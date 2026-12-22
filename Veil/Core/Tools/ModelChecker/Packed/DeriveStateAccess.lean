module

public meta import Lean
public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public meta import Veil.Core.Tools.ModelChecker.Packed.Layout

/-!
# Automatic `StateAccess` Derivation for `Packed1` and `PackedK`

Given any concrete Veil `State` type (`State FieldConcreteType`), runs `computeStateBitLayout`
from `Layout.lean` (or uses a pre-solved co-access-optimized layout), auto-derives O(1) `BitCodec`
instances for all codomain types (including general N-field flat data structures via
`BitCodec.ofEquiv` / `BitCodec.ofProd2` / `BitCodec.prod`), and generates a `@[inline]`
`StateAccess Dom Cod UInt64` (`K = 1`, `≤ 62` bits) or `StateAccess Dom Cod PackedK`
(arbitrary `K ≥ 2`), failing cleanly when a model is unbounded or unsupported so Veil falls
back to the generic A–H engine.
-/

public meta section

open Lean Meta Elab Command

namespace Veil.ModelChecker.Packed

/-- Parse a reduced `List Type` expression into its element expressions. -/
private partial def listExprToArray? (e : Expr) : MetaM (Option (Array Expr)) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then
    return some #[]
  if let some (_, hd, tl) := e.app3? ``List.cons then
    let some rest ← listExprToArray? tl | return none
    return some (#[hd] ++ rest)
  return none

/-- Delaborate a closed type/sort expression cleanly into parenthesized fully-qualified syntax,
    bypassing Veil's `delabVeilTerm` (`veil_term%`) unexpander when elaborating inside a `veil module`. -/
partial def delabClean (e : Expr) : MetaM Term := do
  let e ← instantiateMVars e.consumeMData
  if let some n := e.nat? then
    return Syntax.mkNumLit (toString n)
  if let some (α, p) := e.app2? ``Subtype then
    let αStx ← delabClean α
    let pStx ← PrettyPrinter.delab p
    return ← `(term| (@Subtype $αStx $pStx))
  match e with
  | .const c _ => return mkCIdent c
  | .lit (.natVal n) => return Syntax.mkNumLit (toString n)
  | .app _ _ =>
    e.withApp fun fn args => do
      match fn with
      | .const c _ =>
        let fInfo ← getFunInfoNArgs fn args.size
        let mut explicitArgs : Array Term := #[]
        for i in [:args.size] do
          if h : i < fInfo.paramInfo.size then
            if fInfo.paramInfo[i].isExplicit then
              explicitArgs := explicitArgs.push (← delabClean args[i]!)
          else
            explicitArgs := explicitArgs.push (← delabClean args[i]!)
        if explicitArgs.isEmpty then
          return mkCIdent c
        else
          let head := mkCIdent c
          `(term| ($head $explicitArgs*))
      | _ => PrettyPrinter.delab e
  | _ => PrettyPrinter.delab e

/-- Inspect `ty` to see if it is a non-dependent flat data structure (excluding `Fin`, and
    excluding any structure containing `Prop` or dependent fields). Returns `(structName, #[(fieldName, fieldTy), ...])`
    with all metavariables instantiated and zero escaping local fvars. -/
private def inspectFlatDataStruct? (ty : Expr) : MetaM (Option (Name × Array (Name × Expr))) := do
  let ty ← withTransparency .reducible <| whnf (← instantiateMVars ty)
  let some structName := ty.getAppFn.constName? | return none
  if structName == ``Fin then return none
  let env ← getEnv
  let some sInfo := getStructureInfo? env structName | return none
  if sInfo.fieldNames.isEmpty then return none
  withLocalDeclD `_s ty fun s => do
    let mut fields : Array (Name × Expr) := #[]
    for fname in sInfo.fieldNames do
      let proj ← mkProjection s fname
      let fTy ← instantiateMVars (← inferType proj)
      let fTy ← withTransparency .reducible <| whnf fTy
      if (← isProp fTy) || fTy.containsFVar s.fvarId! || fTy.hasMVar then
        return none
      fields := fields.push (fname, fTy)
    return some (structName, fields)

/-- Ensure a `BitCodec` instance exists for `ty`, recursively auto-deriving O(1) bit-packing
    codecs for flat data structures (1-field via `BitCodec.ofEquiv`, 2-field via `BitCodec.ofProd2`,
    general N-field via right-nested `BitCodec.prod` + `BitCodec.ofEquiv`), and `BitCodec.ofFinEncodable`
    for enums / `Fin n`. No-op if `BitCodec ty` is already synthesizable. -/
partial def ensureBitCodecForType (ty : Expr) (isLocal : Bool := false) : CommandElabM Unit := do
  let ty ← liftTermElabM do
    let ty ← instantiateMVars ty
    withTransparency .reducible <| whnf ty
  if ty.isConstOf ``Bool || ty.isConstOf ``Unit || ty.isConstOf ``PUnit then
    return
  let already ← liftTermElabM do
    let instTy := mkApp (mkConst ``BitCodec) ty
    match ← trySynthInstance instTy with
    | .some _ => pure true
    | _ => pure false
  if already then
    return
  let emitInst (tyStx rhsStx : Term) : CommandElabM Unit := do
    let cmd ←
      if isLocal then
        `(command|
          @[inline] local instance : Veil.ModelChecker.Packed.BitCodec $tyStx := $rhsStx)
      else
        `(command|
          @[inline] instance : Veil.ModelChecker.Packed.BitCodec $tyStx := $rhsStx)
    elabCommand cmd
  -- Finite-set codomains (`BitVecAsFinset`, `ArrayAsFinset`, `OrdList`, `OrdArray`)
  if let some headName := ty.getAppFn.constName? then
    let args := ty.getAppArgs
    if h0 : 0 < args.size then
      let elemTy := args[0]
      if headName == ``Veil.BitVecAsFinset then
        let (tyStx, elemStx) ← liftTermElabM do pure (← delabClean ty, ← delabClean elemTy)
        let rhs ← `(Veil.ModelChecker.Packed.BitCodec.ofBitVecAsFinset $elemStx (by decide))
        emitInst tyStx rhs
        return
      if headName == ``Veil.ArrayAsFinset then
        let (tyStx, elemStx) ← liftTermElabM do pure (← delabClean ty, ← delabClean elemTy)
        let rhs ← `(Veil.ModelChecker.Packed.BitCodec.ofArrayAsFinset $elemStx (by decide))
        emitInst tyStx rhs
        return
      if headName == ``OrdList then
        let (tyStx, elemStx) ← liftTermElabM do pure (← delabClean ty, ← delabClean elemTy)
        let rhs ← `(Veil.ModelChecker.Packed.BitCodec.ofOrdList $elemStx (by decide))
        emitInst tyStx rhs
        return
      if headName == ``OrdArray then
        let (tyStx, elemStx) ← liftTermElabM do pure (← delabClean ty, ← delabClean elemTy)
        let rhs ← `(Veil.ModelChecker.Packed.BitCodec.ofOrdArray $elemStx (by decide))
        emitInst tyStx rhs
        return
  -- Check if `ty` is a flat data structure (e.g. `CacheEntry`, `MsgEntry`, `Fork`, `Prod`, or N-field record).
  let flatInfo? ← liftTermElabM <| inspectFlatDataStruct? ty
  if let some (_structName, fields) := flatInfo? then
    for (_, fTy) in fields do
      ensureBitCodecForType fTy isLocal
    let (tyStx, fieldTyStxs) ← liftTermElabM do
      let tyStx ← delabClean ty
      let fStxs ← fields.mapM fun (_, fTy) => delabClean fTy
      pure (tyStx, fStxs)
    let n := fields.size
    if n == 1 then
      let f0 := mkIdent fields[0]!.1
      let rhs ← `(Veil.ModelChecker.Packed.BitCodec.ofEquiv
        (fun (s : $tyStx) => s.$f0)
        (fun a => ⟨a⟩)
        (fun ⟨_⟩ => rfl))
      emitInst tyStx rhs
      return
    else if n == 2 then
      let f0 := mkIdent fields[0]!.1
      let f1 := mkIdent fields[1]!.1
      let rhs ← `(Veil.ModelChecker.Packed.BitCodec.ofProd2
        (fun (s : $tyStx) => (s.$f0, s.$f1))
        (fun a b => ⟨a, b⟩)
        (fun ⟨_, _⟩ => rfl)
        (by decide))
      emitInst tyStx rhs
      return
    else
      -- General N-field (`N ≥ 3`) flat data structure: right-nested `BitCodec.prod` + `BitCodec.ofEquiv`
      let mut codecStx ← `(inferInstanceAs (Veil.ModelChecker.Packed.BitCodec $(fieldTyStxs[n - 1]!)))
      for k in [0 : n - 1] do
        let i := n - 2 - k
        let ci ← `(inferInstanceAs (Veil.ModelChecker.Packed.BitCodec $(fieldTyStxs[i]!)))
        codecStx ← `(Veil.ModelChecker.Packed.BitCodec.prod $ci $codecStx (by decide))
      let sId := mkIdent `s
      let mut toTupleStx ← `($sId.$(mkIdent fields[n - 1]!.1))
      for k in [0 : n - 1] do
        let i := n - 2 - k
        let fi := mkIdent fields[i]!.1
        toTupleStx ← `(($sId.$fi, $toTupleStx))
      let xs : Array Ident := (Array.range n).map fun i => mkIdent (Name.mkSimple s!"x{i}")
      let mut patStx : TSyntax `term := xs[n - 1]!
      for k in [0 : n - 1] do
        let i := n - 2 - k
        patStx ← `(($(xs[i]!), $patStx))
      let holes : Array (TSyntax `term) ← (Array.range n).mapM fun _ => `(_)
      let rhs ← `(@Veil.ModelChecker.Packed.BitCodec.ofEquiv $tyStx _ $codecStx
        (fun ($sId : $tyStx) => $toTupleStx)
        (fun $patStx => ⟨$[$xs],*⟩)
        (fun ⟨$[$holes],*⟩ => rfl))
      emitInst tyStx rhs
      return
  -- Fallback: `BitCodec.ofFinEncodable` (O(1) for `Fin n` and Veil `enum`s)
  let tyStx ← liftTermElabM <| delabClean ty
  let rhs ← `(Veil.ModelChecker.Packed.BitCodec.ofFinEncodable $tyStx (by decide))
  emitInst tyStx rhs

/-- Programmatic core for deriving `StateAccess Dom Cod PackedTy` (shared by
    `#veil_pack_model` and `#model_check` auto-dispatch).
    Supports arbitrary field arity `N` (`0, 1, 2, 3, 4, ...`) and multi-chunk wide fields (`> 62b`).
    Returns `(layout, fieldArities)` on success or throws cleanly on unsupported/unbounded models. -/
def derivePackedStateAccess (instName : Name) (labelStx domStx codStx stateTyStx : Term)
    (asInstance : Bool := true) (isLocalBitCodec : Bool := false) (quiet : Bool := false)
    (layout? : Option StateBitLayout := none) :
    CommandElabM (StateBitLayout × Array (FieldBitLayout × Nat)) := do
  let (layout, fieldInfo, labelConstName) ← liftTermElabM do
    let labelTy ← Term.elabType labelStx
    let domExpr ← Term.elabTerm domStx none
    let codExpr ← Term.elabTerm codStx none
    let stateTy ← Term.elabType stateTyStx
    Term.synthesizeSyntheticMVarsNoPostponing
    let labelTy ← instantiateMVars labelTy
    let domExpr ← instantiateMVars domExpr
    let codExpr ← instantiateMVars codExpr
    let stateTy ← instantiateMVars stateTy
    let some labelConstName := labelTy.getAppFn.constName?
      | throwError "expected inductive State.Label type"
    let layout ← match layout? with
      | some l => pure l
      | none =>
        let some l ← computeStateBitLayout stateTy
          | throwError "state type is unbounded or infeasible for packed layout; use generic engine"
        pure l
    if layout.fields.isEmpty then
      throwError "empty state structure; use generic engine"
    if layout.numWords == 0 then
      throwError "packed layout requires 0 words; use generic engine"
    let mut info : Array (FieldBitLayout × Nat × Expr) := #[]
    for fl in layout.fields do
      let ctor := mkConst (labelConstName ++ fl.name)
      let some domList ← listExprToArray? (mkApp domExpr ctor)
        | throwError "could not determine domain arity for field {fl.name}"
      let codTy ← withTransparency .reducible <| whnf (← instantiateMVars (mkApp codExpr ctor))
      info := info.push (fl, domList.size, codTy)
    pure (layout, info, labelConstName)

  -- Auto-derive O(1) `BitCodec` instances for all codomain types (zero user boilerplate!)
  for (_, _, codTy) in fieldInfo do
    ensureBitCodecForType codTy (isLocal := isLocalBitCodec)

  -- Emit `@[inline] instance` (or `def`) `<instName> : Veil.StateAccess <Dom> <Cod> <TargetTy>`
  let isSingle := layout.numWords == 1
  let targetTyStx ←
    if isSingle then `(term| UInt64)
    else `(term| Veil.ModelChecker.Packed.PackedK)
  let fId := mkIdent `f
  let wId := mkIdent `w
  let faId := mkIdent `fa
  let vId := mkIdent `v
  let mut getAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut setAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (fl, arity, codTy) in fieldInfo do
    let ctorId := mkIdent (labelConstName ++ fl.name)
    let isBool := codTy.isConstOf ``Bool
    let (getRhs, setRhs) ←
      if fl.isChunked then
        let epcLit := Syntax.mkNumLit (toString fl.elemsPerChunk)
        if fl.chunks.size == 2 then
          let c0 := fl.chunks[0]!
          let c1 := fl.chunks[1]!
          let l0 := Syntax.mkNumLit (toString c0.wordIdx)
          let l1 := Syntax.mkNumLit (toString c1.wordIdx)
          let o0 := Syntax.mkNumLit (toString c0.bitOff)
          let o1 := Syntax.mkNumLit (toString c1.bitOff)
          if isBool then
            let g ← `(Veil.ModelChecker.Packed.packedGetRelKChunked2 ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $wId)
            let s ← `(Veil.ModelChecker.Packed.packedSetRelKChunked2 ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $faId $vId $wId)
            pure (g, s)
          else
            let g ← `(Veil.ModelChecker.Packed.packedGetKChunked2 ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $wId)
            let s ← `(Veil.ModelChecker.Packed.packedSetKChunked2 ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $faId $vId $wId)
            pure (g, s)
        else
          -- Hoist N-chunk table (`N ≥ 3`) to a static closed definition to avoid per-call array init
          let chunksDefName := instName ++ (`_chunks ++ fl.name)
          let chunksId := mkIdent chunksDefName
          let locLits : Array Term := fl.chunks.map fun ch =>
            Syntax.mkNumLit (toString ((ch.wordIdx <<< 6) ||| ch.bitOff))
          let chunksCmd ← `(command| def $chunksId:ident : Array Nat := #[$[$locLits],*])
          elabCommand chunksCmd
          if isBool then
            let g ← `(Veil.ModelChecker.Packed.packedGetRelKChunked $chunksId ($epcLit : UInt64) $wId)
            let s ← `(Veil.ModelChecker.Packed.packedSetRelKChunked $chunksId ($epcLit : UInt64) $faId $vId $wId)
            pure (g, s)
          else
            let g ← `(Veil.ModelChecker.Packed.packedGetKChunked $chunksId ($epcLit : UInt64) $wId)
            let s ← `(Veil.ModelChecker.Packed.packedSetKChunked $chunksId ($epcLit : UInt64) $faId $vId $wId)
            pure (g, s)
      else
        let offLit := Syntax.mkNumLit (toString fl.bitOff)
        let laneLit := Syntax.mkNumLit (toString fl.wordIdx)
        let laneGetStx ←
          if isSingle then `($wId)
          else `(Veil.ModelChecker.Packed.PackedK.getWord $wId ($laneLit : USize))
        let wrapSetStx (fnStx : TSyntax `term) : CommandElabM (TSyntax `term) :=
          if isSingle then `($fnStx $wId)
          else `(Veil.ModelChecker.Packed.onLane ($laneLit : USize) ($fnStx) $wId)
        if arity == 0 then
          if isBool then
            let g ← `(Veil.ModelChecker.Packed.packedGetBool0 ($offLit : UInt64) $laneGetStx)
            let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSetBool0 ($offLit : UInt64) $faId $vId))
            pure (g, s)
          else
            let g ← `(Veil.ModelChecker.Packed.packedGet0 ($offLit : UInt64) $laneGetStx)
            let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSet0 ($offLit : UInt64) $faId $vId))
            pure (g, s)
        else
          if isBool then
            let g ← `(Veil.ModelChecker.Packed.packedGetRel ($offLit : UInt64) $laneGetStx)
            let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSetRel ($offLit : UInt64) $faId $vId))
            pure (g, s)
          else
            let g ← `(Veil.ModelChecker.Packed.packedGet ($offLit : UInt64) $laneGetStx)
            let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSet ($offLit : UInt64) $faId $vId))
            pure (g, s)
    let gArm ← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $getRhs)
    let sArm ← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $setRhs)
    getAlts := getAlts.push ⟨gArm.raw⟩
    setAlts := setAlts.push ⟨sArm.raw⟩

  let instId := mkIdent instName
  let cmd ←
    if asInstance then
      `(command|
        @[inline] instance $instId:ident :
            Veil.StateAccess $domStx $codStx $targetTyStx where
          $(mkIdent `getField):ident $fId:ident $wId:ident := match $fId:ident with $getAlts:matchAlt*
          $(mkIdent `setField):ident $fId:ident $faId:ident $vId:ident $wId:ident := match $fId:ident with $setAlts:matchAlt*)
    else
      `(command|
        @[inline, instance_reducible] def $instId:ident :
            Veil.StateAccess $domStx $codStx $targetTyStx where
          $(mkIdent `getField):ident $fId:ident $wId:ident := match $fId:ident with $getAlts:matchAlt*
          $(mkIdent `setField):ident $fId:ident $faId:ident $vId:ident $wId:ident := match $fId:ident with $setAlts:matchAlt*)
  elabCommand cmd
  if !quiet then
    let tag := if isSingle then "Packed1" else s!"PackedK (K={layout.numWords})"
    logInfo m!"[veil_pack] derived {instName} : StateAccess ... {tag} ({layout.totalBits} bits)"
  return (layout, fieldInfo.map fun (fl, ar, _) => (fl, ar))

end Veil.ModelChecker.Packed

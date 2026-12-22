module

public meta import Lean
public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public meta import Veil.Core.Tools.ModelChecker.Packed.Layout

/-!
# Automatic `StateAccess` Derivation for `Packed1`, `Packed2`, and `Packed4`

Given any concrete Veil `State` type (`State FieldConcreteType`), runs `computeStateBitLayout`
from `Layout.lean` (or uses a pre-solved co-access-optimized layout), auto-derives O(1) `BitCodec`
instances for all codomain types (including general N-field flat data structures via
`BitCodec.ofEquiv` / `BitCodec.ofProd2` / `BitCodec.prod`), and generates a `@[inline]`
`StateAccess Dom Cod UInt64` (`K=1`, ≤ 62b), `Packed2` (`K=2`, ≤ 124b), or `Packed4` (`K=3..4`,
≤ 248b), failing cleanly when a model is unbounded or unsupported so Veil falls back to the
generic A–H engine.
-/

public meta section

open Lean Meta Elab Command

namespace Veil.ModelChecker.Packed

/-- Field arity extracted directly from `State.Label.toDomain`. -/
inductive FieldArity where
  | arity0
  | arity1
  | arity2
  deriving Repr, DecidableEq, Inhabited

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
    `#veil_derive_packed_state_access`, `#veil_pack_model`, and `#model_check` auto-dispatch).
    Returns `(layout, fieldArities)` on success or throws cleanly on unsupported/unbounded models. -/
def derivePackedStateAccess (instName : Name) (labelStx domStx codStx stateTyStx : Term)
    (asInstance : Bool := true) (isLocalBitCodec : Bool := false) (quiet : Bool := false)
    (layout? : Option StateBitLayout := none) :
    CommandElabM (StateBitLayout × Array (FieldBitLayout × FieldArity)) := do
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
          | throwError "state type is unbounded or exceeds 248 bits; use generic engine"
        pure l
    if layout.fields.isEmpty then
      throwError "empty state structure; use generic engine"
    if layout.numWords == 0 || layout.numWords > 4 then
      throwError "packed layout requires {layout.numWords} words ({layout.totalBits} bits); Packed1/Packed2/Packed4 supports ≤ 248 bits"
    let mut info : Array (FieldBitLayout × FieldArity × Expr) := #[]
    for fl in layout.fields do
      let ctor := mkConst (labelConstName ++ fl.name)
      let some domList ← listExprToArray? (mkApp domExpr ctor)
        | throwError "could not determine domain arity for field {fl.name}"
      let arity ← match domList.size with
        | 0 => pure FieldArity.arity0
        | 1 => pure FieldArity.arity1
        | 2 => pure FieldArity.arity2
        | n => throwError "arity-{n} field {fl.name} is not supported in Packed1/Packed2/Packed4; use generic engine"
      let codTy ← withTransparency .reducible <| whnf (← instantiateMVars (mkApp codExpr ctor))
      info := info.push (fl, arity, codTy)
    pure (layout, info, labelConstName)

  -- Auto-derive O(1) `BitCodec` instances for all codomain types (zero user boilerplate!)
  for (_, _, codTy) in fieldInfo do
    ensureBitCodecForType codTy (isLocal := isLocalBitCodec)

  -- Emit `@[inline] instance` (or `def`) `<instName> : Veil.StateAccess <Dom> <Cod> <TargetTy>`
  let reprWords := layout.reprWords
  let targetTyStx ←
    if reprWords == 1 then `(term| UInt64)
    else if reprWords == 2 then `(term| Veil.ModelChecker.Packed.Packed2)
    else `(term| Veil.ModelChecker.Packed.Packed4)
  let fId := mkIdent `f
  let wId := mkIdent `w
  let faId := mkIdent `fa
  let vId := mkIdent `v
  let mut getAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut setAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (fl, arity, codTy) in fieldInfo do
    let ctorId := mkIdent (labelConstName ++ fl.name)
    let offLit := Syntax.mkNumLit (toString fl.bitOff)
    let isBool := codTy.isConstOf ``Bool
    let laneGetStx ←
      if reprWords == 1 then `($wId)
      else if reprWords == 2 then
        if fl.wordIdx == 0 then `(($wId).w0) else `(($wId).w1)
      else
        match fl.wordIdx with
        | 0 => `(($wId).w0)
        | 1 => `(($wId).w1)
        | 2 => `(($wId).w2)
        | _ => `(($wId).w3)
    let wrapSetStx (fnStx : TSyntax `term) : CommandElabM (TSyntax `term) :=
      if reprWords == 1 then `($fnStx $wId)
      else if reprWords == 2 then
        if fl.wordIdx == 0 then `(Veil.ModelChecker.Packed.onW0 ($fnStx) $wId)
        else `(Veil.ModelChecker.Packed.onW1 ($fnStx) $wId)
      else
        match fl.wordIdx with
        | 0 => `(Veil.ModelChecker.Packed.Packed4.onW0 ($fnStx) $wId)
        | 1 => `(Veil.ModelChecker.Packed.Packed4.onW1 ($fnStx) $wId)
        | 2 => `(Veil.ModelChecker.Packed.Packed4.onW2 ($fnStx) $wId)
        | _ => `(Veil.ModelChecker.Packed.Packed4.onW3 ($fnStx) $wId)
    let (getRhs, setRhs) ← match arity with
      | .arity0 =>
        if isBool then
          let g ← `(Veil.ModelChecker.Packed.packedGetBool0 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSetBool0 ($offLit : UInt64) $faId $vId))
          pure (g, s)
        else
          let g ← `(Veil.ModelChecker.Packed.packedGet0 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSet0 ($offLit : UInt64) $faId $vId))
          pure (g, s)
      | .arity1 =>
        if isBool then
          let g ← `(Veil.ModelChecker.Packed.packedGetRel1 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSetRel1 ($offLit : UInt64) $faId $vId))
          pure (g, s)
        else
          let g ← `(Veil.ModelChecker.Packed.packedGet1 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSet1 ($offLit : UInt64) $faId $vId))
          pure (g, s)
      | .arity2 =>
        if isBool then
          let g ← `(Veil.ModelChecker.Packed.packedGetRel2 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSetRel2 ($offLit : UInt64) $faId $vId))
          pure (g, s)
        else
          let g ← `(Veil.ModelChecker.Packed.packedGet2 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSet2 ($offLit : UInt64) $faId $vId))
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
    logInfo m!"[veil_pack] derived {instName} : StateAccess ... Packed{reprWords} ({layout.totalBits} bits)"
  return (layout, fieldInfo.map fun (fl, ar, _) => (fl, ar))

/-- Command `#veil_derive_packed_state_access <instName> <Label> <Dom> <Cod> <StateTy>`
    automatically derives and registers a `@[inline] instance` of `StateAccess Dom Cod UInt64`
    (≤ 62b), `Packed2` (≤ 124b), or `Packed4` (≤ 248b) using `Layout.lean`. -/
elab "#veil_derive_packed_state_access" instId:ident labelStx:term:max domStx:term:max codStx:term:max stateTyStx:term:max : command => do
  discard <| derivePackedStateAccess instId.getId labelStx domStx codStx stateTyStx

end Veil.ModelChecker.Packed

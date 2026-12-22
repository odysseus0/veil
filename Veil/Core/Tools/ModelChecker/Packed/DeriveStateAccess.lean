module

public meta import Lean
public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public meta import Veil.Core.Tools.ModelChecker.Packed.Layout

/-!
# Automatic `StateAccess` Derivation for Universal `PackedK` (`K ≥ 1`)

Auto-derives O(1) `BitCodec` instances for all codomain types (enums, `Fin n`, finite-set codomains,
and arbitrary N-field flat data structures via nested `BitCodec.prod` + `BitCodec.ofEquiv`) and
emits a single `@[inline]` `StateAccess Dom Cod PackedK` for all `K = 1..32`.
-/

public meta section

open Lean Meta Elab Command

namespace Veil.ModelChecker.Packed

private partial def listExprToArray? (e : Expr) : MetaM (Option (Array Expr)) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return some #[]
  if let some (_, hd, tl) := e.app3? ``List.cons then
    return (← listExprToArray? tl).map (#[hd] ++ ·)
  return none

/-- Delaborate a closed type/sort expression cleanly into parenthesized fully-qualified syntax,
    bypassing Veil's `delabVeilTerm` (`veil_term%`) unexpander inside `veil module`. -/
partial def delabClean (e : Expr) : MetaM Term := do
  let e ← instantiateMVars e.consumeMData
  if let some n := e.nat? then return Syntax.mkNumLit (toString n)
  if let some (α, p) := e.app2? ``Subtype then
    return ← `(term| (@Subtype $(← delabClean α) $(← PrettyPrinter.delab p)))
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
        if explicitArgs.isEmpty then return mkCIdent c
        else `(term| ($(mkCIdent c) $explicitArgs*))
      | _ => PrettyPrinter.delab e
  | _ => PrettyPrinter.delab e

private def inspectFlatDataStruct? (ty : Expr) : MetaM (Option (Array (Name × Expr))) := do
  let ty ← withTransparency .reducible <| whnf (← instantiateMVars ty)
  let some structName := ty.getAppFn.constName? | return none
  if structName == ``Fin then return none
  let some sInfo := getStructureInfo? (← getEnv) structName | return none
  if sInfo.fieldNames.isEmpty then return none
  withLocalDeclD `_s ty fun s => do
    let mut fields : Array (Name × Expr) := #[]
    for fname in sInfo.fieldNames do
      let fTy ← withTransparency .reducible <| whnf (← instantiateMVars (← inferType (← mkProjection s fname)))
      if (← isProp fTy) || fTy.containsFVar s.fvarId! || fTy.hasMVar then return none
      fields := fields.push (fname, fTy)
    return some fields

private def finsetCodecTable : Array (Name × Name) := #[
  (``Veil.BitVecAsFinset, ``BitCodec.ofBitVecAsFinset),
  (``Veil.ArrayAsFinset,  ``BitCodec.ofArrayAsFinset),
  (``OrdList,             ``BitCodec.ofOrdList),
  (``OrdArray,            ``BitCodec.ofOrdArray)
]

/-- Recursively auto-derive a proved 3-axiom `BitCodec` instance for `ty` if none exists yet. -/
partial def ensureBitCodecForType (ty : Expr) (isLocal : Bool := false) : CommandElabM Unit := do
  let ty ← liftTermElabM do withTransparency .reducible <| whnf (← instantiateMVars ty)
  if ty.isConstOf ``Bool || ty.isConstOf ``Unit || ty.isConstOf ``PUnit then return
  if ← liftTermElabM do return (← trySynthInstance (mkApp (mkConst ``BitCodec) ty)) matches .some _ then
    return
  let emitInst (tyStx rhsStx : Term) : CommandElabM Unit := do
    let cmd ← if isLocal then
      `(command| @[inline] local instance : Veil.ModelChecker.Packed.BitCodec $tyStx := $rhsStx)
    else
      `(command| @[inline] instance : Veil.ModelChecker.Packed.BitCodec $tyStx := $rhsStx)
    elabCommand cmd
  -- Finite-set codomains
  if let some headName := ty.getAppFn.constName? then
    let args := ty.getAppArgs
    if h0 : 0 < args.size then
      if let some (_, codecFn) := finsetCodecTable.find? (·.1 == headName) then
        let (tyStx, elemStx) ← liftTermElabM do pure (← delabClean ty, ← delabClean args[0])
        emitInst tyStx (← `($(mkCIdent codecFn) $elemStx (by decide)))
        return
  -- Arbitrary N-field (`N ≥ 1`) flat data structure via right-nested `BitCodec.prod` + `BitCodec.ofEquiv`
  if let some fields ← liftTermElabM <| inspectFlatDataStruct? ty then
    for (_, fTy) in fields do ensureBitCodecForType fTy isLocal
    let (tyStx, fStxs) ← liftTermElabM do
      pure (← delabClean ty, ← fields.mapM fun (_, fTy) => delabClean fTy)
    let n := fields.size
    let sId := mkIdent `s
    let xs : Array Ident := (Array.range n).map fun i => mkIdent (Name.mkSimple s!"x{i}")
    let mut codecStx ← `(inferInstanceAs (Veil.ModelChecker.Packed.BitCodec $(fStxs[n - 1]!)))
    let mut toTupleStx ← `($sId.$(mkIdent fields[n - 1]!.1))
    let mut patStx : TSyntax `term := xs[n - 1]!
    for k in [0 : n - 1] do
      let i := n - 2 - k
      let ci ← `(inferInstanceAs (Veil.ModelChecker.Packed.BitCodec $(fStxs[i]!)))
      codecStx ← `(Veil.ModelChecker.Packed.BitCodec.prod $ci $codecStx (by decide))
      toTupleStx ← `(($sId.$(mkIdent fields[i]!.1), $toTupleStx))
      patStx ← `(($(xs[i]!), $patStx))
    let holes : Array (TSyntax `term) ← (Array.range n).mapM fun _ => `(_)
    let rhs ← `(@Veil.ModelChecker.Packed.BitCodec.ofEquiv $tyStx _ $codecStx
      (fun ($sId : $tyStx) => $toTupleStx)
      (fun $patStx => ⟨$[$xs],*⟩)
      (fun ⟨$[$holes],*⟩ => rfl))
    emitInst tyStx rhs
    return
  -- Fallback: `BitCodec.ofFinEncodable` (`Fin n`, Veil enums, `Option`, etc.)
  let tyStx ← liftTermElabM <| delabClean ty
  emitInst tyStx (← `(Veil.ModelChecker.Packed.BitCodec.ofFinEncodable $tyStx (by decide)))

/-- Emit `@[inline]` `StateAccess Dom Cod PackedK` for a pre-computed `StateBitLayout`,
    auto-deriving all codomain `BitCodec`s. Returns `(field, arity)` pairs for `encode`/`decode`. -/
def derivePackedStateAccess (instName : Name) (layout : StateBitLayout) (labelConstName : Name)
    (domExpr codExpr : Expr) (domStx codStx : Term)
    (asInstance : Bool := true) (isLocalBitCodec : Bool := false) (quiet : Bool := false) :
    CommandElabM (Array (FieldBitLayout × Nat)) := do
  if layout.fields.isEmpty || layout.numWords == 0 then
    throwError "empty or 0-word packed layout; use generic engine"
  let fieldInfo ← liftTermElabM do
    layout.fields.mapM fun fl => do
      let ctor := mkConst (labelConstName ++ fl.name)
      let some domList ← listExprToArray? (mkApp domExpr ctor)
        | throwError "could not determine domain arity for field {fl.name}"
      let codTy ← withTransparency .reducible <| whnf (← instantiateMVars (mkApp codExpr ctor))
      pure (fl, domList.size, codTy)
  for (_, _, codTy) in fieldInfo do
    ensureBitCodecForType codTy (isLocal := isLocalBitCodec)
  let fId := mkIdent `f; let wId := mkIdent `w; let faId := mkIdent `fa; let vId := mkIdent `v
  let mut getAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut setAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (fl, _, _) in fieldInfo do
    let ctorId := mkIdent (labelConstName ++ fl.name)
    let (getRhs, setRhs) ←
      if fl.isChunked then
        let epcLit := Syntax.mkNumLit (toString fl.elemsPerChunk)
        if fl.chunks.size == 2 then
          let (c0, c1) := (fl.chunks[0]!, fl.chunks[1]!)
          let (l0, l1) := (Syntax.mkNumLit (toString c0.wordIdx), Syntax.mkNumLit (toString c1.wordIdx))
          let (o0, o1) := (Syntax.mkNumLit (toString c0.bitOff), Syntax.mkNumLit (toString c1.bitOff))
          pure (
            ← `(Veil.ModelChecker.Packed.packedGetChunked2 ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $wId),
            ← `(Veil.ModelChecker.Packed.packedSetChunked2 ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $faId $vId $wId))
        else
          let chunksId := mkIdent (instName ++ (`_chunks ++ fl.name))
          let locLits : Array Term := fl.chunks.map fun ch =>
            Syntax.mkNumLit (toString ((ch.wordIdx <<< 6) ||| ch.bitOff))
          elabCommand (← `(command| def $chunksId:ident : Array Nat := #[$[$locLits],*]))
          pure (
            ← `(Veil.ModelChecker.Packed.packedGetChunked $chunksId ($epcLit : UInt64) $wId),
            ← `(Veil.ModelChecker.Packed.packedSetChunked $chunksId ($epcLit : UInt64) $faId $vId $wId))
      else
        let laneLit := Syntax.mkNumLit (toString fl.wordIdx)
        let offLit := Syntax.mkNumLit (toString fl.bitOff)
        pure (
          ← `(Veil.ModelChecker.Packed.packedGet ($laneLit : USize) ($offLit : UInt64) $wId),
          ← `(Veil.ModelChecker.Packed.packedSet ($laneLit : USize) ($offLit : UInt64) $faId $vId $wId))
    getAlts := getAlts.push ⟨(← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $getRhs)).raw⟩
    setAlts := setAlts.push ⟨(← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $setRhs)).raw⟩
  let instId := mkIdent instName
  let cmd ← if asInstance then
    `(command|
      @[inline] instance $instId:ident : Veil.StateAccess $domStx $codStx Veil.ModelChecker.Packed.PackedK where
        $(mkIdent `getField):ident $fId:ident $wId:ident := match $fId:ident with $getAlts:matchAlt*
        $(mkIdent `setField):ident $fId:ident $faId:ident $vId:ident $wId:ident := match $fId:ident with $setAlts:matchAlt*)
  else
    `(command|
      @[inline, instance_reducible] def $instId:ident : Veil.StateAccess $domStx $codStx Veil.ModelChecker.Packed.PackedK where
        $(mkIdent `getField):ident $fId:ident $wId:ident := match $fId:ident with $getAlts:matchAlt*
        $(mkIdent `setField):ident $fId:ident $faId:ident $vId:ident $wId:ident := match $fId:ident with $setAlts:matchAlt*)
  elabCommand cmd
  if !quiet then
    logInfo m!"[veil_pack] derived {instName} : StateAccess ... PackedK (K={layout.numWords}) ({layout.totalBits} bits)"
  return fieldInfo.map fun (fl, ar, _) => (fl, ar)

end Veil.ModelChecker.Packed

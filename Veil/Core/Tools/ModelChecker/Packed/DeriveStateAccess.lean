module

public meta import Lean
public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public meta import Veil.Core.Tools.ModelChecker.Packed.Layout

/-!
# Automatic `StateAccess` & `LawfulStateAccess` Derivation for Universal `PackedK` (`K ≥ 1`)

Auto-derives O(1) proved 3-axiom `BitCodec` instances for all codomain types (enums, `Fin n`,
`Option α`, finite-set codomains, and arbitrary N-field flat data structures via nested
`BitCodec.prod` + `BitCodec.ofEquiv`), verifies `BitCodec.width == fl.elemBits` and
`FinDomain.card == fl.domCard` in the Lean kernel via `by decide`, and emits BOTH:
1. `@[inline]` `Veil.StateAccess Dom Cod PackedK` (all `K = 1..32`), and
2. Kernel-checked `Veil.LawfulStateAccess Dom Cod PackedK` (strictly 3 axioms, zero `sorry`).

All commands elaborate through `elabCommandChecked`, which throws on any elaboration error or
`sorry` warning so `#model_check` auto-dispatch always rolls back cleanly to generic Veil.
-/

public meta section

open Lean Meta Elab Command

namespace Veil.ModelChecker.Packed

/-- Elaborate a generated command and throw on ANY new error message or `sorry` warning. -/
def elabCommandChecked (cmd : Command) : CommandElabM Unit := do
  let nBefore := (← get).messages.toList.length
  elabCommand cmd
  let newMsgs := (← get).messages.toList.drop nBefore
  let mut errs : List String := []
  for m in newMsgs do
    if m.severity == .error then
      errs := errs ++ [← m.data.toString]
    else if m.severity == .warning then
      let s ← m.data.toString
      if (s.splitOn "sorry").length > 1 then
        errs := errs ++ [s]
  if !errs.isEmpty then
    throwError "packed model command elaboration failed:\n{"\n".intercalate errs}"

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
    elabCommandChecked cmd
  -- Finite-set codomains
  if let some headName := ty.getAppFn.constName? then
    let args := ty.getAppArgs
    if h0 : 0 < args.size then
      if let some (_, codecFn) := finsetCodecTable.find? (·.1 == headName) then
        let (tyStx, elemStx) ← liftTermElabM do pure (← delabClean ty, ← delabClean args[0])
        emitInst tyStx (← `($(mkCIdent codecFn) $elemStx (by decide)))
        return
  -- `Option α` via proved 3-axiom `BitCodec.option` (requires only `BitCodec α`, not `FinEncodable α`)
  if let some innerTy := ty.app1? ``Option then
    ensureBitCodecForType innerTy isLocal
    let (tyStx, innerStx) ← liftTermElabM do pure (← delabClean ty, ← delabClean innerTy)
    let innerInst ← `(inferInstanceAs (Veil.ModelChecker.Packed.BitCodec $innerStx))
    emitInst tyStx (← `(Veil.ModelChecker.Packed.BitCodec.option $innerInst (by decide)))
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
  -- Fallback: `BitCodec.ofFinEncodable` (`Fin n`, Veil enums, etc.)
  let tyStx ← liftTermElabM <| delabClean ty
  emitInst tyStx (← `(Veil.ModelChecker.Packed.BitCodec.ofFinEncodable $tyStx (by decide)))

/-- Emit `@[inline]` `StateAccess Dom Cod PackedK` AND kernel-checked `LawfulStateAccess Dom Cod PackedK`
    for a pre-computed `StateBitLayout`, auto-deriving all codomain `BitCodec`s and verifying every
    field's `BitCodec.width == fl.elemBits` and `FinDomain.card == fl.domCard` in the kernel.
    Returns `(field, arity)` pairs for `encode`/`decode`. -/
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
      let codStxI ← delabClean codTy
      pure (fl, domList.size, codTy, codStxI)
  for (_, _, codTy, _) in fieldInfo do
    ensureBitCodecForType codTy (isLocal := isLocalBitCodec)

  let fId := mkIdent `f; let wId := mkIdent `w; let faId := mkIdent `fa; let vId := mkIdent `v
  let v0Id := mkIdent `v0; let hszId := mkIdent `hsz
  let gId := mkIdent `g; let decId := mkIdent `dec; let hfgId := mkIdent `hfg
  let haggId := mkIdent `hagg; let hdisjId := mkIdent `hdisj
  let kLit := Syntax.mkNumLit (toString layout.numWords)
  let mut getAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut setAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut chunksAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut sameCases : Array (TSyntax `tactic) := #[]
  let mut aggCases : Array (TSyntax `tactic) := #[]
  let mut otherCases : Array (TSyntax `tactic) := #[]
  let mut szCases : Array (TSyntax `tactic) := #[]
  let mut cwCases : Array (TSyntax `tactic) := #[]
  let mut absCases : Array (TSyntax `tactic) := #[]
  let mut checkConjs : Array Term := #[]

  for (fl, _, _, codStxI) in fieldInfo do
    let ctorId := mkIdent (labelConstName ++ fl.name)
    let cardLit := Syntax.mkNumLit (toString fl.domCard)
    let widthLit := Syntax.mkNumLit (toString fl.elemBits)
    let totLit := Syntax.mkNumLit (toString fl.totalBits)
    -- Kernel check that synthesized `BitCodec` width and `FinDomain` cardinality match the layout
    checkConjs := checkConjs.push (← `(
      Veil.ModelChecker.Packed.BitCodec.width $codStxI == $widthLit &&
      Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) == $cardLit))

    let ctorShortId := mkIdent fl.name
    let (getRhs, setRhs, fieldChunksRhs, sameTac, aggTac, otherTac, szTac, cwTac, absTac) ←
      if fl.isChunked then
        let epcLit := Syntax.mkNumLit (toString fl.elemsPerChunk)
        if fl.chunks.size == 2 then
          let (c0, c1) := (fl.chunks[0]!, fl.chunks[1]!)
          let (l0, l1) := (Syntax.mkNumLit (toString c0.wordIdx), Syntax.mkNumLit (toString c1.wordIdx))
          let (o0, o1) := (Syntax.mkNumLit (toString c0.bitOff), Syntax.mkNumLit (toString c1.bitOff))
          let w0Lit := Syntax.mkNumLit (toString (fl.elemsPerChunk * fl.elemBits))
          let w1Lit := Syntax.mkNumLit (toString ((fl.domCard - fl.elemsPerChunk) * fl.elemBits))
          let sameT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              exact Veil.ModelChecker.Packed.packedGetChunked2_packedSetChunked2_same
                ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $decId $faId $vId $wId
                (by simp [Veil.ModelChecker.Packed.validChunked2, Veil.ModelChecker.Packed.chunkDisjoint, hc, hw] <;> decide))
          let aggT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              have h := Veil.ModelChecker.Packed.packedSetChunked2_agreesOutside
                ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $faId $vId $wId
                (by simp [Veil.ModelChecker.Packed.validChunked2, Veil.ModelChecker.Packed.chunkDisjoint, hc, hw] <;> decide)
              simp [hc, hw] at h
              exact h)
          let otherT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              exact Veil.ModelChecker.Packed.packedGetChunked2_eq_of_agreesOutside
                ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64)
                $haggId
                (by simp [Veil.ModelChecker.Packed.validChunked2, Veil.ModelChecker.Packed.chunkDisjoint, hc, hw] <;> decide)
                (by simp [hc, hw]; exact $hdisjId))
          let szT ← `(tactic|
            case $ctorShortId:ident =>
              exact Veil.ModelChecker.Packed.packedSetChunked2_words_size $kLit
                ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $faId $vId $wId
                (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide))
                (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide)) $hszId)
          let cwT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              have h := Veil.ModelChecker.Packed.packedSetChunked2_isChunkWriter $kLit
                ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $faId $vId
                (by decide)
                (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide))
                (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide))
                (by simp [Veil.ModelChecker.Packed.validChunked2, Veil.ModelChecker.Packed.chunkDisjoint, hc, hw] <;> decide)
              simp [hc, hw] at h
              exact h)
          let absT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              exact Veil.ModelChecker.Packed.packedSetChunked2_allNone_absorb $kLit
                ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $decId $faId $vId $v0Id $wId
                (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide))
                (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide)) $hszId
                (by simp [Veil.ModelChecker.Packed.validChunked2, Veil.ModelChecker.Packed.chunkDisjoint, hc, hw] <;> decide))
          pure (
            ← `(Veil.ModelChecker.Packed.packedGetChunked2 ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $wId),
            ← `(Veil.ModelChecker.Packed.packedSetChunked2 ($l0 : USize) ($l1 : USize) ($o0 : UInt64) ($o1 : UInt64) ($epcLit : UInt64) $faId $vId $wId),
            ← `([($l0, $o0, $w0Lit), ($l1, $o1, $w1Lit)]),
            sameT, aggT, otherT, szT, cwT, absT)
        else
          let chunksId := mkIdent (instName ++ (`_chunks ++ fl.name))
          let locLits : Array Term := fl.chunks.map fun ch =>
            Syntax.mkNumLit (toString ((ch.wordIdx <<< 6) ||| ch.bitOff))
          elabCommandChecked (← `(command| def $chunksId:ident : Array Nat := #[$[$locLits],*]))
          let sameT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              exact Veil.ModelChecker.Packed.packedGetChunked_packedSetChunked_same
                $chunksId ($epcLit : UInt64) $decId $faId $vId $wId
                (by rw [hc, hw]; decide))
          let aggT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              have h := Veil.ModelChecker.Packed.packedSetChunked_agreesOutside
                $chunksId ($epcLit : UInt64) $faId $vId $wId
                (by rw [hc, hw]; decide)
              simp [hc, hw] at h
              exact h)
          let otherT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              exact Veil.ModelChecker.Packed.packedGetChunked_eq_of_agreesOutside
                $chunksId ($epcLit : UInt64)
                $haggId (by rw [hc, hw]; decide) (by simp [hc, hw]; exact $hdisjId))
          let szT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              exact Veil.ModelChecker.Packed.packedSetChunked_words_size $kLit
                $chunksId ($epcLit : UInt64) $faId $vId $wId
                (by rw [hc, hw]; decide) (by decide) $hszId)
          let cwT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              have h := Veil.ModelChecker.Packed.packedSetChunked_isChunkWriter $kLit
                $chunksId ($epcLit : UInt64) $faId $vId
                (by decide) (by rw [hc, hw]; decide) (by decide)
              simp [hc, hw] at h
              exact h)
          let absT ← `(tactic|
            case $ctorShortId:ident =>
              have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
              have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
              exact Veil.ModelChecker.Packed.packedSetChunked_allNone_absorb $kLit
                $chunksId ($epcLit : UInt64) $decId $faId $vId $v0Id $wId
                (by rw [hc, hw]; decide) (by decide) $hszId)
          pure (
            ← `(Veil.ModelChecker.Packed.packedGetChunked $chunksId ($epcLit : UInt64) $wId),
            ← `(Veil.ModelChecker.Packed.packedSetChunked $chunksId ($epcLit : UInt64) $faId $vId $wId),
            ← `(Veil.ModelChecker.Packed.chunkEntries $chunksId $epcLit $cardLit $widthLit),
            sameT, aggT, otherT, szT, cwT, absT)
      else
        let laneLit := Syntax.mkNumLit (toString fl.wordIdx)
        let offLit := Syntax.mkNumLit (toString fl.bitOff)
        let sameT ← `(tactic|
          case $ctorShortId:ident =>
            have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
            have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
            exact Veil.ModelChecker.Packed.packedGet_packedSet_same
              ($laneLit : USize) ($offLit : UInt64) $decId $faId $vId $wId
              (by rw [hc, hw]; decide))
        let aggT ← `(tactic|
          case $ctorShortId:ident =>
            have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
            have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
            have h := Veil.ModelChecker.Packed.packedSet_agreesOutside
              ($laneLit : USize) ($offLit : UInt64) $faId $vId $wId
              (by rw [hc, hw]; decide)
            simp [hc, hw] at h
            exact h)
        let otherT ← `(tactic|
          case $ctorShortId:ident =>
            have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
            have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
            exact Veil.ModelChecker.Packed.packedGet_eq_of_agreesOutside
              ($laneLit : USize) ($offLit : UInt64)
              $haggId (by rw [hc, hw]; decide) (by simp [hc, hw]; exact $hdisjId))
        let szT ← `(tactic|
          case $ctorShortId:ident =>
            exact Veil.ModelChecker.Packed.packedSet_words_size $kLit
              ($laneLit : USize) ($offLit : UInt64) $faId $vId $wId
              (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide)) $hszId)
        let cwT ← `(tactic|
          case $ctorShortId:ident =>
            have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
            have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
            have h := Veil.ModelChecker.Packed.packedSet_isChunkWriter $kLit
              ($laneLit : USize) ($offLit : UInt64) $faId $vId
              (by decide)
              (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide))
              (by rw [hc, hw]; decide)
            simp [hc, hw] at h
            exact h)
        let absT ← `(tactic|
          case $ctorShortId:ident =>
            have hc : Veil.ModelChecker.Packed.FinDomain.card ($domStx $ctorId) = $cardLit := by decide
            have hw : Veil.ModelChecker.Packed.BitCodec.width $codStxI = $widthLit := by decide
            exact Veil.ModelChecker.Packed.packedSet_allNone_absorb $kLit
              ($laneLit : USize) ($offLit : UInt64) $decId $faId $vId $v0Id $wId
              (Veil.ModelChecker.Packed.usize_toNat_lt_of_lt (by decide) (by decide)) $hszId (by rw [hc, hw]; decide))
        pure (
          ← `(Veil.ModelChecker.Packed.packedGet ($laneLit : USize) ($offLit : UInt64) $wId),
          ← `(Veil.ModelChecker.Packed.packedSet ($laneLit : USize) ($offLit : UInt64) $faId $vId $wId),
          ← `([($laneLit, $offLit, $totLit)]),
          sameT, aggT, otherT, szT, cwT, absT)

    getAlts := getAlts.push ⟨(← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $getRhs)).raw⟩
    setAlts := setAlts.push ⟨(← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $setRhs)).raw⟩
    chunksAlts := chunksAlts.push ⟨(← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $fieldChunksRhs)).raw⟩
    sameCases := sameCases.push sameTac
    aggCases := aggCases.push aggTac
    otherCases := otherCases.push otherTac
    szCases := szCases.push szTac
    cwCases := cwCases.push cwTac
    absCases := absCases.push absTac

  -- Kernel-checked codec width & domain cardinality assertion across all fields
  let mut allChecks := checkConjs[0]!
  for i in [1 : checkConjs.size] do
    allChecks ← `($allChecks && $(checkConjs[i]!))
  elabCommandChecked (← `(command| example : ($allChecks) = true := by decide))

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
  elabCommandChecked cmd

  -- Auto-emit kernel-checked `LawfulStateAccess Dom Cod PackedK` (strictly 3 axioms, O(N) proof size)
  let chunksFnId := mkIdent (instName ++ `_fieldChunks)
  let chunksDisjId := mkIdent (instName ++ `_chunksDisjoint_ne)
  let labelId := mkIdent labelConstName
  elabCommandChecked (← `(command|
    @[reducible] def $chunksFnId:ident ($fId:ident : $labelId) : List (Nat × Nat × Nat) :=
      match $fId:ident with $chunksAlts:matchAlt*))
  elabCommandChecked (← `(command|
    theorem $chunksDisjId:ident ($fId:ident $gId:ident : $labelId) ($hfgId:ident : $fId ≠ $gId) :
        Veil.ModelChecker.Packed.chunksDisjoint ($chunksFnId $fId) ($chunksFnId $gId) = true := by
      cases $fId:ident <;> cases $gId:ident <;> (first | exact absurd rfl $hfgId | decide)))

  let lawfulId := mkIdent (instName ++ `lawful)
  let sameProof : Term ← `(by cases $fId:ident; $[$sameCases:tactic]*)
  let otherProof : Term ← `(by
    have $haggId:ident : Veil.ModelChecker.Packed.AgreesOutside ($chunksFnId $fId) $wId
        (@Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $fId $faId $vId $wId) := by
      cases $fId:ident
      $[$aggCases:tactic]*
    have $hdisjId:ident : Veil.ModelChecker.Packed.chunksDisjoint ($chunksFnId $fId) ($chunksFnId $gId) = true :=
      $chunksDisjId $fId $gId $hfgId
    cases $gId:ident
    $[$otherCases:tactic]*)
  let lawfulBody : Term ← `(@Veil.LawfulStateAccess.mk _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId
    (fun $fId $decId $faId $vId $wId => $sameProof)
    (fun $fId $gId $hfgId $faId $vId $wId => $otherProof))
  let lawfulCmd ← if asInstance then
    `(command|
      instance $lawfulId:ident :
          @Veil.LawfulStateAccess _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId := $lawfulBody)
  else
    `(command|
      theorem $lawfulId:ident :
          @Veil.LawfulStateAccess _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId := $lawfulBody)
  elabCommandChecked lawfulCmd

  -- Auto-emit kernel-checked `setField` size preservation, `IsChunkWriter`, `allNonePat` absorption,
  -- and disjoint-field commutativity for `LawfulPackedKModel` and `PackedKRefinement` proofs.
  let setSzId := mkIdent (instName ++ `setField_words_size)
  elabCommandChecked (← `(command|
    theorem $setSzId:ident ($fId:ident : $labelId)
        ($faId:ident : Veil.FieldUpdatePat ($domStx $fId))
        ($vId:ident : Veil.CanonicalField ($domStx $fId) ($codStx $fId))
        ($wId:ident : Veil.ModelChecker.Packed.PackedK)
        ($hszId:ident : ($wId).words.size = $kLit) :
        (@Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $fId $faId $vId $wId).words.size = $kLit := by
      cases $fId:ident
      $[$szCases:tactic]*))

  let setCwId := mkIdent (instName ++ `setField_isChunkWriter)
  elabCommandChecked (← `(command|
    theorem $setCwId:ident ($fId:ident : $labelId)
        ($faId:ident : Veil.FieldUpdatePat ($domStx $fId))
        ($vId:ident : Veil.CanonicalField ($domStx $fId) ($codStx $fId)) :
        Veil.ModelChecker.Packed.IsChunkWriter ($chunksFnId $fId) $kLit
          (@Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $fId $faId $vId) := by
      cases $fId:ident
      $[$cwCases:tactic]*))

  let setAbsId := mkIdent (instName ++ `setField_absorb)
  elabCommandChecked (← `(command|
    theorem $setAbsId:ident ($fId:ident : $labelId)
        ($decId:ident : Veil.IteratedProd (($domStx $fId).map DecidableEq))
        ($faId:ident : Veil.FieldUpdatePat ($domStx $fId))
        ($vId:ident $v0Id:ident : Veil.CanonicalField ($domStx $fId) ($codStx $fId))
        ($wId:ident : Veil.ModelChecker.Packed.PackedK)
        ($hszId:ident : ($wId).words.size = $kLit) :
        @Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $fId $faId $vId
          (@Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $fId
            (Veil.ModelChecker.Packed.allNonePat ($domStx $fId)) $v0Id $wId) =
        @Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $fId
          (Veil.ModelChecker.Packed.allNonePat ($domStx $fId)) (($v0Id).set $decId $faId $vId) $wId := by
      cases $fId:ident
      $[$absCases:tactic]*))

  let fa2Id := mkIdent `fa2; let v2Id := mkIdent `v2; let hvalId := mkIdent `hval
  let setCommId := mkIdent (instName ++ `setField_comm)
  elabCommandChecked (← `(command|
    theorem $setCommId:ident ($fId:ident $gId:ident : $labelId) ($hfgId:ident : $fId ≠ $gId)
        ($faId:ident : Veil.FieldUpdatePat ($domStx $fId))
        ($vId:ident : Veil.CanonicalField ($domStx $fId) ($codStx $fId))
        ($fa2Id:ident : Veil.FieldUpdatePat ($domStx $gId))
        ($v2Id:ident : Veil.CanonicalField ($domStx $gId) ($codStx $gId))
        ($wId:ident : Veil.ModelChecker.Packed.PackedK)
        ($hvalId:ident : ($wId).ValidWords $kLit) :
        @Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $fId $faId $vId
          (@Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $gId $fa2Id $v2Id $wId) =
        @Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $gId $fa2Id $v2Id
          (@Veil.StateAccess.setField _ $domStx $codStx Veil.ModelChecker.Packed.PackedK $instId $fId $faId $vId $wId) := by
      exact Veil.ModelChecker.Packed.IsChunkWriter.comm (by decide)
        ($setCwId $fId $faId $vId) ($setCwId $gId $fa2Id $v2Id) ($chunksDisjId $fId $gId $hfgId) $hvalId))

  if !quiet then
    logInfo m!"[veil_pack] derived {instName} : StateAccess ... PackedK (K={layout.numWords}) ({layout.totalBits} bits)"
  return fieldInfo.map fun (fl, ar, _, _) => (fl, ar)

end Veil.ModelChecker.Packed

module

public meta import Lean
public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Layout

/-!
# Automatic `StateAccess` Derivation for `Packed1` (`UInt64`) & `Packed2`

Given any concrete Veil `State` type (`State FieldConcreteType`), runs `computeStateBitLayout`
from `Layout.lean` and generates a `@[inline] instance : StateAccess Dom Cod UInt64` (for ≤ 62b)
or `StateAccess Dom Cod Packed2` (for ≤ 124b), failing cleanly when a model is unbounded so
Veil falls back to the generic A–H engine.
-/

public meta section

open Lean Meta Elab Command

namespace Veil.ModelChecker.Packed

/-- Extract the domain type `D` (if arity-1) and codomain type `V` from a concrete Veil field type. -/
private def fieldDomCodInfo (fieldTy : Expr) : MetaM (Option (Option Expr × Expr)) := do
  let ty ← withTransparency .reducible <| whnf fieldTy
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if let some name := fn.constName? then
    if name == ``Veil.ArrayAsFinset || name == ``Veil.BitVecAsFinset || name == ``Std.ExtTreeSet then
      if h : 0 < args.size then
        return some (some args[0], mkConst ``Bool)
    if name == ``Veil.ArrayAsFinmap then
      if h : 2 < args.size then
        return some (some args[0], args[2])
    if name == ``Std.ExtTreeMap then
      if h : 1 < args.size then
        return some (some args[0], args[1])
  return some (none, fieldTy)

/-- Unwrap `Veil.IteratedProd' [D]` into `D`. -/
private def unwrapUnaryDom (domTy : Expr) : MetaM (Option Expr) := do
  let domW ← whnf domTy
  -- `IteratedProd' [D]` reduces to `D` (for unary) or `D × PUnit`
  if let some (d, rest) := domW.app2? ``Prod then
    let restW ← whnf rest
    if restW.isConstOf ``Unit || restW.isConstOf ``PUnit then
      return some d
    return none
  return some domW

/-- Command `#veil_derive_packed_state_access <instName> <Label> <Dom> <Cod> <StateTy>`
    automatically derives and registers a `@[inline] instance` of `StateAccess Dom Cod UInt64`
    (if ≤ 62b) or `StateAccess Dom Cod Packed2` (if ≤ 124b) using `Layout.lean`. -/
elab "#veil_derive_packed_state_access" instId:ident labelStx:term:max domStx:term:max codStx:term:max stateTyStx:term:max : command => do
  let (layout, fieldInfo, labelTy, domExpr, codExpr) ← liftTermElabM do
    let labelTy ← Term.elabType labelStx
    let domExpr ← Term.elabTerm domStx none
    let codExpr ← Term.elabTerm codStx none
    let stateTy ← Term.elabType stateTyStx
    let some layout ← computeStateBitLayout stateTy
      | throwError "state type is unbounded or exceeds 248 bits; use generic engine"
    if layout.numWords > 2 then
      throwError "packed layout requires {layout.numWords} words ({layout.totalBits} bits); Packed1/Packed2 supports ≤ 124 bits"
    let dummy ← mkFreshExprMVar stateTy
    let mut info : Array (FieldBitLayout × Option Expr × Expr) := #[]
    for fl in layout.fields do
      let proj ← mkProjection dummy fl.name
      let fTy ← inferType proj
      let some (dom?, codTy) ← fieldDomCodInfo fTy
        | throwError "unsupported field type for {fl.name}"
      let dom1? ← match dom? with
        | some d => unwrapUnaryDom d
        | none => pure none
      info := info.push (fl, dom1?, codTy)
    pure (layout, info, labelTy, domExpr, codExpr)

  -- Emit `@[inline] instance <instId> : Veil.StateAccess <Dom> <Cod> <TargetTy>`
  let some labelConstName := labelTy.getAppFn.constName?
    | throwError "expected inductive State.Label type"
  let targetTyStx ← if layout.numWords == 1 then `(term| UInt64) else `(term| Veil.ModelChecker.Packed.Packed2)
  let fId := mkIdent `f
  let wId := mkIdent `w
  let faId := mkIdent `fa
  let vId := mkIdent `v
  let mut getAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut setAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (fl, dom1?, codTy) in fieldInfo do
    let ctorId := mkIdent (labelConstName ++ fl.name)
    let offLit := Syntax.mkNumLit (toString fl.bitOff)
    let isBool := codTy.isConstOf ``Bool
    let laneGetStx ←
      if layout.numWords == 1 then `($wId)
      else if fl.wordIdx == 0 then `(($wId).w0)
      else `(($wId).w1)
    let wrapSetStx (fnStx : TSyntax `term) : CommandElabM (TSyntax `term) :=
      if layout.numWords == 1 then `($fnStx $wId)
      else if fl.wordIdx == 0 then `(Veil.ModelChecker.Packed.onW0 ($fnStx) $wId)
      else `(Veil.ModelChecker.Packed.onW1 ($fnStx) $wId)
    let (getRhs, setRhs) ← match dom1? with
      | none =>
        if isBool then
          let g ← `(Veil.ModelChecker.Packed.packedGetBool0 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSetBool0 ($offLit : UInt64) $faId $vId))
          pure (g, s)
        else
          let g ← `(Veil.ModelChecker.Packed.packedGet0 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSet0 ($offLit : UInt64) $faId $vId))
          pure (g, s)
      | some _ =>
        if isBool then
          let g ← `(Veil.ModelChecker.Packed.packedGetRel1 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSetRel1 ($offLit : UInt64) $faId $vId))
          pure (g, s)
        else
          let g ← `(Veil.ModelChecker.Packed.packedGet1 ($offLit : UInt64) $laneGetStx)
          let s ← wrapSetStx (← `(Veil.ModelChecker.Packed.packedSet1 ($offLit : UInt64) $faId $vId))
          pure (g, s)
    let gArm ← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $getRhs)
    let sArm ← `(Lean.Parser.Term.matchAltExpr| | $ctorId:ident => $setRhs)
    getAlts := getAlts.push ⟨gArm.raw⟩
    setAlts := setAlts.push ⟨sArm.raw⟩

  let _ := (labelTy, domExpr, codExpr)
  let cmd ← `(command|
    @[inline] instance $instId:ident :
        Veil.StateAccess $domStx $codStx $targetTyStx where
      $(mkIdent `getField):ident $fId:ident $wId:ident := match $fId:ident with $getAlts:matchAlt*
      $(mkIdent `setField):ident $fId:ident $faId:ident $vId:ident $wId:ident := match $fId:ident with $setAlts:matchAlt*)
  elabCommand cmd
  logInfo m!"[veil_pack] derived {instId.getId} : StateAccess ... Packed{layout.numWords} ({layout.totalBits} bits)"

end Veil.ModelChecker.Packed

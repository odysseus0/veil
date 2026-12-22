module

public meta import Lean
public import Veil.Frontend.DSL.State.Types
public import Veil.Frontend.DSL.State.Concrete
public import Veil.Frontend.DSL.State.BitVecAsFinset

/-!
# Automatic Bit-Layout Analyzer for Finite-Domain Veil States

Inspects any concrete Veil `State` structure type in `MetaM` and computes a non-straddling
fixed-width bit layout across 62-bit `UInt64` lanes (`Packed1` ≤ 62b, `Packed2` ≤ 124b,
`Packed4` ≤ 248b), or returns `none` when a field is unbounded (`Int`, `List`, `OrdList`, etc.)
so Veil falls back cleanly to the generic engine.
-/

public meta section

open Lean Meta

namespace Veil.ModelChecker.Packed

/-- Bit-width and cardinality of a finite scalar/product/enum value type. -/
structure FiniteTypeLayout where
  card : Nat
  bits : Nat
  deriving Repr, Inhabited

/-- Placement of one Veil state field inside a multi-word packed state. -/
structure FieldBitLayout where
  name      : Name
  wordIdx   : Nat   -- 0-based 62-bit lane index
  bitOff    : Nat   -- bit offset within lane `wordIdx` (`bitOff + totalBits ≤ 62`)
  domCard   : Nat   -- 1 for individuals, `|D|` for relations/functions
  elemBits  : Nat   -- bits per element (1 for relations/Bool, `ceil(log2 |V|)` for functions)
  totalBits : Nat   -- `domCard * elemBits`
  deriving Repr, Inhabited

/-- Complete packed layout of a concrete Veil `State` structure. -/
structure StateBitLayout where
  structName : Name
  numWords   : Nat  -- 1 (`Packed1`), 2 (`Packed2`), or 4 (`Packed4`)
  totalBits  : Nat
  fields     : Array FieldBitLayout
  deriving Repr, Inhabited

/-- Minimum bits to represent `card` distinct values (`0 .. card-1`). -/
def bitsForCard (card : Nat) : Nat :=
  if card <= 1 then 1 else Nat.log2 (card - 1) + 1

/-- Compute `(card, bits)` for a concrete finite value type (`Bool`, `Fin n`, `Unit`,
    nullary enum inductive, or flat structure of finite types). Returns `none` if unbounded. -/
partial def analyzeFiniteType (ty : Expr) : MetaM (Option FiniteTypeLayout) := do
  let ty ← whnf ty
  if ty.isConstOf ``Bool then
    return some { card := 2, bits := 1 }
  if ty.isConstOf ``Unit || ty.isConstOf ``PUnit then
    return some { card := 1, bits := 1 }
  if let some nExpr := ty.app1? ``Fin then
    let nExpr ← whnf nExpr
    if let some n := nExpr.rawNatLit? then
      if n > 0 then
        return some { card := n, bits := bitsForCard n }
    return none
  -- Product `α × β`
  if let some (a, b) := ty.app2? ``Prod then
    let some la ← analyzeFiniteType a | return none
    let some lb ← analyzeFiniteType b | return none
    return some { card := la.card * lb.card, bits := la.bits + lb.bits }
  -- Nullary enum inductive or flat structure of finite fields
  let fn := ty.getAppFn
  let some name := fn.constName? | return none
  let env ← getEnv
  let some (.inductInfo ind) := env.find? name | return none
  if ind.ctors.length == 0 then
    return none
  -- Check if all constructors are nullary (pure enum)
  let mut allNullary := true
  for ctor in ind.ctors do
    let some (.ctorInfo ci) := env.find? ctor | allNullary := false; break
    if ci.numFields > 0 then
      allNullary := false
      break
  if allNullary then
    let k := ind.ctors.length
    return some { card := k, bits := bitsForCard k }
  -- Flat non-recursive structure (e.g., `CacheEntry`, `MsgEntry`, `Fork`)
  if isStructure env name then
    let fields := getStructureFieldsFlattened env name (includeSubobjectFields := false)
    return ← withLocalDeclD `_s ty fun s => do
      let mut totalCard := 1
      let mut totalBits := 0
      for f in fields do
        let proj ← mkProjection s f
        let fTy ← instantiateMVars (← inferType proj)
        if (← isProp fTy) || fTy.containsFVar s.fvarId! then
          return none
        let some lf ← analyzeFiniteType fTy | return none
        totalCard := totalCard * lf.card
        totalBits := totalBits + lf.bits
      return some { card := totalCard, bits := totalBits }
  return none

/-- Analyze a single concrete Veil state field type (individual, `ArrayAsFinset`, `BitVecAsFinset`,
    `Std.ExtTreeSet`, `ArrayAsFinmap`, or `Std.ExtTreeMap`). Returns `(domCard, elemBits)` or `none`. -/
def analyzeFieldType (ty : Expr) : MetaM (Option (Nat × Nat)) := do
  -- Reduce only reducible abbreviations (like `FieldConcreteType`) so `ArrayAsFinset` / `ArrayAsFinmap`
  -- stay intact instead of unfolding into `PackedBitVec` / `SmallArray`.
  let ty ← withTransparency .reducible <| whnf ty
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if let some name := fn.constName? then
    if name == ``Veil.ArrayAsFinset || name == ``Veil.BitVecAsFinset || name == ``Std.ExtTreeSet then
      if h : 0 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        return some (ld.card, 1)
    if name == ``Veil.ArrayAsFinmap then
      if h : 2 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        let some lv ← analyzeFiniteType args[2] | return none
        return some (ld.card, lv.bits)
    if name == ``Std.ExtTreeMap then
      if h : 1 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        let some lv ← analyzeFiniteType args[1] | return none
        return some (ld.card, lv.bits)
  -- Fallback: individual finite value
  let some lv ← analyzeFiniteType ty | return none
  return some (1, lv.bits)

/-- Compute a non-straddling 62-bit-lane layout for a concrete Veil `State` structure `ty`.
    Returns `none` if any field is unbounded or total layout exceeds 4 words (248 bits). -/
def computeStateBitLayout (stateTy : Expr) : MetaM (Option StateBitLayout) := do
  let stateTy ← whnf stateTy
  let some structName := stateTy.getAppFn.constName? | return none
  let env ← getEnv
  if !isStructure env structName then return none
  let fieldNames := getStructureFieldsFlattened env structName (includeSubobjectFields := false)
  withLocalDeclD `_st stateTy fun dummy => do
    let mut curWord := 0
    let mut curBit := 0
    let mut totalBits := 0
    let mut layouts : Array FieldBitLayout := #[]
    for fname in fieldNames do
      let proj ← mkProjection dummy fname
      let fTy ← instantiateMVars (← inferType proj)
      let some (domCard, elemBits) ← analyzeFieldType fTy | return none
      let fBits := domCard * elemBits
      if fBits > 62 then
        -- Field alone exceeds a single 62-bit lane (future: split per-element across lanes)
        return none
      if curBit + fBits > 62 then
        curWord := curWord + 1
        curBit := 0
      if curWord >= 4 then
        return none
      layouts := layouts.push {
        name := fname
        wordIdx := curWord
        bitOff := curBit
        domCard := domCard
        elemBits := elemBits
        totalBits := fBits
      }
      curBit := curBit + fBits
      totalBits := totalBits + fBits
    let wordsUsed := if layouts.isEmpty then 1 else curWord + 1
    let numWords := if wordsUsed <= 1 then 1 else if wordsUsed <= 2 then 2 else 4
    return some {
      structName := structName
      numWords := numWords
      totalBits := totalBits
      fields := layouts
    }

end Veil.ModelChecker.Packed

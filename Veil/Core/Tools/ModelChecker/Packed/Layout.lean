module

public meta import Lean
public meta import cvc5
public import Veil.Frontend.DSL.State.Types
public import Veil.Frontend.DSL.State.Concrete
public import Veil.Frontend.DSL.State.BitVecAsFinset
public import Veil.Util.SortedList
public import Veil.Util.SortedArray

/-!
# Uniform `cvc5` `QF_LIA` Bit-Layout Solver for Finite-Domain Veil States

Computes exact `(domCard, elemBits)` directly from Veil's `(State.Label.toDomain, State.Label.toCodomain)`
specification (with `computeStateBitLayout` retained for struct-only diagnostics), splits wide fields
(`totalBits > 62`, `elemBits ≤ 62`) into non-straddling `≤ 62`-bit chunks, and solves an optimal
minimum-lane `QF_LIA` bin-packing problem (`K ∈ 1..maxWords`, default `32` = `1,984` bits) via Veil's
bundled in-process `cvc5` FFI. Solver output is checked by `validatePacking` and converted to per-word
bit offsets by `assignBitOffsets`.

Strictly `meta` (compile-time only): zero runtime dependencies, zero extra axioms.
-/

public meta section

open Lean Meta

namespace Veil.ModelChecker.Packed

/-- Bit-width and cardinality of a finite scalar/product/enum value type. -/
structure FiniteTypeLayout where
  card : Nat
  bits : Nat
  deriving Repr, Inhabited

/-- Placement of one non-straddling `≤ 62`-bit chunk of a field inside a packed lane. -/
structure FieldChunkLayout where
  wordIdx   : Nat   -- 0-based 62-bit lane index (`0 ≤ wordIdx < numWords`)
  bitOff    : Nat   -- bit offset within lane `wordIdx` (`bitOff + chunkBits ≤ 62`)
  elemStart : Nat   -- starting flattened element index within parent field
  elemCount : Nat   -- number of elements stored in this chunk
  chunkBits : Nat   -- `elemCount * elemBits ≤ 62`
  deriving Repr, Inhabited

/-- Placement of one Veil state field inside a `PackedK` state.
    Normal fields (`totalBits ≤ 62`) have `chunks.size == 1` and `elemsPerChunk == domCard`;
    wide fields (`totalBits > 62`, `elemBits ≤ 62`) split into non-straddling chunks of
    `elemsPerChunk = 62 / elemBits` elements each, placed by the same `cvc5` solver. -/
structure FieldBitLayout where
  name          : Name
  wordIdx       : Nat   -- primary 0-based lane (`chunks[0]!.wordIdx`)
  bitOff        : Nat   -- primary bit offset (`chunks[0]!.bitOff`)
  domCard       : Nat   -- 1 for individuals, `|D|` for relations/functions
  elemBits      : Nat   -- bits per element (1 for relations/Bool, `ceil(log2 |V|)` for functions)
  totalBits     : Nat   -- `domCard * elemBits`
  elemsPerChunk : Nat := domCard
  chunks        : Array FieldChunkLayout := #[]
  deriving Repr, Inhabited

def FieldBitLayout.isChunked (fl : FieldBitLayout) : Bool :=
  fl.chunks.size > 1

/-- Complete packed layout of a concrete Veil `State` structure. -/
structure StateBitLayout where
  structName : Name
  numWords   : Nat  -- exact minimum `K ≥ 1`
  totalBits  : Nat
  fields     : Array FieldBitLayout
  deriving Repr, Inhabited

/-- Extract elements of a closed `List Type` expression (e.g. `State.Label.toDomain f`). -/
partial def listExprToArray? (e : Expr) : MetaM (Option (Array Expr)) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return some #[]
  if let some (_, hd, tl) := e.app3? ``List.cons then
    return (← listExprToArray? tl).map (#[hd] ++ ·)
  return none

/-- Minimum bits to represent `card` distinct values (`0 .. card-1`). -/
def bitsForCard (card : Nat) : Nat :=
  if card <= 1 then 1 else Nat.log2 (card - 1) + 1

/-- Compute `(card, bits)` for a concrete finite value type (`Bool`, `Fin n`, `Unit`, `Option`,
    finite set codomains `BitVecAsFinset`/`ArrayAsFinset`/`OrdList`/`OrdArray`, nullary enum
    inductive, or flat structure of finite types). Returns `none` if unbounded or `bits > 62`. -/
partial def analyzeFiniteType (ty : Expr) : MetaM (Option FiniteTypeLayout) := do
  let tyR ← withTransparency .reducible <| whnf ty
  if let some name := tyR.getAppFn.constName? then
    let args := tyR.getAppArgs
    if name == ``Veil.BitVecAsFinset || name == ``Veil.ArrayAsFinset ||
       name == ``OrdList || name == ``OrdArray then
      if h : 0 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        let bits := max 1 ld.card
        return if bits <= 62 then some { card := 2 ^ ld.card, bits } else none
  let ty ← whnf ty
  if ty.isConstOf ``Bool then return some { card := 2, bits := 1 }
  if ty.isConstOf ``Unit || ty.isConstOf ``PUnit then return some { card := 1, bits := 1 }
  if let some nExpr := ty.app1? ``Fin then
    if let some n := (← whnf nExpr).rawNatLit? then
      return if n > 0 then some { card := n, bits := bitsForCard n } else none
    return none
  if let some a := ty.app1? ``Option then
    let some la ← analyzeFiniteType a | return none
    -- Matches `BitCodec.option`: `none ↦ 0`, `some a ↦ encode a + 1` in `la.bits + 1` bits.
    let bits := la.bits + 1
    return if bits <= 62 then some { card := la.card + 1, bits } else none
  if let some (a, b) := ty.app2? ``Prod then
    let some la ← analyzeFiniteType a | return none
    let some lb ← analyzeFiniteType b | return none
    let bits := la.bits + lb.bits
    return if bits <= 62 then some { card := la.card * lb.card, bits } else none
  let some name := ty.getAppFn.constName? | return none
  let env ← getEnv
  let some (.inductInfo ind) := env.find? name | return none
  if ind.ctors.isEmpty then return none
  let allNullary := ind.ctors.all fun ctor =>
    match env.find? ctor with | some (.ctorInfo ci) => ci.numFields == 0 | _ => false
  if allNullary then
    let k := ind.ctors.length
    return some { card := k, bits := bitsForCard k }
  if isStructure env name then
    let fields := getStructureFieldsFlattened env name (includeSubobjectFields := false)
    if fields.isEmpty then return none
    return ← withLocalDeclD `_s ty fun s => do
      let mut totalCard := 1
      let mut totalBits := 0
      for f in fields do
        let fTy ← instantiateMVars (← inferType (← mkProjection s f))
        if (← isProp fTy) || fTy.containsFVar s.fvarId! then return none
        let some lf ← analyzeFiniteType fTy | return none
        totalCard := totalCard * lf.card
        totalBits := totalBits + lf.bits
      return if totalBits > 0 && totalBits <= 62 then some { card := totalCard, bits := totalBits } else none
  return none

/-- Analyze a concrete Veil state field type (fallback when `(toDomain, toCodomain)` are unavailable). -/
def analyzeFieldType (ty : Expr) : MetaM (Option (Nat × Nat)) := do
  let ty ← withTransparency .reducible <| whnf ty
  let args := ty.getAppArgs
  if let some name := ty.getAppFn.constName? then
    if name == ``Veil.ArrayAsFinset || name == ``Veil.BitVecAsFinset || name == ``Std.ExtTreeSet then
      if h : 0 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        return some (ld.card, 1)
    if name == ``Veil.ArrayAsFinmap then
      if h : 2 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        let some lv ← analyzeFiniteType args[2] | return none
        return some (ld.card, lv.bits)
    if name == ``Veil.BitVecAsFinmap || name == ``Std.ExtTreeMap then
      if h : 1 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        let some lv ← analyzeFiniteType args[1] | return none
        return some (ld.card, lv.bits)
  let some lv ← analyzeFiniteType ty | return none
  return some (1, lv.bits)

/-! ## Validator & Offset Prefix Sum -/

/-- Verify every item is assigned to `0 ≤ b_i < numWords` (`numWords ≥ 1`) and every lane sum is `≤ 62`. -/
def validatePacking (widths : Array Nat) (numWords : Nat) (assign : Array Nat) : Bool :=
  if numWords == 0 || assign.size != widths.size then false
  else
    let loads := (widths.zip assign).foldl (init := Array.replicate numWords 0) fun acc (w, b) =>
      if b < numWords then acc.modify b (· + w) else acc
    assign.all (· < numWords) && loads.all (· ≤ 62)

/-- Compute `(wordIdx, bitOff)` for each item via a per-word prefix sum. -/
def assignBitOffsets (widths : Array Nat) (numWords : Nat) (assign : Array Nat) : Array (Nat × Nat) :=
  (widths.zip assign).foldl (init := (Array.replicate numWords 0, Array.mkEmpty widths.size))
    (fun (offs, res) (w, b) => (offs.modify b (· + w), res.push (b, offs[b]!))) |>.2

/-! ## Uniform In-Process `cvc5` `QF_LIA` Optimal Bin-Packing Solver (`K = 1..maxWords`) -/

private def mkSumTerm (tm : cvc5.TermManager) (zero : cvc5.Term) (ts : Array cvc5.Term) : cvc5.Env cvc5.Term :=
  if ts.isEmpty then pure zero else if ts.size == 1 then pure ts[0]! else tm.mkTerm .ADD ts

private def mkOrTerm (tm : cvc5.TermManager) (ts : Array cvc5.Term) : cvc5.Env cvc5.Term :=
  if ts.isEmpty then tm.mkFalse else if ts.size == 1 then pure ts[0]! else tm.mkTerm .OR ts

/-- Solve `QF_LIA` bin-packing for fixed `k` 62-bit lanes via Veil's bundled in-process `cvc5` FFI,
    with Boolean lane indicators `x_{i,lane}` and exact propositional RGS symmetry breaking. -/
private def solveForK (k : Nat) (widths : Array Nat) (order : Array Nat) : IO (Option (Array Nat)) := do
  let n := widths.size
  let res ← cvc5.Env.run do
    let tm ← cvc5.TermManager.new
    let solver ← cvc5.Solver.new tm
    solver.setLogic "QF_LIA"
    solver.setOption "produce-models" "true"
    solver.setOption "tlimit-per" "2000"
    let boolSort ← tm.getBooleanSort
    let zero ← tm.mkInteger 0
    let capTerm ← tm.mkInteger 62
    let mut xs : Array (Array cvc5.Term) := Array.mkEmpty n
    let mut flatXs : Array cvc5.Term := Array.mkEmpty (n * k)
    for i in [:n] do
      let mut row : Array cvc5.Term := Array.mkEmpty k
      for lane in [:k] do
        let x ← tm.mkConst boolSort s!"x_{i}_{lane}"
        row := row.push x
        flatXs := flatXs.push x
      solver.assertFormula (← mkOrTerm tm row)
      for a in [:k] do
        for b in [a + 1 : k] do
          solver.assertFormula (← tm.mkTerm .NOT #[← tm.mkTerm .AND #[row[a]!, row[b]!]])
      xs := xs.push row
    if n > 0 then
      solver.assertFormula xs[order[0]!]![0]!
      if k > 1 && n > 1 then
        for r in [1 : n] do
          let idxR := order[r]!
          for lane in [1 : k] do
            if lane > r then
              solver.assertFormula (← tm.mkTerm .NOT #[xs[idxR]![lane]!])
            else
              let prevOr ← mkOrTerm tm <| (Array.range r).map fun q => xs[order[q]!]![lane - 1]!
              solver.assertFormula (← tm.mkTerm .IMPLIES #[xs[idxR]![lane]!, prevOr])
    for lane in [:k] do
      let mut terms : Array cvc5.Term := Array.mkEmpty n
      for i in [:n] do
        let w := widths[i]!
        if w > 0 then
          terms := terms.push (← tm.mkTerm .ITE #[xs[i]![lane]!, ← tm.mkInteger w, zero])
      solver.assertFormula (← tm.mkTerm .LEQ #[← mkSumTerm tm zero terms, capTerm])
    if !(← solver.checkSat).isSat then return none
    let vals ← solver.getValues flatXs
    let mut out : Array Nat := Array.replicate n 0
    for i in [:n] do
      for lane in [:k] do
        match vals[i * k + lane]!.getBooleanValue with
        | .ok true => out := out.set! i lane
        | .ok false => pure ()
        | .error err => throw err
    return some out
  return match res with | .ok opt => opt | .error _ => none

/-- Uniform `cvc5` `QF_LIA` bit-packing solver over `K ∈ 1..maxWords`:
    finds minimum `K` and checks the assignment with `validatePacking`. -/
def solveBitPacking (widths : Array Nat) (maxWords : Nat := 32) : MetaM (Option (Nat × Array Nat)) := do
  let n := widths.size
  if n == 0 then return some (1, #[])
  let sumWidths := widths.foldl (· + ·) 0
  if widths.any (· > 62) || maxWords == 0 || sumWidths > maxWords * 62 then return none
  if sumWidths <= 62 then
    let assign := Array.replicate n 0
    if validatePacking widths 1 assign then return some (1, assign)
  let order := (Array.range n).qsort fun i j =>
    if widths[i]! != widths[j]! then widths[i]! > widths[j]! else i < j
  let kMin := max 2 ((sumWidths + 61) / 62)
  let kMax := Nat.min maxWords n
  for k in [kMin : kMax + 1] do
    if let some assign ← (solveForK k widths order : IO _) then
      if validatePacking widths k assign then
        return some (k, assign)
  return none

/-- Pack pre-computed `(fieldName, domCard, elemBits, totalBits)` field specs into 62-bit lanes. -/
def packFieldSpecs (structName : Name) (specs : Array (Name × Nat × Nat × Nat))
    (maxWords : Nat := 32) : MetaM (Option StateBitLayout) := do
  let mut itemWidths : Array Nat := Array.mkEmpty specs.size
  let mut itemElemMeta : Array (Nat × Nat × Nat) := Array.mkEmpty specs.size
  let mut fieldRanges : Array (Nat × Nat × Nat) := Array.mkEmpty specs.size
  for (_, domCard, elemBits, fBits) in specs do
    if domCard == 0 || elemBits == 0 || elemBits > 62 then return none
    let startIdx := itemWidths.size
    if fBits <= 62 then
      itemWidths := itemWidths.push fBits
      itemElemMeta := itemElemMeta.push (0, domCard, fBits)
      fieldRanges := fieldRanges.push (startIdx, 1, domCard)
    else
      let epc := 62 / elemBits
      if epc == 0 then return none
      let nChunks := (domCard + epc - 1) / epc
      for c in [:nChunks] do
        let eStart := c * epc
        let eCount := Nat.min epc (domCard - eStart)
        let cBits := eCount * elemBits
        itemWidths := itemWidths.push cBits
        itemElemMeta := itemElemMeta.push (eStart, eCount, cBits)
      fieldRanges := fieldRanges.push (startIdx, nChunks, epc)
  let totalBits := itemWidths.foldl (· + ·) 0
  let some (numWords, assign) ← solveBitPacking itemWidths maxWords | return none
  if !validatePacking itemWidths numWords assign then return none
  let placements := assignBitOffsets itemWidths numWords assign
  let mut layouts : Array FieldBitLayout := Array.mkEmpty specs.size
  for i in [:specs.size] do
    let (fname, domCard, elemBits, fBits) := specs[i]!
    let (startIdx, nChunks, epc) := fieldRanges[i]!
    let chunks := (Array.range nChunks).map fun c =>
      let itemIdx := startIdx + c
      let (wordIdx, bitOff) := placements[itemIdx]!
      let (elemStart, elemCount, chunkBits) := itemElemMeta[itemIdx]!
      { wordIdx, bitOff, elemStart, elemCount, chunkBits : FieldChunkLayout }
    let (primaryWord, primaryOff) := placements[startIdx]!
    layouts := layouts.push {
      name := fname, wordIdx := primaryWord, bitOff := primaryOff,
      domCard, elemBits, totalBits := fBits, elemsPerChunk := epc, chunks
    }
  return some { structName, numWords, totalBits, fields := layouts }

/-- Compute the packed bit layout directly from Veil's `(State.Label.toDomain, State.Label.toCodomain)`
    specification. Correctly distinguishes `individual s : BitVecAsFinset (Fin 64)` (domain `[]`,
    codomain 64-bit finset → infeasible) from `relation r : Fin 64 → Bool` (domain `[Fin 64]`,
    codomain `Bool` → 64×1b chunked), and supports every `FieldRepresentation` including `CanonicalField`. -/
def computeStateBitLayoutFromSpec (structName labelConstName : Name) (domExpr codExpr : Expr)
    (fieldNames : Array Name) (maxWords : Nat := 32) : MetaM (Option StateBitLayout) := do
  let mut specs : Array (Name × Nat × Nat × Nat) := Array.mkEmpty fieldNames.size
  for fname in fieldNames do
    let ctor := mkConst (labelConstName ++ fname)
    let some domList ← listExprToArray? (mkApp domExpr ctor) | return none
    let mut domCard := 1
    for dTy in domList do
      let some ld ← analyzeFiniteType dTy | return none
      if ld.card == 0 then return none
      domCard := domCard * ld.card
    let codTy ← instantiateMVars (mkApp codExpr ctor)
    let some lv ← analyzeFiniteType codTy | return none
    if lv.bits == 0 || lv.bits > 62 then return none
    specs := specs.push (fname, domCard, lv.bits, domCard * lv.bits)
  packFieldSpecs structName specs maxWords

/-- Compute a minimum-lane 62-bit packed layout directly from a concrete Veil `State` structure type
    (`K ∈ 1..maxWords`, default `32` = `1,984` bits). Prefer `computeStateBitLayoutFromSpec` when
    `(toDomain, toCodomain)` are available. -/
def computeStateBitLayout (stateTy : Expr) (maxWords : Nat := 32) : MetaM (Option StateBitLayout) := do
  let stateTy ← whnf stateTy
  let some structName := stateTy.getAppFn.constName? | return none
  let env ← getEnv
  if !isStructure env structName then return none
  let fieldNames := getStructureFieldsFlattened env structName (includeSubobjectFields := false)
  let fieldSpecs? ← withLocalDeclD `_st stateTy fun dummy => do
    let mut specs : Array (Name × Nat × Nat × Nat) := Array.mkEmpty fieldNames.size
    for fname in fieldNames do
      let fTy ← instantiateMVars (← inferType (← mkProjection dummy fname))
      let some (domCard, elemBits) ← analyzeFieldType fTy | return none
      if elemBits == 0 || elemBits > 62 then return none
      specs := specs.push (fname, domCard, elemBits, domCard * elemBits)
    return some specs
  let some specs := fieldSpecs? | return none
  packFieldSpecs structName specs maxWords

end Veil.ModelChecker.Packed

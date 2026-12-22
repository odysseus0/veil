module

public meta import Lean
public meta import cvc5
public import Veil.Frontend.DSL.State.Types
public import Veil.Frontend.DSL.State.Concrete
public import Veil.Frontend.DSL.State.BitVecAsFinset
public import Veil.Util.SortedList
public import Veil.Util.SortedArray
public meta import Veil.Frontend.DSL.State.StateAccess

/-!
# Uniform Solver-Guided Bit-Layout Analyzer for Finite-Domain Veil States

Inspects any concrete Veil `State` structure type in `MetaM`, extracts optional
`(action / invariant × field)` co-access weights from `NextAct.fold` and invariants,
and solves a single uniform `QF_LIA` layout problem via Veil's bundled in-process `cvc5` FFI:

1. Minimize the number of 62-bit `UInt64` lanes `K ≥ 1` (`Packed1` for `K=1`, `PackedK` for
   `K ≥ 2`, up to configurable `maxWords`, default `16` = `992` bits), returning `none` if
   infeasible, unbounded, or any single field exceeds 62 bits.
2. For `K ≥ 2` with non-zero co-access weights, binary-search with incremental `push`/`pop`
   to minimize total cross-word co-access cost `∑ c_{ij} · 1[b_i ≠ b_j]`.
3. Validate the solver's assignment with a 5-line Lean checker (`validatePacking`) and compute
   per-word bit offsets via a 3-line prefix sum (`assignBitOffsets`).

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

/-- Placement of one Veil state field inside a multi-word packed state.
    Normal fields (`totalBits ≤ 62`) have `chunks.size == 1` and `elemsPerChunk == domCard`;
    wide fields (`totalBits > 62`, `elemBits ≤ 62`) are split into non-straddling chunks of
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

/-- Whether a field is split across multiple `≤ 62`-bit chunks. -/
def FieldBitLayout.isChunked (fl : FieldBitLayout) : Bool :=
  fl.chunks.size > 1

/-- Complete packed layout of a concrete Veil `State` structure. -/
structure StateBitLayout where
  structName : Name
  numWords   : Nat  -- exact minimum `K ≥ 1` (`1` → `Packed1`, `K ≥ 2` → `PackedK`)
  totalBits  : Nat
  fields     : Array FieldBitLayout
  deriving Repr, Inhabited

/-- Minimum bits to represent `card` distinct values (`0 .. card-1`). -/
def bitsForCard (card : Nat) : Nat :=
  if card <= 1 then 1 else Nat.log2 (card - 1) + 1

/-- Compute `(card, bits)` for a concrete finite value type (`Bool`, `Fin n`, `Unit`, `Option`,
    finite set codomains `BitVecAsFinset`/`ArrayAsFinset`/`OrdList`/`OrdArray`, nullary enum
    inductive, or flat structure of finite types). Returns `none` if unbounded. -/
partial def analyzeFiniteType (ty : Expr) : MetaM (Option FiniteTypeLayout) := do
  -- Recognize wrapper finite-set codomains before full `whnf` unfolds `ArrayAsFinset`/`OrdList`/`OrdArray`.
  let tyR ← withTransparency .reducible <| whnf ty
  if let some name := tyR.getAppFn.constName? then
    let args := tyR.getAppArgs
    if name == ``Veil.BitVecAsFinset || name == ``Veil.ArrayAsFinset ||
       name == ``OrdList || name == ``OrdArray then
      if h : 0 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        let bits := max 1 ld.card
        if bits <= 62 then
          return some { card := 2 ^ ld.card, bits }
        return none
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
  if let some a := ty.app1? ``Option then
    let some la ← analyzeFiniteType a | return none
    let c := la.card + 1
    return some { card := c, bits := bitsForCard c }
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
    if name == ``Veil.BitVecAsFinmap || name == ``Std.ExtTreeMap then
      if h : 1 < args.size then
        let some ld ← analyzeFiniteType args[0] | return none
        let some lv ← analyzeFiniteType args[1] | return none
        return some (ld.card, lv.bits)
  -- Fallback: individual finite value
  let some lv ← analyzeFiniteType ty | return none
  return some (1, lv.bits)

/-! ## Validator, Offset Prefix Sum, and Co-Access Cost -/

/-- Verify every field is assigned to a word `0 ≤ b_i < numWords` (`numWords ≥ 1`)
    and each word's sum of bit widths is `≤ 62`. -/
def validatePacking (widths : Array Nat) (numWords : Nat) (assign : Array Nat) : Bool :=
  if numWords == 0 || assign.size != widths.size then false
  else
    let loads := (widths.zip assign).foldl (init := Array.replicate numWords 0) fun acc (w, b) =>
      if b < numWords then acc.modify b (· + w) else acc
    assign.all (· < numWords) && loads.all (· ≤ 62)

/-- Compute `(wordIdx, bitOff)` for each field via a per-word prefix sum. -/
def assignBitOffsets (widths : Array Nat) (numWords : Nat) (assign : Array Nat) : Array (Nat × Nat) :=
  let (_, out) := (widths.zip assign).foldl (init := (Array.replicate numWords 0, Array.mkEmpty widths.size))
    fun (offs, res) (w, b) => (offs.modify b (· + w), res.push (b, offs[b]!))
  out

/-- Cross-word co-access cost `∑_{(i,j)} c_{ij} · 1[b_i ≠ b_j]`. -/
def evalCrossWordCost (weights : Array (Nat × Nat × Nat)) (assign : Array Nat) : Nat :=
  weights.foldl (init := 0) fun acc (i, j, w) =>
    if assign.getD i 0 != assign.getD j 0 then acc + w else acc

/-! ## Uniform In-Process `cvc5` `QF_LIA` Layout Solver (Arbitrary `K ≥ 1`) -/

private def canonicalizeWeights (n : Nat) (weights : Array (Nat × Nat × Nat)) : Array (Nat × Nat × Nat) := Id.run do
  let mut acc : Std.HashMap (Nat × Nat) Nat := {}
  for (i, j, w) in weights do
    if i < n && j < n && i != j && w > 0 then
      let key := if i < j then (i, j) else (j, i)
      acc := acc.insert key ((acc.getD key 0) + w)
  let mut out : Array (Nat × Nat × Nat) := Array.mkEmpty acc.size
  for ((i, j), w) in acc.toList do
    out := out.push (i, j, w)
  return out.qsort fun a b => if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1

private def mkSumTerm (tm : cvc5.TermManager) (zero : cvc5.Term) (ts : Array cvc5.Term) : cvc5.Env cvc5.Term :=
  if ts.isEmpty then pure zero
  else if ts.size == 1 then pure ts[0]!
  else tm.mkTerm .ADD ts

private def mkOrTerm (tm : cvc5.TermManager) (ts : Array cvc5.Term) : cvc5.Env cvc5.Term :=
  if ts.isEmpty then tm.mkFalse
  else if ts.size == 1 then pure ts[0]!
  else tm.mkTerm .OR ts

/-- Solve `QF_LIA` word assignment for a fixed number of 62-bit lanes `k ≥ 1` using
    Veil's bundled in-process `cvc5` FFI. Uses native `Bool` lane indicators `x_{i,lane}`
    with propositional RGS symmetry breaking and pseudo-Boolean `QF_LIA` capacity/cost sums.
    When `k ≥ 2` and `edges` is non-empty, performs incremental `push`/`pop` binary search
    to minimize cross-word co-access cost `∑ c_{ij} · 1[b_i ≠ b_j]`. -/
private def solveForK (k : Nat) (widths : Array Nat) (edges : Array (Nat × Nat × Nat))
    (order : Array Nat) : IO (Option (Array Nat)) := do
  let n := widths.size
  let res ← cvc5.Env.run do
    let tm ← cvc5.TermManager.new
    let solver ← cvc5.Solver.new tm
    solver.setLogic "QF_LIA"
    solver.setOption "produce-models" "true"
    solver.setOption "incremental" "true"
    solver.setOption "tlimit-per" "2000"
    let boolSort ← tm.getBooleanSort
    let zero ← tm.mkInteger 0
    let capTerm ← tm.mkInteger 62
    -- Boolean lane indicators `x[i][lane]` with exactly-one lane per field `i`.
    let mut xs : Array (Array cvc5.Term) := Array.mkEmpty n
    let mut flatXs : Array cvc5.Term := Array.mkEmpty (n * k)
    for i in [:n] do
      let mut row : Array cvc5.Term := Array.mkEmpty k
      for lane in [:k] do
        let x ← tm.mkConst boolSort s!"x_{i}_{lane}"
        row := row.push x
        flatXs := flatXs.push x
      -- At least one lane
      solver.assertFormula (← mkOrTerm tm row)
      -- At most one lane
      for a in [:k] do
        for b in [a + 1 : k] do
          let both ← tm.mkTerm .AND #[row[a]!, row[b]!]
          solver.assertFormula (← tm.mkTerm .NOT #[both])
      xs := xs.push row
    -- Exact propositional Restricted Growth String symmetry breaking in descending-width order:
    -- `x[order[0]][0] = true`, `¬x[order[r]][lane]` for `lane > r`, and
    -- `x[order[r]][lane] → ⋁_{q < r} x[order[q]][lane - 1]` for `1 ≤ lane ≤ r`.
    if n > 0 then
      solver.assertFormula xs[order[0]!]![0]!
      if k > 1 && n > 1 then
        for r in [1 : n] do
          let idxR := order[r]!
          for lane in [1 : k] do
            if lane > r then
              solver.assertFormula (← tm.mkTerm .NOT #[xs[idxR]![lane]!])
            else
              let mut prevLits : Array cvc5.Term := Array.mkEmpty r
              for q in [:r] do
                prevLits := prevLits.push xs[order[q]!]![lane - 1]!
              let prevOr ← mkOrTerm tm prevLits
              solver.assertFormula (← tm.mkTerm .IMPLIES #[xs[idxR]![lane]!, prevOr])
    -- Capacity: `∑_i ite(x[i][lane], w_i, 0) ≤ 62` for each `lane ∈ 0..k-1`.
    for lane in [:k] do
      let mut terms : Array cvc5.Term := Array.mkEmpty n
      for i in [:n] do
        let w := widths[i]!
        if w > 0 then
          let wTerm ← tm.mkInteger w
          terms := terms.push (← tm.mkTerm .ITE #[xs[i]![lane]!, wTerm, zero])
      let loadTerm ← mkSumTerm tm zero terms
      solver.assertFormula (← tm.mkTerm .LEQ #[loadTerm, capTerm])
    -- Feasibility check
    let satRes ← solver.checkSat
    if !satRes.isSat then
      return none
    let readModel : cvc5.Env (Array Nat) := do
      let vals ← solver.getValues flatXs
      let mut out : Array Nat := Array.replicate n 0
      for i in [:n] do
        for lane in [:k] do
          match vals[i * k + lane]!.getBooleanValue with
          | .ok b =>
            if b then
              out := out.set! i lane
          | .error err => throw err
      return out
    let mut bestAssign ← readModel
    -- Lexicographic phase 2: minimize cross-word co-access cost via incremental binary search
    if k >= 2 && !edges.isEmpty then
      solver.setOption "tlimit-per" "500"
      let mut hi := evalCrossWordCost edges bestAssign
      if hi > 0 then
        let mut costTerms : Array cvc5.Term := Array.mkEmpty edges.size
        for (i, j, w) in edges do
          let same ←
            if k == 2 then
              tm.mkTerm .EQUAL #[xs[i]![0]!, xs[j]![0]!]
            else do
              let mut laneSame : Array cvc5.Term := Array.mkEmpty k
              for lane in [:k] do
                laneSame := laneSame.push (← tm.mkTerm .AND #[xs[i]![lane]!, xs[j]![lane]!])
              mkOrTerm tm laneSame
          let wTerm ← tm.mkInteger w
          costTerms := costTerms.push (← tm.mkTerm .ITE #[same, zero, wTerm])
        let costTerm ← mkSumTerm tm zero costTerms
        let mut lo := 0
        while lo < hi do
          let mid := (lo + hi) / 2
          solver.push
          let midTerm ← tm.mkInteger mid
          solver.assertFormula (← tm.mkTerm .LEQ #[costTerm, midTerm])
          let r ← solver.checkSat
          if r.isSat then
            let cand ← readModel
            let c := evalCrossWordCost edges cand
            bestAssign := cand
            hi := Nat.min mid c
            solver.pop
          else if r.isUnsat then
            lo := mid + 1
            solver.pop
          else
            solver.pop
            break
    return some bestAssign
  match res with
  | .ok opt => return opt
  | .error _ => return none

/-- Uniform `cvc5` `QF_LIA` bit-packing solver over `K ∈ 1..maxWords`:
    finds minimum `K` and (when `K ≥ 2` and `weights` is non-empty) minimum cross-word co-access cost,
    then checks the result with `validatePacking`. Returns `none` if infeasible or any item `> 62` bits. -/
def solveBitPacking (widths : Array Nat) (weights : Array (Nat × Nat × Nat) := #[])
    (maxWords : Nat := 32) : MetaM (Option (Nat × Array Nat)) := do
  let n := widths.size
  if n == 0 then
    return some (1, #[])
  let sumWidths := widths.foldl (· + ·) 0
  if widths.any (· > 62) || maxWords == 0 || sumWidths > maxWords * 62 then
    return none
  if sumWidths <= 62 then
    let assign := Array.replicate n 0
    if validatePacking widths 1 assign then
      return some (1, assign)
  -- Pairs with `w_i + w_j > 62` can never share a 62-bit lane (constant objective offset).
  let edges := (canonicalizeWeights n weights).filter fun (i, j, _) =>
    widths[i]! + widths[j]! <= 62
  let deg := edges.foldl (init := Array.replicate n 0) fun acc (i, j, w) =>
    (acc.modify i (· + w)).modify j (· + w)
  let order := (Array.range n).qsort fun i j =>
    if widths[i]! != widths[j]! then widths[i]! > widths[j]!
    else if deg[i]! != deg[j]! then deg[i]! > deg[j]!
    else i < j
  let kMin := max 2 ((sumWidths + 61) / 62)
  let kMax := Nat.min maxWords n
  for k in [kMin : kMax + 1] do
    if let some assign ← (solveForK k widths edges order : IO _) then
      if validatePacking widths k assign then
        return some (k, assign)
  return none

/-! ## Co-Access Weight Extraction from `NextAct.fold` + Invariants -/

private structure CoAccessCtx where
  stateConstName : Name
  casesOnName    : Name
  labelConstName : Name
  modPrefix      : Name
  fieldNames     : Array Name
  labelToIdx     : Std.HashMap Name Nat
  projToIdx      : Std.HashMap Name Nat
  concFields     : Std.HashMap FVarId Nat := {}
  unfolded       : NameSet := {}

private structure CoAccessAcc where
  allFields   : Std.HashSet Nat := {}
  guardFields : Std.HashSet Nat := {}
  directEdges : Array (Nat × Nat × Nat) := #[]
  visited     : Std.HashSet (Expr × Bool) := {}
  steps       : Nat := 0

private def addCliqueWeights (acc : Std.HashMap (Nat × Nat) Nat) (s : Std.HashSet Nat) (w : Nat) :
    Std.HashMap (Nat × Nat) Nat := Id.run do
  let xs := s.toArray
  let mut m := acc
  for a in [:xs.size] do
    for b in [a + 1 : xs.size] do
      let i := xs[a]!
      let j := xs[b]!
      if i != j then
        let key := if i < j then (i, j) else (j, i)
        m := m.insert key ((m.getD key 0) + w)
  return m

private def addDirectEdge (acc : Std.HashMap (Nat × Nat) Nat) (i j w : Nat) :
    Std.HashMap (Nat × Nat) Nat :=
  if i == j || w == 0 then acc
  else
    let key := if i < j then (i, j) else (j, i)
    acc.insert key ((acc.getD key 0) + w)

private def mentionsStateConstLayout (stateConstName : Name) (e : Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf stateConstName).isSome

private def shouldUnfoldForCoAccess (ctx : CoAccessCtx) (name : Name) : MetaM Bool := do
  if ctx.unfolded.contains name then return false
  if ← isInstance name then return false
  let str := name.toString
  if str.endsWith ".fold" || str.endsWith ".extracted" then
    return true
  if ctx.modPrefix.isPrefixOf name && name != ctx.stateConstName && name != ctx.casesOnName
      && !ctx.labelConstName.isPrefixOf name then
    if let .str _ s := name then
      if s.startsWith "inst" then return false
    if let some info := (← getEnv).find? name then
      if info.hasValue && mentionsStateConstLayout ctx.stateConstName info.type then
        return true
  return false

/-- If `e` is `Veil.StateAccess.getField ... f s`, return the field index of `f`. -/
private def getFieldIdx? (ctx : CoAccessCtx) (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Veil.StateAccess.getField && e.getAppNumArgs >= 6 then
    e.getAppArgs[5]!.consumeMData.getAppFn.constName?.bind (ctx.labelToIdx[·]?)
  else
    none

private partial def walkCoAccess (ctx : CoAccessCtx) (inGuard : Bool) (e : Expr)
    (acc : CoAccessAcc) : MetaM CoAccessAcc := do
  if acc.steps >= 8192 then return acc
  let e := e.consumeMData
  if acc.visited.contains (e, inGuard) then return acc
  let mut acc := { acc with steps := acc.steps + 1, visited := acc.visited.insert (e, inGuard) }
  let recordField (acc : CoAccessAcc) (idx : Nat) : CoAccessAcc :=
    let allFields := acc.allFields.insert idx
    let guardFields := if inGuard then acc.guardFields.insert idx else acc.guardFields
    { acc with allFields, guardFields }
  match e with
  | .bvar _ | .sort _ | .lit _ | .mvar _ => return acc
  | .fvar fvid =>
    if let some idx := ctx.concFields[fvid]? then
      return recordField acc idx
    return acc
  | .const cName _ =>
    if let some idx := ctx.projToIdx[cName]? then
      return recordField acc idx
    return acc
  | .mdata _ inner => walkCoAccess ctx inGuard inner acc
  | .proj typeName idx struct =>
    if typeName == ctx.stateConstName && idx < ctx.fieldNames.size then
      acc := recordField acc idx
    walkCoAccess ctx inGuard struct acc
  | .lam n ty body bi =>
    withLocalDecl n bi ty fun fvar =>
      walkCoAccess ctx inGuard (body.instantiate1 fvar) acc
  | .forallE n ty body bi =>
    if bi.isExplicit then
      acc ← walkCoAccess ctx inGuard ty acc
    withLocalDecl n bi ty fun fvar =>
      walkCoAccess ctx inGuard (body.instantiate1 fvar) acc
  | .letE n ty val body nondep =>
    let used := body.hasLooseBVar 0
    if used then
      acc ← walkCoAccess ctx inGuard val acc
    let fIdx? := if used then getFieldIdx? ctx val else none
    withLetDecl n ty val (nondep := nondep) fun fvar => do
      let ctx' := match fIdx? with
        | some idx => { ctx with concFields := ctx.concFields.insert fvar.fvarId! idx }
        | none => ctx
      walkCoAccess ctx' inGuard (body.instantiate1 fvar) acc
  | .app _ _ =>
    e.withApp fun fn args => do
      let mut acc := acc
      -- `Veil.StateAccess.getField {Label} Dom Cod σ [inst] f s ...`
      if fn.isConstOf ``Veil.StateAccess.getField && args.size >= 6 then
        if let some fName := args[5]!.consumeMData.getAppFn.constName? then
          if let some idx := ctx.labelToIdx[fName]? then
            acc := recordField acc idx
        for i in [6 : args.size] do
          acc ← walkCoAccess ctx inGuard args[i]! acc
        return acc

      -- `Veil.StateAccess.setField {Label} Dom Cod σ [inst] f fa v [s ...]`
      if fn.isConstOf ``Veil.StateAccess.setField && args.size >= 8 then
        let dstIdx? := args[5]!.consumeMData.getAppFn.constName?.bind (ctx.labelToIdx[·]?)
        if let some dstIdx := dstIdx? then
          acc := { acc with allFields := acc.allFields.insert dstIdx }
          let fa := args[6]!
          let valExpr := args[7]!
          let isBulk := (fa.find? fun sub => sub.isConstOf ``Option.none).isSome
          let valSub ← walkCoAccess ctx false valExpr {}
          for srcIdx in valSub.allFields.toArray do
            acc := { acc with allFields := acc.allFields.insert srcIdx }
            if srcIdx != dstIdx then
              let w := if isBulk then 20 else 2
              acc := { acc with directEdges := acc.directEdges.push (dstIdx, srcIdx, w) }
          for edge in valSub.directEdges do
            acc := { acc with directEdges := acc.directEdges.push edge }
        else
          acc ← walkCoAccess ctx inGuard args[7]! acc
        for i in [8 : args.size] do
          acc ← walkCoAccess ctx inGuard args[i]! acc
        return acc

      -- `Veil.FieldRepresentation.get {Dom} {Cod} {Conc} [inst] cf ...`
      if fn.isConstOf ``Veil.FieldRepresentation.get && args.size >= 5 then
        if let .fvar fvid := args[4]!.consumeMData then
          if let some idx := ctx.concFields[fvid]? then
            acc := recordField acc idx
        for i in [5 : args.size] do
          acc ← walkCoAccess ctx inGuard args[i]! acc
        return acc

      -- `State.casesOn ... motive scrutinee branch`
      if fn.isConstOf ctx.casesOnName && args.size >= 3 then
        let scrutIdx := args.size - 2
        let branchIdx := args.size - 1
        acc ← walkCoAccess ctx inGuard args[scrutIdx]! acc
        let rec peelFields (idx : Nat) (curBranch : Expr) (fmap : Std.HashMap FVarId Nat) :
            MetaM CoAccessAcc := do
          let curBranch := curBranch.consumeMData
          if idx >= ctx.fieldNames.size then
            walkCoAccess { ctx with concFields := fmap } inGuard curBranch acc
          else
            match curBranch with
            | .lam n ty body bi =>
              withLocalDecl n bi ty fun fvar =>
                peelFields (idx + 1) (body.instantiate1 fvar) (fmap.insert fvar.fvarId! idx)
            | _ =>
              walkCoAccess { ctx with concFields := fmap } inGuard curBranch acc
        return ← peelFields 0 args[branchIdx]! ctx.concFields

      -- Guard conditions in `ite` / `dite` / `cond`: boost co-access among fields read in condition
      if (fn.isConstOf ``ite || fn.isConstOf ``dite) && args.size >= 5 then
        acc ← walkCoAccess ctx true args[1]! acc
        acc ← walkCoAccess ctx true args[2]! acc
        for i in [3 : args.size] do
          acc ← walkCoAccess ctx inGuard args[i]! acc
        return acc
      if fn.isConstOf ``cond && args.size >= 4 then
        acc ← walkCoAccess ctx true args[1]! acc
        for i in [2 : args.size] do
          acc ← walkCoAccess ctx inGuard args[i]! acc
        return acc

      -- Unfold module-local `.fold` / `.extracted` / invariant / ghost helpers taking `State`
      if let .const cName lvls := fn then
        if ← shouldUnfoldForCoAccess ctx cName then
          if let some info := (← getEnv).find? cName then
            if let some val := info.value? then
              let reduced := (val.instantiateLevelParams info.levelParams lvls).beta args
              return ← walkCoAccess { ctx with unfolded := ctx.unfolded.insert cName } inGuard reduced acc

      acc ← walkCoAccess ctx inGuard fn acc
      for arg in args do
        acc ← walkCoAccess ctx inGuard arg acc
      return acc

/-- Extract per-action branch expressions from `NextAct.fold` by peeling lambdas and locating
    the top-level action-label `casesOn`. Falls back to returning the whole expression as 1 unit. -/
private partial def extractActionBranches (stateCasesOn : Name) (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  match e with
  | .lam n ty body bi =>
    withLocalDecl n bi ty fun fvar =>
      extractActionBranches stateCasesOn (body.instantiate1 fvar)
  | .letE n ty val body nondep =>
    withLetDecl n ty val (nondep := nondep) fun fvar =>
      extractActionBranches stateCasesOn (body.instantiate1 fvar)
  | _ =>
    e.withApp fun fn args => do
      if let .const cName lvls := fn then
        -- Unfold top-level `NextAct.fold`
        if cName.toString.endsWith ".fold" then
          if let some info := (← getEnv).find? cName then
            if let some val := info.value? then
              let reduced := (val.instantiateLevelParams info.levelParams lvls).beta args
              return ← extractActionBranches stateCasesOn reduced
        -- Dispatch on action `Label.casesOn`
        if cName.isStr && cName.getString! == "casesOn" && cName != stateCasesOn then
          let indName := cName.getPrefix
          if let some (.inductInfo ind) := (← getEnv).find? indName then
            let k := ind.ctors.length
            if k > 0 && args.size >= k then
              return args[args.size - k : args.size].toArray
      return #[e]

/-- Split top-level conjunctions (`And` / `Bool.and`) of an invariant predicate into units. -/
private partial def splitConjuncts (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if let some (a, b) := e.app2? ``And then
    splitConjuncts a ++ splitConjuncts b
  else if let some (a, b) := e.app2? ``Bool.and then
    splitConjuncts a ++ splitConjuncts b
  else
    #[e]

/-- Extract the symmetric `(field_i, field_j, weight)` co-access matrix from a concrete Veil
    module's `NextAct.fold`, invariant predicate, and optional termination predicate. -/
def extractCoAccessWeights (stateTy : Expr) (labelConstName : Name)
    (nextFoldExpr? : Option Expr := none) (invExpr? : Option Expr := none)
    (termExpr? : Option Expr := none) : MetaM (Array (Nat × Nat × Nat)) := do
  let stateTy ← whnf stateTy
  let some stateConstName := stateTy.getAppFn.constName? | return #[]
  let env ← getEnv
  if !isStructure env stateConstName then return #[]
  let fieldNames := getStructureFieldsFlattened env stateConstName (includeSubobjectFields := false)
  let mut labelToIdx : Std.HashMap Name Nat := {}
  let mut projToIdx : Std.HashMap Name Nat := {}
  for i in [:fieldNames.size] do
    let fn := fieldNames[i]!
    labelToIdx := labelToIdx.insert (labelConstName ++ fn) i
    projToIdx := projToIdx.insert (stateConstName ++ fn) i
  let ctx : CoAccessCtx := {
    stateConstName
    casesOnName := stateConstName ++ `casesOn
    labelConstName
    modPrefix := stateConstName.getPrefix
    fieldNames
    labelToIdx
    projToIdx
  }
  let mut weights : Std.HashMap (Nat × Nat) Nat := {}

  -- 1. Actions from `NextAct.fold`
  if let some nf := nextFoldExpr? then
    let branches ← extractActionBranches ctx.casesOnName nf
    for br in branches do
      let acc ← walkCoAccess ctx false br {}
      weights := addCliqueWeights weights acc.allFields 1
      weights := addCliqueWeights weights acc.guardFields 3
      for (i, j, w) in acc.directEdges do
        weights := addDirectEdge weights i j w

  -- 2. Invariants (each top-level conjunct)
  if let some inv := invExpr? then
    weights ← lambdaTelescope inv fun _ body => do
      let mut m := weights
      for conj in splitConjuncts body do
        let acc ← walkCoAccess ctx false conj {}
        m := addCliqueWeights m acc.allFields 4
      return m

  -- 3. Optional termination predicate
  if let some trm := termExpr? then
    weights ← lambdaTelescope trm fun _ body => do
      let acc ← walkCoAccess ctx false body {}
      return addCliqueWeights weights acc.allFields 2

  let mut out : Array (Nat × Nat × Nat) := Array.mkEmpty weights.size
  for ((i, j), w) in weights.toList do
    if w > 0 then
      out := out.push (i, j, w)
  return out.qsort fun a b => if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1

/-- Compute a solver-optimized 62-bit-lane layout for a concrete Veil `State` structure `stateTy`
    using Veil's in-process `cvc5` `QF_LIA` solver (`K = 1..maxWords`, default `32` = `1,984` bits).
    Wide fields (`elemBits ≤ 62` and `domCard * elemBits > 62`) are split into non-straddling
    `≤ 62`-bit chunks of `elemsPerChunk = 62 / elemBits` elements and fed into the exact same
    `cvc5` solver (inheriting parent co-access weights + sibling affinity).
    Returns `none` if any element is unbounded, `elemBits > 62`, or total size exceeds `maxWords`. -/
def computeStateBitLayout (stateTy : Expr) (coAccess : Array (Nat × Nat × Nat) := #[])
    (maxWords : Nat := 32) : MetaM (Option StateBitLayout) := do
  let stateTy ← whnf stateTy
  let some structName := stateTy.getAppFn.constName? | return none
  let env ← getEnv
  if !isStructure env structName then return none
  let fieldNames := getStructureFieldsFlattened env structName (includeSubobjectFields := false)
  let fieldSpecs? ← withLocalDeclD `_st stateTy fun dummy => do
    let mut specs : Array (Name × Nat × Nat × Nat) := Array.mkEmpty fieldNames.size
    for fname in fieldNames do
      let proj ← mkProjection dummy fname
      let fTy ← instantiateMVars (← inferType proj)
      let some (domCard, elemBits) ← analyzeFieldType fTy | return none
      if elemBits == 0 || elemBits > 62 then
        return none
      let fBits := domCard * elemBits
      specs := specs.push (fname, domCard, elemBits, fBits)
    return some specs
  let some specs := fieldSpecs? | return none
  -- Expand any wide field (`totalBits > 62`) into non-straddling `≤ 62`-bit chunks.
  let mut itemWidths : Array Nat := Array.mkEmpty specs.size
  let mut itemElemMeta : Array (Nat × Nat × Nat) := Array.mkEmpty specs.size
  let mut fieldRanges : Array (Nat × Nat × Nat) := Array.mkEmpty specs.size -- (startItem, numChunks, elemsPerChunk)
  for (_, domCard, elemBits, fBits) in specs do
    let startIdx := itemWidths.size
    if fBits <= 62 then
      itemWidths := itemWidths.push fBits
      itemElemMeta := itemElemMeta.push (0, domCard, fBits)
      fieldRanges := fieldRanges.push (startIdx, 1, domCard)
    else
      let epc := 62 / elemBits
      let nChunks := (domCard + epc - 1) / epc
      for c in [:nChunks] do
        let eStart := c * epc
        let eCount := Nat.min epc (domCard - eStart)
        let cBits := eCount * elemBits
        itemWidths := itemWidths.push cBits
        itemElemMeta := itemElemMeta.push (eStart, eCount, cBits)
      fieldRanges := fieldRanges.push (startIdx, nChunks, epc)
  -- Project parent co-access edges onto expanded chunk items + sibling chunk affinity.
  let mut expandedCoAccess : Array (Nat × Nat × Nat) := Array.mkEmpty coAccess.size
  for (f1, f2, w) in coAccess do
    if f1 < specs.size && f2 < specs.size && f1 != f2 && w > 0 then
      let (s1, n1, _) := fieldRanges[f1]!
      let (s2, n2, _) := fieldRanges[f2]!
      for a in [:n1] do
        for b in [:n2] do
          expandedCoAccess := expandedCoAccess.push (s1 + a, s2 + b, w)
  for (s, n, _) in fieldRanges do
    if n >= 2 then
      for a in [:n] do
        for b in [a + 1 : n] do
          expandedCoAccess := expandedCoAccess.push (s + a, s + b, 8)
  let totalBits := itemWidths.foldl (· + ·) 0
  let some (numWords, assign) ← solveBitPacking itemWidths expandedCoAccess maxWords | return none
  if !validatePacking itemWidths numWords assign then
    return none
  let placements := assignBitOffsets itemWidths numWords assign
  let mut layouts : Array FieldBitLayout := Array.mkEmpty specs.size
  for i in [:specs.size] do
    let (fname, domCard, elemBits, fBits) := specs[i]!
    let (startIdx, nChunks, epc) := fieldRanges[i]!
    let mut chunks : Array FieldChunkLayout := Array.mkEmpty nChunks
    for c in [:nChunks] do
      let itemIdx := startIdx + c
      let (wordIdx, bitOff) := placements[itemIdx]!
      let (elemStart, elemCount, chunkBits) := itemElemMeta[itemIdx]!
      chunks := chunks.push { wordIdx, bitOff, elemStart, elemCount, chunkBits }
    let (primaryWord, primaryOff) := placements[startIdx]!
    layouts := layouts.push {
      name := fname
      wordIdx := primaryWord
      bitOff := primaryOff
      domCard
      elemBits
      totalBits := fBits
      elemsPerChunk := epc
      chunks
    }
  return some {
    structName
    numWords
    totalBits
    fields := layouts
  }

end Veil.ModelChecker.Packed

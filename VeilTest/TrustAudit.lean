module

import Veil
import Veil.Frontend.DSL.State.StateAccess
import Veil.Core.Tools.ModelChecker.Packed.Simulation
import Veil.Core.Tools.ModelChecker.Packed.Runner
import VeilTest.TrustAuditControl

meta section

/-! # What the shipped model-checking routes ask you to trust

`#print axioms` is **not** enough to answer "is this route verified?". It reports the axioms a proof
uses, and `@[implemented_by]` is a compiler directive, not an axiom: a route whose runtime behaviour
comes from hand-written `unsafe` code the kernel never checked still prints a clean
`[propext, Classical.choice, Quot.sound]`.

This file checks that it stays gone. It walks every constant reachable from each shipped route — through
types *and* values — and reports any that carries `@[implemented_by]` or is `unsafe`, ignoring Lean's own
core (`Array.foldlM → Array.foldlMUnsafe` and friends, which every Lean program has) and the `T.ctorIdx`
implementations it generates with inductive types.

**The positive control at the bottom is load-bearing.** Without it a passing run would be
indistinguishable from an audit that simply never finds anything. -/

open Lean

namespace VeilTest.TrustAudit

/-- Every constant reachable from `n`, through both its type and its value. -/
partial def collect (env : Environment) (seen : NameSet) (n : Name) : NameSet :=
  if seen.contains n then seen
  else
    let seen := seen.insert n
    match env.find? n with
    | none => seen
    | some ci =>
      let cs := ci.type.getUsedConstants ++ (ci.value?.map Expr.getUsedConstants).getD #[]
      cs.foldl (fun s c => collect env s c) seen

/-- Lean's own library, whose `@[implemented_by]` uses are part of the toolchain rather than of Veil. -/
def isCore (n : Name) : Bool :=
  [`Lean, `Array, `List, `Nat, `Std, `String, `UInt8, `UInt16, `UInt32, `UInt64, `USize, `IO,
   `ST, `EStateM, `Char, `Option, `Prod, `Subtype, `Substring, `System, `Float,
   `Int, `Fin, `BitVec, `ByteArray, `FloatArray].any (·.isPrefixOf n)

/-- Lean v4.36.0 generates, with an inductive type `T`, a `T.ctorIdx` that the compiler implements by
`T.ctorIdx._impl`, which reads the object's tag (`Lean.mkCtorIdx`). It generates both for the project's
types too, so this is the toolchain's `@[implemented_by]` rather than Veil's. -/
def isGeneratedCtorIdx (env : Environment) (n impl : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" => impl == .str n "_impl" && (env.find? ind matches some (.inductInfo _))
  | _ => false

/-- `(non-core implemented_by, unsafe)` reachable from `roots`. -/
def scan (roots : List Name) : CoreM (Array (Name × Name) × Array Name) := do
  let env ← getEnv
  let seen := roots.foldl (fun s r => collect env s r) {}
  let mut impl : Array (Name × Name) := #[]
  let mut unsaf : Array Name := #[]
  for n in seen.toList do
    if !isCore n then
      if let some i := Lean.Compiler.getImplementedBy? env n then
        unless isGeneratedCtorIdx env n i do impl := impl.push (n, i)
      if let some ci := env.find? n then
        if ci.isUnsafe then unsaf := unsaf.push n
  return (impl, unsaf)

/-- A shipped route must reach no project-local `implemented_by` and no `unsafe`. -/
def mustBeClean (label : String) (roots : List Name) : CoreM Bool := do
  let (impl, unsaf) ← scan roots
  if impl.isEmpty && unsaf.isEmpty then
    IO.println s!"  ok    {label}"
    return true
  else
    IO.println s!"  FAIL  {label}: {impl.size} implemented_by, {unsaf.size} unsafe"
    for (n, i) in impl do IO.println s!"          {n} -> {i}"
    for n in unsaf do IO.println s!"          unsafe: {n}"
    return false

/-- A control must reach at least one, or this file is not testing anything. -/
def mustBeDirty (label : String) (roots : List Name) : CoreM Bool := do
  let (impl, unsaf) ← scan roots
  if impl.isEmpty && unsaf.isEmpty then
    IO.println s!"  FAIL  {label}: expected to find trusted code, found none -- the audit is vacuous"
    return false
  else
    IO.println s!"  ok    {label} (control: {impl.size} implemented_by)"
    return true

def run : CoreM Unit := do
  IO.println "TrustAudit: the routes, and one instrumented control"
  let rs ← [
    mustBeClean "fair      Veil.LivenessMC.checkFair          " [``Veil.LivenessMC.checkFair],
    mustBeClean "prune     Lasso.modelCheckFairFNFPruneOfStep" [``Lasso.modelCheckFairFNFPruneOfStep],
    mustBeClean "patOnly   Lasso.modelCheckFairDirectOfStep  " [``Lasso.modelCheckFairDirectOfStep],
    mustBeClean "crossing  Lasso.modelCheckFairFNFCrossOfStep" [``Lasso.modelCheckFairFNFCrossOfStep],
    mustBeClean "dijkstra  Lasso.modelCheckDijkstraOfStep    " [``Lasso.modelCheckDijkstraOfStep],
    mustBeClean "ndfs      Lasso.modelCheckNDFSOfStep        " [``Lasso.modelCheckNDFSOfStep],
    mustBeClean "interned  Veil.LivenessMC.checkFairInterned  " [``Veil.LivenessMC.checkFairInterned],
    mustBeClean "packedKS  Packed.runPackedKSeq               " [
      ``Veil.ModelChecker.Packed.runPackedKSeq,
      ``Veil.ModelChecker.Packed.runPackedKSeq_sound
    ],
    mustBeClean "packedKP  Packed.runPackedKPar/IO            " [
      ``Veil.ModelChecker.Packed.runPackedKPar,
      ``Veil.ModelChecker.Packed.runPackedKIO
    ],
    mustBeClean "packedTr  Packed.reconstructPackedK/Runner   " [
      ``Veil.ModelChecker.Packed.reconstructPackedKPath,
      ``Veil.ModelChecker.Packed.reconstructPackedKTrace,
      ``Veil.ModelChecker.Packed.packedResultToNoViolation,
      ``Veil.ModelChecker.Packed.runPackedKForModelCheck
    ],
    mustBeClean "packedSet Packed.FlatPackedKSet proofs       " [
      ``Veil.ModelChecker.Packed.FlatPackedKSet.contains_empty,
      ``Veil.ModelChecker.Packed.FlatPackedKSet.contains_insert_self,
      ``Veil.ModelChecker.Packed.FlatPackedKSet.contains_insert_of_contains,
      ``Veil.ModelChecker.Packed.FlatPackedKSet.of_contains_insert
    ],
    mustBeClean "packedOps Packed.BitCodec/PackedStateAccess  " [
      ``Veil.ModelChecker.Packed.BitCodec.option,
      ``Veil.ModelChecker.Packed.BitCodec.ofEquiv,
      ``Veil.ModelChecker.Packed.BitCodec.prod,
      ``Veil.ModelChecker.Packed.BitCodec.ofBitVecAsFinset,
      ``Veil.ModelChecker.Packed.BitCodec.ofArrayAsFinset,
      ``Veil.ModelChecker.Packed.BitCodec.ofOrdList,
      ``Veil.ModelChecker.Packed.BitCodec.ofOrdArray,
      ``Veil.ModelChecker.Packed.foldFinIdx,
      ``Veil.ModelChecker.Packed.packedGet,
      ``Veil.ModelChecker.Packed.packedSet,
      ``Veil.ModelChecker.Packed.packedGetChunked2,
      ``Veil.ModelChecker.Packed.packedSetChunked2,
      ``Veil.ModelChecker.Packed.packedGetChunked,
      ``Veil.ModelChecker.Packed.packedSetChunked,
      ``Veil.ModelChecker.Packed.packedGet_packedSet_same,
      ``Veil.ModelChecker.Packed.packedSet_agreesOutside,
      ``Veil.ModelChecker.Packed.packedGet_eq_of_agreesOutside,
      ``Veil.ModelChecker.Packed.packedGetChunked2_packedSetChunked2_same,
      ``Veil.ModelChecker.Packed.packedSetChunked2_agreesOutside,
      ``Veil.ModelChecker.Packed.packedGetChunked2_eq_of_agreesOutside,
      ``Veil.ModelChecker.Packed.packedGetChunked_packedSetChunked_same,
      ``Veil.ModelChecker.Packed.packedSetChunked_agreesOutside,
      ``Veil.ModelChecker.Packed.packedGetChunked_eq_of_agreesOutside,
      ``Veil.ModelChecker.Packed.packedSet_words_size,
      ``Veil.ModelChecker.Packed.packedSet_allNone_absorb,
      ``Veil.ModelChecker.Packed.packedSetChunked2_words_size,
      ``Veil.ModelChecker.Packed.packedSetChunked2_allNone_absorb,
      ``Veil.ModelChecker.Packed.packedSetChunked_words_size,
      ``Veil.ModelChecker.Packed.packedSetChunked_allNone_absorb,
      ``Veil.ModelChecker.Packed.IsChunkWriter.comm,
      ``Veil.ModelChecker.Packed.IsChunkWriter.preserves_valid,
      ``Veil.ModelChecker.Packed.PackedK.getWord,
      ``Veil.ModelChecker.Packed.PackedK.modifyWord,
      ``Veil.ModelChecker.Packed.PackedK.zero_validWords,
      ``Veil.ModelChecker.Packed.PackedK.modifyWord_validWords,
      ``Veil.ModelChecker.Packed.PackedK.ext_of_valid
    ],
    mustBeClean "packedSim Packed.PackedKRefinement.safety    " [
      ``Veil.ModelChecker.Packed.PackedKRefinement.safety_of_packed,
      ``Veil.ModelChecker.Packed.PackedKRefinement.safety_of_enumerable,
      ``Veil.ModelChecker.Packed.mkLawfulPackedKModel,
      ``Veil.ModelChecker.Packed.mkPackedKRefinement,
      ``Veil.ModelChecker.Packed.hasOkEq_go_modifyGet,
      ``Veil.ModelChecker.Packed.hasOkEq_bind_left,
      ``Veil.ModelChecker.Packed.simRes_of_hasOkEq_left,
      ``Veil.ModelChecker.Packed.simRes_of_hasOkEq_right,
      ``Veil.ModelChecker.Packed.simRes_opMap,
      ``Veil.ModelChecker.Packed.simRes_bind,
      ``Veil.ModelChecker.Packed.allOkSize_of_hasOkEq,
      ``Veil.ModelChecker.Packed.allOkSize_bind
    ],
    mustBeDirty "CONTROL   VeilTest.TrustAudit.checkFairTraced" [``VeilTest.TrustAudit.checkFairTraced]
  ].foldlM (fun acc m => do return acc.push (← m)) (#[] : Array Bool)
  IO.println (if rs.all id then "PASS" else "FAIL")
  if !rs.all id then throwError "TrustAudit failed"

end VeilTest.TrustAudit

-- Load private bodies too: ordinary module imports would make the audit stop at opaque definitions.
#eval show Lean.CoreM Unit from do
  let env ← Lean.importModules
    #[{ «module» := `Veil.Core.Tools.LivenessMC.LivenessMC },
      { «module» := `Veil.Core.Tools.ModelChecker.Packed.Simulation },
      { «module» := `Veil.Core.Tools.ModelChecker.Packed.Runner },
      { «module» := `VeilTest.TrustAuditControl }] {}
    (level := .private)
  Lean.withEnv env VeilTest.TrustAudit.run

# Packed Unboxed Model Checker (`StateAccess` + `Packed1`/`Packed2`/`Packed4`)

## Goal

Give Veil a `veil-fast`-class explicit-state model checker (`7×–20×` faster than stock Veil) for
finite-domain models (`≤ 62` bits in `Packed1 = UInt64`, `≤ 124` bits in `Packed2 = UInt64 × UInt64`,
`≤ 248` bits in `Packed4 = 4 × UInt64`) running automatically through `#model_check` with:
- **Zero user boilerplate** — unmodified Veil modules auto-derive O(1) `BitCodec`s and `StateAccess`,
  solve an optimal co-access-aware bit layout via Veil's bundled in-process `cvc5` FFI, and dispatch
  automatically through `#model_check` with clean silent fallback for unsupported/unbounded models.
- **Zero `unsafe`, zero `@[implemented_by]`, strictly 3 standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), audited by `VeilTest.TrustAudit` and `#print axioms` in
  `VeilTest.PackedModelCheckTest`. `Layout.lean` is strictly `meta` (compile-time only) and introduces
  zero runtime dependencies or extra axioms.
- **Zero overhead on the SAFE hot path** — counterexample shortest-path reconstruction
  (`reconstructPacked{1,2,4}Path`) and concrete `State`/`Label`/`TracePicks` decoding run only when a
  violation is detected.
- **Zero regressions** on Veil's WP/VC/SMT pipeline (`DiningPhilosophers`, `TwoPhaseCommit`, `German`,
  `Paxos`, `bench_mc --oracle`, `heldout_mc`, `VeilTest`).

## Architecture (CoqEAL-Style Refinement)

1. **`Veil.StateAccess` & `LawfulStateAccess`** (`Veil/Frontend/DSL/State/StateAccess.lean`):
   - Whole-state `getField` / `setField` indexed by a module's `State.Label`.
   - `#gen_state` (`StateTheory.lean`) emits `@[inline, wpSimp, actSimp, nextSimp, invSimp] instStateAccessState` for `State χ` (definitionally equal to `FieldRepresentation.get` / `setSingle`).
   - `DoElab/Context.lean` and `DoElab/Assign.lean` route all Veil action state reads/writes through `Veil.StateAccess.getField` / `setField`.
   - `StateAccess.setField_preserves_rel` proves once for all models and actions that `setField` preserves observational equivalence `StateAccess.Rel` between any two lawful state representations.

2. **Uniform `cvc5` `QF_LIA` Co-Access Layout Solver, O(1) Struct Codecs & Packed Combinators** (`Layout.lean`, `BitCodec.lean`, `PackedStateAccess.lean`, `DeriveStateAccess.lean`):
   - `extractCoAccessWeights` extracts the symmetric `(field_i, field_j, weight)` co-access graph from `NextAct.fold` (splitting `Label.casesOn` per action, tracking `let`-bound `StateAccess.getField` aliases, skipping dead `let` bindings, with extra weight on hot guard reads `+3`, point dataflow `+2`, and bulk field copies like `invSet := shrSet` `+20`) plus each invariant conjunct (`+4`) and optional `termination` (`+2`).
   - `solveBitPacking` solves ONE uniform `QF_LIA` problem in Veil's bundled in-process `cvc5` FFI (zero external binary dependencies) across `K ∈ {1, 2, 3, 4}`:
     - Native Boolean lane indicators `x_{i,k}` with exact propositional Restricted Growth String symmetry breaking in descending-width order and 62-bit lane capacity `∑_i ite(x_{i,k}, w_i, 0) ≤ 62`.
     - Lexicographic optimization: (1) minimum `K ∈ {1, 2, 3, 4}` (returning `none` if infeasible so `#model_check` falls back cleanly); (2) when `K ≥ 2` and co-access weights are non-empty, incremental `push`/`pop` binary search minimizing cross-word co-access cost `∑ c_{ij} · 1[b_i ≠ b_j]`.
     - Unverified solver output is checked by a 5-line Lean validator (`validatePacking`) and converted to per-word bit offsets by a 3-line prefix sum (`assignBitOffsets`).
   - On `German33` (`K = 2`, 73b), the solver packs `chan3` alone into `w1` (15b) and co-locates all other 10 fields (`cache`, `chan1`, `chan2`, `invSet`, `shrSet`, `exGntd`, `curCmd`, `curPtr`, `memData`, `auxData` = 58b) in `w0`, cutting cross-word co-access cost **7.1×** (from **134 → 19**) so 10/12 actions and both invariants touch only `w0`. On tricky `[25, 20, 25, 20, 20]` (110b), where naive greedy spills to `K = 3`, `cvc5` packs optimally into `K = 2` in ~1.6 ms.
   - `ensureBitCodecForType` recursively auto-derives O(1) zero-allocation `BitCodec` instances for `Bool`, `Unit`/`PUnit`, `Fin n`, Veil `enum`s, and flat non-dependent N-field structures (`ofEquiv` / `ofProd2` / nested `prod`).
   - `PackedStateAccess.lean` provides arity-0/1/2 getters/setters (`packedGet0/1/2`, `packedSet0/1/2`, `packedGetRel1/2`, `packedSetRel1/2`), 3-axiom SWAR primitives (`allRel1`, `anyRel1`, `copyRel1`, `setAllRel1`), and lane lift helpers (`onW0`/`onW1` for `Packed2`, `Packed4.onW0..onW3` + `onW2`/`onW3` for `Packed4`).
   - `derivePackedStateAccess` emits `@[inline, instance_reducible]` `StateAccess Dom Cod UInt64` (`K=1`), `Packed2` (`K=2`), or `Packed4` (`K=3..4`).

3. **Zero-Rewrite Bridge for Unmodified Veil Modules** (`BridgeCore.lean`, `Bridge.lean`):
   - `packModelCore` (and explicit `#veil_pack_model`) elaborates an unmodified Veil module's `#gen_executable` artifacts (`initializer.ext.extracted`, `NextAct.fold`, invariants, optional `termination`), extracts co-access weights and solves the bit layout before deriving `StateAccess`, strips erased `ConstrainedExtractResult` proof fields, collapses eta-expanded `State.mk` terms (both action projections and ghost `State.casesOn` binders), retargets `StateAccess` to `Packed1`/`Packed2`/`Packed4`, and kernel-typechecks `initPacked`, `nextFoldPacked`, `checkInvPacked`, optional `checkTermPacked`, `decodePacked`, `encodePacked`, `findStepLabel`, and `reconstructTrace`.
   - Syntax keywords (`#veil_pack_model`) live in `Bridge.lean` (separate from `BridgeCore.lean`) so user `veil module` namespaces never collide with tokens like `state`, `label`, or `init`.

4. **Unboxed 1t & 8t Sharded BFS Engine + Violation-Only Trace Reconstruction** (`Word.lean`, `FlatSet.lean`, `Engine.lean`, `Simulation.lean`, `Runner.lean`):
   - `FlatPacked1Set` / `FlatPacked2Set` / `FlatPacked4Set`: 1-, 2-, and 4-lane SoA open-addressed hash sets backed by unboxed scalar `Array Nat` (`0` = empty, `w0.toNat + 1` = occupied; Lean stores `< 2^63` `Nat`s unboxed in 8 bytes with zero RC), with 3-axiom proved size invariants.
   - `runPacked{1,2,4}Par`: 8-shard level-synchronous BFS using persistent `IO.Ref` shards, Phase-2 novel-state-only `checkInv` with borrowed `@& Ctx`, optional per-level `IO.CancelToken` check, and zero-overhead deadlock checking when `checkTerm` is non-trivial.
   - `reconstructPacked{1,2,4}Path`: runs ONLY when `safe == false`, performing bounded BFS to the exact violating packed state and depth, then decoding states via `decodePacked` and recovering concrete transitions and `TracePicks` via `pickSource` / `findStepLabel`.
   - `Packed{1,2,4}Refinement.safety_of_packed`: 3-axiom forward simulation theorems.

5. **Transparent `#model_check` Auto-Dispatch** (`Veil/Frontend/DSL/Module/Elaborators/Core.lean`, `Runner.lean`):
   - Controlled by `veil.modelChecker.packed` (default `true`; trace via `set_option trace.veil.packed true`).
   - `tryMkPackedModelCheckerCall` automatically dispatches `#model_check` (`interpreted`, `compiled`, and default handoff) to `runPacked{1,2,4}ForModelCheck` when:
     - `veil.modelChecker.packed` is `true` and `veil.modelChecker.irOnly` is `false`,
     - `maxDepth == 0` and neither `fingerprintType` nor `seenSet` was explicitly customized,
     - `stateConstraints` is empty, no declarative `transition` blocks exist, no `assert` statements appear in `init`/`nextFold`,
     - `computeStateBitLayout` fits `K ∈ {1..4}` (`≤ 248` bits, per-field width `≤ 62` bits), non-empty fields, arity `≤ 2`, and all `BitCodec` + retargeted definitions kernel-check cleanly.
   - On any unsupported feature or error, `Command.State` is rolled back cleanly and `#model_check` silently falls back to Veil's generic A–H engine.

## Verified Benchmarks (Apple Silicon, Unmodified Veil Modules, Zero Manual `BitCodec`)

Medians of 3 runs via `auto_packed_bench`:

| Model | Layout | States / Outcome | Stock Veil 8t | Auto-Packed 1t | Auto-Packed 8t | Speedup / Rate |
|---|---|---|---:|---:|---:|---:|
| `TwoPhaseCommit` (`N=3`) | `Packed1` (`K=1`, 16b) | 288 SAFE | — | 0.10 ms | — | — |
| `TwoPhaseCommit` (`N=5`) | `Packed1` (`K=1`, 24b) | 8,832 SAFE | — | 3.96 ms | — | — |
| `TwoPhaseCommit` (`N=8`) | `Packed1` (`K=1`, 36b) | 1,745,408 SAFE | 3,968 ms | 1,437.5 ms | **208.8 ms** (`119.6 ns/st`) | **19.0×** |
| `TwoPhaseCommit` (`N=31`, 1M cap) | `Packed4` (`K=3`, 128b) | 7,725,357 SAFE (capped) | — | — | **2,256.5 ms** (`292.1 ns/st`) | 3.42M st/s |
| `GermanCacheCoherence` (`2×2`) | `Packed1` (`K=1`, 41b) | 23,106 SAFE | — | 11.6 ms | — | — |
| `GermanCacheCoherence` (`3×3`, 1M cap) | `Packed2` (`K=2`, 73b) | 1,046,337 SAFE (capped) | 1,195 ms | 1,006.5 ms | **175.4 ms** (`167.6 ns/st`) | **6.8×** |
| `GermanCacheCoherence` (`4×3`, 1M cap) | `Packed2` (`K=2`, 94b) | 1,100,004 SAFE (capped) | — | 1,144.5 ms | **195.8 ms** (`178.0 ns/st`) | 5.62M st/s |
| `GermanCacheCoherence` (`5×5`, 1M cap) | `Packed4` (`K=3`, 138b) | 1,543,975 SAFE (capped) | — | 1,489.0 ms | **348.3 ms** (`225.6 ns/st`) | 4.43M st/s |
| `GermanCacheCoherence` (`6×5`, 1M cap) | `Packed4` (`K=4`, 163b) | 1,139,436 SAFE (capped) | — | — | **303.4 ms** (`266.2 ns/st`) | 3.76M st/s |
| `DiningPhilosophers` (`N=5`) | `Packed1` (`K=1`, 35b) | 67 SAFE | — | 0.06 ms | — | — |
| `DiningPhilosophers` (`N=12`) | `Packed2` (`K=2`, 96b) | 8,195 SAFE | — | 23.5 ms | — | — |
| `AWSDnsRace` (`AWSBuggy`, 2 enactors) | `Packed1` (`K=1`, 61b) | Violation @ step 13 (322 states) | — | **0.11 ms** (+0.09 ms trace) | — | — |

Verified gates:
- `VeilTest.TrustAudit`: PASS (0 `implemented_by`, 0 `unsafe`, strictly `[propext, Classical.choice, Quot.sound]`, including `runPacked4Seq`/`runPacked4Par`/`reconstructPacked4Path`/`reconstructPacked4Trace`/`runPacked4ForModelCheck`/`Packed4Refinement.safety_of_packed`, positive control active).
- `VeilTest.PackedLayoutTest`: PASS (tricky `[25, 20, 25, 20, 20]` → `K=2` in 1.65 ms, `K=3`/`K=4`/infeasible checks, `German33` co-access `invSet`+`shrSet` co-located in `w0` with cost `19` vs greedy `134`).
- `VeilTest.PackedModelCheckTest`: PASS with 0 warnings (3-field flat struct, arity-2 binary relation, `Packed1`/`Packed4` interpreted+compiled SAFE & counterexample traces, deadlock detection, unbounded fallback, `#print axioms` on `TwoPhaseCommit`/`German22`/`German55`/`Dining5`/`AWSDnsRace`).
- `bench_mc --oracle`, `heldout_mc`, `Examples.LivenessMC.TLAPlus.DiningPhilosophers`, `Examples.Ivy.TwoPhaseCommit`: all PASS.

## Remaining Limitations & Future Extensions

1. **Per-field lane limit & arity:** Auto-dispatch covers finite-domain models fitting in `K ∈ {1..4}` 62-bit lanes (`≤ 248` bits total) where each individual field fits in `≤ 62` bits (non-straddling) and field arity is `≤ 2`. Fields individually exceeding 62 bits (e.g. `TwoPhaseCommit N ≥ 32` where `rmState` is 64b, or `DiningPhilosophers N = 20` where `forks` is 120b), models needing `> 4` lanes (`> 248` bits), arity `≥ 3` fields, and unbounded types (`Nat`, `Int`, `List`, `OrdArray`, `HybridFinmapLike`) fall back silently to Veil's generic engine. Splitting a single `> 62`-bit relation/function across multiple 62-bit lanes is a straightforward future extension.
2. **Search features routed to generic fallback:** `state_constraint`, `assert`-containing actions/initializers, declarative `transition` blocks, `(maxDepth := k)`, custom `fingerprintType`/`seenSet`, and `veil.modelChecker.irOnly` fall back cleanly to the generic engine.
3. **SWAR lowering:** `allRel1`, `anyRel1`, `copyRel1`, and `setAllRel1` are ready in `PackedStateAccess.lean` as 3-axiom SWAR primitives, and the co-access solver already places bulk-copied fields (such as `German`'s `invSet` and `shrSet`) in the same word; automatic lowering of `∀`/`∃`/bulk-copy patterns onto those SWAR primitives remains a future Tier 2 optimization.

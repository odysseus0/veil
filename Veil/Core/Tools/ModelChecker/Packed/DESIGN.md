# Packed Unboxed Model Checker (`StateAccess` + Universal `PackedK`)

## Goal

Give Veil a `veil-fast`-class explicit-state model checker (`7×–17.5×` faster than stock Veil on
bit-packed models) backed by **one universal `PackedK` representation and engine for all `K = 1..32`**
(up to `1,984` bits), covering arbitrary field arity (`0, 1, 2, 3, 4, ...`), wide (`> 62b`) chunked
fields, and nested finite-set codomains (`BitVecAsFinset`, `ArrayAsFinset`, `OrdList`, `OrdArray`),
running automatically through `#model_check` with:
- **Zero user boilerplate** — unmodified Veil modules auto-derive O(1) `BitCodec`s and `StateAccess`,
  solve an optimal minimum-lane bit layout via Veil's bundled in-process `cvc5` FFI, and dispatch
  automatically through `#model_check` with clean silent fallback for unsupported/unbounded models.
- **Minimal, reviewable footprint** — `2,331` LOC across `Veil/Core/Tools/ModelChecker/Packed/*.lean`
  and `+251 / -23` LOC across core Veil (`Veil/Base.lean`, `Veil/DSL.lean`, `Veil/Frontend/`).
- **Zero `unsafe`, zero `@[implemented_by]`, strictly 3 standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), audited by `VeilTest.TrustAudit` and `#print axioms` in
  `VeilTest.PackedModelCheckTest`. `Layout.lean` is strictly `meta` (compile-time only) and introduces
  zero runtime dependencies or extra axioms.
- **Zero overhead on the SAFE hot path** — counterexample shortest-path reconstruction
  (`reconstructPackedKPath`) and concrete `State`/`Label`/`TracePicks` decoding run only when a
  violation is detected.
- **Zero regressions** on Veil's WP/VC/SMT pipeline (`DiningPhilosophers`, `TwoPhaseCommit`, `German`,
  `Paxos`, `BcastByz`, `bench_mc --oracle`, `heldout_mc`, `VeilTest`).

## Architecture (CoqEAL-Style Refinement)

1. **`Veil.StateAccess` & `LawfulStateAccess`** (`Veil/Frontend/DSL/State/StateAccess.lean`, 75 LOC):
   - Whole-state `getField` / `setField` indexed by a module's `State.Label`.
   - `#gen_state` (`StateTheory.lean`) emits `@[inline, wpSimp, actSimp, nextSimp, invSimp] instStateAccessState` for `State χ` (definitionally equal to `FieldRepresentation.get` / `setSingle`).
   - `DoElab/Context.lean` and `DoElab/Assign.lean` route all Veil action state reads/writes through `Veil.StateAccess.getField` / `setField`.
   - `StateAccess.setField_preserves_rel` proves once for all models and actions that `setField` preserves observational equivalence `StateAccess.Rel` between any two lawful state representations.

2. **Uniform `cvc5` `QF_LIA` Optimal Bin-Packing Solver, Wide-Field Chunking, O(1) Codecs & Arity-Generic Accessors** (`Layout.lean` 306 LOC, `BitCodec.lean` 322 LOC, `PackedStateAccess.lean` 122 LOC, `DeriveStateAccess.lean` 191 LOC):
   - **Wide-field (`> 62b`) chunking + uniform `cvc5` solver**: any field with `elemBits ≤ 62` and `domCard * elemBits > 62` (such as `TwoPhaseCommit N=32` `rmState` = 64b, `DiningPhilosophers N=20/30` `forks` = 120b/180b, `PaxosFirstOrder (4×3×2)` `one_b_max_vote` = 72b, `SCP (4×2×2)` four 64b arity-4 relations, or `BcastByz N=8` `rcvd` = 64b) splits into non-straddling `≤ 62`-bit chunks of `elemsPerChunk = 62 / elemBits` elements and feeds directly into one uniform `cvc5` `QF_LIA` solver (`K ∈ 1..maxWords`, default `32` = `1,984` bits; fast-paths `K = 1` when `∑ w_i ≤ 62`):
     - Native Boolean lane indicators `x_{i,k}` with exact propositional Restricted Growth String symmetry breaking in descending-width order and 62-bit lane capacity `∑_i ite(x_{i,k}, w_i, 0) ≤ 62`.
     - Unverified solver output is checked by a 5-line Lean validator (`validatePacking`) and converted to per-word bit offsets by a 3-line prefix sum (`assignBitOffsets`).
   - `ensureBitCodecForType` recursively auto-derives proved 3-axiom `BitCodec` instances for `Bool`, `Unit`/`PUnit`, `Fin n`, `Option`, Veil `enum`s, finite-set codomains (`Veil.BitVecAsFinset`, `Veil.ArrayAsFinset`, `OrdList`, `OrdArray` when `card D ≤ 62`), and arbitrary N-field flat structures via a single unified loop over right-nested `BitCodec.prod` + `BitCodec.ofEquiv`.
   - `PackedStateAccess.lean` provides `@[macro_inline]` `FinDomain` flattening (`0, 1, 2, 3, 4, ...` arguments over Veil's `CanonicalField doms cod` / `FieldUpdatePat doms` via `@[specialize]` `foldFinIdx`), single-lane `packedGet`/`packedSet` directly on `PackedK`, 2-chunk register fast-path `packedGetChunked2`/`packedSetChunked2`, and hoisted static-table `packedGetChunked`/`packedSetChunked` for `N ≥ 3` chunks.
   - `derivePackedStateAccess` emits a single `@[inline]` `StateAccess Dom Cod PackedK` for all `K = 1..32`.

3. **Zero-Rewrite Bridge for Unmodified Veil Modules** (`BridgeCore.lean` 456 LOC, `Bridge.lean` 45 LOC):
   - `packModelCore` (and explicit `#veil_pack_model`) runs `computeStateBitLayout` early (bailing out immediately for unbounded/unsupported states), derives `StateAccess ... PackedK`, elaborates `#gen_executable` artifacts (`initializer.ext.extracted`, `NextAct.fold`, invariants, optional `termination`), strips erased `ConstrainedExtractResult` proof fields, collapses eta-expanded `State.mk` terms, preserves `@&` (`borrowed`) binder metadata on `nextFoldPacked`/`checkInvPacked`/`checkTermPacked`, emits arbitrary-arity `decodePacked`/`encodePacked`, preserves `Subtype` (`MinQuorum`/`Quorum`) across `delabClean`, retargets `StateAccess` to `PackedK`, and kernel-typechecks all generated definitions.
   - Syntax keywords (`#veil_pack_model`) live in `Bridge.lean` so user `veil module` namespaces never collide with tokens like `state`, `label`, or `init`.

4. **Universal Unboxed 1t & 8t Sharded BFS Engine + Violation-Only Trace Reconstruction** (`Word.lean` 144 LOC, `FlatSet.lean` 186 LOC, `Engine.lean` 361 LOC, `Simulation.lean` 57 LOC, `Runner.lean` 141 LOC):
   - `PackedK` (`K ≥ 1` 62-bit lanes in an `Array Nat` of unboxed tagged scalars `< 2^63`) with lane-0 unrolling in `hashSlice`, `hashSlotOccupied`, `copySlice`, and `pushSlice` so `K = 1` avoids recursive loop calls while sharing the exact same data representation and engine with `K ≥ 2`.
   - `FlatPackedKSet`: 1 flat `Array Nat` of stride `K` (`slots[slot * K + 0]` stores `0` = empty or `w0.toNat + 1` = occupied; `slots[slot * K + j]` stores `w_j.toNat` for `1 ≤ j < K`) with zero heap objects per state and a 3-axiom proved size invariant (`slots.size = (mask.toNat + 1) * k`).
   - `runPackedKPar`: 8-shard level-synchronous BFS using persistent `IO.Ref` shards, flat stride-`K` `Array Nat` frontiers, an 8-element `Array (Array Nat)` bucket array updated in-place via RC=1 `uget`/`uset #[]`/`pushSlice`/`uset` (avoiding 8-field struct reset/reuse RC churn), a single reusable RC=1 `scratch` `Array Nat` buffer per worker, optional per-level `IO.CancelToken` check, and zero-overhead deadlock checking when `checkTerm` is trivial.
   - `reconstructPackedKPath`: runs ONLY when `safe == false`, performing bounded BFS to the exact violating packed state and depth, then decoding states via `decodePacked` and recovering concrete transitions and `TracePicks` via `pickSource` / `findStepLabel`.
   - `PackedKRefinement.safety_of_packed`: single 3-axiom forward simulation theorem covering all `K ≥ 1`.

5. **Transparent `#model_check` Auto-Dispatch** (`Veil/Frontend/DSL/Module/Elaborators/Core.lean`, `Runner.lean`):
   - Controlled by `veil.modelChecker.packed` (default `true`; trace via `set_option trace.veil.packed true`).
   - `tryMkPackedModelCheckerCall` dispatches `#model_check` (`interpreted`, `compiled`, and default handoff) directly to `runPackedKForModelCheck` when `veil.modelChecker.packed` is `true`, `veil.modelChecker.irOnly` is `false`, `maxDepth == 0`, neither `fingerprintType` nor `seenSet` was customized, `stateConstraints` is empty, no declarative `transition` blocks or `assert` statements appear, `computeStateBitLayout` succeeds (`K ∈ 1..32`), and all retargeted definitions kernel-check cleanly; otherwise rolls back `Command.State` and falls back silently to Veil's generic A–H engine.

## LOC Breakdown (`feat/fast-mc-engine..HEAD`)

| Area / File | LOC | Role |
|---|---:|---|
| `Veil/Core/Tools/ModelChecker/Packed/Word.lean` | 144 | `PackedK`, SplitMix64 `hashSlice`, `copySlice`, `pushSlice`, bit-slice ops |
| `Veil/Core/Tools/ModelChecker/Packed/FlatSet.lean` | 186 | Stride-`K` unboxed `FlatPackedKSet` with 3-axiom capacity proof |
| `Veil/Core/Tools/ModelChecker/Packed/Engine.lean` | 361 | Universal `PackedKModel`, `runPackedKSeq`, `runPackedKPar`, `reconstructPackedKPath` |
| `Veil/Core/Tools/ModelChecker/Packed/Simulation.lean` | 57 | 3-axiom forward simulation (`PackedKRefinement.safety_of_packed`) |
| `Veil/Core/Tools/ModelChecker/Packed/Runner.lean` | 141 | `#model_check` continuation runner + `Trace`/`TracePicks` decoder |
| `Veil/Core/Tools/ModelChecker/Packed/BitCodec.lean` | 322 | 3-axiom typed `BitCodec`s (`Bool`, `PUnit`, `FinEncodable`, `prod`, `ofEquiv`, 4 finset codecs) |
| `Veil/Core/Tools/ModelChecker/Packed/PackedStateAccess.lean` | 122 | Arity-generic `FinDomain`, single-lane & chunked `PackedK` accessors |
| `Veil/Core/Tools/ModelChecker/Packed/Layout.lean` | 306 | Meta-only wide-field chunking + uniform `cvc5` `QF_LIA` bin-packing solver |
| `Veil/Core/Tools/ModelChecker/Packed/DeriveStateAccess.lean` | 191 | Auto `BitCodec` & `StateAccess ... PackedK` derivation + `delabClean` |
| `Veil/Core/Tools/ModelChecker/Packed/BridgeCore.lean` | 456 | Zero-rewrite `packModelCore` retargeting & kernel-checked emission |
| `Veil/Core/Tools/ModelChecker/Packed/Bridge.lean` | 45 | `#veil_pack_model` syntax wrapper |
| **Subtotal `Packed/*.lean`** | **2,331** | **Down from 4,095 LOC (-1,764 / -43.1%)** |
| Core Veil (`Base`, `DSL`, `Frontend/`) | +251 / -23 | `StateAccess`, `DoElab` wiring, `#gen_state` instance, `#model_check` dispatch |
| Tests & Benchmarks (`VeilTest/`, `Benchmarks/`, `lakefile`) | +1,854 / -1 | `TrustAudit`, `PackedLayoutTest`, `PackedModelCheckTest`, `AutoPackedBench` |

## Verified Benchmarks (Apple Silicon, Unmodified Veil Modules, Zero Manual `BitCodec`)

Medians of 3 runs via `auto_packed_bench` (all models on universal `PackedK`, `K = 1..4`):

| Model | Layout | States / Outcome | Stock Veil 8t | Auto-Packed 1t | Auto-Packed 8t | Speedup / Rate |
|---|---|---|---:|---:|---:|---:|
| `TwoPhaseCommit` (`N=3`) | `PackedK` (`K=1`, 16b) | 288 SAFE | — | 0.09 ms | — | — |
| `TwoPhaseCommit` (`N=5`) | `PackedK` (`K=1`, 24b) | 8,832 SAFE | — | 2.88 ms | — | — |
| `TwoPhaseCommit` (`N=8`) | `PackedK` (`K=1`, 36b) | 1,745,408 SAFE | 3,968 ms | 1,192.8 ms | **226.8 ms** (`129.9 ns/st`) | **17.5×** |
| `TwoPhaseCommit` (`N=31`, 1M cap) | `PackedK` (`K=3`, 128b) | 7,725,357 SAFE (capped) | — | — | **2,411.7 ms** (`312.2 ns/st`) | 3.20M st/s |
| `TwoPhaseCommit` (`N=32`, 1M cap, wide 64b) | `PackedK` (`K=3`, 132b, chunked) | 9,047,794 SAFE (capped) | — | — | **3,685.4 ms** (`407.3 ns/st`) | 2.46M st/s |
| `GermanCacheCoherence` (`2×2`) | `PackedK` (`K=1`, 41b) | 23,106 SAFE | — | 9.97 ms | — | — |
| `GermanCacheCoherence` (`3×3`, 1M cap) | `PackedK` (`K=2`, 73b) | 1,046,337 SAFE (capped) | 1,195 ms | 668.3 ms | **167.3 ms** (`159.9 ns/st`) | **7.1×** |
| `GermanCacheCoherence` (`4×3`, 1M cap) | `PackedK` (`K=2`, 94b) | 1,100,004 SAFE (capped) | — | 808.7 ms | **190.1 ms** (`172.8 ns/st`) | 5.79M st/s |
| `GermanCacheCoherence` (`5×5`, 1M cap) | `PackedK` (`K=3`, 138b) | 1,543,975 SAFE (capped) | — | 982.7 ms | **292.6 ms** (`189.5 ns/st`) | 5.28M st/s |
| `GermanCacheCoherence` (`6×5`, 1M cap) | `PackedK` (`K=4`, 163b) | 1,139,436 SAFE (capped) | — | — | **285.0 ms** (`250.1 ns/st`) | 4.00M st/s |
| `DiningPhilosophers` (`N=5`) | `PackedK` (`K=1`, 35b) | 67 SAFE | — | 0.06 ms | — | — |
| `DiningPhilosophers` (`N=12`) | `PackedK` (`K=2`, 96b) | 8,195 SAFE | — | 22.08 ms | — | — |
| `DiningPhilosophers` (`N=20`, 1M cap, wide 120b) | `PackedK` (`K=3`, 180b, chunked) | 1,099,829 SAFE (capped) | — | — | **865.8 ms** (`787.2 ns/st`) | 1.27M st/s |
| `BcastByz` (`N=4`, nested `OrdList (Fin 4)`) | `PackedK` (`K=1`, 36b) | 14,424 SAFE | 24.73 ms | 74.61 ms | **14.76 ms** | **1.68×** (1t: 1.10×) |
| `AWSDnsRace` (`AWSBuggy`, 2 enactors) | `PackedK` (`K=1`, 61b) | Violation @ step 13 (322 states) | — | **0.10 ms** (+0.09 ms trace) | — | — |

Verified gates:
- `VeilTest.TrustAudit`: PASS (0 `implemented_by`, 0 `unsafe`, strictly `[propext, Classical.choice, Quot.sound]`, covering `PackedK` Seq/Par/Trace/Runner/Refinement + `FinDomain`, chunked accessors, and finite-set `BitCodec`s + positive control).
- `VeilTest.PackedLayoutTest`: PASS, 0 warnings (`German33` 73b/K=2, `Tpc32` 132b/K=3 chunked, `Dining20` 180b/K=3 chunked, `PaxosFirstOrder` 55b/K=1 & 131b/K=3 wide, `SCP` 234b/K=4 & 376b/K=7 four 64b chunked arity-4 fields, `BcastByz` 36b/K=1 & 50b/K=1 & 104b/K=2 wide, `BitVecAsFinset`/`ArrayAsFinset`/`OrdList`/`OrdArray` + `>62b` fallback, tricky `[25, 20, 25, 20, 20]` → `K=2`, `K=3..6`, `maxWords`/`>62b` infeasible checks).
- `VeilTest.PackedModelCheckTest`: PASS, 0 warnings (3-field flat struct, arity-2/3/4 relations, `PackedK` `K=1..7`, 2-chunk & 3-chunk wide-field SAFE + cross-chunk counterexample traces, nested `BitVecAsFinset`/`ArrayAsFinset`/`OrdArray` codomains, `PaxosFirstOrder` 3,953 states oracle parity, `SCP` 303 states oracle parity, deadlock detection, unbounded fallback, `#print axioms` on `TwoPhaseCommit`/`Tpc32`/`German22`/`German55`/`Dining5`/`Dining20`/`Dining30`/`AWSDnsRace`/`BcastByz`/`PaxosFirstOrder`/`SCP`).
- `bench_mc --oracle`, `heldout_mc`, `Examples.LivenessMC.TLAPlus.DiningPhilosophers`, `Examples.Ivy.TwoPhaseCommit`, `Examples.TLA.BcastByz`: all PASS.

## Remaining Limitations

1. **Per-element 62-bit codec cap & `maxWords` ceiling:** Auto-dispatch covers finite-domain models fitting in `K ∈ 1..32` 62-bit lanes (`≤ 1,984` bits total) of arbitrary field arity where each individual element's `BitCodec` fits in `≤ 62` bits (wide fields with `domCard * elemBits > 62` are automatically chunked across lanes). Elements individually exceeding 62 bits (e.g. a nested `Finset` over `> 62` elements), models needing `> 32` lanes, and unbounded types (`Nat`, `Int`, `List`) fall back silently to Veil's generic engine.
2. **Enabled-transition copy on `PackedK`:** Failing guards (~90% of label evaluations), `checkTerm`, `checkInv`, and `FlatPackedKSet` probes/inserts perform zero heap allocations via the borrowed RC=1 worker scratch buffer; only an *enabled* `PackedK` transition that executes `setField` allocates one small `K`-element `Array Nat` on its first lane write (and mutates it in-place for subsequent writes in the same action) because `NextAct.fold` borrows the original state across action labels and `pick` branches.
3. **Search features routed to generic fallback:** `state_constraint`, `assert`-containing actions/initializers, declarative `transition` blocks, `(maxDepth := k)`, custom `fingerprintType`/`seenSet`, and `veil.modelChecker.irOnly` fall back cleanly to the generic engine.

# Packed Unboxed Model Checker (`StateAccess` + Universal `PackedK`)

## Goal

Give Veil a `veil-fast`-class explicit-state model checker (`7.5×–16.7×` faster than stock Veil on
bit-packed models) backed by **one universal `PackedK` representation and engine for all `K = 1..32`**
(up to `1,984` bits), covering arbitrary field arity (`0, 1, 2, 3, 4, ...`), wide (`> 62b`) chunked
fields, `Option α`, and nested finite-set codomains (`BitVecAsFinset`, `ArrayAsFinset`, `OrdList`,
`OrdArray`), running automatically through `#model_check` with:
- **Zero user boilerplate** — unmodified Veil modules auto-derive O(1) `BitCodec`s, `StateAccess`,
  and kernel-checked `LawfulStateAccess`, solve an optimal minimum-lane bit layout via Veil's
  bundled in-process `cvc5` FFI directly from `(toDomain, toCodomain)`, and dispatch automatically
  through `#model_check` with clean `sorry`-free silent fallback for unsupported/unbounded models.
- **Zero `unsafe`, zero `@[implemented_by]`, strictly 3 standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), audited by `VeilTest.TrustAudit` and `#print axioms` in
  `VeilTest.PackedModelCheckTest`. `Layout.lean` is strictly `meta` (compile-time only) and introduces
  zero runtime dependencies or extra axioms.
- **Zero overhead on the SAFE hot path** — counterexample shortest-path reconstruction
  (`reconstructPackedKPath`) and concrete `State`/`Label`/`TracePicks` decoding run only when a
  violation is detected.
- **Zero regressions** on Veil's WP/VC/SMT pipeline and generic extraction (`ExtractionSimplifiesFieldRep`
  verifies `*.ext.extracted` deforests 100% of `StateAccess.{getField,setField}` and `FieldRepresentation` ops).

## Verified vs. Trusted Boundary

### Kernel-Proved (Strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `unsafe`, 0 `@[implemented_by]`)
1. **`Word.lean` slice & lane-update laws:** `PackedK.getWord_modifyWord_same`, `getWord_modifyWord_other`,
   `modifyWord_size_of_lt`, `hashSlice_congr`, `hashSlotOccupied_eq_hashSlice`, `copySlice_*`, `pushSlice_*`.
2. **`BitCodec.lean` lossless codecs & bit-slice read/write laws:** `BitCodec.encode_lt`, `decode_encode`
   for `Bool`, `PUnit`, `FinEncodable`, `prod`, `ofEquiv`, `option` (`BitCodec.option`), and all 4 finite-set
   codecs (`BitVecAsFinset`, `ArrayAsFinset`, `OrdList`, `OrdArray`), plus `getSlice_setSlice_{same,other}`
   and `BitCodec.getAt_setAt_{same,other}`.
3. **`PackedStateAccess.lean` & auto-emitted per-model `LawfulStateAccess`:** `LawfulFinDomain`,
   `AgreesOutside`, `chunksDisjoint`, single-lane / 2-chunk / N-chunk read-after-write and disjoint-slice
   non-interference laws (`packedGet*_packedSet*_same`, `packedSet*_agreesOutside`,
   `packedGet*_eq_of_agreesOutside`). `DeriveStateAccess.lean` automatically verifies `BitCodec.width == fl.elemBits`
   and `FinDomain.card == fl.domCard` in the kernel (`by decide`) and emits a kernel-checked
   `Veil.LawfulStateAccess Dom Cod PackedK` instance/theorem for every packed model (`O(N)` proof size, `< 1 ms`).
4. **`StateAccess.setField_preserves_rel` (`StateAccess.lean`):** observational equivalence `StateAccess.Rel`
   between any two lawful state representations is preserved by `setField`.
5. **`FlatSet.lean` hash-set membership specification:** `FlatPackedKSet.empty_wf`, `contains_empty`,
   `insert_wf`, `contains_insert_self`, `contains_insert_of_contains`, `of_contains_insert`.
6. **End-to-end BFS soundness (`Engine.lean` + `Simulation.lean`):** `runPackedKSeq_sound` proves that
   whenever `runPackedKSeq` terminates with `safe = true ∧ capped = false` (guaranteed empty frontier;
   hitting `maxStates`, `maxLevels`, or capacity overflow always sets `capped = true`), **every packed
   state reachable from `initStates` under `expand` satisfies `checkInv`**.
   `PackedKRefinement.safety_of_packed` wires directly to `runPackedKSeq_sound` via a forward simulation `R`.

### Remaining Trusted Layer
1. **`BridgeCore.lean` `MetaM` retargeting & extraction bridge:** compiles `M.initializer.ext`, each
   `NextAct.fold` arm's `<act>.ext`, and invariants/termination onto `PackedK` (unfolding `StateAccess`,
   `packedGet`/`packedSet`, `FinDomain`, and identity `IsSubStateOf`/`IsSubReaderOf` for zero-overhead C
   code, and initializing `initStates` from `encodePacked (default : State)` so non-zero `Inhabited.default`
   fields match generic Veil). All emitted definitions are synchronously kernel-typechecked and verified
   computable, while per-model semantic equivalence between the retargeted `PackedKModel` and Veil's
   `RelationalTransitionSystem` (including `[LawfulPackedKModel Ctx]` and `PackedKRefinement` instantiation)
   is currently not auto-emitted per module (empirically oracle-checked
   against generic Veil across all test models and `bench_mc --oracle`).
2. **`runPackedKPar` / `runPackedKIO` 8-thread IO sharding (`Engine.lean`, `Runner.lean`):** pure Lean
   `partial_fixpoint` IO loops (zero `unsafe`, zero `@[implemented_by]`, zero arbitrary level cutoffs),
   honoring `cancelToken`, `pcfg.thresholdToParallel` (sequential below threshold, seamless promotion
   to 8 shards above), `maxStates` (`res.capped = true` always maps to `.earlyTermination (.reachedStateBound _)`),
   and `Concrete.updateModelCheckProgress`. Even 1-thread `#model_check (sequential := true)` executes
   through `runPackedKIO` (`runPackedKSeqIOLoop`, calling the verified `emitSeqK`/`expandLevelSeqK`
   steps inside an unbounded `partial_fixpoint` IO loop) rather than invoking `runPackedKSeq` directly;
   driver/sharding equivalence to `runPackedKSeq` is empirically oracle-checked rather than proved in the kernel.

## Architecture (CoqEAL-Style Refinement)

1. **`Veil.StateAccess` & `LawfulStateAccess`** (`Veil/Frontend/DSL/State/StateAccess.lean`, 75 LOC):
   - Whole-state `getField` / `setField` indexed by a module's `State.Label`.
   - `#gen_state` (`StateTheory.lean`) emits `@[inline, wpSimp, actSimp, nextSimp, invSimp] instStateAccessState` for `State χ` (definitionally equal to `FieldRepresentation.get` / `setSingle`).
   - `DoElab/Context.lean` and `DoElab/Assign.lean` route all Veil action state reads/writes through `Veil.StateAccess.getField` / `setField`.
   - `Extract.lean` deforests `StateAccess.{getField,setField}` + `instStateAccessState` inside `*.ext.extracted` via `dsimproc_decl simpStateAccess` so generic `#model_check`/`#simulate`/`#temporal_check` suffer zero abstraction overhead, while `.ext` stays purely in terms of `StateAccess` for packed retargeting.

2. **Uniform `cvc5` `QF_LIA` Optimal Bin-Packing Solver, Wide-Field Chunking, O(1) Codecs & Arity-Generic Accessors** (`Layout.lean`, `BitCodec.lean`, `PackedStateAccess.lean`, `DeriveStateAccess.lean`):
   - `computeStateBitLayoutFromSpec` computes `(domCard, elemBits)` directly from `(toDomain f, toCodomain f)`, supporting `CanonicalField` and properly rejecting `> 62b` element types (e.g. `individual s : BitVecAsFinset (Fin 64)`).
   - Wide fields (`elemBits ≤ 62`, `domCard * elemBits > 62`) split into non-straddling `≤ 62`-bit chunks and feed into one uniform `cvc5` `QF_LIA` solver (`K ∈ 1..32`, validated in Lean by `validatePacking`).
   - `DeriveStateAccess.lean` elaborates all generated commands via `elabCommandChecked` (rejecting both errors and `sorry` warnings), kernel-checks `BitCodec.width == fl.elemBits && FinDomain.card == fl.domCard`, and emits both `StateAccess` and `LawfulStateAccess`.

3. **Zero-Rewrite Bridge for Unmodified Veil Modules** (`BridgeCore.lean`, `Bridge.lean`):
   - `packModelCore` (and `#veil_pack_model`) runs `computeStateBitLayoutFromSpec` early, derives `StateAccess` + `LawfulStateAccess`, compiles `M.initializer.ext` and each `NextAct.fold` arm's `<act>.ext` directly onto `PackedK` via Loom's `NonDetT.extractList` + `Veil.Extract.streamFoldMultiExec` (including nested internal-procedure `Bind.bind` streaming), unfolds `StateAccess` + `FinDomain` + identity `getFrom`/`setIn`/`readFrom` to register-level `UInt64` bit ops, defaults `rejectAssertions := true` so `FailedTransition`s are never dropped, starts `initStates` from `encodePacked (default : State)`, and synchronously checks `Meta.check` + errors + `isNoncomputable`.

4. **Universal Unboxed 1t & 8t Sharded BFS Engine + Violation-Only Trace Reconstruction** (`Word.lean`, `FlatSet.lean`, `Engine.lean`, `Simulation.lean`, `Runner.lean`):
   - `PackedK` (`K ≥ 1` 62-bit lanes in an `Array Nat` of unboxed tagged scalars `< 2^63`) with `@[noinline] ensureLane` cold fallback in `modifyWord` so the hot path invokes `f` once with zero closures and zero boxing.
   - `FlatPackedKSet`: 1 flat `Array Nat` of stride `K` with kernel-proved membership laws and capacity invariant.
   - `runPackedKSeq` (kernel-proved via `runPackedKSeq_sound`), `runPackedKPar`, and `runPackedKIO` (unbounded `partial_fixpoint`, adaptive sequential→parallel promotion at `pcfg.thresholdToParallel`, per-level cancellation and VS Code progress updates).
   - `reconstructPackedKPath`: runs ONLY when `safe == false`, decoding concrete `Trace` + `TracePicks`.

5. **Transparent `#model_check` Auto-Dispatch** (`Veil/Frontend/DSL/Module/Elaborators/Core.lean`, `Runner.lean`):
   - Controlled by `veil.modelChecker.packed` (default `true`; trace via `set_option trace.veil.packed true`), using `mkFreshUserName` for macro-hygienic generated names.
   - Rolls back `Command.State` cleanly on any failure and falls back silently to Veil's generic engine.

## LOC Breakdown (`feat/fast-mc-engine..HEAD`)

| Area / File | LOC | Role |
|---|---:|---|
| `Veil/Core/Tools/ModelChecker/Packed/Word.lean` | 495 | `PackedK`, `ensureLane`, SplitMix64 `hashSlice`, `copySlice`/`pushSlice` + 3-axiom slice/lane laws |
| `Veil/Core/Tools/ModelChecker/Packed/FlatSet.lean` | 1,793 | Stride-`K` unboxed `FlatPackedKSet` + 3-axiom membership & WF proofs |
| `Veil/Core/Tools/ModelChecker/Packed/Engine.lean` | 1,131 | `PackedKModel`, `runPackedKSeq`, `runPackedKSeq_sound`, `runPackedKPar`, `runPackedKIO`, trace recon |
| `Veil/Core/Tools/ModelChecker/Packed/Simulation.lean` | 52 | 3-axiom `PackedKRefinement.safety_of_packed` wired directly to `runPackedKSeq_sound` |
| `Veil/Core/Tools/ModelChecker/Packed/Runner.lean` | 159 | `#model_check` adapter, `packedResultToNoViolation`, progress/cancel, `Trace`/`TracePicks` decoder |
| `Veil/Core/Tools/ModelChecker/Packed/BitCodec.lean` | 442 | 3-axiom typed `BitCodec`s (incl. `option`, `prod`, `ofEquiv`, 4 finsets) + slice read/write laws |
| `Veil/Core/Tools/ModelChecker/Packed/PackedStateAccess.lean` | 1,147 | Arity-generic `FinDomain`, single/chunked accessors + 3-axiom `LawfulStateAccess` lemmas |
| `Veil/Core/Tools/ModelChecker/Packed/Layout.lean` | 343 | Meta-only `(toDomain, toCodomain)` layout + wide-field chunking + `cvc5` `QF_LIA` solver |
| `Veil/Core/Tools/ModelChecker/Packed/DeriveStateAccess.lean` | 357 | `elabCommandChecked`, auto `BitCodec`, kernel width/card check, `StateAccess` & `LawfulStateAccess` |
| `Veil/Core/Tools/ModelChecker/Packed/BridgeCore.lean` | 719 | Zero-rewrite `.ext` retargeting, Loom extraction, `default` init, kernel-checked emission |
| `Veil/Core/Tools/ModelChecker/Packed/Bridge.lean` | 45 | `#veil_pack_model` syntax wrapper |
| **Subtotal `Packed/*.lean`** | **6,683** | **Runtime + full 3-axiom verification proofs** |
| Core Veil (`Base`, `DSL`, `Frontend/`) | +428 / -63 | `StateAccess`, `DoElab`, `Extract` deforestation + bind streaming, `#gen_state`, `#model_check` dispatch |
| Tests & Benchmarks (`VeilTest/`, `Benchmarks/`, `lakefile`) | +2,314 / -2 | `TrustAudit`, `ExtractionSimplifiesFieldRep`, `PackedLayoutTest`, `PackedModelCheckTest`, `AutoPackedBench` |

## Verified Benchmarks (Apple Silicon, Unmodified Veil Modules, Zero Manual `BitCodec`)

Medians of 3–5 runs via `auto_packed_bench` (all models on universal `PackedK`, `K = 1..4`):

| Model | Layout | States / Outcome | Stock Veil 8t | Auto-Packed 1t | Auto-Packed 8t | Speedup / Rate |
|---|---|---|---:|---:|---:|---:|
| `TwoPhaseCommit` (`N=3`) | `PackedK` (`K=1`, 16b) | 288 SAFE | — | 0.09 ms | — | — |
| `TwoPhaseCommit` (`N=5`) | `PackedK` (`K=1`, 24b) | 8,832 SAFE | — | 2.81 ms | — | — |
| `TwoPhaseCommit` (`N=8`) | `PackedK` (`K=1`, 36b) | 1,745,408 SAFE | 3,968 ms | 1,182.2 ms | **237.0 ms** (`135.8 ns/st`) | **16.7×** |
| `TwoPhaseCommit` (`N=31`, 1M cap) | `PackedK` (`K=3`, 128b) | 7,725,357 SAFE (capped) | — | — | **2,504.2 ms** (`324.2 ns/st`) | 3.08M st/s |
| `TwoPhaseCommit` (`N=32`, 1M cap, wide 64b) | `PackedK` (`K=3`, 132b, chunked) | 9,047,794 SAFE (capped) | — | — | **3,713.9 ms** (`410.5 ns/st`) | 2.44M st/s |
| `GermanCacheCoherence` (`2×2`) | `PackedK` (`K=1`, 41b) | 23,106 SAFE | — | 7.08 ms | — | — |
| `GermanCacheCoherence` (`3×3`, 1M cap) | `PackedK` (`K=2`, 73b) | 1,046,337 SAFE (capped) | 1,195 ms | 531.9 ms | **159.8 ms** (`152.7 ns/st`) | **7.5×** |
| `GermanCacheCoherence` (`4×3`, 1M cap) | `PackedK` (`K=2`, 94b) | 1,100,004 SAFE (capped) | — | 650.3 ms | **167.7 ms** (`152.4 ns/st`) | 6.56M st/s |
| `GermanCacheCoherence` (`5×5`, 1M cap) | `PackedK` (`K=3`, 138b) | 1,543,975 SAFE (capped) | — | 774.5 ms | **276.9 ms** (`179.3 ns/st`) | 5.58M st/s |
| `GermanCacheCoherence` (`6×5`, 1M cap) | `PackedK` (`K=4`, 163b) | 1,139,436 SAFE (capped) | — | — | **268.2 ms** (`235.4 ns/st`) | 4.25M st/s |
| `DiningPhilosophers` (`N=5`) | `PackedK` (`K=1`, 35b) | 67 SAFE | — | 0.05 ms | — | — |
| `DiningPhilosophers` (`N=12`) | `PackedK` (`K=2`, 96b) | 8,195 SAFE | — | 20.82 ms | — | — |
| `DiningPhilosophers` (`N=20`, 1M cap, wide 120b) | `PackedK` (`K=3`, 180b, chunked) | 1,099,829 SAFE (capped) | — | — | **863.5 ms** (`785.1 ns/st`) | 1.27M st/s |
| `BcastByz` (`N=4`, nested `OrdList (Fin 4)`) | `PackedK` (`K=1`, 36b) | 14,424 SAFE | 22.6 ms | 43.9 ms | **10.55 ms** | **2.14×** (1t: 1.75×) |
| `AWSDnsRace` (`AWSBuggy`, 2 enactors) | `PackedK` (`K=1`, 61b) | Violation @ step 13 (322 states) | — | **0.10 ms** (+0.10 ms trace) | — | — |

Verified gates:
- `VeilTest.TrustAudit`: PASS (0 `implemented_by`, 0 `unsafe`, strictly `[propext, Classical.choice, Quot.sound]`, auditing `PackedK` Seq/Par/IO/Trace/Runner, `FlatPackedKSet` proofs, `runPackedKSeq_sound`, `PackedKRefinement.safety_of_packed`, `BitCodec.option` + finsets, `PackedStateAccess` laws + positive control).
- `VeilTest.Regression.ExtractionSimplifiesFieldRep`: PASS, 0 warnings (all 24 `#guard_no_field_representation` checks enforce zero leaked `StateAccess.getField`/`setField`/`instStateAccessState` and zero `FieldRepresentation` ops across `Default`, `Array`, `BitVec`, and `CanonicalField`).
- `VeilTest.PackedLayoutTest`: PASS, 0 warnings.
- `VeilTest.PackedModelCheckTest`: PASS, 0 warnings (all existing tests + all 4 `[P0]` regressions: non-zero `Inhabited.default`, `BitCodec.option` & `sorry`-free fallback for `Option RawPacket` / `individual BitVecAsFinset (Fin 64)`, `res.capped` / `maxLevels` / `cancelToken` / `thresholdToParallel` engine contracts; plus `[P1]` `CanonicalField` dispatch, macro hygiene, `assert` rejection/fallback, and kernel-checked `LawfulStateAccess` `inferInstance` + 3-axiom audits on `Tpc3`, `German22`, `Dining5`, `PaxosFirstOrder`, `Tpc32`, `Dining30`, `SCP4Wide`).
- `bench_mc --oracle`, `heldout_mc`, `Examples.{LivenessMC.TLAPlus.DiningPhilosophers,Ivy.TwoPhaseCommit,TLA.BcastByz}`: all PASS, 0 warnings.

## Remaining Limitations

1. **Per-element 62-bit codec cap & `maxWords` ceiling:** Auto-dispatch covers finite-domain models fitting in `K ∈ 1..32` 62-bit lanes (`≤ 1,984` bits total) of arbitrary field arity where each individual element's `BitCodec` fits in `≤ 62` bits (wide fields with `domCard * elemBits > 62` are automatically chunked across lanes). Elements individually exceeding 62 bits (e.g. a nested `Finset` over `> 62` elements), models needing `> 32` lanes, and unbounded types (`Nat`, `Int`, `List`) fall back silently to Veil's generic engine.
2. **Enabled-transition copy on `PackedK`:** Failing guards (~90% of label evaluations), `checkTerm`, `checkInv`, and `FlatPackedKSet` probes/inserts perform zero heap allocations via the borrowed RC=1 worker scratch buffer; only an *enabled* `PackedK` transition that executes `setField` allocates one small `K`-element `Array Nat` on its first lane write (and mutates it in-place for subsequent writes in the same action) because `NextAct.fold` borrows the original state across action labels and `pick` branches.
3. **Search features routed to generic fallback:** `state_constraint`, `assert`-containing actions/initializers, declarative `transition` blocks, `(maxDepth := k)`, custom `fingerprintType`/`seenSet`, and `veil.modelChecker.irOnly` fall back cleanly to the generic engine.

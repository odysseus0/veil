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

### Kernel-Proved (Strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `unsafe`, 0 `@[implemented_by]`, 0 `native_decide`)
1. **`Word.lean` slice & lane-update laws:** `PackedK.getWord_modifyWord_same`, `getWord_modifyWord_other`,
   `modifyWord_size_of_lt`, `ValidWords`, `zero_validWords`, `modifyWord_validWords`,
   `modifyWord_modifyWord_{same,comm}`, `ext_of_valid`, `hashSlice_congr`,
   `hashSlotOccupied_eq_hashSlice`, `copySlice_*`, `pushSlice_*`.
2. **`BitCodec.lean` lossless codecs & bit-slice read/write laws:** `BitCodec.encode_lt`, `decode_encode`
   for `Bool`, `PUnit`, `FinEncodable`, `prod`, `ofEquiv`, `option` (`BitCodec.option`), and all 4 finite-set
   codecs (`BitVecAsFinset`, `ArrayAsFinset`, `OrdList`, `OrdArray`), plus `getSlice_setSlice_{same,other}`,
   `setSlice_getLsbD`, `setSlice_setSlice_{same,comm}`, and `BitCodec.{getAt,setAt}_setAt_{same,other,comm}`.
3. **`PackedStateAccess.lean` & auto-emitted per-model `LawfulStateAccess` + writer algebra:** `LawfulFinDomain`
   (including writer/commutativity/`allNone` absorption laws), `AgreesOutside`, `chunksDisjoint`, `IsChunkWriter`,
   single-lane / 2-chunk / N-chunk read-after-write, disjoint-slice non-interference, `*_words_size`,
   `*_isChunkWriter`, and `*_allNone_absorb` laws. `DeriveStateAccess.lean` automatically verifies
   `BitCodec.width == fl.elemBits` and `FinDomain.card == fl.domCard` in the kernel (`by decide`) and emits
   kernel-checked `Veil.LawfulStateAccess Dom Cod PackedK`, `setField_words_size`, `setField_isChunkWriter`,
   `setField_absorb`, and `setField_comm` per packed model.
4. **`StateAccess.lean`:** `StateAccess.setField_preserves_rel` (observational equivalence `StateAccess.Rel`
   between any two lawful state representations is preserved by `setField`).
5. **`FlatSet.lean` hash-set membership specification:** `FlatPackedKSet.empty_wf`, `contains_empty`,
   `insert_wf`, `contains_insert_self`, `contains_insert_of_contains`, `of_contains_insert`.
6. **End-to-end BFS soundness (`Engine.lean` + `Simulation.lean`):** `runPackedKSeq_sound` proves that
   whenever `runPackedKSeq` terminates with `safe = true ∧ capped = false` (guaranteed empty frontier;
   hitting `maxStates`, `maxLevels`, or capacity overflow always sets `capped = true`), **every packed
   state reachable from `initStates` under `expand` satisfies `checkInv`**.
   `PackedKRefinement.safety_of_packed` and `PackedKRefinement.safety_of_enumerable` (via
   `EnumerableTransitionSystem.reachable_equiv_relational`) connect `runPackedKSeq_sound` directly to
   Veil's `EnumerableTransitionSystem.reachable`.
7. **Auto-emitted per-model `LawfulPackedKModel` + `PackedKRefinement` + `safety_of_packed` (`ProveRefinement.lean`, `BridgeCore.lean`, `Extract.lean`):**
   For every packed model emitted via `#veil_pack_model` or `#model_check`, Lean's kernel automatically checks:
   - `encodePacked_{validWords,words_size}`, `{getField,setField}_encodePacked` (algebraic simulation of `encodePacked`);
   - `initPacked_eq`, `checkInvPacked_eq`, and `nextFoldPacked_eq` (from `streamFoldMultiExec`'s kernel proof,
     relating the unfolded runtime `initPacked` / `nextFoldPacked` / `checkInvPacked` to the `StateAccess` forms);
   - `instLawfulPackedModel : LawfulPackedKModel Ctx` (`init_words_size`, `step_words_size`, `expand_eq_foldl`);
   - `refinement : (th : Theory) → PackedKRefinement (M.enumerableTransitionSystem ... th).toRelational th { th := th, labels := Enumeration.allValues.toArray } (inv th)`
     binding the **exact** emitted `PackedKModel` to Veil's **exact** `EnumerableTransitionSystem`;
   - `safety_of_packed` instantiating `PackedKRefinement.safety_of_enumerable` directly on `runPackedKSeq`.
   All 13 audit models in `VeilTest.PackedModelCheckTest` (`Tpc3`, `German22`, `Dining5`, `AwsBuggy`,
   `German55` K=3, `Tpc32` K=3, `Dining20` K=3, `Dining30` K=5, `BcastByz4`, `PaxosFol3`, `SCP4Wide` K=7/376b,
   `NonZeroDefaultMC`, `OptionFlatPackedMC`) and all 15 `auto_packed_bench` models emit and kernel-check all
   three declarations with `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
8. **Zero IO-loop gap in 1-thread mode (`Runner.lean`):** When `sequential := true` (`parallelCfg := none`),
   `runPackedKForModelCheck` invokes the kernel-proved pure `runPackedKSeq ctx maxStates (initPow2 := 10)`
   directly (after the initial assumption and cancellation check). Combined with the per-model `safety_of_packed`
   theorem, a SAFE uncapped 1-thread `#model_check (sequential := true)` run has **zero unverified semantic gaps**
   between Veil's `EnumerableTransitionSystem.reachable` and the executed `runPackedKSeq` safety verdict.

### Remaining Trusted / Optional Layer
1. **8-thread `runPackedKPar` / `runPackedKIO` IO sharding (`Engine.lean`, `Runner.lean`):** Optional parallel
   mode (`parallelCfg := some _`, default unless `sequential := true`), using pure Lean `partial_fixpoint` IO
   loops (zero `unsafe`, zero `@[implemented_by]`, preserving 8-thread `~17×` speedup, `pcfg.thresholdToParallel`
   promotion, live `cancelToken`, and `Concrete.updateModelCheckProgress`). Driver/sharding equivalence to
   `runPackedKSeq` is empirically oracle-checked rather than kernel-proved.
2. **Deadlock check (`checkTerm`), violation trace decoding, and `#model_check` CLI/IO wrapper (`Runner.lean`):**
   `safety_of_packed` certifies invariant safety (`checkInv`) for SAFE uncapped runs; deadlock checking
   (`checkTerm` under non-trivial `termination`), violation-only counterexample shortest-path reconstruction
   (`reconstructPackedKPath` / `decodePathWithPicks`), and `#model_check` UI/progress formatting remain
   empirically tested rather than kernel-proved.
3. **Refinement coverage scope (`ProveRefinement.lean`):** Emitting `refinement` + `safety_of_packed` requires
   `M.enumerableTransitionSystem` (generated by `#gen_spec`) and covers standard Veil/Loom `VeilMultiExecM`
   combinators (`readThen`, `getThen`, `modifyGetThen`, `go {get,read,modifyGet}`, `pure`, `empty`, `log`,
   `opMap`/`findOfCandidates`, `ite`/`dite`, `casesOn`, `bind`, local `let`s). Invoking `#veil_pack_model`
   without `enumerableTransitionSystem` still emits `instLawfulPackedModel` (omitting `refinement`); any
   unsupported exotic Lean construct inside an action causes `#model_check` to fall back cleanly to the generic engine.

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
| `Veil/Core/Tools/ModelChecker/Packed/Word.lean` | 575 | `PackedK`, `ensureLane`, SplitMix64 `hashSlice`, `copySlice`/`pushSlice` + 3-axiom slice/lane/`ValidWords` laws |
| `Veil/Core/Tools/ModelChecker/Packed/FlatSet.lean` | 1,793 | Stride-`K` unboxed `FlatPackedKSet` + 3-axiom membership & WF proofs |
| `Veil/Core/Tools/ModelChecker/Packed/Engine.lean` | 1,141 | `PackedKModel`, `runPackedKSeq`, `runPackedKSeq_sound`, `runPackedKPar`, `runPackedKIO`, trace recon |
| `Veil/Core/Tools/ModelChecker/Packed/Simulation.lean` | 1,333 | 3-axiom `PackedKRefinement.safety_of_{packed,enumerable}`, `AllOkSize`/`SimRes` combinators, `mkLawfulPackedKModel`, `mkPackedKRefinement` |
| `Veil/Core/Tools/ModelChecker/Packed/Runner.lean` | 164 | `#model_check` adapter (direct `runPackedKSeq` for `sequential := true`), `packedResultToNoViolation`, progress/cancel, `Trace`/`TracePicks` decoder |
| `Veil/Core/Tools/ModelChecker/Packed/BitCodec.lean` | 521 | 3-axiom typed `BitCodec`s (incl. `option`, `prod`, `ofEquiv`, 4 finsets) + slice read/write/comm laws |
| `Veil/Core/Tools/ModelChecker/Packed/PackedStateAccess.lean` | 2,282 | Arity-generic `FinDomain`, single/chunked accessors + 3-axiom `LawfulStateAccess`, `IsChunkWriter`, size/absorb/comm laws |
| `Veil/Core/Tools/ModelChecker/Packed/Layout.lean` | 343 | Meta-only `(toDomain, toCodomain)` layout + wide-field chunking + `cvc5` `QF_LIA` solver |
| `Veil/Core/Tools/ModelChecker/Packed/DeriveStateAccess.lean` | 499 | `elabCommandChecked`, auto `BitCodec`, kernel width/card check, `StateAccess`, `LawfulStateAccess`, writer/absorb/comm proofs |
| `Veil/Core/Tools/ModelChecker/Packed/ProveRefinement.lean` | 1,906 | Per-model 3-axiom proof synthesizer (`encodePacked` laws, `LawfulPackedKModel`, `PackedKRefinement`, `safety_of_packed`) |
| `Veil/Core/Tools/ModelChecker/Packed/BridgeCore.lean` | 875 | Zero-rewrite `.ext` retargeting, Loom extraction, `default` init, kernel-checked emission + per-model proofs |
| `Veil/Core/Tools/ModelChecker/Packed/Bridge.lean` | 45 | `#veil_pack_model` syntax wrapper |
| **Subtotal `Packed/*.lean`** | **11,477** | **Runtime + full 3-axiom verification & per-model refinement proofs** |
| Core Veil (`Base`, `DSL`, `Frontend/`) | +507 / -67 | `StateAccess`, `DoElab`, `Extract` deforestation + kernel-proved bind streaming, `#gen_state`, `#model_check` dispatch |
| Tests & Benchmarks (`VeilTest/`, `Benchmarks/`, `lakefile`) | +2,585 / -2 | `TrustAudit`, `ExtractionSimplifiesFieldRep`, `PackedLayoutTest`, `PackedModelCheckTest`, `AutoPackedBench` |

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
- `VeilTest.TrustAudit`: PASS (0 `implemented_by`, 0 `unsafe`, strictly `[propext, Classical.choice, Quot.sound]`, auditing `PackedK` Seq/Par/IO/Trace/Runner, `FlatPackedKSet` proofs, `runPackedKSeq_sound`, `PackedKRefinement.safety_of_{packed,enumerable}`, `mkLawfulPackedKModel`, `mkPackedKRefinement`, `BitCodec.option` + finsets, `PackedStateAccess` / `IsChunkWriter` / `ValidWords` laws + positive control).
- `VeilTest.Regression.ExtractionSimplifiesFieldRep`: PASS, 0 warnings (all 24 `#guard_no_field_representation` checks enforce zero leaked `StateAccess.getField`/`setField`/`instStateAccessState` and zero `FieldRepresentation` ops across `Default`, `Array`, `BitVec`, and `CanonicalField`).
- `VeilTest.PackedLayoutTest`: PASS, 0 warnings.
- `VeilTest.PackedModelCheckTest`: PASS, 0 warnings (all existing tests + all `[P0]`/`[P1]` regressions + direct 1-thread `runPackedKForModelCheck` contract + kernel-checked `LawfulStateAccess`, `LawfulPackedKModel`, `PackedKRefinement`, and `safety_of_packed` `#print axioms` audits strictly `[propext, Classical.choice, Quot.sound]` across all 13 models: `Tpc3`, `German22`, `Dining5`, `AwsBuggy`, `German55`, `Tpc32`, `Dining20`, `Dining30`, `BcastByz4`, `PaxosFol3`, `SCP4Wide`, `NonZeroDefaultMC`, `OptionFlatPackedMC`).
- `Examples.TLA.EWD840` & `auto_packed_bench`: all PASS, 0 warnings; zero hot-path regression (3-run medians: `tpc8` 8t `223.6 ms`, `german33` 1M 8t `155.1 ms`, `german55` 1M 8t `254.5 ms`).

## Remaining Limitations

1. **Per-element 62-bit codec cap & `maxWords` ceiling:** Auto-dispatch covers finite-domain models fitting in `K ∈ 1..32` 62-bit lanes (`≤ 1,984` bits total) of arbitrary field arity where each individual element's `BitCodec` fits in `≤ 62` bits (wide fields with `domCard * elemBits > 62` are automatically chunked across lanes). Elements individually exceeding 62 bits (e.g. a nested `Finset` over `> 62` elements), models needing `> 32` lanes, and unbounded types (`Nat`, `Int`, `List`) fall back silently to Veil's generic engine.
2. **Enabled-transition copy on `PackedK`:** Failing guards (~90% of label evaluations), `checkTerm`, `checkInv`, and `FlatPackedKSet` probes/inserts perform zero heap allocations via the borrowed RC=1 worker scratch buffer; only an *enabled* `PackedK` transition that executes `setField` allocates one small `K`-element `Array Nat` on its first lane write (and mutates it in-place for subsequent writes in the same action) because `NextAct.fold` borrows the original state across action labels and `pick` branches.
3. **Search features routed to generic fallback:** `state_constraint`, `assert`-containing actions/initializers, declarative `transition` blocks, `(maxDepth := k)`, custom `fingerprintType`/`seenSet`, and `veil.modelChecker.irOnly` fall back cleanly to the generic engine.

# Packed Unboxed Model Checker (`StateAccess` + `Packed1`/`Packed2`)

## Goal

Give Veil a `veil-fast`-class explicit-state model checker (`7×–20×` faster than stock Veil) for
finite-domain models (`≤ 62` bits in `Packed1 = UInt64`, `≤ 124` bits in `Packed2 = UInt64 × UInt64`)
running automatically through `#model_check` with:
- **Zero user boilerplate** — unmodified Veil modules auto-derive O(1) `BitCodec`s and `StateAccess`, and `#model_check` dispatches automatically with clean silent fallback for unsupported/unbounded models.
- **Zero `unsafe`, zero `@[implemented_by]`, strictly 3 standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), audited by `VeilTest.TrustAudit` and `#print axioms` in `VeilTest.PackedModelCheckTest`.
- **Zero overhead on the SAFE hot path** — counterexample shortest-path reconstruction (`reconstructPacked1Path`/`reconstructPacked2Path`) and concrete `State`/`Label`/`TracePicks` decoding run only when a violation is detected.
- **Zero regressions** on Veil's WP/VC/SMT pipeline (`DiningPhilosophers`, `TwoPhaseCommit`, `German`, `Paxos`, `bench_mc --oracle`, `heldout_mc`, `VeilTest`).

## Architecture (CoqEAL-Style Refinement)

1. **`Veil.StateAccess` & `LawfulStateAccess`** (`Veil/Frontend/DSL/State/StateAccess.lean`):
   - Whole-state `getField` / `setField` indexed by a module's `State.Label`.
   - `#gen_state` (`StateTheory.lean`) emits `@[inline, wpSimp, actSimp, nextSimp, invSimp] instStateAccessState` for `State χ` (definitionally equal to `FieldRepresentation.get` / `setSingle`).
   - `DoElab/Context.lean` and `DoElab/Assign.lean` route all Veil action state reads/writes through `Veil.StateAccess.getField` / `setField`.
   - `StateAccess.setField_preserves_rel` proves once for all models and actions that `setField` preserves observational equivalence `StateAccess.Rel` between any two lawful state representations.

2. **Automatic Bit Layout, O(1) Struct Codecs & Packed Combinators** (`Layout.lean`, `BitCodec.lean`, `PackedStateAccess.lean`, `DeriveStateAccess.lean`):
   - `computeStateBitLayout` analyzes concrete Veil `State` structures into non-straddling 62-bit lanes (`Packed1` ≤ 62b, `Packed2` ≤ 124b; unbounded, empty, or > 124b falls back cleanly to Veil's generic engine).
   - `ensureBitCodecForType` recursively auto-derives O(1) zero-allocation `BitCodec` instances for all codomain types:
     - `Bool`, `Unit`, `PUnit`: built-in O(1) instances.
     - Flat non-dependent data structures (excluding `Fin` and `Prop`-bearing structures): 1-field via `BitCodec.ofEquiv`, 2-field via `BitCodec.ofProd2` (`CacheEntry`, `MsgEntry`, `Fork`, `Prod`), and general N-field (`N ≥ 3`) via right-nested `BitCodec.prod` + `BitCodec.ofEquiv`.
     - `Fin n` and Veil `enum`s: `BitCodec.ofFinEncodable` (O(1)).
   - `PackedStateAccess.lean` provides arity-0, arity-1, and arity-2 getters/setters (`packedGet0/1/2`, `packedSet0/1/2`, `packedGetRel1/2`, `packedSetRel1/2`) plus 3-axiom O(1) bitmask combinators (`allRel1`, `anyRel1`, `copyRel1`, `setAllRel1`).
   - `derivePackedStateAccess` inspects exact field arities directly from `State.Label.toDomain`, derives missing `BitCodec`s, and emits `@[inline, instance_reducible]` `StateAccess Dom Cod UInt64` / `Packed2`.

3. **Zero-Rewrite Bridge for Unmodified Veil Modules** (`BridgeCore.lean`, `Bridge.lean`):
   - `packModelCore` (and explicit `#veil_pack_model`) takes an unmodified Veil module's `#gen_executable` artifacts (`initializer.ext.extracted`, `NextAct.fold`, invariants, and optional `termination`), strips erased `ConstrainedExtractResult` proof fields (`.val` projection reduction via `reduceExtractVal?`), collapses eta-expanded `State.mk` terms from `elabExactState` (both action projections and nested ghost `State.casesOn` binders, enabling ghost-calling modules like `DiningPhilosophers` with zero blast radius on `Assertions.lean` / WP / VC proofs), retargets `StateAccess` to `Packed1`/`Packed2`, and kernel-typechecks `initPacked`, `nextFoldPacked`, `checkInvPacked`, optional `checkTermPacked`, `decodePacked`, `encodePacked`, `findStepLabel`, and `reconstructTrace`.
   - Syntax keywords (`#veil_pack_model`) live in `Bridge.lean` (separate from `BridgeCore.lean`) so user `veil module` namespaces never collide with tokens like `state`, `label`, or `init`.

4. **Unboxed 1t & 8t Sharded BFS Engine + Violation-Only Trace Reconstruction** (`Word.lean`, `FlatSet.lean`, `Engine.lean`, `Simulation.lean`, `Runner.lean`):
   - `FlatPacked1Set` / `FlatPacked2Set`: open-addressed hash sets backed by unboxed scalar `Array Nat` (`0` = empty, `w + 1` = occupied; Lean stores `< 2^63` `Nat`s unboxed in 8 bytes with zero RC).
   - `runPacked1Par` / `runPacked2Par`: 8-shard level-synchronous BFS using persistent `IO.Ref` shards, Phase-2 novel-state-only `checkInv` with borrowed `@& Ctx`, optional per-level `IO.CancelToken` check, and zero-overhead deadlock checking when `checkTerm` is non-trivial (`termination false` checks bucket-length delta once per expanded state without touching `emitPar1`/`emitPar2`).
   - `reconstructPacked1Path` / `reconstructPacked2Path`: runs ONLY when `safe == false`, performing bounded BFS to the exact violating packed state and depth, then decoding states via `decodePacked` (`StateAccess.getField`/`setField`) and recovering concrete transitions and `TracePicks` via `pickSource` / `findStepLabel`.
   - `Packed1Refinement.safety_of_packed` / `Packed2Refinement.safety_of_packed`: 3-axiom forward simulation theorems.

5. **Transparent `#model_check` Auto-Dispatch** (`Veil/Frontend/DSL/Module/Elaborators/Core.lean`, `Runner.lean`):
   - Controlled by `veil.modelChecker.packed` (default `true`; trace via `set_option trace.veil.packed true`).
   - `tryMkPackedModelCheckerCall` automatically dispatches `#model_check` (`interpreted`, `compiled`, and default handoff) to `runPacked1ForModelCheck` / `runPacked2ForModelCheck` when:
     - `veil.modelChecker.packed` is `true` and `veil.modelChecker.irOnly` is `false`,
     - `maxDepth == 0` and neither `fingerprintType` nor `seenSet` was explicitly customized,
     - `stateConstraints` is empty, no declarative `transition` blocks exist, no `assert` statements appear in `init`/`nextFold`,
     - `computeStateBitLayout` fits ≤ 124 bits (`Packed1`/`Packed2`), non-empty fields, arity ≤ 2, and all `BitCodec` + retargeted definitions kernel-check cleanly.
   - On any unsupported feature or error, `Command.State` is rolled back cleanly and `#model_check` silently falls back to Veil's generic A–H engine.

## Verified Benchmarks (Apple Silicon, Unmodified Veil Modules, Zero Manual `BitCodec`)

| Model | Layout | States / Outcome | Stock Veil 8t | Auto-Packed 1t | Auto-Packed 8t | Speedup vs Stock 8t |
|---|---|---|---:|---:|---:|---:|
| `TwoPhaseCommit` (`N=3`) | `Packed1` (16b) | 288 SAFE | — | 0.10 ms | — | — |
| `TwoPhaseCommit` (`N=5`) | `Packed1` (24b) | 8,832 SAFE | — | 4.06 ms | — | — |
| `TwoPhaseCommit` (`N=8`) | `Packed1` (36b) | 1,745,408 SAFE | 3,968 ms | 1,449 ms | **206.8 ms** (`118.5 ns/st`) | **19.2×** |
| `GermanCacheCoherence` (`2×2`) | `Packed1` (41b) | 23,106 SAFE | — | 11.5 ms | — | — |
| `GermanCacheCoherence` (`3×3`, 1M cap) | `Packed2` (73b) | 1,046,337 SAFE (capped) | 1,195 ms | 983 ms | **175.2 ms** (`167.4 ns/st`) | **6.8×** |
| `DiningPhilosophers` (`N=5`) | `Packed1` (35b) | 67 SAFE | — | 0.05 ms | — | — |
| `DiningPhilosophers` (`N=12`) | `Packed2` (96b) | 8,195 SAFE | — | 19.2 ms | — | — |
| `AWSDnsRace` (`AWSBuggy`, 2 enactors) | `Packed1` (61b) | Violation @ step 13 (322 states) | — | **0.12 ms** (+0.10 ms trace) | — | — |

Verified gates:
- `VeilTest.TrustAudit`: PASS (0 `implemented_by`, 0 `unsafe`, strictly `[propext, Classical.choice, Quot.sound]`, positive control active).
- `VeilTest.PackedModelCheckTest`: PASS with 0 warnings (3-field flat struct, arity-2 binary relation, interpreted+compiled counterexamples, deadlock detection, unbounded fallback, `#print axioms` on generated `TwoPhaseCommit`/`German`/`DiningPhilosophers`/`AWSDnsRace` packed defs).
- `bench_mc --oracle` & `heldout_mc`: PASS.

## Remaining Limitations & Future Extensions

1. **Bit budget & arity:** Auto-dispatch covers finite-domain models fitting in ≤ 124 bits (`Packed1`/`Packed2`) with per-field width ≤ 62 bits and field arity ≤ 2. Larger finite models (`> 124` bits / `Packed4`), arity ≥ 3 fields, and unbounded types (`Nat`, `Int`, `List`, `OrdArray`, `HybridFinmapLike`) fall back silently to Veil's generic engine.
2. **Search features routed to generic fallback:** `state_constraint`, `assert`-containing actions/initializers, declarative `transition` blocks, `(maxDepth := k)`, custom `fingerprintType`/`seenSet`, and `veil.modelChecker.irOnly` fall back cleanly to the generic engine.
3. **Solver & SWAR plug-in points:**
   - Optimal $K$-word co-access layout (for models > 62b) plugs directly into `Layout.lean` without changing `StateAccess` or `Engine.lean`.
   - `allRel1`, `anyRel1`, `copyRel1`, and `setAllRel1` are available in `PackedStateAccess.lean` as 3-axiom SWAR primitives; automatic quantifier/copy lowering and optional per-action `bv_decide` proofs (smoke-tested in `VeilTest/PackedBvDecideSmoke.lean`) remain optional Tier 2 optimizations.

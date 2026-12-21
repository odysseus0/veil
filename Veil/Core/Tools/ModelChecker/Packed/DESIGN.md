# Packed Unboxed Model Checker (`StateAccess` + `Packed1`/`Packed2`)

## Goal

Give Veil a `veil-fast`-class explicit-state falsifier (`10×–20×` faster than stock Veil) for
finite-domain models (`≤ 62` bits in `Packed1 = UInt64`, `≤ 124` bits in `Packed2 = UInt64 × UInt64`)
with:
- **Zero `unsafe`, zero `@[implemented_by]`, strictly 3 standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), audited by `VeilTest.TrustAudit`.
- **Zero brittle `MetaM` data-structure reverse-engineering** — actions read and write state through a single whole-state typeclass (`Veil.StateAccess`).
- **Zero regressions** on Veil's WP/VC/SMT pipeline (`DiningPhilosophers`, `TwoPhaseCommit`, `German`, `Paxos`, `bench_mc`, `heldout_mc`).

## Architecture (CoqEAL-Style Refinement)

1. **`Veil.StateAccess` & `LawfulStateAccess`** (`Veil/Frontend/DSL/State/StateAccess.lean`):
   - Whole-state `getField` / `setField` indexed by a module's `State.Label`.
   - `#gen_state` (`StateTheory.lean`) emits `@[inline, wpSimp, actSimp, nextSimp, invSimp] instStateAccessState` for `State χ` (definitionally equal to `FieldRepresentation.get` / `setSingle`).
   - `DoElab/Context.lean` and `DoElab/Assign.lean` route all Veil action state reads/writes through `Veil.StateAccess.getField` / `setField` (net `-8` lines in `DoElab`).
   - `StateAccess.setField_preserves_rel` proves once for all models and actions that `setField` preserves observational equivalence `StateAccess.Rel` between any two lawful state representations.

2. **Automatic Bit Layout & Codecs** (`Layout.lean`, `BitCodec.lean`, `PackedStateAccess.lean`, `DeriveStateAccess.lean`):
   - `computeStateBitLayout` analyzes `State (FieldConcreteType ...)` into non-straddling 62-bit lanes (`Packed1` ≤ 62b, `Packed2` ≤ 124b; unbounded or > 124b falls back cleanly to Veil's generic engine).
   - `BitCodec` provides proved `encode`/`decode` round-trips (`Bool`, `Unit`, `BitCodec.ofFinEncodable`, and O(1) bit-concatenation `BitCodec.ofProd2` for flat records like `CacheEntry`/`MsgEntry` so structs avoid `instFinEncodableOfEnumerationOfDecidableEq`'s `List` allocation/scan).
   - `#veil_derive_packed_state_access` auto-derives `@[inline] instance : StateAccess Dom Cod UInt64` (or `Packed2`).

3. **Zero-Rewrite Bridge for Unmodified Veil Modules** (`Bridge.lean`):
   - `#veil_pack_model` takes an unmodified Veil module's `#gen_executable` outputs (`initializer.ext.extracted`, `NextAct.fold`, and invariant(s)), retargets `StateAccess`'s carrier/instance from `State (FieldConcreteType ...)` to `Packed1`/`Packed2`, kernel-typechecks the resulting `initPacked`, `nextFoldPacked`, and `checkInvPacked`, and registers `Packed1Model` / `Packed2Model`.

4. **Unboxed 1t & 8t Sharded BFS Engine** (`Word.lean`, `FlatSet.lean`, `Engine.lean`, `Simulation.lean`):
   - `FlatPacked1Set` / `FlatPacked2Set`: open-addressed hash sets backed by unboxed scalar `Array Nat` (`0` = empty, `w + 1` = occupied; Lean stores `< 2^63` `Nat`s unboxed in 8 bytes with zero RC).
   - `runPacked1Par` / `runPacked2Par`: 8-shard level-synchronous BFS using persistent `IO.Ref` shards (avoiding `lean_mark_mt` walks on 524k-slot arrays) and Phase-2 novel-state-only `checkInv` with borrowed `@& Ctx` (eliminating atomic RC ping-pong).
   - `Packed1Refinement.safety_of_packed` / `Packed2Refinement.safety_of_packed`: 3-axiom forward simulation theorems.

## Verified Benchmarks (Apple Silicon, Unmodified Veil Modules)

| Model | Layout | States | Stock Veil 8t | Auto-Packed 1t | Auto-Packed 8t | Speedup vs Stock 8t |
|---|---|---:|---:|---:|---:|---:|
| `TwoPhaseCommit` (`N=3`) | `Packed1` (16b) | 288 SAFE | — | 0.10 ms | — | — |
| `TwoPhaseCommit` (`N=5`) | `Packed1` (24b) | 8,832 SAFE | — | 3.94 ms | — | — |
| `TwoPhaseCommit` (`N=8`) | `Packed1` (36b) | 1,745,408 SAFE | 3,968 ms | 1,418 ms | **202 ms** (`116 ns/st`) | **19.6×** |
| `GermanCacheCoherence` (`2×2`) | `Packed1` (41b) | 23,106 SAFE | — | 11.5 ms | — | — |
| `GermanCacheCoherence` (`3×3`, 1M cap) | `Packed2` (73b) | 1,000,000+ SAFE | 1,195 ms | 1,031 ms | **170 ms** (`162 ns/st`) | **7.0×** |

Hand-written `StateAccessTpc` (`Benchmarks/StateAccessTpc.lean`) reaches `171 ms` (`23.2×`) on `tpc8` 8t; auto-packed `TwoPhaseCommit` (`202 ms`) is within `1.18×` with zero hand-written transitions or invariants.

## Known Limitations & Upstream Notes for `verse-lab/veil`

1. **Ghost functions & invariants still elaborate via `State.casesOn` / `elabExactState` (`Assertions.lean`):**
   - `TwoPhaseCommit` and `GermanCacheCoherence` retarget cleanly because their invariants only read fields via `FieldRepresentation.get`.
   - Modules whose actions invoke Veil ghost functions passing concrete `State` values (e.g. `DiningPhilosophers.leftFork`/`rightFork`) currently hit `elabExactState` / `State.casesOn` concrete field binders. Switching `Assertions.lean`'s `withTheoryAndStateTermTemplate` to `StateAccess.getField` (matching `DoElab`) removes `State.casesOn` uniformly and makes ghost-calling modules work automatically.
2. **Struct `BitCodec` derivation:**
   - Veil's `deriving instance Veil.Enumeration` on structs produces `instFinEncodableOfEnumerationOfDecidableEq` (O(N) `List` scan per encode/decode). Using `BitCodec.ofProd2` gave a `151×` speedup on `german33` (`26.1s → 170 ms`). Auto-deriving `BitCodec.ofProd2` inside `DeriveStateAccess.lean` for arbitrary flat structs is a straightforward follow-up.
3. **Solver plug-in points:**
   - Optimal $K$-word co-access layout (for models > 62b) plugs directly into `Layout.lean` without changing `StateAccess` or `Engine.lean`.
   - Optional SWAR micro-optimizations (e.g. whole-word `TCConsistency` / OR-only `RMPrepare`) can be verified per-action via `bv_decide` (smoke-tested in `VeilTest/PackedBvDecideSmoke.lean`, `308 ms`).

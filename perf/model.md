# Veil Model Checker — Living Performance Cost Model

- **Repo / Branch:** `odysseus0/veil` (`feat/fast-mc-engine`, branched off `feat/streaming-packed-mc` @ `6ffb47274`)
- **Hardware:** Apple Silicon (arm64, macOS; `perf/preflight.json`)
- **Trust Boundary:** Strictly 3 axioms (`propext`, `Classical.choice`, `Quot.sound`), 0 `sorry`, 0 warnings, `VeilTest.TrustAudit` PASS.
- **Oracle:** `./.lake/build/bin/bench_mc --oracle` (< 1 s): `tpc3=288`, `tpc5=8832`, `dining5=67`, `german22=23106`, `aws_buggy=VIOLATION(safetyFailure [DnsConsistent], steps=13)`.

## Causal Ladder — Train Regimes (4 Stratified Regimes)

| Stage / Commit | Decision | `tpc8` (100k) | `tpc8` uncapped (1.75M) | `german33` (100k) | `dining12` (8,195 SAFE) | `paxos2` (100k) | Key Mechanism |
|---|---|---:|---:|---:|---:|---:|---|
| Baseline (`e13a1d3d`) | base | 2,632.6 ns/st | **CRASH (Stack Overflow)** | 1,439.5 ns/st | 8,187.1 ns/st | 7,513.0 ns/st | Harness + `reachedStateBound` |
| Trial 1 (`20261221T064207Z`) | **revert** | 2,574 ns/st | — | 1,542 ns/st | 8,798 ns/st | 7,790 ns/st | `@[inline]` on `IteratedArrow`/`FinmapLike` alone blocked by opaque `instFieldRepresentation` |
| Trial 2 (`99e0fcda`) | **keep** | 1,242.5 ns/st (**2.12×**) | — | 876.6 ns/st (**1.64×**) | 7,304.4 ns/st (**1.12×**) | 7,351.8 ns/st (**1.02×**) | Arity 0..3 `FinmapLike.get` specialization + `@[inline] instFieldRepresentation` |
| Trial 3 (`5ef86d28`) | **keep** | 1,174.1 ns/st (-5.5%) | **4.12 s** (2,360.9 ns/st) | 822.0 ns/st (-6.2%) | 7,178.1 ns/st (-1.7%) | 6,964.6 ns/st (-5.3%) | Flat `Array`-backed `fQueue` + 4096-step `IO.monoMsNow` throttle (fixes stack overflow) |
| Trial 4 (`20261221T072132Z`) | **revert** | 1,255.4 ns/st (+6.9%) | 4.32 s (+4.9%) | 894.6 ns/st (+8.8%) | 7,671.4 ns/st (+6.9%) | 7,058.4 ns/st (+1.3%) | 3-array `FlatLog` (`ctrl`/`keys`/`vals`) with zero-alloc `findEmptySlot`; regressed because 3 separate arrays + `Nat` fuel lose to `Std.HashMap` on 90% duplicate hits without unboxed `UInt64` keys/no-value set |
| Trial 5 (`46ca5b8f`) | **keep** | 1,079.3 ns/st (-8.1%) | 3.79 s (-8.0%) | 779.9 ns/st (-5.1%) | 6,959.0 ns/st (-3.1%) | 7,341.5 ns/st | Non-recursive `@[inline]` `IteratedProd.toIteratedProd'` (arity 0..3) + arity 0..3 `FinmapLike.setSingle'` |
| Trial 6 (`e939e21e`) | **keep** | 1,032.5 ns/st (-4.3%) | 3.42 s (-9.9%) | 752.7 ns/st (-3.5%) | 6,794.1 ns/st (-2.4%) | 7,055.6 ns/st (-3.9%) | `@[always_inline]` on `instFieldRepresentation` + `FinmapLike.get/setSingle'` |
| Trial 7 (`f3844370`) | **keep** | **753.3 ns/st** (**3.49×**) | **2.60 s** (1,489.3 ns/st) | **789.3 ns/st** (**1.82×**) | **6,331.7 ns/st** (**1.29×**) | **6,965.2 ns/st** (**1.08×**) | `@[macro_inline]` on generated `instFieldRepresentation` expands before lambda-lifting (0 refs in `PerfBench.c`) |

### Exhaustive / Large-Scale Final Timings (`f3844370`)
- `tpc8` uncapped: **1,745,408 states SAFE in 2.60 s** (`1,489.3 ns/st`; baseline crashed with stack overflow).
- `german33` 1M states: **1,000,000 states CAPPED in 1.06 s** (`1,062.4 ns/st`).
- `dining12` uncapped: **8,195 states SAFE in 52.82 ms** (`6,445.1 ns/st`).
- `paxos2` uncapped: **362,361 states SAFE in 3.51 s** (`9,700.1 ns/st`).

## Held-Out Generalization (3 Frozen Untouched Corpus Models, 3-run median)

| Held-out Model | States | Baseline (`e13a1d3d`) | Final (`f3844370`) | Speedup |
|---|---:|---:|---:|---:|
| `Examples.TLA.Bakery` | 100,001 | 2,359.3 ns/st (235.93 ms) | **1,431.1 ns/st** (143.11 ms) | **1.65×** |
| `Examples.TLA.LeaderlessLog` | 100,001 | 3,247.6 ns/st (324.76 ms) | **1,092.1 ns/st** (109.21 ms) | **2.97×** |
| `Examples.LivenessMC.TLAPlus.SimpleAllocator` | 400 (SAFE) | 3,092.3 ns/st (1.24 ms) | **1,571.4 ns/st** (0.63 ms) | **1.97×** |

## Verified FileCheck Witnesses (`witnesses.toml`)
1. `direct_field_read` — `Veil_anyLT_go` invariant field reads compile to direct `lean_array_fget_borrowed` with zero `lean_apply_`, `IteratedArrow_curry`, `Function_comp`, or `instFieldRepresentation`.
2. `array_fqueue_enqueue` — `fQueue.enqueue` uses `lean_array_push` with zero `List.cons` allocation.
3. `no_iterated_prod_wrapper` — `TwoPhaseCommit_RMPrepare_ext_fold` contains zero `IteratedProd_toIteratedProd_x27`, `FieldRepresentation_FinmapLike_setSingle`, or `IteratedProd_foldMap`.
4. `direct_transition_update` — specialized `TwoPhaseCommit_RMPrepare_ext_fold` compiles field reads and updates directly to `lean_array_fget_borrowed` and `lean_array_fset`.

## Next Bottlenecks (Post-Trial-7 Profile)
1. **Visited-table DRAM latency & allocation on million-state models (`tpc8` uncapped 1,489 ns/st, `german33` 1M 1,062 ns/st):**
   - `tryExploreNeighbor` + `Std.HashMap` (`contains` + `insert` double lookup on new states + `AssocList.cons` heap nodes + `ActionStat` per-transition `LabelTable.modify`) now dominate (~50% of CPU on `tpc8` / `german33`).
   - Trial 4 proved that naive 3-array open addressing (`ctrl`/`keys`/`vals`) with `Nat` fuel does NOT beat `Std.HashMap` because duplicate hits touch `ctrl` + `keys` + `LogEntry`-sized footprint. To beat `Std.HashMap` in DRAM, the next step is a **batched software-prefetched visited set** storing unboxed 64-bit fingerprints (separating the hot visited filter from cold parent-trace storage, or flat packed key+val slots with batched frontier prefetch).
2. **State hashing (`Array.foldlMUnsafe` ~9% on `german33`, ~5% on `tpc8`) & bitfield-level packed state updates:**
   - Currently Veil updates `ArrayAsFinmap` (`lean_array_fset` copies an 8-element `Array` per transition) and re-hashes the whole state. Bit-packing ≤64-bit states into a single `UInt64` word (`pack(unpack(s))` cancellation / direct bitfield mask-and-shift updates) would eliminate both `Array` copying and `Array.foldlMUnsafe` hashing on packed models.
3. **Quantifier-heavy `OrdList` models (`paxos2` ~9,700 ns/st uncapped):**
   - `OrdList.sortedContains` (`O(n)` linear scan calling non-inlined `Paxos_instOrdMsg_ord`) accounts for ~35% of `paxos2` CPU. Switching `OrdArray.contains` (currently `sortedContains a s.val.toList`!) to `O(log n)` binary search on sorted `Array` and defaulting finite sets to `OrdArray` will directly attack Regime 4.

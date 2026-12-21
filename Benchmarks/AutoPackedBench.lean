import Veil
import Veil.Core.Tools.ModelChecker.Packed.Bridge
import Examples.TLA.TwoPhaseCommit
import Examples.TLA.German

/-!
# End-to-End Auto-Packed Benchmark on Unmodified Veil Modules

Zero hand-written transitions, zero hand-written invariants!
Every model below is derived automatically from the unmodified Veil module's
`initializer.ext.extracted`, `NextAct.fold`, and invariants via `#veil_pack_model`
and executed directly on `Packed1` (`UInt64`, ≤ 62b) or `Packed2` (`UInt64 × UInt64`, ≤ 124b).
-/

namespace Benchmarks.AutoPackedBench

open Veil Veil.ModelChecker.Packed
open scoped Veil TwoPhaseCommit GermanCacheCoherence

-- 1. TwoPhaseCommit (`ArrayAsFinmap`/`ArrayAsFinset` → `Packed1`, ≤ 36b)
abbrev RMSt := TwoPhaseCommit.RMStateType_IndT
abbrev TMSt := TwoPhaseCommit.TMStateType_IndT
@[inline] instance : BitCodec RMSt := BitCodec.ofFinEncodable RMSt (by decide)
@[inline] instance : BitCodec TMSt := BitCodec.ofFinEncodable TMSt (by decide)

#veil_pack_model Tpc3
  (label := TwoPhaseCommit.State.Label)
  (dom := TwoPhaseCommit.State.Label.toDomain (Fin 3) RMSt TMSt)
  (cod := TwoPhaseCommit.State.Label.toCodomain (Fin 3) RMSt TMSt)
  (state := TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 3) RMSt TMSt))
  (init := TwoPhaseCommit.initializer.ext.extracted
             (TwoPhaseCommit.Theory (Fin 3) RMSt TMSt)
             (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 3) RMSt TMSt))
             (Fin 3) RMSt TMSt)
  (nextFold := TwoPhaseCommit.NextAct.fold
                 (TwoPhaseCommit.Theory (Fin 3) RMSt TMSt)
                 (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 3) RMSt TMSt))
                 (Fin 3) RMSt TMSt)
  (inv := fun th st => TwoPhaseCommit.TCConsistency th st)

#veil_pack_model Tpc5
  (label := TwoPhaseCommit.State.Label)
  (dom := TwoPhaseCommit.State.Label.toDomain (Fin 5) RMSt TMSt)
  (cod := TwoPhaseCommit.State.Label.toCodomain (Fin 5) RMSt TMSt)
  (state := TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 5) RMSt TMSt))
  (init := TwoPhaseCommit.initializer.ext.extracted
             (TwoPhaseCommit.Theory (Fin 5) RMSt TMSt)
             (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 5) RMSt TMSt))
             (Fin 5) RMSt TMSt)
  (nextFold := TwoPhaseCommit.NextAct.fold
                 (TwoPhaseCommit.Theory (Fin 5) RMSt TMSt)
                 (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 5) RMSt TMSt))
                 (Fin 5) RMSt TMSt)
  (inv := fun th st => TwoPhaseCommit.TCConsistency th st)

#veil_pack_model Tpc8
  (label := TwoPhaseCommit.State.Label)
  (dom := TwoPhaseCommit.State.Label.toDomain (Fin 8) RMSt TMSt)
  (cod := TwoPhaseCommit.State.Label.toCodomain (Fin 8) RMSt TMSt)
  (state := TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 8) RMSt TMSt))
  (init := TwoPhaseCommit.initializer.ext.extracted
             (TwoPhaseCommit.Theory (Fin 8) RMSt TMSt)
             (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 8) RMSt TMSt))
             (Fin 8) RMSt TMSt)
  (nextFold := TwoPhaseCommit.NextAct.fold
                 (TwoPhaseCommit.Theory (Fin 8) RMSt TMSt)
                 (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 8) RMSt TMSt))
                 (Fin 8) RMSt TMSt)
  (inv := fun th st => TwoPhaseCommit.TCConsistency th st)

-- 2. GermanCacheCoherence (`ArrayAsFinmap`/`ArrayAsFinset` + `pick` → `Packed1` 41b / `Packed2` 73b)
abbrev GCache := GermanCacheCoherence.CacheState_IndT
abbrev GMsg := GermanCacheCoherence.MsgCmd_IndT
@[inline] instance : BitCodec GCache := BitCodec.ofFinEncodable GCache (by decide)
@[inline] instance : BitCodec GMsg := BitCodec.ofFinEncodable GMsg (by decide)
@[inline] instance : BitCodec (Fin 2) := BitCodec.ofFinEncodable (Fin 2) (by decide)
@[inline] instance : BitCodec (Fin 3) := BitCodec.ofFinEncodable (Fin 3) (by decide)
@[inline] instance : BitCodec (GermanCacheCoherence.CacheEntry GCache (Fin 2)) :=
  BitCodec.ofProd2 (fun e => (e.state, e.dat)) (fun s d => ⟨s, d⟩) (fun ⟨_, _⟩ => rfl) (by decide)
@[inline] instance : BitCodec (GermanCacheCoherence.MsgEntry GMsg (Fin 2)) :=
  BitCodec.ofProd2 (fun e => (e.cmd, e.dat)) (fun c d => ⟨c, d⟩) (fun ⟨_, _⟩ => rfl) (by decide)
@[inline] instance : BitCodec (GermanCacheCoherence.CacheEntry GCache (Fin 3)) :=
  BitCodec.ofProd2 (fun e => (e.state, e.dat)) (fun s d => ⟨s, d⟩) (fun ⟨_, _⟩ => rfl) (by decide)
@[inline] instance : BitCodec (GermanCacheCoherence.MsgEntry GMsg (Fin 3)) :=
  BitCodec.ofProd2 (fun e => (e.cmd, e.dat)) (fun c d => ⟨c, d⟩) (fun ⟨_, _⟩ => rfl) (by decide)

#veil_pack_model German22
  (label := GermanCacheCoherence.State.Label)
  (dom := GermanCacheCoherence.State.Label.toDomain GCache GMsg (Fin 2) (Fin 2))
  (cod := GermanCacheCoherence.State.Label.toCodomain GCache GMsg (Fin 2) (Fin 2))
  (state := GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 2) (Fin 2)))
  (init := GermanCacheCoherence.initializer.ext.extracted
             (GermanCacheCoherence.Theory GCache GMsg (Fin 2) (Fin 2))
             (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 2) (Fin 2)))
             GCache GMsg (Fin 2) (Fin 2))
  (nextFold := GermanCacheCoherence.NextAct.fold
                 (GermanCacheCoherence.Theory GCache GMsg (Fin 2) (Fin 2))
                 (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 2) (Fin 2)))
                 GCache GMsg (Fin 2) (Fin 2))
  (inv := fun th st => GermanCacheCoherence.ctrlProp th st ∧ GermanCacheCoherence.DataProp th st)

#veil_pack_model German33
  (label := GermanCacheCoherence.State.Label)
  (dom := GermanCacheCoherence.State.Label.toDomain GCache GMsg (Fin 3) (Fin 3))
  (cod := GermanCacheCoherence.State.Label.toCodomain GCache GMsg (Fin 3) (Fin 3))
  (state := GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 3) (Fin 3)))
  (init := GermanCacheCoherence.initializer.ext.extracted
             (GermanCacheCoherence.Theory GCache GMsg (Fin 3) (Fin 3))
             (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 3) (Fin 3)))
             GCache GMsg (Fin 3) (Fin 3))
  (nextFold := GermanCacheCoherence.NextAct.fold
                 (GermanCacheCoherence.Theory GCache GMsg (Fin 3) (Fin 3))
                 (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 3) (Fin 3)))
                 GCache GMsg (Fin 3) (Fin 3))
  (inv := fun th st => GermanCacheCoherence.ctrlProp th st ∧ GermanCacheCoherence.DataProp th st)

@[noinline] def timeIO {α : Type} (act : IO α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e6)

@[noinline] def timePure {α : Type} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e6)

def fmtF (x : Float) (dec : Nat := 2) : String :=
  let scale := (10 : Float) ^ dec.toFloat
  let rounded := (x * scale + 0.5).toUInt64.toNat
  let pow10 := 10 ^ dec
  let whole := rounded / pow10
  let frac := rounded % pow10
  let fracStr := toString frac
  let pad := String.ofList (List.replicate (dec - fracStr.length) '0')
  s!"{whole}.{pad}{fracStr}"

def main : IO Unit := do
  let envMax := match ← IO.getEnv "VEIL_BENCH_MAX" with
    | some s => s.toNat?.getD 0
    | none => 0
  let tpc3Ctx : Tpc3.Ctx := ⟨{}, (Veil.Enumeration.allValues (α := TwoPhaseCommit.Label (Fin 3) RMSt TMSt)).toArray⟩
  let tpc5Ctx : Tpc5.Ctx := ⟨{}, (Veil.Enumeration.allValues (α := TwoPhaseCommit.Label (Fin 5) RMSt TMSt)).toArray⟩
  let tpc8Ctx : Tpc8.Ctx := ⟨{}, (Veil.Enumeration.allValues (α := TwoPhaseCommit.Label (Fin 8) RMSt TMSt)).toArray⟩
  let g22Ctx : German22.Ctx := ⟨{ initData := 0 }, (Veil.Enumeration.allValues (α := GermanCacheCoherence.Label GCache GMsg (Fin 2) (Fin 2))).toArray⟩
  let g33Ctx : German33.Ctx := ⟨{ initData := 0 }, (Veil.Enumeration.allValues (α := GermanCacheCoherence.Label GCache GMsg (Fin 3) (Fin 3))).toArray⟩

  let (r3, ms3) ← timePure fun () => runPacked1Seq tpc3Ctx envMax 12
  let (r5, ms5) ← timePure fun () => runPacked1Seq tpc5Ctx envMax 16
  let (r8s, ms8s) ← timePure fun () => runPacked1Seq tpc8Ctx envMax 22
  let (r8p, ms8p) ← timeIO (runPacked1Par tpc8Ctx envMax 19)
  let (rg22, msg22) ← timePure fun () => runPacked1Seq g22Ctx envMax 16
  let (rg33s, msg33s) ← timePure fun () => runPacked2Seq g33Ctx (1000000 + envMax) 21
  let (rg33p, msg33p) ← timeIO (runPacked2Par g33Ctx (1000000 + envMax) 18)

  IO.println s!"tpc3     1t: states={r3.states} safe={r3.safe} {fmtF ms3} ms"
  IO.println s!"tpc5     1t: states={r5.states} safe={r5.safe} {fmtF ms5} ms"
  IO.println s!"tpc8     1t: states={r8s.states} safe={r8s.safe} {fmtF ms8s} ms ({fmtF (ms8s * 1e6 / r8s.states.toFloat)} ns/st)"
  IO.println s!"tpc8     8t: states={r8p.states} safe={r8p.safe} {fmtF ms8p} ms ({fmtF (ms8p * 1e6 / r8p.states.toFloat)} ns/st)"
  IO.println s!"german22 1t: states={rg22.states} safe={rg22.safe} {fmtF msg22} ms"
  IO.println s!"german33 1t: states={rg33s.states} safe={rg33s.safe} capped={rg33s.capped} {fmtF msg33s} ms ({fmtF (msg33s * 1e6 / rg33s.states.toFloat)} ns/st)"
  IO.println s!"german33 8t: states={rg33p.states} safe={rg33p.safe} capped={rg33p.capped} {fmtF msg33p} ms ({fmtF (msg33p * 1e6 / rg33p.states.toFloat)} ns/st)"

end Benchmarks.AutoPackedBench

def main : IO Unit := Benchmarks.AutoPackedBench.main

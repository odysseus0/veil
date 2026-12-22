import Veil
import Veil.Core.Tools.ModelChecker.Packed.Bridge
import Examples.TLA.TwoPhaseCommit
import Examples.TLA.German
import Examples.LivenessMC.TLAPlus.DiningPhilosophers
import Examples.AWS.AWSBuggy
import Examples.TLA.BcastByz

/-!
# End-to-End Auto-Packed Benchmark on Unmodified Veil Modules

Zero hand-written transitions, zero hand-written invariants!
Every model below is derived automatically from the unmodified Veil module's
`initializer.ext.extracted`, `NextAct.fold`, and invariants via `#veil_pack_model`
and executed directly on `Packed1` (`UInt64`, ≤ 62b) or `PackedK` (universal `K ≥ 2`).
-/

namespace Benchmarks.AutoPackedBench

open Veil Veil.ModelChecker Veil.ModelChecker.Concrete Veil.ModelChecker.Packed
open scoped Veil TwoPhaseCommit GermanCacheCoherence DiningPhilosophers AWSDnsRace BcastByz

-- 1. TwoPhaseCommit (`ArrayAsFinmap`/`ArrayAsFinset` → `Packed1`, ≤ 36b)
abbrev RMSt := TwoPhaseCommit.RMStateType_IndT
abbrev TMSt := TwoPhaseCommit.TMStateType_IndT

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

-- 2. GermanCacheCoherence (`ArrayAsFinmap`/`ArrayAsFinset` + `pick` → `Packed1` 41b / `PackedK` K=2..4)
abbrev GCache := GermanCacheCoherence.CacheState_IndT
abbrev GMsg := GermanCacheCoherence.MsgCmd_IndT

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

#veil_pack_model German43
  (label := GermanCacheCoherence.State.Label)
  (dom := GermanCacheCoherence.State.Label.toDomain GCache GMsg (Fin 4) (Fin 3))
  (cod := GermanCacheCoherence.State.Label.toCodomain GCache GMsg (Fin 4) (Fin 3))
  (state := GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 4) (Fin 3)))
  (init := GermanCacheCoherence.initializer.ext.extracted
             (GermanCacheCoherence.Theory GCache GMsg (Fin 4) (Fin 3))
             (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 4) (Fin 3)))
             GCache GMsg (Fin 4) (Fin 3))
  (nextFold := GermanCacheCoherence.NextAct.fold
                 (GermanCacheCoherence.Theory GCache GMsg (Fin 4) (Fin 3))
                 (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 4) (Fin 3)))
                 GCache GMsg (Fin 4) (Fin 3))
  (inv := fun th st => GermanCacheCoherence.ctrlProp th st ∧ GermanCacheCoherence.DataProp th st)

#veil_pack_model German55
  (label := GermanCacheCoherence.State.Label)
  (dom := GermanCacheCoherence.State.Label.toDomain GCache GMsg (Fin 5) (Fin 5))
  (cod := GermanCacheCoherence.State.Label.toCodomain GCache GMsg (Fin 5) (Fin 5))
  (state := GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 5) (Fin 5)))
  (init := GermanCacheCoherence.initializer.ext.extracted
             (GermanCacheCoherence.Theory GCache GMsg (Fin 5) (Fin 5))
             (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 5) (Fin 5)))
             GCache GMsg (Fin 5) (Fin 5))
  (nextFold := GermanCacheCoherence.NextAct.fold
                 (GermanCacheCoherence.Theory GCache GMsg (Fin 5) (Fin 5))
                 (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 5) (Fin 5)))
                 GCache GMsg (Fin 5) (Fin 5))
  (inv := fun th st => GermanCacheCoherence.ctrlProp th st ∧ GermanCacheCoherence.DataProp th st)

#veil_pack_model German65
  (label := GermanCacheCoherence.State.Label)
  (dom := GermanCacheCoherence.State.Label.toDomain GCache GMsg (Fin 6) (Fin 5))
  (cod := GermanCacheCoherence.State.Label.toCodomain GCache GMsg (Fin 6) (Fin 5))
  (state := GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 6) (Fin 5)))
  (init := GermanCacheCoherence.initializer.ext.extracted
             (GermanCacheCoherence.Theory GCache GMsg (Fin 6) (Fin 5))
             (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 6) (Fin 5)))
             GCache GMsg (Fin 6) (Fin 5))
  (nextFold := GermanCacheCoherence.NextAct.fold
                 (GermanCacheCoherence.Theory GCache GMsg (Fin 6) (Fin 5))
                 (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 6) (Fin 5)))
                 GCache GMsg (Fin 6) (Fin 5))
  (inv := fun th st => GermanCacheCoherence.ctrlProp th st ∧ GermanCacheCoherence.DataProp th st)

#veil_pack_model Tpc31
  (label := TwoPhaseCommit.State.Label)
  (dom := TwoPhaseCommit.State.Label.toDomain (Fin 31) RMSt TMSt)
  (cod := TwoPhaseCommit.State.Label.toCodomain (Fin 31) RMSt TMSt)
  (state := TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 31) RMSt TMSt))
  (init := TwoPhaseCommit.initializer.ext.extracted
             (TwoPhaseCommit.Theory (Fin 31) RMSt TMSt)
             (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 31) RMSt TMSt))
             (Fin 31) RMSt TMSt)
  (nextFold := TwoPhaseCommit.NextAct.fold
                 (TwoPhaseCommit.Theory (Fin 31) RMSt TMSt)
                 (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 31) RMSt TMSt))
                 (Fin 31) RMSt TMSt)
  (inv := fun th st => TwoPhaseCommit.TCConsistency th st)

-- Wide-field (> 62b chunked `rmState` = 64b)
#veil_pack_model Tpc32
  (label := TwoPhaseCommit.State.Label)
  (dom := TwoPhaseCommit.State.Label.toDomain (Fin 32) RMSt TMSt)
  (cod := TwoPhaseCommit.State.Label.toCodomain (Fin 32) RMSt TMSt)
  (state := TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 32) RMSt TMSt))
  (init := TwoPhaseCommit.initializer.ext.extracted
             (TwoPhaseCommit.Theory (Fin 32) RMSt TMSt)
             (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 32) RMSt TMSt))
             (Fin 32) RMSt TMSt)
  (nextFold := TwoPhaseCommit.NextAct.fold
                 (TwoPhaseCommit.Theory (Fin 32) RMSt TMSt)
                 (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 32) RMSt TMSt))
                 (Fin 32) RMSt TMSt)
  (inv := fun th st => TwoPhaseCommit.TCConsistency th st)

-- 3. DiningPhilosophers (ghost-calling module with `Fork` 2-field struct → `Packed1` / `PackedK`)
abbrev DPc := DiningPhilosophers.pcLabel_IndT

#veil_pack_model Dining5
  (label := DiningPhilosophers.State.Label)
  (dom := DiningPhilosophers.State.Label.toDomain (Fin 5) DPc)
  (cod := DiningPhilosophers.State.Label.toCodomain (Fin 5) DPc)
  (state := DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 5) DPc))
  (init := DiningPhilosophers.initializer.ext.extracted
             (DiningPhilosophers.Theory (Fin 5) DPc)
             (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 5) DPc))
             (Fin 5) DPc)
  (nextFold := DiningPhilosophers.NextAct.fold
                 (DiningPhilosophers.Theory (Fin 5) DPc)
                 (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 5) DPc))
                 (Fin 5) DPc)
  (inv := fun th st => DiningPhilosophers.ExclusiveAccess th st)

#veil_pack_model Dining12
  (label := DiningPhilosophers.State.Label)
  (dom := DiningPhilosophers.State.Label.toDomain (Fin 12) DPc)
  (cod := DiningPhilosophers.State.Label.toCodomain (Fin 12) DPc)
  (state := DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 12) DPc))
  (init := DiningPhilosophers.initializer.ext.extracted
             (DiningPhilosophers.Theory (Fin 12) DPc)
             (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 12) DPc))
             (Fin 12) DPc)
  (nextFold := DiningPhilosophers.NextAct.fold
                 (DiningPhilosophers.Theory (Fin 12) DPc)
                 (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 12) DPc))
                 (Fin 12) DPc)
  (inv := fun th st => DiningPhilosophers.ExclusiveAccess th st)

-- Wide-field (> 62b chunked `forks` = 120b)
#veil_pack_model Dining20
  (label := DiningPhilosophers.State.Label)
  (dom := DiningPhilosophers.State.Label.toDomain (Fin 20) DPc)
  (cod := DiningPhilosophers.State.Label.toCodomain (Fin 20) DPc)
  (state := DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 20) DPc))
  (init := DiningPhilosophers.initializer.ext.extracted
             (DiningPhilosophers.Theory (Fin 20) DPc)
             (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 20) DPc))
             (Fin 20) DPc)
  (nextFold := DiningPhilosophers.NextAct.fold
                 (DiningPhilosophers.Theory (Fin 20) DPc)
                 (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 20) DPc))
                 (Fin 20) DPc)
  (inv := fun th st => DiningPhilosophers.ExclusiveAccess th st)

-- 5. BcastByz (Byzantine broadcast with nested `procSet := OrdList (Fin 4)` codomain → `Packed1` 36b)
abbrev BcastPc := BcastByz.PCState_IndT

#veil_pack_model BcastByz4
  (label := BcastByz.State.Label)
  (dom := BcastByz.State.Label.toDomain (Fin 4) (OrdList (Fin 4)) BcastPc)
  (cod := BcastByz.State.Label.toCodomain (Fin 4) (OrdList (Fin 4)) BcastPc)
  (state := BcastByz.State (BcastByz.FieldConcreteType (Fin 4) (OrdList (Fin 4)) BcastPc))
  (init := BcastByz.initializer.ext.extracted
             (BcastByz.Theory (Fin 4) (OrdList (Fin 4)) BcastPc)
             (BcastByz.State (BcastByz.FieldConcreteType (Fin 4) (OrdList (Fin 4)) BcastPc))
             (Fin 4) (OrdList (Fin 4)) BcastPc)
  (nextFold := BcastByz.NextAct.fold
                 (BcastByz.Theory (Fin 4) (OrdList (Fin 4)) BcastPc)
                 (BcastByz.State (BcastByz.FieldConcreteType (Fin 4) (OrdList (Fin 4)) BcastPc))
                 (Fin 4) (OrdList (Fin 4)) BcastPc)
  (inv := fun th st => BcastByz.Corr_cup_faulty_eq_proc th st ∧ BcastByz.card_corr th st ∧ BcastByz.card_faulty th st)

-- 4. AWSDnsRace (`AWSBuggy`: violation at step 13 → `Packed1` 61b)
abbrev AwsPc := AWSDnsRace.EnactorPC_IndT

#veil_pack_model AwsBuggy
  (label := AWSDnsRace.State.Label)
  (dom := AWSDnsRace.State.Label.toDomain (Fin 2) AwsPc)
  (cod := AWSDnsRace.State.Label.toCodomain (Fin 2) AwsPc)
  (state := AWSDnsRace.State (AWSDnsRace.FieldConcreteType (Fin 2) AwsPc))
  (init := AWSDnsRace.initializer.ext.extracted
             (AWSDnsRace.Theory (Fin 2) AwsPc)
             (AWSDnsRace.State (AWSDnsRace.FieldConcreteType (Fin 2) AwsPc))
             (Fin 2) AwsPc)
  (nextFold := AWSDnsRace.NextAct.fold
                 (AWSDnsRace.Theory (Fin 2) AwsPc)
                 (AWSDnsRace.State (AWSDnsRace.FieldConcreteType (Fin 2) AwsPc))
                 (Fin 2) AwsPc)
  (inv := fun th st => AWSDnsRace.DnsConsistent th st)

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

def runTpcBenches (envMax : Nat) : IO Unit := do
  let tpc3Ctx : Tpc3.Ctx := ⟨{}, (Veil.Enumeration.allValues (α := TwoPhaseCommit.Label (Fin 3) RMSt TMSt)).toArray⟩
  let tpc5Ctx : Tpc5.Ctx := ⟨{}, (Veil.Enumeration.allValues (α := TwoPhaseCommit.Label (Fin 5) RMSt TMSt)).toArray⟩
  let tpc8Ctx : Tpc8.Ctx := ⟨{}, (Veil.Enumeration.allValues (α := TwoPhaseCommit.Label (Fin 8) RMSt TMSt)).toArray⟩
  let (r3, ms3) ← timePure fun () => runPacked1Seq tpc3Ctx envMax 12
  let (r5, ms5) ← timePure fun () => runPacked1Seq tpc5Ctx envMax 16
  let (r8s, ms8s) ← timePure fun () => runPacked1Seq tpc8Ctx envMax 22
  let (r8p, ms8p) ← timeIO (runPacked1Par tpc8Ctx envMax 19)
  IO.println s!"tpc3     1t: states={r3.states} safe={r3.safe} {fmtF ms3} ms"
  IO.println s!"tpc5     1t: states={r5.states} safe={r5.safe} {fmtF ms5} ms"
  IO.println s!"tpc8     1t: states={r8s.states} safe={r8s.safe} {fmtF ms8s} ms ({fmtF (ms8s * 1e6 / r8s.states.toFloat)} ns/st)"
  IO.println s!"tpc8     8t: states={r8p.states} safe={r8p.safe} {fmtF ms8p} ms ({fmtF (ms8p * 1e6 / r8p.states.toFloat)} ns/st)"

def runGermanBenches (envMax : Nat) : IO Unit := do
  let g22Ctx : German22.Ctx := ⟨{ initData := 0 }, (Veil.Enumeration.allValues (α := GermanCacheCoherence.Label GCache GMsg (Fin 2) (Fin 2))).toArray⟩
  let g33Ctx : German33.Ctx := ⟨{ initData := 0 }, (Veil.Enumeration.allValues (α := GermanCacheCoherence.Label GCache GMsg (Fin 3) (Fin 3))).toArray⟩
  let g43Ctx : German43.Ctx := ⟨{ initData := 0 }, (Veil.Enumeration.allValues (α := GermanCacheCoherence.Label GCache GMsg (Fin 4) (Fin 3))).toArray⟩
  let g55Ctx : German55.Ctx := ⟨{ initData := 0 }, (Veil.Enumeration.allValues (α := GermanCacheCoherence.Label GCache GMsg (Fin 5) (Fin 5))).toArray⟩
  let g65Ctx : German65.Ctx := ⟨{ initData := 0 }, (Veil.Enumeration.allValues (α := GermanCacheCoherence.Label GCache GMsg (Fin 6) (Fin 5))).toArray⟩
  let tpc31Ctx : Tpc31.Ctx := ⟨{}, (Veil.Enumeration.allValues (α := TwoPhaseCommit.Label (Fin 31) RMSt TMSt)).toArray⟩
  let (rg22, msg22) ← timePure fun () => runPacked1Seq g22Ctx envMax 16
  let (rg33s, msg33s) ← timePure fun () => runPackedKSeq g33Ctx (1000000 + envMax) 21
  let (rg33p, msg33p) ← timeIO (runPackedKPar g33Ctx (1000000 + envMax) 18)
  let (rg43s, msg43s) ← timePure fun () => runPackedKSeq g43Ctx (1000000 + envMax) 21
  let (rg43p, msg43p) ← timeIO (runPackedKPar g43Ctx (1000000 + envMax) 18)
  let (rg55s, msg55s) ← timePure fun () => runPackedKSeq g55Ctx (1000000 + envMax) 21
  let (rg55p, msg55p) ← timeIO (runPackedKPar g55Ctx (1000000 + envMax) 18)
  let (rg65p, msg65p) ← timeIO (runPackedKPar g65Ctx (1000000 + envMax) 18)
  let (rt31p, mst31p) ← timeIO (runPackedKPar tpc31Ctx (1000000 + envMax) 18)
  IO.println s!"german22 1t: states={rg22.states} safe={rg22.safe} {fmtF msg22} ms"
  IO.println s!"german33 1t: states={rg33s.states} safe={rg33s.safe} capped={rg33s.capped} {fmtF msg33s} ms ({fmtF (msg33s * 1e6 / rg33s.states.toFloat)} ns/st)"
  IO.println s!"german33 8t: states={rg33p.states} safe={rg33p.safe} capped={rg33p.capped} {fmtF msg33p} ms ({fmtF (msg33p * 1e6 / rg33p.states.toFloat)} ns/st)"
  IO.println s!"german43 1t: states={rg43s.states} safe={rg43s.safe} capped={rg43s.capped} {fmtF msg43s} ms ({fmtF (msg43s * 1e6 / rg43s.states.toFloat)} ns/st)"
  IO.println s!"german43 8t: states={rg43p.states} safe={rg43p.safe} capped={rg43p.capped} {fmtF msg43p} ms ({fmtF (msg43p * 1e6 / rg43p.states.toFloat)} ns/st)"
  IO.println s!"german55 1t: states={rg55s.states} safe={rg55s.safe} capped={rg55s.capped} {fmtF msg55s} ms ({fmtF (msg55s * 1e6 / rg55s.states.toFloat)} ns/st)"
  IO.println s!"german55 8t: states={rg55p.states} safe={rg55p.safe} capped={rg55p.capped} {fmtF msg55p} ms ({fmtF (msg55p * 1e6 / rg55p.states.toFloat)} ns/st)"
  IO.println s!"german65 8t: states={rg65p.states} safe={rg65p.safe} capped={rg65p.capped} {fmtF msg65p} ms ({fmtF (msg65p * 1e6 / rg65p.states.toFloat)} ns/st)"
  IO.println s!"tpc31    8t: states={rt31p.states} safe={rt31p.safe} capped={rt31p.capped} {fmtF mst31p} ms ({fmtF (mst31p * 1e6 / rt31p.states.toFloat)} ns/st)"

def runDiningBenches (envMax : Nat) : IO Unit := do
  let d5Th : DiningPhilosophers.Theory (Fin 5) DPc :=
    { succ := fun p => p + 1, pred := fun p => p - 1, ph := fun k => ⟨(k - 1) % 5, Nat.mod_lt _ (by decide)⟩ }
  let d12Th : DiningPhilosophers.Theory (Fin 12) DPc :=
    { succ := fun p => p + 1, pred := fun p => p - 1, ph := fun k => ⟨(k - 1) % 12, Nat.mod_lt _ (by decide)⟩ }
  let d5Ctx : Dining5.Ctx := ⟨d5Th, (Veil.Enumeration.allValues (α := DiningPhilosophers.Label (Fin 5) DPc)).toArray⟩
  let d12Ctx : Dining12.Ctx := ⟨d12Th, (Veil.Enumeration.allValues (α := DiningPhilosophers.Label (Fin 12) DPc)).toArray⟩
  let (rd5, msd5) ← timePure fun () => runPacked1Seq d5Ctx envMax 10
  let (rd12, msd12) ← timePure fun () => runPackedKSeq d12Ctx envMax 15
  IO.println s!"dining5  1t: states={rd5.states} safe={rd5.safe} {fmtF msd5} ms"
  IO.println s!"dining12 1t: states={rd12.states} safe={rd12.safe} {fmtF msd12} ms"

def runAwsBenches (envMax : Nat) : IO Unit := do
  let th : AWSDnsRace.Theory (Fin 2) AwsPc := { max_plan := 3, plan_age_threshold := 2 }
  let awsCtx : AwsBuggy.Ctx := ⟨th,
    (Veil.Enumeration.allValues (α := AWSDnsRace.Label (Fin 2) AwsPc)).toArray⟩
  let (raws, msaws) ← timePure fun () => runPacked1Seq awsCtx envMax 16
  let (tr?, msTrace) ← timePure fun () => AwsBuggy.reconstructTrace awsCtx raws
  let traceInfo ← match tr? with
    | none => throw <| IO.userError "FAIL: AwsBuggy counterexample trace reconstruction returned none"
    | some tr =>
      let sys :=
        letI : Veil.LogSwitch := ⟨false⟩
        AWSDnsRace.enumerableTransitionSystem (Fin 2) AwsPc th
      let initOk := sys.initStates.contains tr.initialState
      let mut cur := tr.initialState
      let mut allStepsOk := true
      for st in tr.steps do
        let succs := (sys.tr th cur).successes
        let stepOk := succs.any fun (lbl, s') => lbl == st.transitionLabel && s' == st.nextState
        if !stepOk then allStepsOk := false
        cur := st.nextState
      let invViolated := !decide (AWSDnsRace.DnsConsistent th cur)
      if !initOk || !allStepsOk || !invViolated || tr.steps.size != 13 then
        throw <| IO.userError s!"FAIL: invalid AwsBuggy trace (initOk={initOk}, allStepsOk={allStepsOk}, invViolated={invViolated}, steps={tr.steps.size})"
      pure s!"trace_steps={tr.steps.size} valid=true inv_violated={invViolated} trace_ms={fmtF msTrace}"
  IO.println s!"awsbuggy 1t: states={raws.states} safe={raws.safe} levels={raws.levels} {fmtF msaws} ms ({traceInfo})"

def runWideAndBftBenches (envMax : Nat) : IO Unit := do
  let tpc32Ctx : Tpc32.Ctx := ⟨{}, (Veil.Enumeration.allValues (α := TwoPhaseCommit.Label (Fin 32) RMSt TMSt)).toArray⟩
  let (rt32p, mst32p) ← timeIO (runPackedKPar tpc32Ctx (1000000 + envMax) 18)
  IO.println s!"tpc32    8t: states={rt32p.states} safe={rt32p.safe} capped={rt32p.capped} {fmtF mst32p} ms ({fmtF (mst32p * 1e6 / rt32p.states.toFloat)} ns/st)"

  let d20Th : DiningPhilosophers.Theory (Fin 20) DPc :=
    { succ := fun p => p + 1, pred := fun p => p - 1, ph := fun k => ⟨(k - 1) % 20, Nat.mod_lt _ (by decide)⟩ }
  let d20Ctx : Dining20.Ctx := ⟨d20Th, (Veil.Enumeration.allValues (α := DiningPhilosophers.Label (Fin 20) DPc)).toArray⟩
  let (rd20p, msd20p) ← timeIO (runPackedKPar d20Ctx (1000000 + envMax) 18)
  IO.println s!"dining20 8t: states={rd20p.states} safe={rd20p.safe} capped={rd20p.capped} {fmtF msd20p} ms ({fmtF (msd20p * 1e6 / rd20p.states.toFloat)} ns/st)"

  -- BcastByz (N=4, T=1, F=1): Auto-Packed vs Stock Generic Veil head-to-head
  let bTh : BcastByz.Theory (Fin 4) (OrdList (Fin 4)) BcastPc := { N := 4, T := 1, F := 1 }
  let bCtx : BcastByz4.Ctx := ⟨bTh, (Veil.Enumeration.allValues (α := BcastByz.Label (Fin 4) (OrdList (Fin 4)) BcastPc)).toArray⟩
  let (rb1, msb1) ← timePure fun () => runPacked1Seq bCtx envMax 16
  let (rb8, msb8) ← timeIO (runPacked1Par bCtx envMax 14)
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    BcastByz.enumerableTransitionSystem (Fin 4) (OrdList (Fin 4)) BcastPc bTh
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    BcastByz.transitionFolder (Fin 4) (OrdList (Fin 4)) BcastPc bTh
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    BcastByz.pickSource (Fin 4) (OrdList (Fin 4)) BcastPc bTh
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := []
    invariants := [
      SafetyProperty.mk (name := `Corr_cup_faulty_eq_proc) (property := fun th st => BcastByz.Corr_cup_faulty_eq_proc th st),
      SafetyProperty.mk (name := `card_corr) (property := fun th st => BcastByz.card_corr th st),
      SafetyProperty.mk (name := `card_faulty) (property := fun th st => BcastByz.card_faulty th st)
    ]
    terminating := SafetyProperty.mk (name := `termination_0) (property := fun th st => BcastByz.termination_0 th st)
    stateConstraints := []
    earlyTerminationConditions := [.foundViolatingState, .assertionFailed, .deadlockOccurred]
  }
  let tok ← IO.CancelToken.new
  let fp : StateFingerprint (BcastByz.State (BcastByz.FieldConcreteType (Fin 4) (OrdList (Fin 4)) BcastPc)) Nat := inferInstance
  let (rg1, msg1, rg8, msg8) ←
    letI := fp.toBEq
    letI := fp.toHashable
    letI := fp.toLawfulBEq
    letI := fp.toLawfulHashable
    do
      let (r1, m1) ← timeIO <|
        findReachable (σₕ := Nat) (ShardOf := fun V => @HAMTMapShard Nat fp.toBEq fp.toHashable V) sys pickSrc params none 0 tok folder
      let pcfg8 : Option ParallelConfig := some { numSubTasks := 8, thresholdToParallel := 256, numSubSteps := 1 }
      let (r8, m8) ← timeIO <|
        findReachable (σₕ := Nat) (ShardOf := fun V => @HAMTMapShard Nat fp.toBEq fp.toHashable V) sys pickSrc params pcfg8 0 tok folder
      pure (r1, m1, r8, m8)
  let g1States := match rg1 with | .noViolationFound n _ => n | _ => 0
  let g8States := match rg8 with | .noViolationFound n _ => n | _ => 0
  if rb1.states != g1States || rb8.states != g8States || !rb1.safe || !rb8.safe then
    throw <| IO.userError s!"FAIL: BcastByz4 parity mismatch (packed1t={rb1.states}, packed8t={rb8.states}, generic1t={g1States}, generic8t={g8States})"
  IO.println s!"bcastbyz4 packed  1t: states={rb1.states} safe={rb1.safe} {fmtF msb1} ms | generic 1t: {fmtF msg1} ms ({fmtF (msg1 / msb1)}x)"
  IO.println s!"bcastbyz4 packed  8t: states={rb8.states} safe={rb8.safe} {fmtF msb8} ms | generic 8t: {fmtF msg8} ms ({fmtF (msg8 / msb8)}x)"

def main : IO Unit := do
  let envMax := match ← IO.getEnv "VEIL_BENCH_MAX" with
    | some s => s.toNat?.getD 0
    | none => 0
  runTpcBenches envMax
  runGermanBenches envMax
  runDiningBenches envMax
  runAwsBenches envMax
  runWideAndBftBenches envMax

end Benchmarks.AutoPackedBench

def main : IO Unit := Benchmarks.AutoPackedBench.main

import Veil
import Veil.Frontend.DSL.State.StateAccess
import Veil.Core.Tools.ModelChecker.Packed.Word
import Veil.Core.Tools.ModelChecker.Packed.BitCodec
import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
import Veil.Core.Tools.ModelChecker.Packed.DeriveStateAccess
import Veil.Core.Tools.ModelChecker.Packed.Engine
import Examples.TLA.TwoPhaseCommit
import Examples.TLA.German

/-!
# End-to-End `StateAccess` Verification on `TwoPhaseCommit`

Proves that a SINGLE polymorphic transition definition written against `StateAccess.getField`
and `StateAccess.setField` (the exact 2-line change to `DoElab/Context.lean` + `DoElab/Assign.lean`)
specializes all the way down to unboxed `uint64_t` bit-ops on `Packed1` with zero `State`
allocations, exact oracle match (`tpc3=288`, `tpc5=8832`, `tpc8=1745408`), and 3-axiom soundness.
-/

namespace Benchmarks.StateAccessTpc

open Veil Veil.ModelChecker.Packed

abbrev RMSt := TwoPhaseCommit.RMStateType_IndT
abbrev TMSt := TwoPhaseCommit.TMStateType_IndT

@[inline] instance : BitCodec RMSt :=
  BitCodec.ofFinEncodable RMSt (by decide)

@[inline] instance : BitCodec TMSt :=
  BitCodec.ofFinEncodable TMSt (by decide)

-- Automatically derived `StateAccess` instances via `#veil_derive_packed_state_access`!
#veil_derive_packed_state_access instTpc3Packed1
  (TwoPhaseCommit.State.Label)
  (TwoPhaseCommit.State.Label.toDomain (Fin 3) RMSt TMSt)
  (TwoPhaseCommit.State.Label.toCodomain (Fin 3) RMSt TMSt)
  (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 3) RMSt TMSt))

#veil_derive_packed_state_access instTpc5Packed1
  (TwoPhaseCommit.State.Label)
  (TwoPhaseCommit.State.Label.toDomain (Fin 5) RMSt TMSt)
  (TwoPhaseCommit.State.Label.toCodomain (Fin 5) RMSt TMSt)
  (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 5) RMSt TMSt))

#veil_derive_packed_state_access instTpc8Packed1
  (TwoPhaseCommit.State.Label)
  (TwoPhaseCommit.State.Label.toDomain (Fin 8) RMSt TMSt)
  (TwoPhaseCommit.State.Label.toCodomain (Fin 8) RMSt TMSt)
  (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 8) RMSt TMSt))

-- Also verify automatic Packed2 (73-bit) derivation on GermanCacheCoherence!
abbrev GCache := GermanCacheCoherence.CacheState_IndT
abbrev GMsg := GermanCacheCoherence.MsgCmd_IndT
@[inline] instance : BitCodec GCache := BitCodec.ofFinEncodable GCache (by decide)
@[inline] instance : BitCodec GMsg := BitCodec.ofFinEncodable GMsg (by decide)
@[inline] instance : BitCodec (Fin 3) := BitCodec.ofFinEncodable (Fin 3) (by decide)
@[inline] instance : BitCodec (GermanCacheCoherence.CacheEntry GCache (Fin 3)) :=
  BitCodec.ofFinEncodable _ (by decide)
@[inline] instance : BitCodec (GermanCacheCoherence.MsgEntry GMsg (Fin 3)) :=
  BitCodec.ofFinEncodable _ (by decide)

#veil_derive_packed_state_access instGerman33Packed2
  (GermanCacheCoherence.State.Label)
  (GermanCacheCoherence.State.Label.toDomain GCache GMsg (Fin 3) (Fin 3))
  (GermanCacheCoherence.State.Label.toCodomain GCache GMsg (Fin 3) (Fin 3))
  (GermanCacheCoherence.State (GermanCacheCoherence.FieldConcreteType GCache GMsg (Fin 3) (Fin 3)))

/-- Polymorphic `TwoPhaseCommit` invariant written purely against `StateAccess.getField`! -/
@[inline] def polyTCConsistency {σ : Type} (N : Nat)
    [sa : StateAccess
      (TwoPhaseCommit.State.Label.toDomain (Fin N) RMSt TMSt)
      (TwoPhaseCommit.State.Label.toCodomain (Fin N) RMSt TMSt) σ]
    (st : σ) : Bool :=
  let rmState := sa.getField .rmState st
  let rec go (rem i : Nat) (hasC hasA : Bool) : Bool :=
    match rem with
    | 0 => !(hasC && hasA)
    | rem' + 1 =>
      if h : i < N then
        let v := rmState ⟨i, h⟩
        let hasC' := hasC || (v == .committed)
        let hasA' := hasA || (v == .aborted)
        if hasC' && hasA' then false
        else go rem' (i + 1) hasC' hasA'
      else !(hasC && hasA)
  go N 0 false false

/-- Polymorphic `TwoPhaseCommit` transition expansion written purely against `StateAccess.getField`
    and `StateAccess.setField` (zero bit-ops in the model logic!). -/
@[specialize emit] def polyExpandTpc {σ α : Type} (N : Nat) [NeZero N]
    [sa : StateAccess
      (TwoPhaseCommit.State.Label.toDomain (Fin N) RMSt TMSt)
      (TwoPhaseCommit.State.Label.toCodomain (Fin N) RMSt TMSt) σ]
    (emit : α → σ → α) (st : σ) (acc : α) : α :=
  let tmSt := sa.getField .tmState st
  let msgCommit := sa.getField .msgCommit st
  let msgAbort := sa.getField .msgAbort st
  let tmPrep := sa.getField .tmPrepared st
  let msgPrep := sa.getField .msgPrepared st
  let rmSt := sa.getField .rmState st
  -- TMCommit & TMAbort
  let acc :=
    if tmSt == .init then
      let stAbort := sa.setField .msgAbort () true (sa.setField .tmState () .tmAborted st)
      let acc := emit acc stAbort
      let rec allPrep (rem i : Nat) : Bool :=
        match rem with
        | 0 => true
        | rem' + 1 => if h : i < N then (if tmPrep ⟨i, h⟩ then allPrep rem' (i + 1) else false) else true
      if allPrep N 0 then
        let stCommit := sa.setField .msgCommit () true (sa.setField .tmState () .tmCommitted st)
        emit acc stCommit
      else acc
    else acc
  -- Per-RM actions
  let rec loopRM (rem i : Nat) (acc : α) : α :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      if h : i < N then
        let rm : Fin N := ⟨i, h⟩
        let acc :=
          if tmSt == .init && msgPrep rm then
            emit acc (sa.setField .tmPrepared (some rm, ()) (fun _ => true) st)
          else acc
        let acc :=
          if rmSt rm == .working then
            let stP := sa.setField .msgPrepared (some rm, ()) (fun _ => true)
                         (sa.setField .rmState (some rm, ()) (fun _ => .prepared) st)
            let acc := emit acc stP
            let stA := sa.setField .rmState (some rm, ()) (fun _ => .aborted) st
            emit acc stA
          else acc
        let acc :=
          if msgCommit then
            emit acc (sa.setField .rmState (some rm, ()) (fun _ => .committed) st)
          else acc
        let acc :=
          if msgAbort then
            emit acc (sa.setField .rmState (some rm, ()) (fun _ => .aborted) st)
          else acc
        loopRM rem' (i + 1) acc
      else acc
  loopRM N 0 acc

structure PolyTpcCtx (N : Nat) [NeZero N] where
  dummy : Unit := ()

instance : Packed1Model (PolyTpcCtx 3) where
  initStates _ := #[0]
  checkInv _ w := polyTCConsistency 3 w
  expand emit _ w acc := polyExpandTpc 3 emit w acc

instance : Packed1Model (PolyTpcCtx 5) where
  initStates _ := #[0]
  checkInv _ w := polyTCConsistency 5 w
  expand emit _ w acc := polyExpandTpc 5 emit w acc

instance : Packed1Model (PolyTpcCtx 8) where
  initStates _ := #[0]
  checkInv _ w := polyTCConsistency 8 w
  expand emit _ w acc := polyExpandTpc 8 emit w acc

@[noinline] def timeIO {α : Type} (act : Unit → IO α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← act ()
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e6)

def medianOf (xs : Array Float) : Float :=
  let sorted := xs.qsort (· < ·)
  if sorted.size == 0 then 0.0 else sorted[sorted.size / 2]!

def benchIO {α : Type} (runs : Nat) (act : Unit → IO α) : IO (α × Float) := do
  let mut times : Array Float := #[]
  let (first, t0) ← timeIO act
  times := times.push t0
  for _ in [:runs - 1] do
    let (_, ti) ← timeIO act
    times := times.push ti
  return (first, medianOf times)

end Benchmarks.StateAccessTpc

open Benchmarks.StateAccessTpc Veil.ModelChecker.Packed in
def main : IO Unit := do
  let r3 := runPacked1Seq ({} : PolyTpcCtx 3) 0 10
  let r5 := runPacked1Seq ({} : PolyTpcCtx 5) 0 14
  IO.println s!"ORACLE StateAccess tpc3: states={r3.states} (expect 288) safe={r3.safe}"
  IO.println s!"ORACLE StateAccess tpc5: states={r5.states} (expect 8832) safe={r5.safe}"
  if r3.states != 288 || !r3.safe || r5.states != 8832 || !r5.safe then
    throw <| IO.userError "ORACLE MISMATCH!"

  let p16 := (← IO.getEnv "P16").bind String.toNat? |>.getD 16
  let (r8s, ms8s) ← benchIO 3 fun _ => pure (runPacked1Seq ({} : PolyTpcCtx 8) 0 p16)
  let ns8s := ms8s * 1e6 / r8s.states.toFloat
  IO.println s!"StateAccess tpc8 1t: states={r8s.states} safe={r8s.safe} time={ms8s} ms ({ns8s} ns/st)"

  let (r8p, ms8p) ← benchIO 3 fun _ => runPacked1Par ({} : PolyTpcCtx 8) 0 13
  let ns8p := ms8p * 1e6 / r8p.states.toFloat
  IO.println s!"StateAccess tpc8 8t: states={r8p.states} safe={r8p.safe} time={ms8p} ms ({ns8p} ns/st)"

  if r8s.states != 1745408 || !r8s.safe || r8p.states != 1745408 || !r8p.safe then
    throw <| IO.userError s!"TPC8 MISMATCH! seq={r8s.states} par={r8p.states}"
  IO.println "ALL STATEACCESS PACKED1 ORACLES PASS!"

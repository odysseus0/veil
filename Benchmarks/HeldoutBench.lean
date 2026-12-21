import Veil
import Examples.TLA.Bakery
import Examples.TLA.LeaderlessLog
import Examples.LivenessMC.TLAPlus.SimpleAllocator

set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

open Veil
open Veil.ModelChecker
open Veil.ModelChecker.Concrete
open scoped Veil Bakery LeaderlessLog SimpleAllocator

namespace Benchmarks.HeldoutBench

@[noinline] def timeIO {α : Type} (act : IO α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e6)

def medianOf (xs : Array Float) : Float :=
  let sorted := xs.qsort (· < ·)
  if sorted.size == 0 then 0.0 else sorted[sorted.size / 2]!

def benchIO {α : Type} (runs : Nat) (act : IO α) : IO (α × Float) := do
  let mut times : Array Float := #[]
  let (first, t0) ← timeIO act
  times := times.push t0
  for _ in [:runs - 1] do
    let (_, ti) ← timeIO act
    times := times.push ti
  return (first, medianOf times)

def fmtF (x : Float) (dec : Nat := 2) : String :=
  let scale := (10 : Float) ^ dec.toFloat
  let rounded := (x * scale + 0.5).toUInt64.toNat
  let pow10 := 10 ^ dec
  let whole := rounded / pow10
  let frac := rounded % pow10
  let fracStr := toString frac
  let pad := String.ofList (List.replicate (dec - fracStr.length) '0')
  s!"{whole}.{pad}{fracStr}"

def resultStates {ρ σ κ σₕ : Type} (r : ModelCheckingResult ρ σ κ σₕ) : Nat × Bool × String :=
  match r with
  | .noViolationFound n reason =>
    let tag := match reason with
      | .exploredAllReachableStates => "SAFE"
      | .earlyTermination (.reachedStateBound _) => "CAPPED"
      | .earlyTermination _ => "EARLY"
    (n, true, tag)
  | .foundViolation _ k tr? _ =>
    let steps := match tr? with | some tr => tr.steps.size | none => 0
    (steps, false, s!"VIOLATION({reprStr k},steps={steps})")
  | .cancelled => (0, false, "CANCELLED")

def withStateBound (maxStates : Nat) (conds : List EarlyTerminationCondition) : List EarlyTerminationCondition :=
  if maxStates > 0 then conds ++ [.reachedStateBound maxStates] else conds

@[inline] def runBakery (maxStates : Nat) (runs : Nat) : IO (Nat × Float × String) := do
  let th : Bakery.Theory 2 3 Bakery.pc_state_IndT (OrdList (Bakery.ProcTy 2)) := {}
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    Bakery.enumerableTransitionSystem 2 3 Bakery.pc_state_IndT (OrdList (Bakery.ProcTy 2)) th
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    Bakery.transitionFolder 2 3 Bakery.pc_state_IndT (OrdList (Bakery.ProcTy 2)) th
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    Bakery.pickSource 2 3 Bakery.pc_state_IndT (OrdList (Bakery.ProcTy 2)) th
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := []
    invariants := [
      SafetyProperty.mk (name := `mutual_exclusion)
        (property := fun th st => Bakery.mutual_exclusion th st),
      SafetyProperty.mk (name := `iinv)
        (property := fun th st => Bakery.iinv th st)
    ]
    terminating := SafetyProperty.mk (name := `no_deadlock) (property := fun _ _ => true)
    stateConstraints := []
    earlyTerminationConditions := withStateBound maxStates [.foundViolatingState, .assertionFailed]
  }
  let tok ← IO.CancelToken.new
  let (r, ms) ← benchIO runs do
    findReachable (σₕ := Nat) (ShardOf := TreeMapShard Nat) sys pickSrc params none 0 tok folder
  let (st, _, tag) := resultStates r
  return (st, ms, tag)

@[inline] def runLeaderlessLog (maxStates : Nat) (runs : Nat) : IO (Nat × Float × String) := do
  let th : LeaderlessLog.Theory (Fin 2) 13 2
      LeaderlessLog.EntryType_IndT LeaderlessLog.LogState_IndT
      LeaderlessLog.WriterState_IndT LeaderlessLog.CompactorState_IndT
      LeaderlessLog.ReaderResult_IndT :=
    { CompactRangeStart := 1, CompactRangeEnd := 3,
      CompactRange2Start := 4, CompactRange2End := 5 }
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    LeaderlessLog.enumerableTransitionSystem (Fin 2) 13 2
      LeaderlessLog.EntryType_IndT LeaderlessLog.LogState_IndT
      LeaderlessLog.WriterState_IndT LeaderlessLog.CompactorState_IndT
      LeaderlessLog.ReaderResult_IndT th
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    LeaderlessLog.transitionFolder (Fin 2) 13 2
      LeaderlessLog.EntryType_IndT LeaderlessLog.LogState_IndT
      LeaderlessLog.WriterState_IndT LeaderlessLog.CompactorState_IndT
      LeaderlessLog.ReaderResult_IndT th
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    LeaderlessLog.pickSource (Fin 2) 13 2
      LeaderlessLog.EntryType_IndT LeaderlessLog.LogState_IndT
      LeaderlessLog.WriterState_IndT LeaderlessLog.CompactorState_IndT
      LeaderlessLog.ReaderResult_IndT th
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := []
    invariants := [
      SafetyProperty.mk (name := `TypeOK)
        (property := fun th st => LeaderlessLog.TypeOK th st)
    ]
    terminating := SafetyProperty.mk (name := `termination_0)
      (property := fun th st => LeaderlessLog.termination_0 th st)
    stateConstraints := []
    earlyTerminationConditions := withStateBound maxStates [.foundViolatingState, .assertionFailed, .deadlockOccurred]
  }
  let tok ← IO.CancelToken.new
  let (r, ms) ← benchIO runs do
    findReachable (σₕ := Nat) (ShardOf := TreeMapShard Nat) sys pickSrc params none 0 tok folder
  let (st, _, tag) := resultStates r
  return (st, ms, tag)

@[inline] def runSimpleAllocator (maxStates : Nat) (runs : Nat) : IO (Nat × Float × String) := do
  let th : SimpleAllocator.Theory (Fin 3) (Fin 2) (OrdList (Fin 2)) := {}
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    SimpleAllocator.enumerableTransitionSystem (Fin 3) (Fin 2) (OrdList (Fin 2)) th
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    SimpleAllocator.transitionFolder (Fin 3) (Fin 2) (OrdList (Fin 2)) th
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    SimpleAllocator.pickSource (Fin 3) (Fin 2) (OrdList (Fin 2)) th
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := []
    invariants := [
      SafetyProperty.mk (name := `ResourceMutex)
        (property := fun th st => SimpleAllocator.ResourceMutex th st)
    ]
    terminating := SafetyProperty.mk (name := `termination_0)
      (property := fun th st => SimpleAllocator.termination_0 th st)
    stateConstraints := []
    earlyTerminationConditions := withStateBound maxStates [.foundViolatingState, .assertionFailed, .deadlockOccurred]
  }
  let tok ← IO.CancelToken.new
  let (r, ms) ← benchIO runs do
    findReachable (σₕ := Nat) (ShardOf := TreeMapShard Nat) sys pickSrc params none 0 tok folder
  let (st, _, tag) := resultStates r
  return (st, ms, tag)

def printRow (name : String) (st : Nat) (ms : Float) (tag : String) : IO Unit := do
  let nsPerState := if st > 0 then (ms * 1e6) / st.toFloat else 0.0
  IO.println s!"model={name} status={tag} states={st} ms={fmtF ms} ns_per_state={fmtF nsPerState 1}"

end Benchmarks.HeldoutBench

open Benchmarks.HeldoutBench in
def main (args : List String) : IO Unit := do
  let mut maxStates : Nat := 100000
  let mut runs : Nat := 3
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    if arr[i]! == "--max-states" && i + 1 < arr.size then
      maxStates := (arr[i + 1]!).toNat!
      i := i + 2
    else if arr[i]! == "--runs" && i + 1 < arr.size then
      runs := (arr[i + 1]!).toNat!
      i := i + 2
    else
      i := i + 1
  let (st1, ms1, tag1) ← runBakery maxStates runs
  printRow "bakery" st1 ms1 tag1
  let (st2, ms2, tag2) ← runLeaderlessLog maxStates runs
  printRow "leaderless_log" st2 ms2 tag2
  let (st3, ms3, tag3) ← runSimpleAllocator maxStates runs
  printRow "simple_allocator" st3 ms3 tag3

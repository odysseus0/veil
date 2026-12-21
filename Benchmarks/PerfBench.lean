import Veil
import Examples.TLA.TwoPhaseCommit
import Examples.TLA.German
import Examples.LivenessMC.TLAPlus.DiningPhilosophers
import Examples.TLA.Paxos
import Examples.AWS.AWSBuggy

set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

open Veil
open Veil.ModelChecker
open Veil.ModelChecker.Concrete
open scoped Veil TwoPhaseCommit GermanCacheCoherence DiningPhilosophers Paxos AWSDnsRace

namespace Benchmarks.PerfBench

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

@[inline] def runWithCfg {ρ σ κ : Type} {T : Type → Type}
    [LabelTable κ T] [Display κ] {th : ρ}
    [fp : StateFingerprint σ Nat]
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (pickSrc : Unit → PickSource σ κ)
    (params : SearchParameters ρ σ)
    (threads : Nat) (shard : String) (tok : IO.CancelToken)
    (folder : TransitionFolder sys) : IO (ModelCheckingResult ρ σ κ Nat) := do
  let pcfg : Option ParallelConfig :=
    if threads <= 1 then none
    else some { numSubTasks := threads, thresholdToParallel := 256, numSubSteps := 1 }
  letI := fp.toBEq
  letI := fp.toHashable
  letI := fp.toLawfulBEq
  letI := fp.toLawfulHashable
  match shard with
  | "hamt" =>
    findReachable (σₕ := Nat) (ShardOf := fun V => @HAMTMapShard Nat fp.toBEq fp.toHashable V) sys pickSrc params pcfg 0 tok folder
  | "hash" =>
    findReachable (σₕ := Nat) (ShardOf := fun V => @Std.HashMap Nat V fp.toBEq fp.toHashable) sys pickSrc params pcfg 0 tok folder
  | _ =>
    findReachable (σₕ := Nat) (ShardOf := TreeMapShard Nat) sys pickSrc params pcfg 0 tok folder

/-! ## Regime 1: Packed <= 64b (`TwoPhaseCommit`) -/

@[inline] def runTpc (N : Nat) [NeZero N] (maxStates : Nat) (runs : Nat) (threads : Nat := 1) (shard : String := "tree") : IO (Nat × Float × String) := do
  let th : TwoPhaseCommit.Theory (Fin N) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT := {}
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    TwoPhaseCommit.enumerableTransitionSystem (Fin N) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT th
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    TwoPhaseCommit.transitionFolder (Fin N) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT th
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    TwoPhaseCommit.pickSource (Fin N) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT th
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := []
    invariants := [
      SafetyProperty.mk (name := `TCConsistency)
        (property := fun th st => TwoPhaseCommit.TCConsistency th st)
    ]
    terminating := SafetyProperty.mk (name := `termination_0)
      (property := fun th st => TwoPhaseCommit.termination_0 th st)
    stateConstraints := []
    earlyTerminationConditions := withStateBound maxStates [.foundViolatingState, .assertionFailed, .deadlockOccurred]
  }
  let tok ← IO.CancelToken.new
  let (r, ms) ← benchIO runs do
    runWithCfg sys pickSrc params threads shard tok folder
  let (st, _, tag) := resultStates r
  return (st, ms, tag)

/-! ## Regime 2: Packed > 64b DRAM-bound (`German`) -/

@[inline] def runGerman (N D : Nat) [NeZero N] [NeZero D] (maxStates : Nat) (runs : Nat) (threads : Nat := 1) (shard : String := "tree") : IO (Nat × Float × String) := do
  let th : GermanCacheCoherence.Theory GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin N) (Fin D) :=
    { initData := 0 }
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    GermanCacheCoherence.enumerableTransitionSystem
      GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin N) (Fin D) th
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    GermanCacheCoherence.transitionFolder
      GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin N) (Fin D) th
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    GermanCacheCoherence.pickSource
      GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin N) (Fin D) th
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := []
    invariants := [
      SafetyProperty.mk (name := `ctrlProp) (property := fun th st => GermanCacheCoherence.ctrlProp th st),
      SafetyProperty.mk (name := `DataProp) (property := fun th st => GermanCacheCoherence.DataProp th st)
    ]
    terminating := SafetyProperty.mk (name := `termination_0)
      (property := fun th st => GermanCacheCoherence.termination_0 th st)
    stateConstraints := []
    earlyTerminationConditions := withStateBound maxStates [.foundViolatingState, .assertionFailed, .deadlockOccurred]
  }
  let tok ← IO.CancelToken.new
  let (r, ms) ← benchIO runs do
    runWithCfg sys pickSrc params threads shard tok folder
  let (st, _, tag) := resultStates r
  return (st, ms, tag)

/-! ## Regime 3: Wide / `ExtTreeMap` (`DiningPhilosophers`) -/

@[inline] def mkDiningTheory (N : Nat) [NeZero N] : DiningPhilosophers.Theory (Fin N) DiningPhilosophers.pcLabel_IndT :=
  { succ := fun p => p + 1,
    pred := fun p => p - 1,
    ph := fun k => ⟨(k - 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ }

@[inline] def runDining (N : Nat) [NeZero N] (maxStates : Nat) (runs : Nat) (threads : Nat := 1) (shard : String := "tree") : IO (Nat × Float × String) := do
  let th := mkDiningTheory N
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    DiningPhilosophers.enumerableTransitionSystem (Fin N) DiningPhilosophers.pcLabel_IndT th
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    DiningPhilosophers.transitionFolder (Fin N) DiningPhilosophers.pcLabel_IndT th
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    DiningPhilosophers.pickSource (Fin N) DiningPhilosophers.pcLabel_IndT th
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := []
    invariants := [
      SafetyProperty.mk (name := `ExclusiveAccess)
        (property := fun th st => DiningPhilosophers.ExclusiveAccess th st)
    ]
    terminating := SafetyProperty.mk (name := `termination_0)
      (property := fun th st => DiningPhilosophers.termination_0 th st)
    stateConstraints := []
    earlyTerminationConditions := withStateBound maxStates [.foundViolatingState, .assertionFailed, .deadlockOccurred]
  }
  let tok ← IO.CancelToken.new
  let (r, ms) ← benchIO runs do
    runWithCfg sys pickSrc params threads shard tok folder
  let (st, _, tag) := resultStates r
  return (st, ms, tag)

/-! ## Regime 4: Quantifier-heavy (`Paxos`) -/

@[inline] def runPaxos (maxBallot : Nat) (maxStates : Nat) (runs : Nat) (threads : Nat := 1) (shard : String := "tree") : IO (Nat × Float × String) := do
  let th : Paxos.Theory (Fin 3) (Fin 3) (MinQuorum (Fin 3)) maxBallot
      (OrdArray (Paxos.PaxosMsg (Fin 3) (Fin 3) maxBallot)) (OrdArray (Fin 3)) := {}
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    Paxos.enumerableTransitionSystem (Fin 3) (Fin 3) (MinQuorum (Fin 3)) maxBallot
      (OrdArray (Paxos.PaxosMsg (Fin 3) (Fin 3) maxBallot)) (OrdArray (Fin 3)) th
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    Paxos.transitionFolder (Fin 3) (Fin 3) (MinQuorum (Fin 3)) maxBallot
      (OrdArray (Paxos.PaxosMsg (Fin 3) (Fin 3) maxBallot)) (OrdArray (Fin 3)) th
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    Paxos.pickSource (Fin 3) (Fin 3) (MinQuorum (Fin 3)) maxBallot
      (OrdArray (Paxos.PaxosMsg (Fin 3) (Fin 3) maxBallot)) (OrdArray (Fin 3)) th
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := [
      TheoryProperty.mk (name := `quorum_intersection)
        (property := fun th => Paxos.quorum_intersection th)
    ]
    invariants := [
      SafetyProperty.mk (name := `Consistency) (property := fun th st => Paxos.Consistency th st),
      SafetyProperty.mk (name := `TypeOK) (property := fun th st => Paxos.TypeOK th st)
    ]
    stateConstraints := []
    earlyTerminationConditions := withStateBound maxStates [.foundViolatingState, .assertionFailed]
  }
  let tok ← IO.CancelToken.new
  let (r, ms) ← benchIO runs do
    runWithCfg sys pickSrc params threads shard tok folder
  let (st, _, tag) := resultStates r
  return (st, ms, tag)

/-! ## Violation Oracle (`AWSDnsRace`) -/

def runAwsBuggy (threads : Nat := 1) (shard : String := "tree") : IO (Nat × Bool × String) := do
  let th : AWSDnsRace.Theory (Fin 2) AWSDnsRace.EnactorPC_IndT :=
    { max_plan := 3, plan_age_threshold := 2 }
  let sys :=
    letI : Veil.LogSwitch := ⟨false⟩
    AWSDnsRace.enumerableTransitionSystem (Fin 2) AWSDnsRace.EnactorPC_IndT th
  let folder :=
    letI : Veil.LogSwitch := ⟨false⟩
    AWSDnsRace.transitionFolder (Fin 2) AWSDnsRace.EnactorPC_IndT th
  let pickSrc : Unit → PickSource _ _ := fun _ =>
    letI : Veil.LogSwitch := ⟨true⟩
    AWSDnsRace.pickSource (Fin 2) AWSDnsRace.EnactorPC_IndT th
  let params : SearchParameters _ _ := veil_dsimp_field_reads% {
    assumptions := []
    invariants := [
      SafetyProperty.mk (name := `DnsConsistent) (property := fun th st => AWSDnsRace.DnsConsistent th st)
    ]
    stateConstraints := []
    earlyTerminationConditions := [.foundViolatingState, .assertionFailed]
  }
  let tok ← IO.CancelToken.new
  let r ← runWithCfg sys pickSrc params threads shard tok folder
  return resultStates r

def printMetric (name : String) (states : Nat) (ms : Float) (tag : String) (threads : Nat := 1) (shard : String := "tree") : IO Unit := do
  let nsPerState := if states > 0 then (ms * 1e6) / states.toFloat else 0.0
  IO.println s!"model={name} threads={threads} shard={shard} status={tag} states={states} ms={fmtF ms 2} ns_per_state={fmtF nsPerState 1}"

def runOracle (threads : Nat := 1) (shard : String := "tree") : IO Unit := do
  let (sTpc3, _, tTpc3) ← runTpc 3 0 1 threads shard
  if sTpc3 != 288 || tTpc3 != "SAFE" then
    throw <| IO.userError s!"ORACLE FAIL: tpc3 expected SAFE 288, got {tTpc3} {sTpc3}"
  let (sTpc5, _, tTpc5) ← runTpc 5 0 1 threads shard
  if sTpc5 != 8832 || tTpc5 != "SAFE" then
    throw <| IO.userError s!"ORACLE FAIL: tpc5 expected SAFE 8832, got {tTpc5} {sTpc5}"
  let (sDin5, _, tDin5) ← runDining 5 0 1 threads shard
  if sDin5 != 67 || tDin5 != "SAFE" then
    throw <| IO.userError s!"ORACLE FAIL: dining5 expected SAFE 67, got {tDin5} {sDin5}"
  let (sGer22, _, tGer22) ← runGerman 2 2 0 1 threads shard
  if sGer22 != 23106 || tGer22 != "SAFE" then
    throw <| IO.userError s!"ORACLE FAIL: german22 expected SAFE 23106, got {tGer22} {sGer22}"
  let (sAws, okAws, tAws) ← runAwsBuggy threads shard
  if okAws || sAws == 0 then
    throw <| IO.userError s!"ORACLE FAIL: aws_buggy expected violation with trace, got {tAws}"
  IO.println s!"ORACLE PASS (threads={threads}, shard={shard}, tpc3={sTpc3}, tpc5={sTpc5}, dining5={sDin5}, german22={sGer22}, aws_buggy={tAws})"

def parseArgs (args : List String) : String × Nat × Nat × Nat × String :=
  let rec go (model : String) (maxStates : Nat) (runs : Nat) (threads : Nat) (shard : String) : List String → String × Nat × Nat × Nat × String
    | [] => (model, maxStates, runs, threads, shard)
    | "--oracle" :: rest => go "oracle" maxStates runs threads shard rest
    | "--model" :: m :: rest => go m maxStates runs threads shard rest
    | "--max-states" :: n :: rest => go model (n.toNat?.getD maxStates) runs threads shard rest
    | "--runs" :: r :: rest => go model maxStates (max 1 (r.toNat?.getD runs)) threads shard rest
    | "--threads" :: t :: rest => go model maxStates runs (max 1 (t.toNat?.getD threads)) shard rest
    | "--shard" :: s :: rest => go model maxStates runs threads s rest
    | _ :: rest => go model maxStates runs threads shard rest
  go "all-train" 0 3 1 "tree" args

@[noinline] def benchTpc7 (maxStates runs threads : Nat) (shard : String) := runTpc 7 maxStates runs threads shard
@[noinline] def benchTpc8 (maxStates runs threads : Nat) (shard : String) := runTpc 8 maxStates runs threads shard
@[noinline] def benchGerman33 (maxStates runs threads : Nat) (shard : String) := runGerman 3 3 maxStates runs threads shard
@[noinline] def benchDining8 (maxStates runs threads : Nat) (shard : String) := runDining 8 maxStates runs threads shard
@[noinline] def benchDining12 (maxStates runs threads : Nat) (shard : String) := runDining 12 maxStates runs threads shard
@[noinline] def benchDining14 (maxStates runs threads : Nat) (shard : String) := runDining 14 maxStates runs threads shard
@[noinline] def benchPaxos2 (maxStates runs threads : Nat) (shard : String) := runPaxos 2 maxStates runs threads shard
@[noinline] def benchPaxos3 (maxStates runs threads : Nat) (shard : String) := runPaxos 3 maxStates runs threads shard

end Benchmarks.PerfBench

open Benchmarks.PerfBench in
def main (args : List String) : IO Unit := do
  let (model, maxStates, runs, threads, shard) := parseArgs args
  match model with
  | "oracle" => runOracle threads shard
  | "tpc7" =>
    let (st, ms, tag) ← benchTpc7 maxStates runs threads shard
    printMetric "tpc7" st ms tag threads shard
  | "tpc8" =>
    let (st, ms, tag) ← benchTpc8 maxStates runs threads shard
    printMetric "tpc8" st ms tag threads shard
  | "german33" =>
    let (st, ms, tag) ← benchGerman33 maxStates runs threads shard
    printMetric "german33" st ms tag threads shard
  | "dining8" =>
    let (st, ms, tag) ← benchDining8 maxStates runs threads shard
    printMetric "dining8" st ms tag threads shard
  | "dining12" =>
    let (st, ms, tag) ← benchDining12 maxStates runs threads shard
    printMetric "dining12" st ms tag threads shard
  | "dining14" =>
    let (st, ms, tag) ← benchDining14 maxStates runs threads shard
    printMetric "dining14" st ms tag threads shard
  | "paxos2" =>
    let (st, ms, tag) ← benchPaxos2 maxStates runs threads shard
    printMetric "paxos2" st ms tag threads shard
  | "paxos3" =>
    let (st, ms, tag) ← benchPaxos3 maxStates runs threads shard
    printMetric "paxos3" st ms tag threads shard
  | "all-train" =>
    let (s1, m1, t1) ← benchTpc8 (if maxStates > 0 then maxStates else 100000) runs threads shard
    printMetric "tpc8" s1 m1 t1 threads shard
    let (s2, m2, t2) ← benchGerman33 (if maxStates > 0 then maxStates else 100000) runs threads shard
    printMetric "german33" s2 m2 t2 threads shard
    let (s3, m3, t3) ← benchDining12 (if maxStates > 0 then maxStates else 20000) runs threads shard
    printMetric "dining12" s3 m3 t3 threads shard
    let (s4, m4, t4) ← benchPaxos2 (if maxStates > 0 then maxStates else 100000) runs threads shard
    printMetric "paxos2" s4 m4 t4 threads shard
  | other =>
    throw <| IO.userError s!"Unknown model: {other}"

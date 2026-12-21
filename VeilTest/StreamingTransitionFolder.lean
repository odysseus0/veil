module

public import Veil
public meta import Veil.Frontend.DSL.Module.Elaborators.Core

/-! # Streaming `TransitionFolder` & Public Executable Module API Tests

Verifies:
1. `Module.ensureExecutableModelCheckerDefinitions` and `Module.toExecutableModule` are public
   and can auto-generate executable model-checker definitions without a prior `#gen_executable`.
2. Generated `transitionFolder` (`foldTr`, `foldSucc`, `successors` / `ForIn Id`) matches
   `enumerableTransitionSystem.tr` across deterministic actions, nondeterministic `let x :| ...`
   picks, and assertion failures.
3. All streaming transition proofs stay strictly within Lean's standard 3 axioms.
-/

veil module StreamingTransitionFolderDemo

enum mode = { idle, active, done }

type node
relation flag : node → Bool
individual cur : mode

#gen_state

after_init {
  flag N := false
  cur := idle
}

action activate (n : node) {
  require cur = idle
  flag n := true
  cur := active
}

action pickNext {
  require cur = active
  let n : node :| ¬flag n
  flag n := true
}

action finish {
  require cur = active
  cur := done
}

action boom {
  require cur = done
  assert false
}

invariant true

/-- warning: This assertion can fail even if the module's invariants hold when `boom` starts. -/
#guard_msgs in
#gen_spec

-- Verify public API can auto-generate executable definitions without `#gen_executable`.
open Lean Elab Command Veil in
run_cmd do
  let mod ← getCurrentModule
  mod.ensureExecutableModelCheckerDefinitions
  let em ← mod.toExecutableModule
  if em.name != mod.name then
    throwError "unexpected ExecutableModule name: {em.name}"
  unless (← getEnv).contains `StreamingTransitionFolderDemo.transitionFolder do
    throwError "ensureExecutableModelCheckerDefinitions did not generate transitionFolder"

-- Verify `foldTr`, `foldSucc`, and `ForIn` over `folder.successors` match `sys.tr`
-- across every reachable state (deterministic steps, nondeterministic pick, and assertion failure).
#eval letI : LogSwitch := ⟨false⟩; show IO Unit from do
  let th : Theory mode_IndT (Fin 3) := {}
  let sys := enumerableTransitionSystem mode_IndT (Fin 3) th
  let folder := transitionFolder mode_IndT (Fin 3) th
  let mut visited : Array (State (FieldConcreteType mode_IndT (Fin 3))) := #[]
  let mut queue := sys.initStates
  let mut sawPick := false
  let mut sawFailure := false
  while !queue.isEmpty do
    match queue with
    | [] => break
    | st :: rest =>
      queue := rest
      if visited.any (· == st) then
        continue
      visited := visited.push st
      let ts := sys.tr th st
      let (cnt, succsRev, failsRev) :=
        folder.foldTr th st
          ([] : List _)
          (fun _ acc l s' => (l, s') :: acc)
          ([] : List _)
          (fun acc f => f :: acc)
      assert! cnt == ts.successes.length
      assert! succsRev.reverse == ts.successes
      assert! failsRev.reverse.map (fun f => (f.label, f.error, f.state)) ==
        ts.failures.map (fun f => (f.label, f.error, f.state))
      let foldSuccRev :=
        folder.foldSucc th st ([] : List _) (fun acc l s' => (l, s') :: acc)
      assert! foldSuccRev.reverse == ts.successes
      let forInSuccs : Array _ := Id.run do
        let mut acc := #[]
        for (l, s') in folder.successors th st do
          acc := acc.push (l, s')
        return acc
      assert! forInSuccs.toList == ts.successes
      if ts.successes.length > 1 then sawPick := true
      if !ts.failures.isEmpty then sawFailure := true
      for (_, s') in ts.successes do
        queue := queue ++ [s']
  assert! visited.size == 15
  assert! sawPick
  assert! sawFailure

/--
info: 'StreamingTransitionFolderDemo.transitionFolder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms transitionFolder

end StreamingTransitionFolderDemo

-- Strict 3-axiom check on core streaming folder & BFS soundness theorems.
/-- info: 'Veil.TransitionFolder.foldTr_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Veil.TransitionFolder.foldTr_eq

/-- info: 'Veil.TransitionFolder.foldSucc_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Veil.TransitionFolder.foldSucc_eq

/-- info: 'Veil.Extract.foldTransitionsOfLabelsArray_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Veil.Extract.foldTransitionsOfLabelsArray_eq

/--
info: 'Veil.ModelChecker.Concrete.SequentialSearchContext.bfsStepStreaming_preserves_invs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Veil.ModelChecker.Concrete.SequentialSearchContext.bfsStepStreaming_preserves_invs

/--
info: 'Veil.ModelChecker.Concrete.SequentialSearchContext.bfsStepStreaming_log_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Veil.ModelChecker.Concrete.SequentialSearchContext.bfsStepStreaming_log_sound

/--
info: 'Veil.ModelChecker.Concrete.MapReduceSearchContextLocalInvariants.processStateStreaming_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Veil.ModelChecker.Concrete.MapReduceSearchContextLocalInvariants.processStateStreaming_progress

/--
info: 'Veil.ModelChecker.Concrete.MapReduceSearchContextLocal.processStateStreaming_log_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Veil.ModelChecker.Concrete.MapReduceSearchContextLocal.processStateStreaming_log_sound

import Veil
import Examples.TLA.Paxos

/-!
# `WordSet` and masks

The search finds the same states and the same violations with a sorted list of messages, with a `WordSet`,
and with a `WordSet` whose loops became masks. For Paxos, the system with masks is proved equal to the
one without.
-/

/-! ## Every kind of loop, with 70 possible messages, which take two words -/

veil module Votes

type node
type ballot
type MsgSet

@[veil_decl]
inductive Msg (node ballot : Type) where
  | propose (b : ballot)
  | vote (n : node) (b : ballot)
deriving instance Veil.Enumeration for Msg
deriving instance Veil.FinEncodable for Msg

instantiate msgSet : TSet (Msg node ballot) MsgSet

individual msgs : MsgSet
relation voted (n : node)

#gen_state

after_init {
  msgs := msgSet.empty
  voted N := false
}

-- `∃`, whose mask depends on the argument `b`
action Propose (b : ballot) {
  require ¬ ∃ m : { m // m ∈ msgs }, (match m.val with
    | .propose b' => decide (b' = b)
    | _ => false) = true
  msgs := msgSet.insert (.propose b) msgs
}

-- a pick
action Vote (n : node) {
  require ¬ voted n
  let m : { m // m ∈ msgs } :| (match m.val with
    | .propose _ => true
    | _ => false) = true
  let b := match m.val with
    | .propose b => b
    | .vote _ b => b
  msgs := msgSet.insert (.vote n b) msgs
  voted n := true
}

-- a filter, and `∀`
action Forget (b : ballot) {
  veil_let votes := msgSet.filter msgs fun m => match m with
    | .vote .. => true
    | _ => false
  require ∀ m : { m // m ∈ votes }, (match m.val with
    | .vote _ b' => decide (b' = b)
    | _ => false) = true
  msgs := votes
}

invariant [someoneHasNotVoted] ∃ n, ¬ voted n
-- `∀ x, r x → f x ∈ s`, `∀` and `∃`, in an invariant
invariant [oneDecision] ∀ n b1 b2, (∀ m, m ≠ n → msgSet.contains (.vote m b1) msgs) ∧
  (∀ m, m ≠ n → msgSet.contains (.vote m b2) msgs) → b1 = b2
invariant [votesAreCounted] ∀ b, (∃ m : { m // m ∈ msgs }, (match m.val with
    | .vote _ b' => decide (b' = b)
    | _ => false) = true) → ∃ n, voted n

#gen_spec

/-- info: ✅ No violation (explored 986 states) -/
#guard_msgs in
set_option veil.modelChecker.setMasks false in
#model_check interpreted { node := Fin 6, ballot := Fin 10, MsgSet := OrdList _ } {} (maxDepth := 2)
/-- info: ✅ No violation (explored 986 states) -/
#guard_msgs in
set_option veil.modelChecker.setMasks false in
#model_check interpreted { node := Fin 6, ballot := Fin 10, MsgSet := WordSet _ } {} (maxDepth := 2)
/-- info: ✅ No violation (explored 986 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 6, ballot := Fin 10, MsgSet := WordSet _ } {} (maxDepth := 2)

/--
error: ❌ Violation: safety_failure (violates: someoneHasNotVoted)
  State 0 (via init):
    msgs = {}
    voted = {}
  State 1 (via Propose(b=1)):
    msgs = {propose(b=1)}
    voted = {}
  State 2 (via Vote(n=1)):
    choices: m = propose(b=1)
    msgs = {propose(b=1), vote(n=1, b=1)}
    voted = {1}
  State 3 (via Vote(n=0)):
    choices: m = propose(b=1)
    msgs = {propose(b=1), vote(n=0, b=1), vote(n=1, b=1)}
    voted = {0, 1}
-/
#guard_msgs in
set_option veil.modelChecker.setMasks false in
#model_check interpreted { node := Fin 2, ballot := Fin 2, MsgSet := OrdList _ }
/--
error: ❌ Violation: safety_failure (violates: someoneHasNotVoted)
  State 0 (via init):
    msgs = {}
    voted = {}
  State 1 (via Propose(b=1)):
    msgs = {propose(b=1)}
    voted = {}
  State 2 (via Vote(n=1)):
    choices: m = propose(b=1)
    msgs = {propose(b=1), vote(n=1, b=1)}
    voted = {1}
  State 3 (via Vote(n=0)):
    choices: m = propose(b=1)
    msgs = {propose(b=1), vote(n=0, b=1), vote(n=1, b=1)}
    voted = {0, 1}
-/
#guard_msgs in
#model_check interpreted { node := Fin 2, ballot := Fin 2, MsgSet := WordSet _ }

end Votes

/-! ## Paxos as it is in `Examples` -/

namespace MaskedPaxos
open Veil Paxos

deriving instance Veil.FinEncodable for Paxos.Msg

abbrev Msgs := WordSet (PaxosMsg (Fin 3) (Fin 2) 1)
abbrev Accs := WordSet (Fin 3)

abbrev original :=
  letI : LogSwitch := ⟨false⟩
  Paxos.enumerableTransitionSystem (Fin 3) (Fin 2) (MinQuorum (Fin 3)) 1 Msgs Accs {}

def masked := veil_masks%
  (letI : LogSwitch := ⟨false⟩
   Paxos.enumerableTransitionSystem (Fin 3) (Fin 2) (MinQuorum (Fin 3)) 1 Msgs Accs {})

theorem masked_eq_original : masked = original := masked.masks_1.system_eq

/-- info: 'MaskedPaxos.masked_eq_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms masked_eq_original

abbrev consistency : ModelChecker.SafetyProperty (Theory (Fin 3) (Fin 2) (MinQuorum (Fin 3)) 1 Msgs Accs)
    (State (FieldConcreteType (Fin 3) (Fin 2) (MinQuorum (Fin 3)) 1 Msgs Accs)) :=
  { name := `Consistency, property := fun th st => Consistency th st }

def maskedConsistency := veil_masks% (ModelChecker.SafetyProperty.mk (name := `Consistency)
  (ρ := Theory (Fin 3) (Fin 2) (MinQuorum (Fin 3)) 1 Msgs Accs)
  (σ := State (FieldConcreteType (Fin 3) (Fin 2) (MinQuorum (Fin 3)) 1 Msgs Accs))
  (property := fun th st => Consistency th st))

theorem maskedConsistency_eq : maskedConsistency = consistency := maskedConsistency.masks_1.property_eq

/-- info: 'MaskedPaxos.maskedConsistency_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maskedConsistency_eq

-- No loop over the messages is left in the step.
open Lean in
run_cmd do
  let some (.defnInfo step) := (← getEnv).find? `MaskedPaxos.masked.masks_1.step | throwError "no step"
  -- A pick's log still names its condition, but the log is off.
  let step := step.value.replace fun e =>
    if e.isAppOf ``MonadPersistentLog.log then some (mkConst ``Unit.unit) else none
  for loop in [``Veil.TSet.filter, ``Veil.instEnumerationSubtypeMem] do
    if (step.find? (·.isConstOf loop)).isSome then throwError "{loop} is left"

end MaskedPaxos

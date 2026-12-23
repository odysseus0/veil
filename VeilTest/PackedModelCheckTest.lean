module

public import Veil
public meta import Veil.Core.Tools.ModelChecker.Packed.Bridge
public import Veil.Core.Tools.ModelChecker.Packed.Simulation
public import Examples.TLA.TwoPhaseCommit
public import Examples.TLA.German
public import Examples.LivenessMC.TLAPlus.DiningPhilosophers
public import Examples.AWS.AWSBuggy
public import Examples.TLA.BcastByz
public import Examples.StellarConsensus.SCP

/-!
# End-to-End Tests for Tier 1 Auto-Packed `#model_check`

Covers:
1. Auto-dispatch on 3-field flat struct (`BitCodec.ofEquiv` + nested `BitCodec.prod`, zero manual `BitCodec`).
2. Auto-dispatch on arity-2 binary relations (`packedGetRel2` / `packedSetRel2`).
3. Violation-only counterexample trace reconstruction (`#model_check interpreted` and `compiled`).
4. Deadlock detection under `termination false`.
5. Clean silent fallback for unbounded (`Nat`) state types.
6. Axiom audit (`#print axioms`) on auto-generated packed model defs for unmodified
   `TwoPhaseCommit`, `GermanCacheCoherence`, `DiningPhilosophers`, and `AWSDnsRace`.
-/

-- 1. 3-field flat data struct + compiled & interpreted `#model_check` (zero manual `BitCodec`)
veil module ThreeFieldStructMC

type node
enum Color = { Red, Green, Blue }

@[veil_decl] structure Packet (node : Type) (Color : Type) where
  src   : node
  color : Color
  valid : Bool

function slot : node → Packet node Color
relation seen : node → node → Bool

#gen_state

after_init {
  slot N := { src := N, color := Red, valid := false }
  seen M N := false
}

action send (n m : node) {
  require !(slot n).valid
  slot n := { src := m, color := Green, valid := true }
  seen n m := true
}

action clear (n : node) {
  require (slot n).valid
  slot n := { slot n with color := Blue, valid := false }
}

invariant [valid_seen] ∀ n, (slot n).valid → seen n (slot n).src

#gen_spec

/-- info: ✅ No violation (explored 81 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 2 } {} (sequential := true)

/-- info: ✅ No violation (explored 81 states) -/
#guard_msgs in
#model_check compiled { node := Fin 2 } {} (sequential := true)

-- Cross-check against generic engine (`veil.modelChecker.packed := false`)
/-- info: ✅ No violation (explored 81 states) -/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted { node := Fin 2 } {} (sequential := true)

end ThreeFieldStructMC

-- 2. Safety violation + counterexample trace reconstruction (both interpreted and compiled)
veil module PackedCounterexampleMC

individual x : Fin 4
individual bad : Bool

#gen_state

after_init {
  x := 0
  bad := false
}

action inc {
  require x < 3
  x := x + 1
}

action trigger {
  require x = 3
  bad := true
}

safety [never_bad] ¬ bad

#gen_spec

/--
error: ❌ Violation: safety_failure (violates: never_bad)
  State 0 (via init):
    x = 0
    bad = false
  State 1 (via inc):
    x = 1
    bad = false
  State 2 (via inc):
    x = 2
    bad = false
  State 3 (via inc):
    x = 3
    bad = false
  State 4 (via trigger):
    x = 3
    bad = true
-/
#guard_msgs in
#model_check interpreted {} {} (sequential := true)

/--
error: ❌ Violation: safety_failure (violates: never_bad)
  State 0 (via init):
    x = 0
    bad = false
  State 1 (via inc):
    x = 1
    bad = false
  State 2 (via inc):
    x = 2
    bad = false
  State 3 (via inc):
    x = 3
    bad = false
  State 4 (via trigger):
    x = 3
    bad = true
-/
#guard_msgs in
#model_check compiled {} {} (sequential := true)

end PackedCounterexampleMC

-- 3. Deadlock detection under `termination false`
veil module PackedDeadlockMC

individual step : Fin 3

#gen_state

after_init { step := 0 }

action advance {
  require step < 2
  step := step + 1
}

invariant true
termination false

#gen_spec

/--
error: ❌ Violation: deadlock
  State 0 (via init):
    step = 0
  State 1 (via advance):
    step = 1
  State 2 (via advance):
    step = 2
-/
#guard_msgs in
#model_check interpreted {} {} (sequential := true)

end PackedDeadlockMC

-- 4. Clean silent fallback for unbounded `Nat` state
veil module UnboundedFallbackMC

individual counter : Nat

#gen_state

after_init { counter := 0 }

action inc {
  require counter < 3
  counter := counter + 1
}

invariant counter ≤ 3

#gen_spec

    /-- info: ✅ No violation (explored 4 states) -/
#guard_msgs in
#model_check interpreted {} {} (sequential := true)

end UnboundedFallbackMC

-- 4b. Full `PackedK` (K = 5, 260 bits > 248b!) end-to-end `#model_check` (SAFE + counterexample trace)
veil module PackedKSafeMC

type slot
function lane0 : slot → Fin 32
function lane1 : slot → Fin 32
function lane2 : slot → Fin 32
function lane3 : slot → Fin 32
function lane4 : slot → Fin 32
individual phase : Fin 4

#gen_state

after_init {
  lane0 S := 0
  lane1 S := 0
  lane2 S := 0
  lane3 S := 0
  lane4 S := 0
  phase := 0
}

action step (s : slot) {
  require phase < 3
  if phase = 0 then
    lane0 s := 1
    lane1 s := 2
    phase := 1
  else if phase = 1 then
    lane2 s := 3
    lane3 s := 4
    phase := 2
  else
    lane4 s := 5
    phase := 3
}

invariant [lane4_matches_phase]
  ∀ s : slot, lane4 s = 5 → phase = 3

#gen_spec

/-- info: ✅ No violation (explored 1111 states) -/
#guard_msgs in
#model_check interpreted { slot := Fin 10 } {} (sequential := true)

/-- info: ✅ No violation (explored 1111 states) -/
#guard_msgs in
#model_check compiled { slot := Fin 10 } {} (sequential := true)

/-- info: ✅ No violation (explored 1111 states) -/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted { slot := Fin 10 } {} (sequential := true)

end PackedKSafeMC

veil module PackedKViolationMC

type slot
function lane0 : slot → Fin 16
function lane1 : slot → Fin 16
function lane2 : slot → Fin 16
function lane3 : slot → Fin 16
individual phase : Fin 4
individual bad : Bool

#gen_state

after_init {
  lane0 S := 0
  lane1 S := 0
  lane2 S := 0
  lane3 S := 0
  phase := 0
  bad := false
}

action bump {
  require phase < 2
  phase := phase + 1
}

action trip {
  require phase = 2
  bad := true
}

safety [never_bad] ¬ bad

#gen_spec

/--
error: ❌ Violation: safety_failure (violates: never_bad)
  State 0 (via init):
    lane0 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane1 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane2 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane3 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    phase = 0
    bad = false
  State 1 (via bump):
    lane0 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane1 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane2 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane3 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    phase = 1
    bad = false
  State 2 (via bump):
    lane0 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane1 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane2 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane3 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    phase = 2
    bad = false
  State 3 (via trip):
    lane0 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane1 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane2 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane3 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    phase = 2
    bad = true
-/
#guard_msgs in
#model_check interpreted { slot := Fin 10 } {} (sequential := true)

/--
error: ❌ Violation: safety_failure (violates: never_bad)
  State 0 (via init):
    lane0 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane1 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane2 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane3 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    phase = 0
    bad = false
  State 1 (via bump):
    lane0 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane1 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane2 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane3 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    phase = 1
    bad = false
  State 2 (via bump):
    lane0 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane1 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane2 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane3 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    phase = 2
    bad = false
  State 3 (via trip):
    lane0 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane1 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane2 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    lane3 = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0}
    phase = 2
    bad = true
-/
#guard_msgs in
#model_check compiled { slot := Fin 10 } {} (sequential := true)

end PackedKViolationMC

-- 4c. Wide-field (> 62b chunked: both 2-chunk and 3-chunk) end-to-end `#model_check` (SAFE + counterexample across chunk boundary!)
veil module WideFieldSafeMC

function cells : Fin 32 → Fin 4
relation grid3 : Fin 5 → Fin 4 → Fin 4 → Bool
function wide3 : Fin 32 → Fin 32
individual stage : Fin 3

#gen_state

after_init {
  cells I := 0
  grid3 A B C := false
  wide3 I := 0
  stage := 0
}

action writeChunk0 {
  require stage = 0
  cells ⟨0, by decide⟩ := 1
  grid3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ := true
  wide3 ⟨0, by decide⟩ := 7
  stage := 1
}

action writeChunk1 {
  require stage = 1
  cells ⟨31, by decide⟩ := 3
  grid3 ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ := true
  wide3 ⟨15, by decide⟩ := 19
  wide3 ⟨31, by decide⟩ := 29
  stage := 2
}

action wildcardSlice {
  require stage = 2
  require cells ⟨31, by decide⟩ = 3
  require wide3 ⟨15, by decide⟩ = 19 ∧ wide3 ⟨31, by decide⟩ = 29
  grid3 ⟨4, by decide⟩ B ⟨3, by decide⟩ := true
}

invariant [chunk1_implies_chunk0]
  (cells ⟨31, by decide⟩ = 3 → cells ⟨0, by decide⟩ = 1 ∧ grid3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ∧ wide3 ⟨0, by decide⟩ = 7) ∧
  (wide3 ⟨31, by decide⟩ = 29 → wide3 ⟨15, by decide⟩ = 19) ∧
  (grid3 ⟨4, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ → grid3 ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩)

#gen_spec

/--
trace: [veil.packed] auto-dispatched #model_check to PackedK (K=5) (306 bits)
---
info: ✅ No violation (explored 4 states)
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted {} {} (sequential := true)

/-- info: ✅ No violation (explored 4 states) -/
#guard_msgs in
#model_check compiled {} {} (sequential := true)

/-- info: ✅ No violation (explored 4 states) -/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted {} {} (sequential := true)

end WideFieldSafeMC

veil module WideFieldViolationMC

function cells : Fin 32 → Fin 4
individual armed : Bool

#gen_state

after_init {
  cells I := 0
  armed := false
}

action arm {
  require ¬ armed
  cells ⟨0, by decide⟩ := 1
  armed := true
}

action tripChunk1 {
  require armed
  require cells ⟨0, by decide⟩ = 1
  cells ⟨31, by decide⟩ := 2
}

safety [chunk1_never_two] cells ⟨31, by decide⟩ ≠ 2

#gen_spec

/--
error: ❌ Violation: safety_failure (violates: chunk1_never_two)
  State 0 (via init):
    cells = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0, 10 ↦ 0, 11 ↦ 0,
             12 ↦ 0, 13 ↦ 0, 14 ↦ 0, 15 ↦ 0, 16 ↦ 0, 17 ↦ 0, 18 ↦ 0, 19 ↦ 0, 20 ↦ 0, 21 ↦ 0, 22 ↦ 0,
             23 ↦ 0, 24 ↦ 0, 25 ↦ 0, 26 ↦ 0, 27 ↦ 0, 28 ↦ 0, 29 ↦ 0, 30 ↦ 0, 31 ↦ 0}
    armed = false
  State 1 (via arm):
    cells = {0 ↦ 1, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0, 10 ↦ 0, 11 ↦ 0,
             12 ↦ 0, 13 ↦ 0, 14 ↦ 0, 15 ↦ 0, 16 ↦ 0, 17 ↦ 0, 18 ↦ 0, 19 ↦ 0, 20 ↦ 0, 21 ↦ 0, 22 ↦ 0,
             23 ↦ 0, 24 ↦ 0, 25 ↦ 0, 26 ↦ 0, 27 ↦ 0, 28 ↦ 0, 29 ↦ 0, 30 ↦ 0, 31 ↦ 0}
    armed = true
  State 2 (via tripChunk1):
    cells = {0 ↦ 1, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0, 10 ↦ 0, 11 ↦ 0,
             12 ↦ 0, 13 ↦ 0, 14 ↦ 0, 15 ↦ 0, 16 ↦ 0, 17 ↦ 0, 18 ↦ 0, 19 ↦ 0, 20 ↦ 0, 21 ↦ 0, 22 ↦ 0,
             23 ↦ 0, 24 ↦ 0, 25 ↦ 0, 26 ↦ 0, 27 ↦ 0, 28 ↦ 0, 29 ↦ 0, 30 ↦ 0, 31 ↦ 2}
    armed = true
-/
#guard_msgs in
#model_check interpreted {} {} (sequential := true)

/--
error: ❌ Violation: safety_failure (violates: chunk1_never_two)
  State 0 (via init):
    cells = {0 ↦ 0, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0, 10 ↦ 0, 11 ↦ 0,
             12 ↦ 0, 13 ↦ 0, 14 ↦ 0, 15 ↦ 0, 16 ↦ 0, 17 ↦ 0, 18 ↦ 0, 19 ↦ 0, 20 ↦ 0, 21 ↦ 0, 22 ↦ 0,
             23 ↦ 0, 24 ↦ 0, 25 ↦ 0, 26 ↦ 0, 27 ↦ 0, 28 ↦ 0, 29 ↦ 0, 30 ↦ 0, 31 ↦ 0}
    armed = false
  State 1 (via arm):
    cells = {0 ↦ 1, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0, 10 ↦ 0, 11 ↦ 0,
             12 ↦ 0, 13 ↦ 0, 14 ↦ 0, 15 ↦ 0, 16 ↦ 0, 17 ↦ 0, 18 ↦ 0, 19 ↦ 0, 20 ↦ 0, 21 ↦ 0, 22 ↦ 0,
             23 ↦ 0, 24 ↦ 0, 25 ↦ 0, 26 ↦ 0, 27 ↦ 0, 28 ↦ 0, 29 ↦ 0, 30 ↦ 0, 31 ↦ 0}
    armed = true
  State 2 (via tripChunk1):
    cells = {0 ↦ 1, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0, 4 ↦ 0, 5 ↦ 0, 6 ↦ 0, 7 ↦ 0, 8 ↦ 0, 9 ↦ 0, 10 ↦ 0, 11 ↦ 0,
             12 ↦ 0, 13 ↦ 0, 14 ↦ 0, 15 ↦ 0, 16 ↦ 0, 17 ↦ 0, 18 ↦ 0, 19 ↦ 0, 20 ↦ 0, 21 ↦ 0, 22 ↦ 0,
             23 ↦ 0, 24 ↦ 0, 25 ↦ 0, 26 ↦ 0, 27 ↦ 0, 28 ↦ 0, 29 ↦ 0, 30 ↦ 0, 31 ↦ 2}
    armed = true
-/
#guard_msgs in
#model_check compiled {} {} (sequential := true)

end WideFieldViolationMC

-- 4d. Nested finite-set codomains (`BitVecAsFinset`, `ArrayAsFinset`, `OrdArray`) end-to-end `#model_check`
veil module FinsetCodomainMC

type proc
type procArrSet
instantiate aset : TSet proc procArrSet

function bvRcvd : proc → Veil.BitVecAsFinset (Fin 3)
function arrRcvd : proc → Veil.ArrayAsFinset (Fin 3)
individual sent : procArrSet

#gen_state

after_init {
  bvRcvd P := Veil.BitVecAsFinset.empty
  arrRcvd P := default
  sent := aset.empty
}

action send (p : proc) {
  sent := aset.insert p sent
}

action deliver (p : proc) (q : Fin 3) {
  require (bvRcvd p).card < 2
  bvRcvd p := (bvRcvd p).insert q
  arrRcvd p := Veil.FinmapLike.insert q true (arrRcvd p)
}

invariant [bv_arr_agree]
  ∀ (p : proc) (q : Fin 3), (q ∈ bvRcvd p) ↔ (Veil.FinmapLike.get (arrRcvd p) q = true)

#gen_spec

/--
trace: [veil.packed] auto-dispatched #model_check to PackedK (K=1) (14 bits)
---
info: ✅ No violation (explored 196 states)
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted { proc := Fin 2, procArrSet := OrdArray (Fin 2) } {} (sequential := true)

/-- info: ✅ No violation (explored 196 states) -/
#guard_msgs in
#model_check compiled { proc := Fin 2, procArrSet := OrdArray (Fin 2) } {} (sequential := true)

/-- info: ✅ No violation (explored 196 states) -/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted { proc := Fin 2, procArrSet := OrdArray (Fin 2) } {} (sequential := true)

end FinsetCodomainMC

-- 4e. Arity 3 & 4 Consensus: `PaxosFirstOrder` (verbatim spec, finite instantiation)
veil module PaxosFirstOrderMC

type node
type value
type quorum
type round

individual none : round
instantiate tot : TotalOrder round
immutable relation member (N : node) (Q : quorum)

relation one_a (R : round)
relation one_b_max_vote (N : node) (R1 : round) (R2 : round) (V : value)
relation proposal (R : round) (V : value)
relation vote (N : node) (R : round) (V : value)
relation decision (N : node) (R : round) (V : value)

#gen_state

assumption ∀ (Q1 : quorum) (Q2 : quorum), ∃ (N : node), member N Q1 ∧ member N Q2

after_init {
  one_a R := false
  one_b_max_vote N R1 R2 V := false
  proposal R V := false
  vote N R V := false
  decision N R V := false
}

action send_1a {
  let r : round ← pick
  require r ≠ none
  one_a r := true
}

action join_round (n : node) (r : round) {
  require r ≠ none
  require one_a r
  require ¬ (∃ (r' : round) (rMAX : round) (v : value),
    one_b_max_vote n r' rMAX v ∧ ¬ tot.le r' r)
  let maxr : round ← pick
  let v : value ← pick
  require
    (maxr = none ∧
        ∀ (mAXR : round) (v' : value), ¬ (¬ tot.le r mAXR ∧ vote n mAXR v')) ∨
      (maxr ≠ none ∧ ¬ tot.le r maxr ∧ vote n maxr v ∧
        (∀ (mAXR : round) (v' : value),
          (¬ tot.le r mAXR ∧ vote n mAXR v') → tot.le mAXR maxr))
  one_b_max_vote n r maxr v := true
}

action propose (r : round) (q : quorum) {
  require r ≠ none
  require ∀ V, ¬ proposal r V
  require ∀ (n : node), member n q → ∃ (r' : round) (v : value), one_b_max_vote n r r' v
  let maxr : round ← pick
  let v : value ← pick
  require
    (maxr = none ∧
        ∀ (n : node) (mAXR : round) (v : value),
          ¬ (member n q ∧ one_b_max_vote n r mAXR v ∧ mAXR ≠ none)) ∨
      (maxr ≠ none ∧
        (∃ (n : node), member n q ∧ one_b_max_vote n r maxr v) ∧
        (∀ (n : node) (mAXR : round) (v : value),
          (member n q ∧ one_b_max_vote n r mAXR v ∧ mAXR ≠ none) → tot.le mAXR maxr))
  proposal r v := true
}

action cast_vote (n : node) (v : value) (r : round) {
  require r ≠ none
  require ¬ (∃ (r' : round) (rMAX : round) (v' : value),
    one_b_max_vote n r' rMAX v' ∧ ¬ tot.le r' r)
  require proposal r v
  vote n r v := true
}

action decide (n : node) (r : round) (v : value) (q : quorum) {
  require r ≠ none
  require ∀ N, member N q → vote N r v
  decision n r v := true
}

safety [coherence] decision N1 R1 V1 ∧ decision N2 R2 V2 → V1 = V2
invariant [unique_proposals] proposal R V1 ∧ proposal R V2 → V1 = V2
invariant [vote_proposal] vote N R V → proposal R V

#gen_spec
#gen_executable

/--
trace: [veil.packed] auto-dispatched #model_check to PackedK (K=1) (55 bits)
---
info: ✅ No violation (explored 3953 states)
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted
  { node := Fin 3, value := Fin 2, quorum := Veil.MinQuorum (Fin 3), round := Fin 2 }
  { member := fun n q => n ∈ q } (sequential := true)

/-- info: ✅ No violation (explored 3953 states) -/
#guard_msgs in
#model_check compiled
  { node := Fin 3, value := Fin 2, quorum := Veil.MinQuorum (Fin 3), round := Fin 2 }
  { member := fun n q => n ∈ q } (sequential := true)

/-- info: ✅ No violation (explored 3953 states) -/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted
  { node := Fin 3, value := Fin 2, quorum := Veil.MinQuorum (Fin 3), round := Fin 2 }
  { member := fun n q => n ∈ q } (sequential := true)

end PaxosFirstOrderMC

-- 4f. Arity 3 & 4 + Wide (> 62b) Consensus: `SCP` imperative core
@[expose] public section SCPFinBg
@[instance_reducible] def mkSCPBgFin (n : Nat) : SCP.Background (Fin n) (Veil.MinQuorum (Fin n)) where
  well_behaved _ := True
  intertwined _ := True
  intact _ := True
  member a q := a ∈ q
  is_quorum _ := True
  blocks_slices _ _ := False
  axiom_0 _ h := h
  axiom_1 _ h := h
  qi_intertwined q1 q2 _ := by
    obtain ⟨a, ha1, ha2⟩ := Veil.MinQuorum.quorum_intersection q1 q2
    exact ⟨a, trivial, ha1, ha2⟩

local instance instSCPBgFin2 : SCP.Background (Fin 2) (Veil.MinQuorum (Fin 2)) := mkSCPBgFin 2
local instance (a : Fin 2) : Decidable (SCP.Background.well_behaved (nset := Veil.MinQuorum (Fin 2)) a) := isTrue trivial
local instance (a : Fin 2) : Decidable (SCP.Background.intertwined (nset := Veil.MinQuorum (Fin 2)) a) := isTrue trivial
local instance (a : Fin 2) : Decidable (SCP.Background.intact (nset := Veil.MinQuorum (Fin 2)) a) := isTrue trivial
local instance (a : Fin 2) (q : Veil.MinQuorum (Fin 2)) : Decidable (SCP.Background.member a q) := inferInstanceAs (Decidable (a ∈ q))
local instance (q : Veil.MinQuorum (Fin 2)) : Decidable (SCP.Background.is_quorum (node := Fin 2) q) := isTrue trivial
local instance (q : Veil.MinQuorum (Fin 2)) (a : Fin 2) : Decidable (SCP.Background.blocks_slices q a) := isFalse id
end SCPFinBg

veil module SCPExecMC

type value
type node
type nset
type ballot

instantiate tot : TotalOrderWithMinimum ballot
instantiate bg : SCP.Background node nset

open SCP.Background

relation voted_prepared (N : node) (B : ballot) (V : value)
relation accepted_prepared (N : node) (B : ballot) (V : value)
relation confirmed_prepared (N : node) (B : ballot) (V : value)
relation voted_committed (N : node) (B : ballot) (V : value)
relation accepted_committed (N : node) (B : ballot) (V : value)
relation confirmed_committed (N : node) (B : ballot) (V : value)
relation nomination_output (N : node) (V : value)
relation started (N : node) (B : ballot)
relation left_ballot (N : node) (B : ballot)
relation received_vote_prepare (N1 : node) (N2 : node) (B : ballot) (V : value)
relation received_accept_prepare (N1 : node) (N2 : node) (B : ballot) (V : value)
relation received_vote_commit (N1 : node) (N2 : node) (B : ballot) (V : value)
relation received_accept_commit (N1 : node) (N2 : node) (B : ballot) (V : value)

#gen_state

after_init {
  voted_prepared N B V := false
  accepted_prepared N B V := false
  confirmed_prepared N B V := false
  voted_committed N B V := false
  accepted_committed N B V := false
  confirmed_committed N B V := false
  nomination_output N X := false
  left_ballot N B := false
  started N B := false
  received_vote_prepare N1 N2 B V := false
  received_vote_commit N1 N2 B V := false
  received_accept_prepare N1 N2 B V := false
  received_accept_commit N1 N2 B V := false
}

action nomination_update (n : node) (v : value) {
  nomination_output n V := V == v
}

action change_ballot (n : node) (b : ballot) {
  require ¬ left_ballot n b ∧ ¬ started n b
  left_ballot n B := decide $ tot.lt B b
  started n b := true
  let bmax : ballot ← pick
  let vmax : value ← pick
  require
    ((∀ B V, tot.lt B b → ¬ confirmed_prepared n B V) ∧ nomination_output n vmax) ∨
      (tot.lt bmax b ∧ confirmed_prepared n bmax vmax ∧
        (∀ B V, tot.lt B b ∧ confirmed_prepared n B V → tot.le B bmax))
  voted_prepared n b vmax := true
}

action receive_vote_prepare (na nb : node) (b : ballot) (v : value) {
  require voted_prepared nb b v
  received_vote_prepare na nb b v := true
  if (∃ Q, is_quorum Q ∧ member na Q ∧
      (∀ N, member N Q → (received_vote_prepare na N b v ∨ received_accept_prepare na N b v)))
    ∧ (∀ B V, ¬ (accepted_committed na B V ∧ tot.lt B b ∧ V ≠ v))
    ∧ (∀ V, ¬ accepted_prepared na b V) then
    accepted_prepared na b v := true
}

action receive_accept_prepare (na nb : node) (b : ballot) (v : value) {
  require accepted_prepared nb b v
  received_accept_prepare na nb b v := true
  if (∃ Q, is_quorum Q ∧ member na Q ∧
      (∀ N, member N Q → received_accept_prepare na N b v)) then
    confirmed_prepared na b v := true
    if ¬ left_ballot na b then
      voted_committed na b v := true
  if ((∃ Q, is_quorum Q ∧ member na Q ∧
        (∀ N, member N Q → (received_vote_prepare na N b v ∨ received_accept_prepare na N b v)))
      ∨ (∃ S, blocks_slices S na ∧ (∀ N, member N S → received_accept_prepare na N b v)))
    ∧ (∀ B V, ¬ (accepted_committed na B V ∧ tot.lt B b ∧ V ≠ v))
    ∧ (∀ V, ¬ accepted_prepared na b V) then
    accepted_prepared na b v := true
}

action receive_vote_commit (na nb : node) (b : ballot) (v : value) {
  require voted_committed nb b v
  received_vote_commit na nb b v := true
  if (∃ Q, is_quorum Q ∧ member na Q ∧
      (∀ N, member N Q → (received_vote_commit na N b v ∨ received_accept_commit na N b v)))
    ∧ (∀ B V, ¬ (accepted_prepared na B V ∧ tot.lt b B ∧ V ≠ v))
    ∧ (∀ V, ¬ accepted_committed na b V)
    ∧ confirmed_prepared na b v then
    accepted_committed na b v := true
}

action receive_accept_commit (na nb : node) (b : ballot) (v : value) {
  require accepted_committed nb b v
  received_accept_commit na nb b v := true
  if (∃ Q, is_quorum Q ∧ member na Q ∧
      (∀ N, member N Q → received_accept_commit na N b v)) then
    confirmed_committed na b v := true
  if ((∃ Q, is_quorum Q ∧ member na Q ∧
        (∀ N, member N Q → (received_vote_commit na N b v ∨ received_accept_commit na N b v)))
      ∨ (∃ S, blocks_slices S na ∧ (∀ N, member N S → received_accept_commit na N b v)))
    ∧ (∀ B V, ¬ (accepted_prepared na B V ∧ tot.lt b B ∧ V ≠ v))
    ∧ (∀ V, ¬ accepted_committed na b V)
    ∧ confirmed_prepared na b v then
    accepted_committed na b v := true
}

safety [intertwined_safe]
  ∀ (n1 n2 : node) (b1 b2 : ballot) (v1 v2 : value),
    intertwined n1 ∧ intertwined n2 ∧ confirmed_committed n1 b1 v1 ∧ confirmed_committed n2 b2 v2 → v1 = v2

#gen_spec
#gen_executable

local instance : SCP.Background (Fin 2) (Veil.MinQuorum (Fin 2)) := mkSCPBgFin 2
local instance (a : Fin 2) : Decidable (SCP.Background.well_behaved (nset := Veil.MinQuorum (Fin 2)) a) := isTrue trivial
local instance (a : Fin 2) : Decidable (SCP.Background.intertwined (nset := Veil.MinQuorum (Fin 2)) a) := isTrue trivial
local instance (a : Fin 2) : Decidable (SCP.Background.intact (nset := Veil.MinQuorum (Fin 2)) a) := isTrue trivial
local instance (a : Fin 2) (q : Veil.MinQuorum (Fin 2)) : Decidable (SCP.Background.member a q) := inferInstanceAs (Decidable (a ∈ q))
local instance (q : Veil.MinQuorum (Fin 2)) : Decidable (SCP.Background.is_quorum (node := Fin 2) q) := isTrue trivial
local instance (q : Veil.MinQuorum (Fin 2)) (a : Fin 2) : Decidable (SCP.Background.blocks_slices q a) := isFalse id

/--
trace: [veil.packed] auto-dispatched #model_check to PackedK (K=1) (34 bits)
---
info: ✅ No violation (explored 303 states)
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted
  { value := Fin 1, node := Fin 2, nset := Veil.MinQuorum (Fin 2), ballot := Fin 1 } {} (sequential := true)

/-- info: ✅ No violation (explored 303 states) -/
#guard_msgs in
#model_check compiled
  { value := Fin 1, node := Fin 2, nset := Veil.MinQuorum (Fin 2), ballot := Fin 1 } {} (sequential := true)

/-- info: ✅ No violation (explored 303 states) -/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted
  { value := Fin 1, node := Fin 2, nset := Veil.MinQuorum (Fin 2), ballot := Fin 1 } {} (sequential := true)

end SCPExecMC

-- 4g. [P0 #1] Non-zero `Inhabited.default` regression: unassigned `cfg 1` keeps `armed := true`
veil module NonZeroDefaultMC

@[veil_decl] structure Cfg where
  armed : Bool := true

function cfg : Fin 2 → Cfg
individual fired : Bool

#gen_state

after_init {
  -- Leave `cfg 1` unassigned so it inherits `Inhabited.default` (`armed := true`)
  cfg ⟨0, by decide⟩ := { armed := false }
  fired := false
}

action fire (i : Fin 2) {
  require (cfg i).armed
  fired := true
}

safety [never_fired] ¬ fired

#gen_spec

/--
trace: [veil.packed] auto-dispatched #model_check to PackedK (K=1) (3 bits)
---
error: ❌ Violation: safety_failure (violates: never_fired)
  State 0 (via init):
    cfg = {0 ↦ { armed := false }}
    fired = false
  State 1 (via fire(i=1)):
    cfg = {0 ↦ { armed := false }}
    fired = true
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted {} {} (sequential := true)

/--
error: ❌ Violation: safety_failure (violates: never_fired)
  State 0 (via init):
    cfg = {0 ↦ { armed := false }}
    fired = false
  State 1 (via fire(i=1)):
    cfg = {0 ↦ { armed := false }}
    fired = true
-/
#guard_msgs in
#model_check compiled {} {} (sequential := true)

/--
error: ❌ Violation: safety_failure (violates: never_fired)
  State 0 (via init):
    cfg = {0 ↦ { armed := false }}
    fired = false
  State 1 (via fire(i=1)):
    cfg = {0 ↦ { armed := false }}
    fired = true
-/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted {} {} (sequential := true)

end NonZeroDefaultMC

-- 4h. [P0 #2] `BitCodec.option` over flat struct auto-dispatches cleanly to `PackedK`
veil module OptionFlatPackedMC

@[veil_decl] structure FlatPkt where
  tag : Fin 4
  ok  : Bool

function slot : Fin 2 → Option FlatPkt

#gen_state

after_init {
  slot I := none
}

action put (i : Fin 2) (t : Fin 4) {
  require slot i = none
  slot i := some { tag := t, ok := true }
}

action drop (i : Fin 2) {
  require (slot i).isSome
  slot i := none
}

invariant [all_some_ok] ∀ i p, slot i = some p → p.ok

#gen_spec

/--
trace: [veil.packed] auto-dispatched #model_check to PackedK (K=1) (8 bits)
---
info: ✅ No violation (explored 25 states)
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted {} {} (sequential := true)

/-- info: ✅ No violation (explored 25 states) -/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted {} {} (sequential := true)

end OptionFlatPackedMC

-- 4i. [P0 #2] `Option RawPacket` (no `FinEncodable`) rolls back cleanly with ZERO `sorry` errors
public inductive RawPacket
  | p0
  | p1
deriving DecidableEq, Repr, Inhabited, Hashable, Lean.ToJson

veil module OptionRawFallbackMC

function slot : Fin 2 → Option RawPacket

#gen_state

after_init {
  slot I := none
}

action put (i : Fin 2) {
  require slot i = none
  slot i := some RawPacket.p0
}

invariant [never_p1] ∀ i, slot i ≠ some RawPacket.p1

#gen_spec

/-- info: ✅ No violation (explored 4 states) -/
#guard_msgs in
#model_check interpreted {} {} (sequential := true)

end OptionRawFallbackMC

-- 4j. [P0 #2 & P1 #5] `individual s : BitVecAsFinset (Fin 64)` (> 62b element) falls back with ZERO `sorry`
veil module WideIndividualFinsetFallbackMC

individual s : Veil.BitVecAsFinset (Fin 64)

#gen_state

after_init {
  s := Veil.BitVecAsFinset.empty
}

action add0 {
  s := s.insert ⟨0, by decide⟩
}

invariant [bounded] s.card ≤ 1

#gen_spec

/--
trace: [veil.packed] packed auto-dispatch falling back to generic engine: state type is unbounded or infeasible for packed layout; use generic engine
---
info: ✅ No violation (explored 2 states)
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted {} {} (sequential := true)

end WideIndividualFinsetFallbackMC

-- 4k. [P1 #5] `CanonicalField` auto-dispatches cleanly to `PackedK` via `(toDomain, toCodomain)`
veil module CanonicalFieldPackedMC

type node
relation r : node → Bool
function f : node → Fin 3

veil_set_field_representation relation Veil.CanonicalField
veil_set_field_representation function Veil.CanonicalField

#gen_state

after_init {
  r N := false
  f N := 0
}

action bump (n : node) {
  r n := true
  f n := if f n = 2 then 0 else f n + 1
}

invariant [safe] ∀ n, f n ≠ 0 → r n

#gen_spec

/--
trace: [veil.packed] auto-dispatched #model_check to PackedK (K=1) (6 bits)
---
info: ✅ No violation (explored 16 states)
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted { node := Fin 2 } {} (sequential := true)

/-- info: ✅ No violation (explored 16 states) -/
#guard_msgs in
set_option veil.modelChecker.packed false in
#model_check interpreted { node := Fin 2 } {} (sequential := true)

end CanonicalFieldPackedMC

-- 4l. [P1 #6] Macro hygiene (`mkFreshUserName` prevents `_veil_packed_*` collision on macro-expanded `#model_check`s)
veil module MacroHygieneMC

individual x : Fin 3

#gen_state

after_init { x := 0 }
action inc { require x < 2; x := x + 1 }
invariant x ≤ 2

#gen_spec

macro "double_packed_mc" : command => `(
  #model_check interpreted {} {} (sequential := true)
  #model_check interpreted {} {} (sequential := true)
)

/--
info: ✅ No violation (explored 3 states)
---
info: ✅ No violation (explored 3 states)
-/
#guard_msgs in
double_packed_mc

end MacroHygieneMC

-- 4m. [P1 #6] `assert`-bearing action falls back cleanly in `#model_check` and is rejected by default in `#veil_pack_model`
veil module AssertFallbackMC

individual x : Fin 3

#gen_state

after_init { x := 0 }

action guardedAssert {
  require x = 0
  assert x = 0
  x := 1
}

invariant true

#gen_spec

/--
trace: [veil.packed] packed auto-dispatch falling back to generic engine: model contains assertions in AssertFallbackMC.guardedAssert.ext; falling back to generic engine
---
info: ✅ No violation (explored 2 states)
-/
#guard_msgs in
set_option trace.veil.packed true in
#model_check interpreted {} {} (sequential := true)

end AssertFallbackMC

-- 5. Axiom audit on generated packed model defs for unmodified Veil modules
@[expose] public section
namespace VeilTest.PackedAxiomAudit

open Veil Veil.ModelChecker.Packed
open scoped Veil TwoPhaseCommit GermanCacheCoherence DiningPhilosophers AWSDnsRace BcastByz PaxosFirstOrderMC SCPExecMC NonZeroDefaultMC OptionFlatPackedMC

abbrev RMSt := TwoPhaseCommit.RMStateType_IndT
abbrev TMSt := TwoPhaseCommit.TMStateType_IndT
abbrev GCache := GermanCacheCoherence.CacheState_IndT
abbrev GMsg := GermanCacheCoherence.MsgCmd_IndT
abbrev DPc := DiningPhilosophers.pcLabel_IndT
abbrev AwsPc := AWSDnsRace.EnactorPC_IndT
abbrev BcastPc := BcastByz.PCState_IndT

/--
info: [veil_pack] derived AuditTpc3.instStateAccess : StateAccess ... PackedK (K=1) (16 bits)
---
info: [veil_pack_model] derived AuditTpc3 : PackedKModel (K=1) (16 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditTpc3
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

/--
info: [veil_pack] derived AuditGerman22.instStateAccess : StateAccess ... PackedK (K=1) (41 bits)
---
info: [veil_pack_model] derived AuditGerman22 : PackedKModel (K=1) (41 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditGerman22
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

/--
info: [veil_pack] derived AuditDining5.instStateAccess : StateAccess ... PackedK (K=1) (35 bits)
---
info: [veil_pack_model] derived AuditDining5 : PackedKModel (K=1) (35 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditDining5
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

/--
info: [veil_pack] derived AuditAwsBuggy.instStateAccess : StateAccess ... PackedK (K=1) (61 bits)
---
info: [veil_pack_model] derived AuditAwsBuggy : PackedKModel (K=1) (61 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditAwsBuggy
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

/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc3.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditTpc3.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc3.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditTpc3.checkInvPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman22.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditGerman22.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman22.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditGerman22.checkInvPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining5.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditDining5.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining5.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditDining5.checkInvPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditAwsBuggy.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditAwsBuggy.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditAwsBuggy.reconstructTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditAwsBuggy.reconstructTrace

/--
info: [veil_pack] derived AuditGerman55.instStateAccess : StateAccess ... PackedK (K=3) (138 bits)
---
info: [veil_pack_model] derived AuditGerman55 : PackedKModel (K=3) (138 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditGerman55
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

/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman55.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditGerman55.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman55.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditGerman55.checkInvPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman55.reconstructTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditGerman55.reconstructTrace

-- Wide-field (> 62b chunked), nested Finset (`BcastByz`), and arity-3/4 consensus (`PaxosFirstOrder`, `SCP`) axiom audits
/--
info: [veil_pack] derived AuditTpc32.instStateAccess : StateAccess ... PackedK (K=3) (132 bits)
---
info: [veil_pack_model] derived AuditTpc32 : PackedKModel (K=3) (132 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditTpc32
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

/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc32.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditTpc32.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc32.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditTpc32.checkInvPacked

/--
info: [veil_pack] derived AuditDining20.instStateAccess : StateAccess ... PackedK (K=3) (180 bits)
---
info: [veil_pack_model] derived AuditDining20 : PackedKModel (K=3) (180 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditDining20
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

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining20.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditDining20.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining20.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditDining20.checkInvPacked

/--
info: [veil_pack] derived AuditDining30.instStateAccess : StateAccess ... PackedK (K=5) (270 bits)
---
info: [veil_pack_model] derived AuditDining30 : PackedKModel (K=5) (270 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditDining30
  (label := DiningPhilosophers.State.Label)
  (dom := DiningPhilosophers.State.Label.toDomain (Fin 30) DPc)
  (cod := DiningPhilosophers.State.Label.toCodomain (Fin 30) DPc)
  (state := DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 30) DPc))
  (init := DiningPhilosophers.initializer.ext.extracted
             (DiningPhilosophers.Theory (Fin 30) DPc)
             (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 30) DPc))
             (Fin 30) DPc)
  (nextFold := DiningPhilosophers.NextAct.fold
                 (DiningPhilosophers.Theory (Fin 30) DPc)
                 (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 30) DPc))
                 (Fin 30) DPc)
  (inv := fun th st => DiningPhilosophers.ExclusiveAccess th st)

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining30.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditDining30.nextFoldPacked

/--
info: [veil_pack] derived AuditBcastByz4.instStateAccess : StateAccess ... PackedK (K=1) (36 bits)
---
info: [veil_pack_model] derived AuditBcastByz4 : PackedKModel (K=1) (36 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditBcastByz4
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

/-- info: 'VeilTest.PackedAxiomAudit.AuditBcastByz4.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditBcastByz4.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditBcastByz4.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditBcastByz4.checkInvPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditBcastByz4.reconstructTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditBcastByz4.reconstructTrace

/--
info: [veil_pack] derived AuditPaxosFol3.instStateAccess : StateAccess ... PackedK (K=1) (55 bits)
---
info: [veil_pack_model] derived AuditPaxosFol3 : PackedKModel (K=1) (55 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditPaxosFol3
  (label := PaxosFirstOrderMC.State.Label)
  (dom := PaxosFirstOrderMC.State.Label.toDomain (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2))
  (cod := PaxosFirstOrderMC.State.Label.toCodomain (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2))
  (state := PaxosFirstOrderMC.State (PaxosFirstOrderMC.FieldConcreteType (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2)))
  (init := PaxosFirstOrderMC.initializer.ext.extracted
             (PaxosFirstOrderMC.Theory (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2))
             (PaxosFirstOrderMC.State (PaxosFirstOrderMC.FieldConcreteType (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2)))
             (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2))
  (nextFold := PaxosFirstOrderMC.NextAct.fold
                 (PaxosFirstOrderMC.Theory (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2))
                 (PaxosFirstOrderMC.State (PaxosFirstOrderMC.FieldConcreteType (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2)))
                 (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2))
  (inv := fun th st => PaxosFirstOrderMC.coherence th st ∧ PaxosFirstOrderMC.unique_proposals th st ∧ PaxosFirstOrderMC.vote_proposal th st)

/-- info: 'VeilTest.PackedAxiomAudit.AuditPaxosFol3.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditPaxosFol3.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditPaxosFol3.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditPaxosFol3.checkInvPacked

section AuditSCP4
local instance : SCP.Background (Fin 4) (Veil.MinQuorum (Fin 4)) := mkSCPBgFin 4
local instance (a : Fin 4) : Decidable (SCP.Background.well_behaved (nset := Veil.MinQuorum (Fin 4)) a) := isTrue trivial
local instance (a : Fin 4) : Decidable (SCP.Background.intertwined (nset := Veil.MinQuorum (Fin 4)) a) := isTrue trivial
local instance (a : Fin 4) : Decidable (SCP.Background.intact (nset := Veil.MinQuorum (Fin 4)) a) := isTrue trivial
local instance (a : Fin 4) (q : Veil.MinQuorum (Fin 4)) : Decidable (SCP.Background.member a q) := inferInstanceAs (Decidable (a ∈ q))
local instance (q : Veil.MinQuorum (Fin 4)) : Decidable (SCP.Background.is_quorum (node := Fin 4) q) := isTrue trivial
local instance (q : Veil.MinQuorum (Fin 4)) (a : Fin 4) : Decidable (SCP.Background.blocks_slices q a) := isFalse id

/--
info: [veil_pack] derived AuditSCP4Wide.instStateAccess : StateAccess ... PackedK (K=7) (376 bits)
---
info: [veil_pack_model] derived AuditSCP4Wide : PackedKModel (K=7) (376 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditSCP4Wide
  (label := SCPExecMC.State.Label)
  (dom := SCPExecMC.State.Label.toDomain (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2))
  (cod := SCPExecMC.State.Label.toCodomain (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2))
  (state := SCPExecMC.State (SCPExecMC.FieldConcreteType (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2)))
  (init := SCPExecMC.initializer.ext.extracted
             (SCPExecMC.Theory (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2))
             (SCPExecMC.State (SCPExecMC.FieldConcreteType (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2)))
             (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2))
  (nextFold := SCPExecMC.NextAct.fold
                 (SCPExecMC.Theory (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2))
                 (SCPExecMC.State (SCPExecMC.FieldConcreteType (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2)))
                 (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2))
  (inv := fun th st => SCPExecMC.intertwined_safe th st)

/-- info: 'VeilTest.PackedAxiomAudit.AuditSCP4Wide.nextFoldPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditSCP4Wide.nextFoldPacked

/-- info: 'VeilTest.PackedAxiomAudit.AuditSCP4Wide.checkInvPacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuditSCP4Wide.checkInvPacked

-- Kernel-checked `LawfulStateAccess` instance synthesis & 3-axiom audit on wide K=7 `AuditSCP4Wide`
example : Veil.LawfulStateAccess
    (SCPExecMC.State.Label.toDomain (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2))
    (SCPExecMC.State.Label.toCodomain (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2))
    PackedK := inferInstance

/-- info: 'VeilTest.PackedAxiomAudit.AuditSCP4Wide.instStateAccess.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditSCP4Wide.instStateAccess.lawful

-- Kernel-checked `LawfulPackedKModel` + `PackedKRefinement` + `safety_of_packed` on wide K=7 `AuditSCP4Wide`
example : LawfulPackedKModel AuditSCP4Wide.Ctx := inferInstance

/-- info: 'VeilTest.PackedAxiomAudit.AuditSCP4Wide.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditSCP4Wide.instLawfulPackedModel

/-- info: 'VeilTest.PackedAxiomAudit.AuditSCP4Wide.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditSCP4Wide.refinement

/-- info: 'VeilTest.PackedAxiomAudit.AuditSCP4Wide.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditSCP4Wide.safety_of_packed
end AuditSCP4

-- Non-zero default & `Option FlatPkt` per-model audits
/--
info: [veil_pack] derived AuditNonZeroDefault.instStateAccess : StateAccess ... PackedK (K=1) (3 bits)
---
info: [veil_pack_model] derived AuditNonZeroDefault : PackedKModel (K=1) (3 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditNonZeroDefault
  (label := NonZeroDefaultMC.State.Label)
  (dom := NonZeroDefaultMC.State.Label.toDomain)
  (cod := NonZeroDefaultMC.State.Label.toCodomain)
  (state := NonZeroDefaultMC.State NonZeroDefaultMC.FieldConcreteType)
  (init := NonZeroDefaultMC.initializer.ext.extracted
             NonZeroDefaultMC.Theory
             (NonZeroDefaultMC.State NonZeroDefaultMC.FieldConcreteType))
  (nextFold := NonZeroDefaultMC.NextAct.fold
                 NonZeroDefaultMC.Theory
                 (NonZeroDefaultMC.State NonZeroDefaultMC.FieldConcreteType))
  (inv := fun th st => NonZeroDefaultMC.never_fired th st)

/--
info: [veil_pack] derived AuditOptionFlat.instStateAccess : StateAccess ... PackedK (K=1) (8 bits)
---
info: [veil_pack_model] derived AuditOptionFlat : PackedKModel (K=1) (8 bits, kernel-checked)
-/
#guard_msgs in
#veil_pack_model AuditOptionFlat
  (label := OptionFlatPackedMC.State.Label)
  (dom := OptionFlatPackedMC.State.Label.toDomain)
  (cod := OptionFlatPackedMC.State.Label.toCodomain)
  (state := OptionFlatPackedMC.State OptionFlatPackedMC.FieldConcreteType)
  (init := OptionFlatPackedMC.initializer.ext.extracted
             OptionFlatPackedMC.Theory
             (OptionFlatPackedMC.State OptionFlatPackedMC.FieldConcreteType))
  (nextFold := OptionFlatPackedMC.NextAct.fold
                 OptionFlatPackedMC.Theory
                 (OptionFlatPackedMC.State OptionFlatPackedMC.FieldConcreteType))
  (inv := fun th st => OptionFlatPackedMC.all_some_ok th st)

-- 6. Kernel-checked `LawfulStateAccess` instance & 3-axiom verification on Tpc3, German22, Dining5, PaxosFirstOrder, Tpc32, Dining30
example : Veil.LawfulStateAccess
    (TwoPhaseCommit.State.Label.toDomain (Fin 3) RMSt TMSt)
    (TwoPhaseCommit.State.Label.toCodomain (Fin 3) RMSt TMSt)
    PackedK := inferInstance

example : Veil.LawfulStateAccess
    (GermanCacheCoherence.State.Label.toDomain GCache GMsg (Fin 2) (Fin 2))
    (GermanCacheCoherence.State.Label.toCodomain GCache GMsg (Fin 2) (Fin 2))
    PackedK := inferInstance

example : Veil.LawfulStateAccess
    (DiningPhilosophers.State.Label.toDomain (Fin 5) DPc)
    (DiningPhilosophers.State.Label.toCodomain (Fin 5) DPc)
    PackedK := inferInstance

example : Veil.LawfulStateAccess
    (PaxosFirstOrderMC.State.Label.toDomain (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2))
    (PaxosFirstOrderMC.State.Label.toCodomain (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2))
    PackedK := inferInstance

example : Veil.LawfulStateAccess
    (TwoPhaseCommit.State.Label.toDomain (Fin 32) RMSt TMSt)
    (TwoPhaseCommit.State.Label.toCodomain (Fin 32) RMSt TMSt)
    PackedK := inferInstance

example : Veil.LawfulStateAccess
    (DiningPhilosophers.State.Label.toDomain (Fin 30) DPc)
    (DiningPhilosophers.State.Label.toCodomain (Fin 30) DPc)
    PackedK := inferInstance

/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc3.instStateAccess.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditTpc3.instStateAccess.lawful

/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman22.instStateAccess.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditGerman22.instStateAccess.lawful

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining5.instStateAccess.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining5.instStateAccess.lawful

/-- info: 'VeilTest.PackedAxiomAudit.AuditPaxosFol3.instStateAccess.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditPaxosFol3.instStateAccess.lawful

/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc32.instStateAccess.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditTpc32.instStateAccess.lawful

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining30.instStateAccess.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining30.instStateAccess.lawful

-- 6b. Per-model kernel-checked `LawfulPackedKModel` + `PackedKRefinement` + `safety_of_packed`
--     (binding exact emitted `PackedKModel` to exact Veil `EnumerableTransitionSystem`, strictly 3 axioms)
example : LawfulPackedKModel AuditTpc3.Ctx := inferInstance
example : LawfulPackedKModel AuditGerman22.Ctx := inferInstance
example : LawfulPackedKModel AuditDining5.Ctx := inferInstance
example : LawfulPackedKModel AuditAwsBuggy.Ctx := inferInstance
example : LawfulPackedKModel AuditGerman55.Ctx := inferInstance
example : LawfulPackedKModel AuditTpc32.Ctx := inferInstance
example : LawfulPackedKModel AuditDining20.Ctx := inferInstance
example : LawfulPackedKModel AuditDining30.Ctx := inferInstance
example : LawfulPackedKModel AuditBcastByz4.Ctx := inferInstance
example : LawfulPackedKModel AuditPaxosFol3.Ctx := inferInstance
example : LawfulPackedKModel AuditNonZeroDefault.Ctx := inferInstance
example : LawfulPackedKModel AuditOptionFlat.Ctx := inferInstance

/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc3.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditTpc3.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc3.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditTpc3.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc3.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditTpc3.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman22.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditGerman22.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman22.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditGerman22.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman22.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditGerman22.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining5.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining5.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditDining5.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining5.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditDining5.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining5.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditAwsBuggy.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditAwsBuggy.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditAwsBuggy.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditAwsBuggy.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditAwsBuggy.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditAwsBuggy.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman55.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditGerman55.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman55.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditGerman55.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditGerman55.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditGerman55.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc32.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditTpc32.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc32.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditTpc32.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditTpc32.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditTpc32.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining20.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining20.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditDining20.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining20.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditDining20.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining20.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditDining30.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining30.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditDining30.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining30.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditDining30.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditDining30.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditBcastByz4.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditBcastByz4.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditBcastByz4.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditBcastByz4.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditBcastByz4.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditBcastByz4.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditPaxosFol3.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditPaxosFol3.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditPaxosFol3.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditPaxosFol3.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditPaxosFol3.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditPaxosFol3.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditNonZeroDefault.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditNonZeroDefault.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditNonZeroDefault.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditNonZeroDefault.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditNonZeroDefault.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditNonZeroDefault.safety_of_packed

/-- info: 'VeilTest.PackedAxiomAudit.AuditOptionFlat.instLawfulPackedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditOptionFlat.instLawfulPackedModel
/-- info: 'VeilTest.PackedAxiomAudit.AuditOptionFlat.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditOptionFlat.refinement
/-- info: 'VeilTest.PackedAxiomAudit.AuditOptionFlat.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AuditOptionFlat.safety_of_packed

-- 7. End-to-end soundness theorem chain & `FlatPackedKSet` / `BitCodec.option` 3-axiom audits
/-- info: 'Veil.ModelChecker.Packed.BitCodec.option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Veil.ModelChecker.Packed.BitCodec.option

/-- info: 'Veil.ModelChecker.Packed.FlatPackedKSet.contains_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Veil.ModelChecker.Packed.FlatPackedKSet.contains_empty

/-- info: 'Veil.ModelChecker.Packed.FlatPackedKSet.contains_insert_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Veil.ModelChecker.Packed.FlatPackedKSet.contains_insert_self

/-- info: 'Veil.ModelChecker.Packed.FlatPackedKSet.contains_insert_of_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Veil.ModelChecker.Packed.FlatPackedKSet.contains_insert_of_contains

/-- info: 'Veil.ModelChecker.Packed.runPackedKSeq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Veil.ModelChecker.Packed.runPackedKSeq_sound

/-- info: 'Veil.ModelChecker.Packed.PackedKRefinement.safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Veil.ModelChecker.Packed.PackedKRefinement.safety_of_packed

-- 7b. Concrete non-vacuous 2-state instantiation of `LawfulPackedKModel` + `PackedKRefinement.safety_of_packed`
section NonVacuityRefinement
structure TwoStatePackedCtx where

instance : PackedKModel TwoStatePackedCtx where
  numWords := 1
  initStates _ := #[⟨#[0]⟩]
  checkInv _ p := p.getWord 0 < 2
  checkTerm _ _ := true
  expand emit _ p acc := if p.getWord 0 == 0 then emit acc ⟨#[1]⟩ else acc

instance : LawfulPackedKModel TwoStatePackedCtx where
  init_words_size _ p hp := by
    simp only [PackedKModel.initStates, List.toList_toArray, List.mem_singleton] at hp
    subst hp; rfl
  step_words_size _ p p' _ hp' := by
    simp only [PackedKModel.expand] at hp'
    split at hp'
    · simp only [Array.push, List.toList_toArray, List.concat_eq_append, List.nil_append,
        List.mem_singleton] at hp'
      subst hp'; rfl
    · simp at hp'
  expand_eq_foldl emit _ p acc := by
    simp only [PackedKModel.expand]
    split <;> rfl

abbrev twoStateRelSys : Veil.RelationalTransitionSystem Unit (Fin 3) Unit :=
  ⟨⟨⟩, fun _ => True, fun _ s => s = ⟨0, by decide⟩,
   fun _ s _ s' => s = ⟨0, by decide⟩ ∧ s' = ⟨1, by decide⟩⟩

theorem twoState_reach0 : twoStateRelSys.reachable () ⟨0, by decide⟩ :=
  Veil.RelationalTransitionSystem.reachable.init (⟨0, by decide⟩ : Fin 3) trivial rfl

theorem twoState_reach1 : twoStateRelSys.reachable () ⟨1, by decide⟩ :=
  Veil.RelationalTransitionSystem.reachable.step (⟨0, by decide⟩ : Fin 3) (⟨1, by decide⟩ : Fin 3)
    twoState_reach0 ⟨(), rfl, rfl⟩

theorem twoState_inv_nontrivial : ¬ (∀ s : Fin 3, s.val < 2) := fun h => by
  have h2 := h ⟨2, by decide⟩
  exact absurd h2 (by decide)

def twoStateRefinement :
    PackedKRefinement twoStateRelSys () TwoStatePackedCtx.mk (fun s => s.val < 2) where
  encode s := ⟨#[s.val]⟩
  init_ok s hs := by
    dsimp [twoStateRelSys] at hs
    subst hs; simp [PackedKModel.initStates]
  step_ok s s' hnext := by
    rcases hnext with ⟨_, h0, h1⟩
    subst h0; subst h1
    simp [PackedKModel.expand, PackedK.getWord]
  inv_ok s hinv := by
    rcases s with ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact Nat.zero_lt_succ 1
    | 1, _ => exact Nat.lt_succ_self 1
    | 2, _ => simp [PackedKModel.checkInv, PackedK.getWord] at hinv

private theorem twoState_usize_and_3 (u : UInt64) : (u.toUSize &&& 3).toNat = u.toNat % 4 := by
  have hbits := System.Platform.numBits_eq
  have h4 : 4 < USize.size := by rw [USize.size]; rcases hbits with h | h <;> simp [h]
  rw [USize.toNat_and, USize.toNat_ofNat_of_lt (by omega : 3 < USize.size),
      UInt64.toUSize, USize.toNat_ofNat',
      show (3 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hdvd : 4 ∣ 2 ^ System.Platform.numBits := by
    rcases hbits with h | h <;> rw [h] <;> decide
  exact Nat.mod_mod_of_dvd u.toNat hdvd

theorem twoStateRefinement_safety_of_packed :
    ∀ s, twoStateRelSys.reachable () s → s.val < 2 := by
  have hpow : 4 < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hbits : 4 < USize.size := by rw [USize.size]; exact hpow
  have h1toNat : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt (by omega : 1 < USize.size)
  have h3toNat : (3 : USize).toNat = 3 := USize.toNat_ofNat_of_lt (by omega : 3 < USize.size)
  have h3mod : 3 % 2 ^ System.Platform.numBits = 3 := Nat.mod_eq_of_lt (by omega)
  have hhash0 : (hashSlice #[0] 0 1).toUSize &&& 3 = 0 := by
    have hv : hashSlice #[0] 0 1 = mix64 (0x9e3779b97f4a7c15 ^^^ (0 + 0x9e3779b97f4a7c15)) := by
      unfold hashSlice; simp [Array.uget]
    apply USize.toNat_inj.mp; rw [hv, twoState_usize_and_3, USize.toNat_zero]; decide
  have hhash1 : (hashSlice #[1] 0 1).toUSize &&& 3 = 0 := by
    have hv : hashSlice #[1] 0 1 = mix64 (0x9e3779b97f4a7c15 ^^^ (1 + 0x9e3779b97f4a7c15)) := by
      unfold hashSlice; simp [Array.uget]
    apply USize.toNat_inj.mp; rw [hv, twoState_usize_and_3, USize.toNat_zero]; decide
  have h0mul1 : (0 : USize) * 1 = 0 := by
    apply USize.toNat_inj.mp; simp
  let s0 : FlatPackedKSet :=
    { k := 1, kUS := 1, slots := #[0, 0, 0, 0], mask := 3, count := 0,
      hk := by decide, hcap := by simp [h3toNat], hsz := by simpa using hbits }
  let s1 : FlatPackedKSet :=
    { k := 1, kUS := 1, slots := #[1, 0, 0, 0], mask := 3, count := 1,
      hk := by decide, hcap := by simp [h3toNat], hsz := by simpa using hbits }
  let s2 : FlatPackedKSet :=
    { k := 1, kUS := 1, slots := #[1, 2, 0, 0], mask := 3, count := 2,
      hk := by decide, hcap := by simp [h3toNat], hsz := by simpa using hbits }
  have hempty : FlatPackedKSet.empty 1 2 = s0 := by
    unfold FlatPackedKSet.empty
    simp [s0, h3mod, hbits, Nat.toUSize]
    exact ⟨rfl, rfl⟩
  have hstep0 :
      emitSeqK (SeqKState.mk s0 #[] TwoStatePackedCtx.mk 1 0 false false #[] true false) ⟨#[0]⟩ =
        SeqKState.mk s1 #[0] TwoStatePackedCtx.mk 1 0 false false #[] true false := by
    simp [s0, s1, emitSeqK, FlatPackedKSet.containsSliceH, FlatPackedKSet.containsAux,
      FlatPackedKSet.insertSliceH, FlatPackedKSet.insertSliceHNoGrow,
      FlatPackedKSet.probeInsertAux, PackedKModel.checkInv, PackedK.getWord,
      pushSlice, Array.uget, Array.uset, h3toNat, hhash0, h0mul1]
  have hstep1 :
      emitSeqK (SeqKState.mk s1 #[] TwoStatePackedCtx.mk 1 0 false false #[] true false) ⟨#[1]⟩ =
        SeqKState.mk s2 #[1] TwoStatePackedCtx.mk 1 0 false false #[] true false := by
    simp [s1, s2, emitSeqK, FlatPackedKSet.containsSliceH, FlatPackedKSet.containsAux,
      FlatPackedKSet.insertSliceH, FlatPackedKSet.insertSliceHNoGrow,
      FlatPackedKSet.probeInsertAux, PackedKModel.checkInv, PackedK.getWord,
      pushSlice, Array.uget, Array.uset, h1toNat, h3toNat, hhash1, h0mul1]
  have hcp0 : copySlice (Array.replicate 1 0) #[0] 0 1 = #[0] := by
    simp [copySlice, Array.uget, Array.uset]
  have hcp1 : copySlice #[0] #[1] 0 1 = #[1] := by
    simp [copySlice, Array.uget, Array.uset]
  have hrun : (runPackedKSeq TwoStatePackedCtx.mk 0 2 4).safe = true ∧
      (runPackedKSeq TwoStatePackedCtx.mk 0 2 4).capped = false ∧
      (runPackedKSeq TwoStatePackedCtx.mk 0 2 4).states = 2 := by
    have hnotge1 : ¬ ((1 : Nat) ≥ USize.size) := by omega
    have hnotge0 : ¬ ((0 : Nat) ≥ USize.size) := by omega
    have hsh0 : (#[] : Array Nat).shrink 0 = #[] := Array.eq_empty_of_size_eq_zero (by simp)
    have hsh1 : (#[0] : Array Nat).shrink 0 = #[] := Array.eq_empty_of_size_eq_zero (by simp)
    unfold runPackedKSeq
    simp only [PackedKModel.numWords, Nat.max_self, hnotge1, ↓reduceIte,
      show (1 : Nat).toUSize = 1 from rfl, hempty, show s0.k = 1 from rfl,
      bne_self_eq_false, Bool.false_eq_true, PackedKModel.initStates,
      Array.mkEmpty_eq, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, hstep0]
    unfold bfsSeqK
    simp only [List.size_toArray, List.length_cons, List.length_nil, hnotge1,
      show 1 % 1 = 0 by decide, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show 1 / 1 = 1 by decide, show (1 == 0) = false by decide,
      hsh0, expandLevelSeqK, hcp0, PackedKModel.checkTerm, PackedKModel.expand,
      show (PackedK.getWord ⟨#[0]⟩ 0 == 0) = true by simp [PackedK.getWord, Array.uget],
      hstep1, Bool.not_true, Bool.false_and]
    unfold bfsSeqK
    simp only [List.size_toArray, List.length_cons, List.length_nil, hnotge1,
      show 1 % 1 = 0 by decide, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show 1 / 1 = 1 by decide, show (1 == 0) = false by decide,
      hsh1, expandLevelSeqK, hcp1, PackedKModel.checkTerm, PackedKModel.expand,
      show (PackedK.getWord ⟨#[1]⟩ 0 == 0) = false by simp [PackedK.getWord, Array.uget],
      Bool.not_true, Bool.false_and]
    unfold bfsSeqK
    simp [s2, hnotge0]
  exact twoStateRefinement.safety_of_packed 0 2 4 hrun.1 hrun.2.1

/-- info: 'VeilTest.PackedAxiomAudit.twoStateRefinement_safety_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoStateRefinement_safety_of_packed
end NonVacuityRefinement

-- 8. [P0 #3] `res.capped`, `maxLevels` exhaustion, `cancelToken`, and `thresholdToParallel` contracts
meta section EngineContracts
structure ChainCtx where
  bound : Nat

instance : PackedKModel ChainCtx where
  numWords := 1
  initStates _ := #[⟨#[0]⟩]
  checkInv _ _ := true
  checkTerm _ _ := true
  expand emit ctx p acc :=
    let x := (p.getWord 0).toNat
    let acc := if x + 1 < ctx.bound then emit acc ⟨#[x + 1]⟩ else acc
    if x + 2 < ctx.bound then emit acc ⟨#[x + 2]⟩ else acc

/-- info: engine contracts OK (capped=true, maxLevels=capped, cancelled=true, seq=40, promoted=40, directSeq=40, directCancel=true) -/
#guard_msgs in
#eval show IO Unit from do
  let ctx : ChainCtx := ⟨40⟩
  -- 1. Hitting `maxStates` sets `capped = true` and maps to `.earlyTermination (.reachedStateBound _)`
  let rCap := runPackedKSeq ctx (maxStates := 5)
  unless rCap.safe && rCap.capped do
    throw <| IO.userError s!"expected safe=true capped=true on maxStates=5, got safe={rCap.safe} capped={rCap.capped}"
  match packedResultToNoViolation (ρ := Unit) (σ := Unit) (κ := Unit) rCap with
  | .noViolationFound _ (.earlyTermination (.reachedStateBound _)) => pure ()
  | _ => throw <| IO.userError "packedResultToNoViolation returned exploredAllReachableStates on capped result!"
  -- 2. Exhausting `maxLevels` on non-empty frontier MUST set `capped = true` (NEVER false-safe!)
  let rLvl := runPackedKSeq ctx (maxStates := 0) (maxLevels := 2)
  unless rLvl.safe && rLvl.capped do
    throw <| IO.userError s!"expected safe=true capped=true on maxLevels=2, got safe={rLvl.safe} capped={rLvl.capped}"
  -- 3. Cancellation via `shouldStop` returns `cancelled = true` and maps to `.cancelled`
  let tok ← IO.CancelToken.new
  tok.set
  let rCan ← runPackedKIO ctx 0 (some { numSubTasks := 4, thresholdToParallel := 1 }) tok.isSet
  unless rCan.cancelled do
    throw <| IO.userError "expected cancelled=true when cancelToken is set"
  match packedResultToNoViolation (ρ := Unit) (σ := Unit) (κ := Unit) rCan with
  | .cancelled => pure ()
  | _ => throw <| IO.userError "packedResultToNoViolation did not return .cancelled"
  -- 4. `thresholdToParallel`: stay sequential when below threshold, promote to parallel when crossed
  let rSeq ← runPackedKIO ctx 0 (some { numSubTasks := 8, thresholdToParallel := 1000 })
  let rPar ← runPackedKIO ctx 0 (some { numSubTasks := 8, thresholdToParallel := 2 })
  unless rSeq.safe && !rSeq.capped && rSeq.states == 40 do
    throw <| IO.userError s!"seq below threshold failed: safe={rSeq.safe} capped={rSeq.capped} states={rSeq.states}"
  unless rPar.safe && !rPar.capped && rPar.states == 40 do
    throw <| IO.userError s!"par promotion failed: safe={rPar.safe} capped={rPar.capped} states={rPar.states}"
  -- 5. Single-threaded `runPackedKForModelCheck` (`parallelCfg := none`) executes pure `runPackedKSeq` directly
  let tokFresh ← IO.CancelToken.new
  let emptyParams : Veil.ModelChecker.SearchParameters Unit Unit :=
    { invariants := [], earlyTerminationConditions := [] }
  let emptyPick : Unit → Veil.ModelChecker.PickSource Unit Unit := fun _ =>
    { initStates := [], tr := fun _ => ⟨[], []⟩ }
  let directStates ← runPackedKForModelCheck () ctx (fun _ => ()) (fun _ => ⟨#[0]⟩)
    (fun _ _ _ => some ()) emptyPick emptyParams none 0 tokFresh fun
    | .noViolationFound n .exploredAllReachableStates => pure n
    | _ => throw <| IO.userError "direct sequential runPackedKForModelCheck did not return exploredAllReachableStates"
  let directCancelled ← runPackedKForModelCheck () ctx (fun _ => ()) (fun _ => ⟨#[0]⟩)
    (fun _ _ _ => some ()) emptyPick emptyParams none 0 tok fun
    | .cancelled => pure true
    | _ => throw <| IO.userError "cancelled sequential runPackedKForModelCheck did not return .cancelled"
  IO.println s!"engine contracts OK (capped={rCap.capped}, maxLevels=capped, cancelled={rCan.cancelled}, seq={rSeq.states}, promoted={rPar.states}, directSeq={directStates}, directCancel={directCancelled})"
end EngineContracts

-- Verify `#veil_pack_model` rejects assertion-bearing models by default (`rejectAssertions := true`)
/--
info: [veil_pack] derived RejectAssertAudit.instStateAccess : StateAccess ... PackedK (K=1) (2 bits)
---
error: model contains assertions in AssertFallbackMC.guardedAssert.ext; falling back to generic engine
-/
#guard_msgs in
#veil_pack_model RejectAssertAudit
  (label := AssertFallbackMC.State.Label)
  (dom := AssertFallbackMC.State.Label.toDomain)
  (cod := AssertFallbackMC.State.Label.toCodomain)
  (state := AssertFallbackMC.State AssertFallbackMC.FieldConcreteType)
  (init := AssertFallbackMC.initializer.ext.extracted
             AssertFallbackMC.Theory
             (AssertFallbackMC.State AssertFallbackMC.FieldConcreteType))
  (nextFold := AssertFallbackMC.NextAct.fold
                 AssertFallbackMC.Theory
                 (AssertFallbackMC.State AssertFallbackMC.FieldConcreteType))
  (inv := fun _ _ => True)

end VeilTest.PackedAxiomAudit
end

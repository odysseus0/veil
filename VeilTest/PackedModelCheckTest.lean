module

public import Veil
public meta import Veil.Core.Tools.ModelChecker.Packed.Bridge
public import Examples.TLA.TwoPhaseCommit
public import Examples.TLA.German
public import Examples.LivenessMC.TLAPlus.DiningPhilosophers
public import Examples.AWS.AWSBuggy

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

-- 5. Axiom audit on generated packed model defs for unmodified Veil modules
@[expose] public section
namespace VeilTest.PackedAxiomAudit

open Veil Veil.ModelChecker.Packed
open scoped Veil TwoPhaseCommit GermanCacheCoherence DiningPhilosophers AWSDnsRace

abbrev RMSt := TwoPhaseCommit.RMStateType_IndT
abbrev TMSt := TwoPhaseCommit.TMStateType_IndT
abbrev GCache := GermanCacheCoherence.CacheState_IndT
abbrev GMsg := GermanCacheCoherence.MsgCmd_IndT
abbrev DPc := DiningPhilosophers.pcLabel_IndT
abbrev AwsPc := AWSDnsRace.EnactorPC_IndT

/--
info: [veil_pack] derived AuditTpc3.instStateAccess : StateAccess ... Packed1 (16 bits)
---
info: [veil_pack_model] derived AuditTpc3 : Packed1Model (16 bits, kernel-checked)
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
info: [veil_pack] derived AuditGerman22.instStateAccess : StateAccess ... Packed1 (41 bits)
---
info: [veil_pack_model] derived AuditGerman22 : Packed1Model (41 bits, kernel-checked)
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
info: [veil_pack] derived AuditDining5.instStateAccess : StateAccess ... Packed1 (35 bits)
---
info: [veil_pack_model] derived AuditDining5 : Packed1Model (35 bits, kernel-checked)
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
info: [veil_pack] derived AuditAwsBuggy.instStateAccess : StateAccess ... Packed1 (61 bits)
---
info: [veil_pack_model] derived AuditAwsBuggy : Packed1Model (61 bits, kernel-checked)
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

end VeilTest.PackedAxiomAudit
end

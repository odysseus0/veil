import Std.Tactic.BVDecide
import Veil.Core.Tools.ModelChecker.Packed.Word

/-!
# `bv_decide` Smoke Test for Packed `UInt64` Transition & Invariant Equivalence

Tests whether Lean 4.36's `bv_decide` (SAT + LRAT) automatically proves:
1. Bit-op transition `packedRMPrepare` matches field-level read/write semantics for all 64-bit `w`.
2. O(1) SWAR invariant `checkTCConsistency` matches the explicit `∀ r1 r2 : Fin 8` quantifier spec.
Also prints the exact axioms used by `bv_decide`.
-/

namespace VeilTest.PackedBvDecideSmoke

open Veil.ModelChecker.Packed

/-- Read `rmState(r)` (2 bits at `2*r`). -/
@[inline] def getRmState (w : UInt64) (r : UInt64) : UInt64 :=
  (w >>> (r * 2)) &&& 3

/-- Read `msgPrepared(r)` (1 bit at `24 + r`). -/
@[inline] def getMsgPrepared (w : UInt64) (r : UInt64) : Bool :=
  ((w >>> (24 + r)) &&& 1) != 0

/-- Packed `RMPrepare(r)`: when `rmState(r) == 0`, set `rmState(r) := 1` and `msgPrepared(r) := true`. -/
@[inline] def packedRMPrepare (w : UInt64) (r : UInt64) : UInt64 :=
  w ||| (1 <<< (r * 2)) ||| (1 <<< (24 + r))

/-- Field-level `setSlice` / `setBit` spec of `RMPrepare(r)`. -/
@[inline] def specRMPrepare (w : UInt64) (r : UInt64) : UInt64 :=
  setBit (setSlice w (r * 2) 3 1) (24 + r) true

/-- 1. Transition equivalence: fast OR-only `packedRMPrepare` equals general `setSlice`/`setBit`
    whenever `rmState(r) == 0` (the action's `require` guard) and `r < 8`. -/
theorem rmPrepare_equiv (w r : UInt64)
    (hr : r < 8) (hguard : getRmState w r = 0) :
    packedRMPrepare w r = specRMPrepare w r := by
  unfold packedRMPrepare specRMPrepare getRmState setSlice setBit at *
  bv_decide

/-- 2. O(1) SWAR `TCConsistency` equals checking every pair of RMs `0..7`. -/
@[inline] def swarTCConsistency (w : UInt64) : Bool :=
  let hi := w >>> 1
  let hasCommitted := ((hi &&& (~~~w)) &&& 0x5555) != 0
  let hasAborted   := ((hi &&& w) &&& 0x5555) != 0
  !(hasCommitted && hasAborted)

def hasVal (w val : UInt64) : Bool :=
  (getRmState w 0 == val) || (getRmState w 1 == val) ||
  (getRmState w 2 == val) || (getRmState w 3 == val) ||
  (getRmState w 4 == val) || (getRmState w 5 == val) ||
  (getRmState w 6 == val) || (getRmState w 7 == val)

theorem tcConsistency_swar_equiv (w : UInt64) :
    swarTCConsistency w = !(hasVal w 2 && hasVal w 3) := by
  unfold swarTCConsistency hasVal getRmState
  simp only [bne]
  bv_decide

#print axioms rmPrepare_equiv
#print axioms tcConsistency_swar_equiv

end VeilTest.PackedBvDecideSmoke

module

public import Veil.Frontend.DSL.State.Types
public import Veil.Util.ValueDisplay

@[expose] public section

/-!
# Finite subsets as bit vectors

`Veil.BitVecAsFinset α` stores a subset of the finitely encodable type `α` as a bit vector of
width `FinEncodable.card α`: bit `FinEncodable.equiv a` is set iff `a` is in the set.
Membership is a bit test, and `Repr` shows the elements as `{a, b}`. It is a field
representation for relations (`veil_set_field_representation relation Veil.BitVecAsFinset`,
instances in `Concrete.lean`) and the carrier of `Quorum`, `MinQuorum` and `ByzNSet`
(`Veil/Frontend/Std.lean`).
-/

open Veil

/-! ## `BitVec` -/

/-- Number of set bits. -/
def BitVec.popCount (bv : BitVec n) : Nat := bv.cpopNatRec n 0

/-- `x.getLsbD i` with `Nat.testBit` unfolded. `Nat.testBit` is an ordinary function of `Init`, so
`x[i]` and `x.getLsbD i` compile to a call into the runtime library for every test; the shift, mask
and comparison here are compiler primitives that the C backend inlines. -/
@[inline] def BitVec.getLsbInline (x : BitVec w) (i : Nat) : Bool := 1 &&& (x.toNat >>> i) != 0

@[simp] theorem BitVec.getLsbInline_eq_getLsbD (x : BitVec w) (i : Nat) :
    x.getLsbInline i = x.getLsbD i := rfl

theorem BitVec.shiftLeft_one_lt_two_pow {i w : Nat} (hi : i < w) :
    1 <<< i < 2 ^ w := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) hi

theorem BitVec.or_shiftLeft_one_lt_two_pow {x i w : Nat} (hx : x < 2 ^ w) (hi : i < w) :
    x ||| (1 <<< i) < 2 ^ w :=
  Nat.or_lt_two_pow hx (BitVec.shiftLeft_one_lt_two_pow hi)

theorem BitVec.clearBit_lt_two_pow {x i w : Nat} (hx : x < 2 ^ w) (hi : i < w) :
    (x ||| (1 <<< i)) ^^^ (1 <<< i) < 2 ^ w :=
  Nat.xor_lt_two_pow (BitVec.or_shiftLeft_one_lt_two_pow hx hi) (BitVec.shiftLeft_one_lt_two_pow hi)

private theorem nat_toUInt64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    n.toUInt64.toNat = n := by
  simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem two_pow_le_two_pow_64 {w : Nat} (hw : w ≤ 63) : 2 ^ w < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by omega)

private theorem uint64_shiftLeft_one_toNat {i : Nat} (hi : i < 64) :
    ((1 : UInt64) <<< i.toUInt64).toNat = 1 <<< i := by
  have hi64 : i < 2 ^ 64 := Nat.lt_trans hi (by decide)
  rw [UInt64.toNat_shiftLeft, nat_toUInt64_toNat_of_lt hi64, Nat.mod_eq_of_lt hi]
  simp only [UInt64.toNat_one]
  exact Nat.mod_eq_of_lt (BitVec.shiftLeft_one_lt_two_pow hi)

private theorem uint64_setBit_toNat {w : Nat} (hw : w ≤ 63) (x : BitVec w) (i : Fin w) :
    (x.toNat.toUInt64 ||| ((1 : UInt64) <<< i.val.toUInt64)).toNat = x.toNat ||| (1 <<< i.val) := by
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (two_pow_le_two_pow_64 hw)
  have hi64 : i.val < 64 := Nat.lt_of_lt_of_le i.isLt (by omega)
  rw [UInt64.toNat_or, nat_toUInt64_toNat_of_lt hx64, uint64_shiftLeft_one_toNat hi64]

private theorem uint64_clearBit_toNat {w : Nat} (hw : w ≤ 63) (x : BitVec w) (i : Fin w) :
    let bit : UInt64 := (1 : UInt64) <<< i.val.toUInt64
    ((x.toNat.toUInt64 ||| bit) ^^^ bit).toNat =
      (x.toNat ||| (1 <<< i.val)) ^^^ (1 <<< i.val) := by
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (two_pow_le_two_pow_64 hw)
  have hi64 : i.val < 64 := Nat.lt_of_lt_of_le i.isLt (by omega)
  simp only [UInt64.toNat_xor, UInt64.toNat_or, nat_toUInt64_toNat_of_lt hx64,
    uint64_shiftLeft_one_toNat hi64]

/-- Test bit `i : Fin w` using unboxed `UInt64` shift+mask when `w ≤ 63`, avoiding `lean_nat_shiftr`. -/
@[inline] def BitVec.getBitInline {w : Nat} (x : BitVec w) (i : Fin w) : Bool :=
  if w ≤ 63 then
    ((x.toNat.toUInt64 >>> i.val.toUInt64) &&& 1) != 0
  else
    1 &&& (x.toNat >>> i.val) != 0

@[simp] theorem BitVec.getBitInline_eq_getLsbD {w : Nat} (x : BitVec w) (i : Fin w) :
    x.getBitInline i = x.getLsbD i.val := by
  rw [← BitVec.getLsbInline_eq_getLsbD]
  unfold BitVec.getBitInline BitVec.getLsbInline
  split
  · rename_i hw
    have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (two_pow_le_two_pow_64 hw)
    have hi64 : i.val < 64 := Nat.lt_of_lt_of_le i.isLt (by omega)
    have hi264 : i.val < 2 ^ 64 := Nat.lt_trans hi64 (by decide)
    have hshift : ((x.toNat.toUInt64 >>> i.val.toUInt64) &&& 1).toNat = 1 &&& (x.toNat >>> i.val) := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, nat_toUInt64_toNat_of_lt hx64,
        nat_toUInt64_toNat_of_lt hi264, Nat.mod_eq_of_lt hi64, UInt64.toNat_one, Nat.and_comm]
    cases h : ((x.toNat.toUInt64 >>> i.val.toUInt64) &&& 1 != 0)
    · have h0 : ((x.toNat.toUInt64 >>> i.val.toUInt64) &&& 1) = 0 := by simpa using h
      have h0' : 1 &&& (x.toNat >>> i.val) = 0 := by rw [← hshift, h0]; rfl
      simp [h0']
    · have hne : ((x.toNat.toUInt64 >>> i.val.toUInt64) &&& 1) ≠ 0 := by simpa using h
      have hne' : 1 &&& (x.toNat >>> i.val) ≠ 0 := by
        intro heq; apply hne; apply UInt64.ext; rw [UInt64.toNat_zero, hshift]; exact heq
      exact (bne_iff_ne.mpr hne').symm
  · rfl

/-- Set bit `i` of `x` using unboxed `UInt64` shift+or when `w ≤ 63` (zero GMP allocation). -/
@[inline] def BitVec.setBitInline {w : Nat} (x : BitVec w) (i : Fin w) : BitVec w :=
  if hw : w ≤ 63 then
    BitVec.ofFin ⟨(x.toNat.toUInt64 ||| ((1 : UInt64) <<< i.val.toUInt64)).toNat, by
      rw [uint64_setBit_toNat hw]; exact BitVec.or_shiftLeft_one_lt_two_pow x.isLt i.isLt⟩
  else
    BitVec.ofFin ⟨x.toNat ||| (1 <<< i.val), BitVec.or_shiftLeft_one_lt_two_pow x.isLt i.isLt⟩

/-- Clear bit `i` of `x` using unboxed `UInt64` shift+or+xor when `w ≤ 63` (zero GMP allocation). -/
@[inline] def BitVec.clearBitInline {w : Nat} (x : BitVec w) (i : Fin w) : BitVec w :=
  if hw : w ≤ 63 then
    let bit : UInt64 := (1 : UInt64) <<< i.val.toUInt64
    BitVec.ofFin ⟨((x.toNat.toUInt64 ||| bit) ^^^ bit).toNat, by
      rw [uint64_clearBit_toNat hw]; exact BitVec.clearBit_lt_two_pow x.isLt i.isLt⟩
  else
    let bit := 1 <<< i.val
    BitVec.ofFin ⟨(x.toNat ||| bit) ^^^ bit, BitVec.clearBit_lt_two_pow x.isLt i.isLt⟩

private theorem testBit_one_eq (k : Nat) : Nat.testBit 1 k = decide (k = 0) := by
  cases k <;> simp [Nat.testBit_succ]

@[simp] theorem BitVec.getLsbD_setBitInline {w : Nat} (x : BitVec w) (i : Fin w) (j : Nat) :
    (x.setBitInline i).getLsbD j = (decide (i.val = j) || x.getLsbD j) := by
  have htoNat : (x.setBitInline i).toNat = x.toNat ||| (1 <<< i.val) := by
    unfold BitVec.setBitInline
    split
    · rename_i hw; simp [uint64_setBit_toNat hw]
    · simp
  simp only [BitVec.getLsbD, htoNat, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq]
  by_cases h : i.val = j
  · subst h; simp
  · by_cases hle : i.val ≤ j
    · have hne : j - i.val ≠ 0 := by omega
      simp [h, hle, hne]
    · simp [h, hle]

@[simp] theorem BitVec.getLsbD_clearBitInline {w : Nat} (x : BitVec w) (i : Fin w) (j : Nat) :
    (x.clearBitInline i).getLsbD j = (!decide (i.val = j) && x.getLsbD j) := by
  have htoNat : (x.clearBitInline i).toNat = (x.toNat ||| (1 <<< i.val)) ^^^ (1 <<< i.val) := by
    unfold BitVec.clearBitInline
    split
    · rename_i hw; simp [uint64_clearBit_toNat hw]
    · simp
  simp only [BitVec.getLsbD, htoNat, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq]
  by_cases h : i.val = j
  · subst h; simp
  · by_cases hle : i.val ≤ j
    · have hne : j - i.val ≠ 0 := by omega
      simp [h, hle, hne]
    · simp [h, hle]

private theorem uint64_lowMask_toNat {bl : Nat} (hbl : bl < 64) :
    (((1 : UInt64) <<< bl.toUInt64) - 1).toNat = 2 ^ bl - 1 := by
  have h1 : ((1 : UInt64) <<< bl.toUInt64).toNat = 1 <<< bl := uint64_shiftLeft_one_toNat hbl
  have hpow : 1 <<< bl = 2 ^ bl := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hpos : 1 ≤ 2 ^ bl := Nat.one_le_two_pow
  rw [UInt64.toNat_sub_of_le]
  · simp only [h1, hpow, UInt64.toNat_one]
  · exact UInt64.le_iff_toNat_le.mpr (by simp only [h1, hpow, UInt64.toNat_one]; exact hpos)

private theorem uint64_extractField_toNat {w : Nat} (hw : w ≤ 63) (x : BitVec w)
    (offset bl : Nat) (h : offset + bl ≤ w) :
    let mask : UInt64 := ((1 : UInt64) <<< bl.toUInt64) - 1
    ((x.toNat.toUInt64 >>> offset.toUInt64) &&& mask).toNat = (x.extractLsb' offset bl).toNat := by
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (two_pow_le_two_pow_64 hw)
  have hoff64 : offset < 64 := by omega
  have hoff264 : offset < 2 ^ 64 := Nat.lt_trans hoff64 (by decide)
  have hbl64 : bl < 64 := by omega
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, nat_toUInt64_toNat_of_lt hx64,
    nat_toUInt64_toNat_of_lt hoff264, Nat.mod_eq_of_lt hoff64, uint64_lowMask_toNat hbl64,
    BitVec.extractLsb'_toNat, Nat.and_two_pow_sub_one_eq_mod]

/-- Extract `bl` bits starting at `offset` using unboxed `UInt64` shift+mask when `w ≤ 63`. -/
@[inline] def BitVec.extractFieldInline {w : Nat} (x : BitVec w) (offset bl : Nat)
    (h : offset + bl ≤ w) : BitVec bl :=
  if hw : w ≤ 63 then
    let mask : UInt64 := ((1 : UInt64) <<< bl.toUInt64) - 1
    BitVec.ofFin ⟨((x.toNat.toUInt64 >>> offset.toUInt64) &&& mask).toNat, by
      rw [uint64_extractField_toNat hw x offset bl h]; exact (x.extractLsb' offset bl).isLt⟩
  else
    x.extractLsb' offset bl

theorem BitVec.extractFieldInline_eq_extractLsb' {w : Nat} (x : BitVec w) (offset bl : Nat)
    (h : offset + bl ≤ w) :
    x.extractFieldInline offset bl h = x.extractLsb' offset bl := by
  unfold BitVec.extractFieldInline
  split
  · rename_i hw
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofFin]
    exact uint64_extractField_toNat hw x offset bl h
  · rfl

private theorem uint64_setField_toNat {w bl : Nat} (hw : w ≤ 63) (x : BitVec w)
    (offset : Nat) (v : BitVec bl) (h : offset + bl ≤ w) :
    let mask : UInt64 := (((1 : UInt64) <<< bl.toUInt64) - 1) <<< offset.toUInt64
    let cleared : UInt64 := (x.toNat.toUInt64 ||| mask) ^^^ mask
    (cleared ||| (v.toNat.toUInt64 <<< offset.toUInt64)).toNat =
      (x ^^^ ((v ^^^ x.extractLsb' offset bl |>.zeroExtend w) <<< offset)).toNat := by
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (two_pow_le_two_pow_64 hw)
  have hv64 : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hoff64 : offset < 64 := by omega
  have hoff264 : offset < 2 ^ 64 := Nat.lt_trans hoff64 (by decide)
  have hbl64 : bl < 64 := by omega
  have hmask_lt : (2 ^ bl - 1) * 2 ^ offset < 2 ^ w := by
    calc (2 ^ bl - 1) * 2 ^ offset < 2 ^ bl * 2 ^ offset :=
          Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos bl) (by decide)) (Nat.two_pow_pos offset)
      _ = 2 ^ (bl + offset) := (Nat.pow_add 2 bl offset).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hv_shift_lt : v.toNat * 2 ^ offset < 2 ^ w := by
    calc v.toNat * 2 ^ offset < 2 ^ bl * 2 ^ offset :=
          Nat.mul_lt_mul_of_pos_right v.isLt (Nat.two_pow_pos offset)
      _ = 2 ^ (bl + offset) := (Nat.pow_add 2 bl offset).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hmask_toNat : ((((1 : UInt64) <<< bl.toUInt64) - 1) <<< offset.toUInt64).toNat =
      (2 ^ bl - 1) <<< offset := by
    rw [UInt64.toNat_shiftLeft, uint64_lowMask_toNat hbl64, nat_toUInt64_toNat_of_lt hoff264,
      Nat.mod_eq_of_lt hoff64, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hmask_lt (two_pow_le_two_pow_64 hw))
  have hv_toNat : (v.toNat.toUInt64 <<< offset.toUInt64).toNat = v.toNat <<< offset := by
    rw [UInt64.toNat_shiftLeft, nat_toUInt64_toNat_of_lt hv64, nat_toUInt64_toNat_of_lt hoff264,
      Nat.mod_eq_of_lt hoff64, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hv_shift_lt (two_pow_le_two_pow_64 hw))
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [UInt64.toNat_or, UInt64.toNat_xor, nat_toUInt64_toNat_of_lt hx64,
    hmask_toNat, hv_toNat, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, BitVec.toNat_xor, BitVec.toNat_shiftLeft,
    BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · simp only [hj, decide_true, Bool.true_and]
    by_cases hge : offset ≤ j
    · by_cases hlt : j - offset < bl
      · have h1 : decide (j - offset < w) = true := decide_eq_true (by omega)
        simp only [hge, hlt, h1, decide_true, Bool.true_and, Nat.testBit_shiftRight]
        have hadd : offset + (j - offset) = j := by omega
        rw [hadd]
        cases x.toNat.testBit j <;> cases v.toNat.testBit (j - offset) <;> rfl
      · have hv0 : v.toNat.testBit (j - offset) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hge, hlt, hv0]
    · simp [hge]
  · have hx0 : x.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hge : offset ≤ j := by omega
    have hlt : ¬ (j - offset < bl) := by omega
    have hv0 : v.toNat.testBit (j - offset) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hj, hx0, hge, hlt, hv0]

/-- Replace `bl` bits starting at `offset` with `v` using unboxed `UInt64` bit ops when `w ≤ 63`. -/
@[inline] def BitVec.setFieldInline {w bl : Nat} (x : BitVec w) (offset : Nat) (v : BitVec bl)
    (h : offset + bl ≤ w) : BitVec w :=
  if hw : w ≤ 63 then
    let mask : UInt64 := (((1 : UInt64) <<< bl.toUInt64) - 1) <<< offset.toUInt64
    let cleared : UInt64 := (x.toNat.toUInt64 ||| mask) ^^^ mask
    BitVec.ofFin ⟨(cleared ||| (v.toNat.toUInt64 <<< offset.toUInt64)).toNat, by
      rw [uint64_setField_toNat hw x offset v h]
      exact (x ^^^ ((v ^^^ x.extractLsb' offset bl |>.zeroExtend w) <<< offset)).isLt⟩
  else
    let oldval := x.extractLsb' offset bl
    x ^^^ ((v ^^^ oldval |>.zeroExtend w) <<< offset)

theorem BitVec.setFieldInline_eq {w bl : Nat} (x : BitVec w) (offset : Nat) (v : BitVec bl)
    (h : offset + bl ≤ w) :
    x.setFieldInline offset v h = x ^^^ ((v ^^^ x.extractLsb' offset bl |>.zeroExtend w) <<< offset) := by
  unfold BitVec.setFieldInline
  split
  · rename_i hw
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofFin]
    exact uint64_setField_toNat hw x offset v h
  · rfl

/-- Thin wrapper around `BitVec w` whose `Hashable` instance is `@[always_inline]` (avoiding
out-of-line `l_BitVec_hash` calls in tight model-checking loops). -/
@[ext]
structure PackedBitVec (w : Nat) where
  bits : BitVec w
deriving DecidableEq, BEq, Inhabited

@[always_inline]
instance {w : Nat} : Hashable (PackedBitVec w) where
  hash x := hash x.bits.toNat

instance {w : Nat} : Ord (PackedBitVec w) where
  compare a b := compare a.bits b.bits

instance {w : Nat} : ReflBEq (PackedBitVec w) where
  rfl := by intro a; exact BEq.rfl (a := a.bits)

instance {w : Nat} : LawfulBEq (PackedBitVec w) where
  eq_of_beq := by intro a b h; exact PackedBitVec.ext (eq_of_beq (α := BitVec w) h)

instance {w : Nat} : LawfulHashable (PackedBitVec w) where
  hash_eq := by intro a b h; rw [eq_of_beq h]

instance {w : Nat} : Std.ReflOrd (PackedBitVec w) where
  compare_self := by intro a; exact Std.ReflOrd.compare_self (a := a.bits)

instance {w : Nat} : Std.OrientedOrd (PackedBitVec w) where
  eq_swap := by intro a b; exact Std.OrientedOrd.eq_swap (a := a.bits) (b := b.bits)

instance {w : Nat} : Std.TransOrd (PackedBitVec w) where
  isLE_trans := by intro a b c h1 h2; exact Std.TransOrd.isLE_trans (a := a.bits) (b := b.bits) (c := c.bits) h1 h2

instance {w : Nat} : Std.LawfulEqOrd (PackedBitVec w) where
  eq_of_compare := by intro a b h; exact PackedBitVec.ext (Std.LawfulEqOrd.eq_of_compare (a := a.bits) (b := b.bits) h)

/-- The bit vector of width `n` whose lowest `k` bits are set. -/
def BitVec.lowOnes (n k : Nat) : BitVec n := BitVec.setWidth n (BitVec.allOnes k)

theorem BitVec.popCount_allOnes (n : Nat) : (BitVec.allOnes n).popCount = n := by simp [BitVec.popCount]

theorem BitVec.popCount_lowOnes {n k : Nat} (h : k ≤ n) : (BitVec.lowOnes n k).popCount = k := by
  unfold BitVec.popCount BitVec.lowOnes
  rw [← BitVec.toNat_cpop, BitVec.toNat_cpop_setWidth_eq_of_le h]
  simp

/-- Two bit vectors share at least `x.popCount + y.popCount - n` set bits. -/
theorem BitVec.popCount_add_popCount_le (x y : BitVec n) :
    x.popCount + y.popCount ≤ n + (x &&& y).popCount := by
  unfold BitVec.popCount
  have h : ∀ k, x.cpopNatRec k 0 + y.cpopNatRec k 0 ≤ k + (x &&& y).cpopNatRec k 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add, BitVec.getLsbD_and]
      cases x.getLsbD k <;> cases y.getLsbD k <;> simp_all <;> omega
  exact h n

theorem BitVec.cpopNatRec_zero_eq_countP (x : BitVec w) (k : Nat) :
    x.cpopNatRec k 0 = (List.range k).countP (x.getLsbD ·) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add, ih, List.range_succ, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    cases x.getLsbD k <;> simp

theorem BitVec.popCount_eq_countP (x : BitVec n) :
    x.popCount = (List.range n).countP (x.getLsbD ·) :=
  BitVec.cpopNatRec_zero_eq_countP x n

theorem BitVec.exists_getLsbD_of_popCount_pos (x : BitVec n) (h : 0 < x.popCount) :
    ∃ i, i < n ∧ x.getLsbD i = true := by
  rw [BitVec.popCount_eq_countP] at h
  obtain ⟨i, hi, hx⟩ := List.countP_pos_iff.mp h
  exact ⟨i, List.mem_range.mp hi, hx⟩

theorem BitVec.popCount_le_popCount {x y : BitVec n}
    (h : ∀ i, i < n → x.getLsbD i = true → y.getLsbD i = true) : x.popCount ≤ y.popCount := by
  rw [BitVec.popCount_eq_countP, BitVec.popCount_eq_countP]
  exact List.countP_mono_left fun i hi => h i (List.mem_range.mp hi)

namespace Veil

/-! ## `BitVecAsFinset` -/

/-- A subset of the finitely encodable type `α`, stored as a bit vector of width
`FinEncodable.card α`: bit `FinEncodable.equiv a` is set iff `a` is in the set. -/
@[ext]
structure BitVecAsFinset (α : Type u) [FinEncodable α] where
  bits : BitVec (FinEncodable.card α)

veil_derive_wrapper_instances BitVecAsFinset

namespace BitVecAsFinset

variable {α : Type u} [inst : FinEncodable α]

instance : Membership α (BitVecAsFinset α) where
  mem s a := s.bits[inst.equiv a]

theorem mem_def {a : α} {s : BitVecAsFinset α} : a ∈ s ↔ s.bits[inst.equiv a] = true := Iff.rfl

theorem mem_iff_getLsbD {a : α} {s : BitVecAsFinset α} :
    a ∈ s ↔ s.bits.getLsbD (inst.equiv a).val = true := by
  rw [mem_def, Fin.getElem_fin, BitVec.getLsbD_eq_getElem]

-- `decide (a ∈ s)` must compile to the bit test itself, inside the caller's loop:
-- * `macro_inline`: an instance is never inlined by the compiler, and otherwise the `FinEncodable`
--   dictionary is passed at run time and `equiv` is a closure call;
-- * `getLsbInline` rather than `s.bits[_]`, which is a call to `Nat.testBit`;
-- * the term itself (`a ∈ s` is definitionally `s.bits.getLsbInline _ = true`): `inferInstanceAs`
--   puts the body into an auxiliary definition that is not inlined, and `decidable_of_iff` leaves a
--   redundant branch.
@[macro_inline] instance instDecidableMem (a : α) (s : BitVecAsFinset α) : Decidable (a ∈ s) :=
  instDecidableEqBool (s.bits.getLsbInline (inst.equiv a).val) true

/-- Number of elements. -/
def card (s : BitVecAsFinset α) : Nat := s.bits.popCount

/-- The members in encoding order, built in one pass. -/
def members (s : BitVecAsFinset α) : Array α :=
  Fin.foldl inst.card (fun out i =>
    if s.bits.getLsbInline i then out.push (inst.equiv.symm i) else out) #[]

def empty : BitVecAsFinset α := ⟨0⟩
/-- The full set containing all elements of `α`. -/
def full : BitVecAsFinset α := ⟨BitVec.allOnes _⟩
@[inline] def insert (a : α) (s : BitVecAsFinset α) : BitVecAsFinset α :=
  ⟨s.bits.setBitInline (inst.equiv a)⟩
@[inline] def erase (a : α) (s : BitVecAsFinset α) : BitVecAsFinset α :=
  ⟨s.bits.clearBitInline (inst.equiv a)⟩
def inter (s t : BitVecAsFinset α) : BitVecAsFinset α := ⟨s.bits &&& t.bits⟩
def union (s t : BitVecAsFinset α) : BitVecAsFinset α := ⟨s.bits ||| t.bits⟩
def ofList (l : List α) : BitVecAsFinset α := l.foldl (fun s a => s.insert a) empty

instance : Inhabited (BitVecAsFinset α) := ⟨empty⟩
instance : EmptyCollection (BitVecAsFinset α) := ⟨empty⟩

theorem mem_inter {a : α} {s t : BitVecAsFinset α} : a ∈ s.inter t ↔ a ∈ s ∧ a ∈ t := by
  simp only [mem_iff_getLsbD, inter, BitVec.getLsbD_and, Bool.and_eq_true]

theorem card_add_card_le (s t : BitVecAsFinset α) :
    s.card + t.card ≤ inst.card + (s.inter t).card :=
  BitVec.popCount_add_popCount_le s.bits t.bits

theorem card_full : (full : BitVecAsFinset α).card = inst.card := BitVec.popCount_allOnes _

theorem exists_mem_of_card_pos (s : BitVecAsFinset α) (h : 0 < s.card) : ∃ a, a ∈ s := by
  obtain ⟨i, hi, hs⟩ := BitVec.exists_getLsbD_of_popCount_pos s.bits h
  refine ⟨inst.equiv.symm ⟨i, hi⟩, ?_⟩
  rw [mem_iff_getLsbD, Equiv.apply_symm_apply]
  exact hs

theorem exists_mem_of_card_lt_add (s t : BitVecAsFinset α) (h : inst.card < s.card + t.card) :
    ∃ a, a ∈ s ∧ a ∈ t := by
  have := card_add_card_le s t
  obtain ⟨a, ha⟩ := exists_mem_of_card_pos (s.inter t) (by omega)
  exact ⟨a, mem_inter.mp ha⟩

theorem card_le_card {s t : BitVecAsFinset α} (h : ∀ a, a ∈ s → a ∈ t) : s.card ≤ t.card := by
  show s.bits.popCount ≤ t.bits.popCount
  apply BitVec.popCount_le_popCount
  intro i hi hs
  have := h (inst.equiv.symm ⟨i, hi⟩)
  rw [mem_iff_getLsbD, mem_iff_getLsbD, Equiv.apply_symm_apply] at this
  exact this hs

instance [Repr α] : Repr (BitVecAsFinset α) where
  reprPrec s _ := Veil.ValueDisplay.setFormat s.members.toList

instance [Lean.ToJson α] : Lean.ToJson (BitVecAsFinset α) where
  toJson s := Veil.ValueDisplay.setJson Lean.toJson s.members

instance [Veil.Display α] : Veil.Display (BitVecAsFinset α) where
  display s := Veil.ValueDisplay.setJson Veil.Display.display s.members

instance : Enumeration (BitVecAsFinset α) where
  allValues := (Enumeration.allValues (α := BitVec inst.card)).map BitVecAsFinset.mk
  complete := fun s => List.mem_map.mpr ⟨s.bits, Enumeration.complete _, rfl⟩

/-- Encoded by its bits (`BitVec.toFin`), the same order as its `Enumeration`. -/
@[always_inline]
instance : FinEncodable (BitVecAsFinset α) where
  card := 2 ^ inst.card
  equiv := { toFun := fun s => s.bits.toFin
             invFun := fun i => ⟨BitVec.ofFin i⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }

/-! ## Subsets -/

/-- The subsets of `α` whose number of elements satisfies `p`. `Quorum` and `MinQuorum`
(`Veil/Frontend/Std.lean`) are instances of it.

As an `abbrev` of `Subtype`, it takes `DecidableEq`, `Hashable`, `Ord` with its laws (`Std.TransOrd`,
`Std.LawfulEqOrd`, ...), `Repr`, `ToJson` and `Enumeration` from the generic `Subtype` instances,
which act on `.val`. -/
abbrev Sized (α : Type u) [FinEncodable α] (p : Nat → Prop) := { s : BitVecAsFinset α // p s.card }

/-! Membership, which has no generic `Subtype` counterpart, is stated for every subtype of
`BitVecAsFinset α`, not for `Sized α p`: type class resolution may see the type fully unfolded
(`#model_check` reduces `__veil_inst.quorum` to `{ s // (fun k => …) s.card }`), which
`Sized ?α ?p` does not unify with (`?p s.card` is not a pattern), while `Subtype ?P` does. -/

section Subtype

variable {P : BitVecAsFinset α → Prop}

instance instMembershipSubtype : Membership α { s : BitVecAsFinset α // P s } where
  mem q a := a ∈ q.val

theorem mem_val {a : α} {q : { s : BitVecAsFinset α // P s }} : a ∈ q ↔ a ∈ q.val := Iff.rfl

@[macro_inline] instance instDecidableMemSubtype (a : α) (q : { s : BitVecAsFinset α // P s }) :
    Decidable (a ∈ q) :=
  instDecidableMem a q.val

end Subtype

end BitVecAsFinset

end Veil

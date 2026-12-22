module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Frontend.DSL.State.Types
public import Veil.Frontend.DSL.State.BitVecAsFinset
public import Veil.Frontend.DSL.State.Concrete
public import Veil.Util.SortedList
public import Veil.Util.SortedArray

/-!
# CoqEAL-Style Typed Bit Codecs (`BitCodec`) & Bit-Slice Laws

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms.
Every finite Veil value type (`Bool`, `Unit`/`PUnit`, `Fin n`, enums, flat N-field structures,
and finite-set codomains `BitVecAsFinset`/`ArrayAsFinset`/`OrdList`/`OrdArray` with `≤ 62` bits)
gets a proved `encode`/`decode` round-trip into an unboxed `UInt64` slice.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Minimum bit width to represent `card` values (`0 .. card - 1`). -/
@[inline] def bitWidthOfCard (card : Nat) : Nat :=
  if card <= 1 then 1 else Nat.log2 (card - 1) + 1

/-- CoqEAL-style typed refinement codec between an abstract Veil value `α` and a `width`-bit
    unboxed `UInt64` slice (`width ≤ 62`). -/
class BitCodec (α : Type) where
  width         : Nat
  hwidth        : width ≤ 62
  encode        : α → UInt64
  decode        : UInt64 → α
  encode_lt     : ∀ a, (encode a).toNat < 2 ^ width
  decode_encode : ∀ a, decode (encode a) = a

namespace BitCodec

/-- Bitmask `(1 <<< width) - 1` for a `BitCodec α`. -/
@[inline] def mask (α : Type) [c : BitCodec α] : UInt64 :=
  ((1 : UInt64) <<< c.width.toUInt64) - 1

/-- Read an `α` value from `w` at bit offset `off`. -/
@[inline] def getAt {α : Type} [c : BitCodec α] (w : UInt64) (off : UInt64) : α :=
  c.decode (getSlice w off (mask α))

/-- Write an `α` value into `w` at bit offset `off`. -/
@[inline] def setAt {α : Type} [c : BitCodec α] (w : UInt64) (off : UInt64) (a : α) : UInt64 :=
  setSlice w off (mask α) (c.encode a)

end BitCodec

/-! ## Shared `UInt64` / `Nat` Bit-Arithmetic Lemmas -/

private theorem toUInt64_toNat_of_lt {n w : Nat} (hw : w ≤ 62) (h : n < 2 ^ w) :
    n.toUInt64.toNat = n := by
  have h64 : n < 2 ^ 64 := Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by omega))
  simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]

private theorem shiftLeft_toNat_eq (x : UInt64) {k w : Nat}
    (hk : k < 64) (hx : x.toNat < 2 ^ w) (hsum : k + w < 64) :
    (x <<< k.toUInt64).toNat = x.toNat * 2 ^ k := by
  have hmul : x.toNat * 2 ^ k < 2 ^ 64 := by
    calc x.toNat * 2 ^ k < 2 ^ w * 2 ^ k := Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide))
      _ = 2 ^ (k + w) := by rw [Nat.pow_add, Nat.mul_comm]
      _ < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsum
  rw [UInt64.toNat_shiftLeft, toUInt64_toNat_of_lt (w := 6) (by decide) (by omega),
      Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul]

private theorem one_shiftLeft_toNat {k : Nat} (hk : k < 63) :
    ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  have h := shiftLeft_toNat_eq 1 (k := k) (w := 1) (by omega) (by decide) (by omega)
  simpa using h

private theorem or_mul_two_pow_eq_add {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| b * 2 ^ k = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm a, Nat.mul_comm b, Nat.testBit_two_pow_mul_add _ ha,
      Nat.testBit_two_pow_mul]
  by_cases hi : i < k
  · simp [hi, Nat.not_le.mpr hi]
  · have h0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp [hi, h0, Nat.le_of_not_lt hi]

private theorem getBit_eq_testBit (u : UInt64) {k : Nat} (hk : k < 64) :
    getBit u k.toUInt64 = u.toNat.testBit k := by
  have hsh : ((u >>> k.toUInt64) &&& 1).toNat = (u.toNat >>> k) &&& 1 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight,
        toUInt64_toNat_of_lt (w := 6) (by decide) (by omega), Nat.mod_eq_of_lt hk, UInt64.toNat_one]
  rw [getBit, Nat.testBit, Nat.and_comm]
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, ← UInt64.toNat_inj, hsh]

/-! ## Core `BitCodec` Instances & Combinators -/

@[inline] instance : BitCodec Bool where
  width := 1
  hwidth := by decide
  encode b := if b then 1 else 0
  decode u := (u &&& 1) != 0
  encode_lt b := by cases b <;> decide
  decode_encode b := by cases b <;> decide

@[inline] instance : BitCodec PUnit where
  width := 1
  hwidth := by decide
  encode _ := 0
  decode _ := PUnit.unit
  encode_lt _ := by decide
  decode_encode u := by cases u; rfl

/-- Zero-overhead `BitCodec` transported across an equivalence (`ofInner (toInner s) = s`). -/
@[inline, instance_reducible] def BitCodec.ofEquiv {S α : Type} [c : BitCodec α]
    (toInner : S → α) (ofInner : α → S)
    (hround : ∀ s, ofInner (toInner s) = s) : BitCodec S where
  width := c.width
  hwidth := c.hwidth
  encode s := c.encode (toInner s)
  decode u := ofInner (c.decode u)
  encode_lt s := c.encode_lt (toInner s)
  decode_encode s := by rw [c.decode_encode, hround]

theorem lt_two_pow_bitWidthOfCard {n c : Nat} (h : n < c) :
    n < 2 ^ bitWidthOfCard c := by
  unfold bitWidthOfCard
  split
  · omega
  · have hpow : c - 1 < 2 ^ (Nat.log2 (c - 1) + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    omega

/-- Generic `BitCodec` from any Veil `FinEncodable α` (`Fin n`, Veil enums, etc.). -/
@[inline, instance_reducible] def BitCodec.ofFinEncodable (α : Type) [fe : Veil.FinEncodable α] [Inhabited α]
    (hcard : bitWidthOfCard fe.card ≤ 62) : BitCodec α where
  width := bitWidthOfCard fe.card
  hwidth := hcard
  encode a := (fe.equiv a).val.toUInt64
  decode u := if h : u.toNat < fe.card then fe.equiv.invFun ⟨u.toNat, h⟩ else default
  encode_lt a := by
    have hlt := lt_two_pow_bitWidthOfCard (fe.equiv a).isLt
    rwa [toUInt64_toNat_of_lt hcard hlt]
  decode_encode a := by
    have htoNat := toUInt64_toNat_of_lt hcard (lt_two_pow_bitWidthOfCard (fe.equiv a).isLt)
    have hcond : ((fe.equiv a).val.toUInt64).toNat < fe.card := by
      rw [htoNat]; exact (fe.equiv a).isLt
    simp only [hcond, ↓reduceDIte]
    have hfin : (⟨((fe.equiv a).val.toUInt64).toNat, hcond⟩ : Fin fe.card) = fe.equiv a := Fin.ext htoNat
    rw [hfin, fe.equiv.left_inv]

/-- O(1) zero-allocation `BitCodec` for `α × β` via bit concatenation
    `encode (a, b) = c1.encode a ||| (c2.encode b <<< c1.width)`. -/
@[inline, instance_reducible] def BitCodec.prod {α β : Type}
    (c1 : BitCodec α) (c2 : BitCodec β)
    (hw : c1.width + c2.width ≤ 62) : BitCodec (α × β) where
  width := c1.width + c2.width
  hwidth := hw
  encode p := c1.encode p.1 ||| (c2.encode p.2 <<< c1.width.toUInt64)
  decode u :=
    let m1 : UInt64 := ((1 : UInt64) <<< c1.width.toUInt64) - 1
    (c1.decode (u &&& m1), c2.decode (u >>> c1.width.toUInt64))
  encode_lt p := by
    have ha := c1.encode_lt p.1
    have hb := c2.encode_lt p.2
    have hsh := shiftLeft_toNat_eq (c2.encode p.2) (k := c1.width) (w := c2.width) (by omega) hb (by omega)
    rw [UInt64.toNat_or, hsh]
    exact Nat.or_lt_two_pow
      (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
      (by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ c1.width)]
        exact Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide)))
  decode_encode p := by
    rcases p with ⟨a, b⟩
    have ha := c1.encode_lt a
    have hb := c2.encode_lt b
    have hw1 : c1.width < 63 := by omega
    have hsh := shiftLeft_toNat_eq (c2.encode b) (k := c1.width) (w := c2.width) (by omega) hb (by omega)
    have hadd := or_mul_two_pow_eq_add (b := (c2.encode b).toNat) ha
    have hlow : ((c1.encode a ||| (c2.encode b <<< c1.width.toUInt64)) &&&
        (((1 : UInt64) <<< c1.width.toUInt64) - 1)) = c1.encode a := by
      apply UInt64.toNat_inj.mp
      have h1sh := one_shiftLeft_toNat hw1
      have hmask : (((1 : UInt64) <<< c1.width.toUInt64) - 1).toNat = 2 ^ c1.width - 1 := by
        have hge : (1 : UInt64) ≤ (1 : UInt64) <<< c1.width.toUInt64 := by
          rw [UInt64.le_iff_toNat_le, h1sh]; exact Nat.one_le_two_pow
        rw [UInt64.toNat_sub_of_le _ _ hge, h1sh]; rfl
      rw [UInt64.toNat_and, UInt64.toNat_or, hsh, hmask, hadd,
          Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have hhigh : ((c1.encode a ||| (c2.encode b <<< c1.width.toUInt64)) >>> c1.width.toUInt64) =
        c2.encode b := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, UInt64.toNat_or, hsh, hadd,
          toUInt64_toNat_of_lt (w := 6) (by decide) (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    dsimp only
    rw [hlow, hhigh, c1.decode_encode, c2.decode_encode]

/-- O(1) zero-allocation `BitCodec` for `Option α` (`none ↦ 0`, `some a ↦ c.encode a + 1`,
    width `c.width + 1 ≤ 62`). Works for any `[BitCodec α]` without requiring `FinEncodable α`. -/
@[inline, instance_reducible] def BitCodec.option {α : Type}
    (c : BitCodec α) (hw : c.width + 1 ≤ 62) : BitCodec (Option α) where
  width := c.width + 1
  hwidth := hw
  encode
    | none => 0
    | some a => c.encode a + 1
  decode u := if u == 0 then none else some (c.decode (u - 1))
  encode_lt
    | none => Nat.two_pow_pos _
    | some a => by
      have ha := c.encode_lt a
      have hpow : 2 ^ c.width < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hadd : (c.encode a + 1).toNat = (c.encode a).toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      rw [hadd, Nat.pow_succ]
      omega
  decode_encode
    | none => rfl
    | some a => by
      have ha := c.encode_lt a
      have hpow : 2 ^ c.width < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hadd : (c.encode a + 1).toNat = (c.encode a).toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      have hne : c.encode a + 1 ≠ 0 := by
        intro h
        have h0 : (c.encode a + 1).toNat = 0 := by rw [h]; rfl
        omega
      have hsub : c.encode a + 1 - 1 = c.encode a := by
        apply UInt64.toNat_inj.mp
        have hle : (1 : UInt64) ≤ c.encode a + 1 := by
          rw [UInt64.le_iff_toNat_le, hadd, UInt64.toNat_one]; omega
        rw [UInt64.toNat_sub_of_le _ _ hle, hadd, UInt64.toNat_one]; omega
      simp [hne, hsub, c.decode_encode]

/-! ## Bit-Slice Read-After-Write Laws (`getSlice` / `setSlice` / `BitCodec.getAt` / `setAt`) -/

private theorem maskOf_toNat (w : Nat) (hw : w ≤ 62) :
    (((1 : UInt64) <<< w.toUInt64) - 1).toNat = 2 ^ w - 1 := by
  have h1sh := one_shiftLeft_toNat (k := w) (by omega)
  have hge : (1 : UInt64) ≤ (1 : UInt64) <<< w.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, h1sh]; exact Nat.one_le_two_pow
  rw [UInt64.toNat_sub_of_le _ _ hge, h1sh]; rfl

private theorem maskOf_getLsbD (w : Nat) (hw : w ≤ 62) (i : Nat) (hi : i < 64) :
    (((1 : UInt64) <<< w.toUInt64) - 1).toBitVec.getLsbD i = decide (i < w) := by
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
  change (((1 : UInt64) <<< w.toUInt64) - 1).toNat.testBit i = decide (i < w)
  rw [maskOf_toNat w hw, Nat.testBit_two_pow_sub_one]

theorem getSlice_setSlice_same (w off val : UInt64) (width : Nat)
    (hwidth : width ≤ 62) (hfit : off.toNat + width ≤ 62)
    (hval : val.toNat < 2 ^ width) :
    let m := ((1 : UInt64) <<< width.toUInt64) - 1
    getSlice (setSlice w off m val) off m = val := by
  intro m
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hoff : off.toNat < 64 := by omega
  have hmod : off.toNat % 64 = off.toNat := Nat.mod_eq_of_lt hoff
  have hm : ∀ k, k < 64 → m.toBitVec.getLsbD k = decide (k < width) := fun k hk =>
    maskOf_getLsbD width hwidth k hk
  simp [getSlice, setSlice, hmod]
  rw [hm i hi]
  by_cases hlt : i < width
  · have hsum : off.toNat + i < 64 := by omega
    have hge : ¬ (off.toNat + i < off.toNat) := by omega
    simp [hlt, hsum, hge]
  · simp only [hlt, decide_false, Bool.and_false]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    change false = val.toNat.testBit i
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))

theorem getSlice_setSlice_other (w off1 off2 val : UInt64) (w1 w2 : Nat)
    (hw1 : w1 ≤ 62) (hw2 : w2 ≤ 62)
    (hfit1 : off1.toNat + w1 ≤ 62) (hfit2 : off2.toNat + w2 ≤ 62)
    (hdisj : off1.toNat + w1 ≤ off2.toNat ∨ off2.toNat + w2 ≤ off1.toNat) :
    let m1 := ((1 : UInt64) <<< w1.toUInt64) - 1
    let m2 := ((1 : UInt64) <<< w2.toUInt64) - 1
    getSlice (setSlice w off1 m1 val) off2 m2 = getSlice w off2 m2 := by
  intro m1 m2
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hoff1 : off1.toNat < 64 := by omega
  have hoff2 : off2.toNat < 64 := by omega
  have hmod1 : off1.toNat % 64 = off1.toNat := Nat.mod_eq_of_lt hoff1
  have hmod2 : off2.toNat % 64 = off2.toNat := Nat.mod_eq_of_lt hoff2
  simp [getSlice, setSlice, hmod1, hmod2]
  rw [maskOf_getLsbD w2 hw2 i hi]
  by_cases hlt : i < w2
  · have hsum : off2.toNat + i < 64 := by omega
    simp only [hlt, decide_true, Bool.and_true]
    by_cases hlt1 : off2.toNat + i < off1.toNat
    · simp [hsum, hlt1]
    · have hge : off1.toNat + w1 ≤ off2.toNat + i := by omega
      have hk : off2.toNat + i - off1.toNat < 64 := by omega
      have hm1 : m1.toBitVec.getLsbD (off2.toNat + i - off1.toNat) = false := by
        rw [maskOf_getLsbD w1 hw1 _ hk]; simp; omega
      simp [hsum, hlt1, hm1]
  · simp [hlt]

theorem BitCodec.getAt_setAt_same {α : Type} [c : BitCodec α] (w off : UInt64) (a : α)
    (hfit : off.toNat + c.width ≤ 62) :
    BitCodec.getAt (α := α) (BitCodec.setAt w off a) off = a := by
  unfold BitCodec.getAt BitCodec.setAt BitCodec.mask
  rw [getSlice_setSlice_same w off (c.encode a) c.width c.hwidth hfit (c.encode_lt a), c.decode_encode]

theorem BitCodec.getAt_setAt_other {α β : Type} [c1 : BitCodec α] [c2 : BitCodec β]
    (w off1 off2 : UInt64) (a : α)
    (hfit1 : off1.toNat + c1.width ≤ 62) (hfit2 : off2.toNat + c2.width ≤ 62)
    (hdisj : off1.toNat + c1.width ≤ off2.toNat ∨ off2.toNat + c2.width ≤ off1.toNat) :
    BitCodec.getAt (α := β) (BitCodec.setAt (α := α) w off1 a) off2 = BitCodec.getAt (α := β) w off2 := by
  unfold BitCodec.getAt BitCodec.setAt BitCodec.mask
  rw [getSlice_setSlice_other w off1 off2 (c1.encode a) c1.width c2.width c1.hwidth c2.hwidth hfit1 hfit2 hdisj]

theorem setSlice_getLsbD (w off val : UInt64) (width : Nat)
    (hwidth : width ≤ 62) (hfit : off.toNat + width ≤ 62) (i : Nat) (hi : i < 64) :
    let m := ((1 : UInt64) <<< width.toUInt64) - 1
    (setSlice w off m val).toBitVec.getLsbD i =
      if off.toNat ≤ i ∧ i < off.toNat + width then val.toBitVec.getLsbD (i - off.toNat)
      else w.toBitVec.getLsbD i := by
  intro m
  have hoff : off.toNat < 64 := by omega
  have hmod : off.toNat % 64 = off.toNat := Nat.mod_eq_of_lt hoff
  simp [setSlice, hmod]
  by_cases hlo : i < off.toNat
  · have hnot : ¬ (off.toNat ≤ i ∧ i < off.toNat + width) := by omega
    simp [hi, hlo, hnot]
  · have hge : off.toNat ≤ i := Nat.le_of_not_lt hlo
    have hdiff : i - off.toNat < 64 := by omega
    rw [maskOf_getLsbD width hwidth (i - off.toNat) hdiff]
    by_cases hhi : i < off.toNat + width
    · have hlt : i - off.toNat < width := by omega
      simp [hi, hlo, hge, hhi, hlt]
    · have hnotlt : ¬ (i - off.toNat < width) := by omega
      simp [hi, hlo, hge, hhi, hnotlt]

theorem setSlice_setSlice_same (w off v1 v2 : UInt64) (width : Nat)
    (hwidth : width ≤ 62) (hfit : off.toNat + width ≤ 62) :
    let m := ((1 : UInt64) <<< width.toUInt64) - 1
    setSlice (setSlice w off m v1) off m v2 = setSlice w off m v2 := by
  intro m
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [setSlice_getLsbD _ off v2 width hwidth hfit i hi,
      setSlice_getLsbD w off v2 width hwidth hfit i hi,
      setSlice_getLsbD w off v1 width hwidth hfit i hi]
  by_cases h : off.toNat ≤ i ∧ i < off.toNat + width <;> simp [h]

theorem setSlice_setSlice_comm (w off1 off2 v1 v2 : UInt64) (w1 w2 : Nat)
    (hw1 : w1 ≤ 62) (hw2 : w2 ≤ 62)
    (hfit1 : off1.toNat + w1 ≤ 62) (hfit2 : off2.toNat + w2 ≤ 62)
    (hdisj : off1.toNat + w1 ≤ off2.toNat ∨ off2.toNat + w2 ≤ off1.toNat) :
    let m1 := ((1 : UInt64) <<< w1.toUInt64) - 1
    let m2 := ((1 : UInt64) <<< w2.toUInt64) - 1
    setSlice (setSlice w off1 m1 v1) off2 m2 v2 = setSlice (setSlice w off2 m2 v2) off1 m1 v1 := by
  intro m1 m2
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [setSlice_getLsbD _ off2 v2 w2 hw2 hfit2 i hi,
      setSlice_getLsbD w off1 v1 w1 hw1 hfit1 i hi,
      setSlice_getLsbD _ off1 v1 w1 hw1 hfit1 i hi,
      setSlice_getLsbD w off2 v2 w2 hw2 hfit2 i hi]
  by_cases h1 : off1.toNat ≤ i ∧ i < off1.toNat + w1 <;>
    by_cases h2 : off2.toNat ≤ i ∧ i < off2.toNat + w2
  · omega
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem BitCodec.setAt_getLsbD {α : Type} [c : BitCodec α] (w off : UInt64) (a : α)
    (hfit : off.toNat + c.width ≤ 62) (i : Nat) (hi : i < 64) :
    (BitCodec.setAt (α := α) w off a).toBitVec.getLsbD i =
      if off.toNat ≤ i ∧ i < off.toNat + c.width then (c.encode a).toBitVec.getLsbD (i - off.toNat)
      else w.toBitVec.getLsbD i :=
  setSlice_getLsbD w off (c.encode a) c.width c.hwidth hfit i hi

theorem BitCodec.setAt_setAt_same {α : Type} [c : BitCodec α] (w off : UInt64) (a1 a2 : α)
    (hfit : off.toNat + c.width ≤ 62) :
    BitCodec.setAt (α := α) (BitCodec.setAt (α := α) w off a1) off a2 =
      BitCodec.setAt (α := α) w off a2 :=
  setSlice_setSlice_same w off (c.encode a1) (c.encode a2) c.width c.hwidth hfit

theorem BitCodec.setAt_setAt_comm {α β : Type} [c1 : BitCodec α] [c2 : BitCodec β]
    (w off1 off2 : UInt64) (a1 : α) (a2 : β)
    (hfit1 : off1.toNat + c1.width ≤ 62) (hfit2 : off2.toNat + c2.width ≤ 62)
    (hdisj : off1.toNat + c1.width ≤ off2.toNat ∨ off2.toNat + c2.width ≤ off1.toNat) :
    BitCodec.setAt (α := β) (BitCodec.setAt (α := α) w off1 a1) off2 a2 =
      BitCodec.setAt (α := α) (BitCodec.setAt (α := β) w off2 a2) off1 a1 :=
  setSlice_setSlice_comm w off1 off2 (c1.encode a1) (c2.encode a2) c1.width c2.width
    c1.hwidth c2.hwidth hfit1 hfit2 hdisj

/-! ## Finite-Set Codomain `BitCodec` Instances (`BitVecAsFinset`, `ArrayAsFinset`, `OrdList`, `OrdArray`) -/

/-- O(1) `BitCodec` for `Veil.BitVecAsFinset D` (`card D ≤ 62`), storing its `card D`-bit mask. -/
@[inline, instance_reducible] def BitCodec.ofBitVecAsFinset (D : Type) [fe : Veil.FinEncodable D]
    (hcard : fe.card ≤ 62) : BitCodec (Veil.BitVecAsFinset D) where
  width := max 1 fe.card
  hwidth := by omega
  encode s := s.bits.toNat.toUInt64
  decode u := ⟨BitVec.ofNat fe.card u.toNat⟩
  encode_lt s := by
    have hlt := Nat.lt_of_lt_of_le s.bits.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_max_right 1 _))
    rwa [toUInt64_toNat_of_lt (w := max 1 fe.card) (by omega) hlt]
  decode_encode s := by
    apply Veil.BitVecAsFinset.ext
    apply BitVec.eq_of_toNat_eq
    simp [toUInt64_toNat_of_lt hcard s.bits.isLt]

/-- O(1) `BitCodec` for `Veil.ArrayAsFinset D` (`card D ≤ 62`). -/
@[inline, instance_reducible] def BitCodec.ofArrayAsFinset (D : Type) [fe : Veil.FinEncodable D]
    (hcard : fe.card ≤ 62) : BitCodec (Veil.ArrayAsFinset D) :=
  @BitCodec.ofEquiv (Veil.ArrayAsFinset D) (Veil.BitVecAsFinset D) (BitCodec.ofBitVecAsFinset D hcard)
    (fun s => ⟨s.val.bits⟩) (fun b => ⟨⟨b.bits⟩, trivial⟩) (fun ⟨⟨_⟩, _⟩ => rfl)

@[inline] def encodeFinList {D : Type} [fe : Veil.FinEncodable D] : List D → UInt64 → UInt64
  | [], acc => acc
  | a :: t, acc => encodeFinList t (acc ||| ((1 : UInt64) <<< (fe.equiv a).val.toUInt64))

theorem encodeFinList_lt {D : Type} [fe : Veil.FinEncodable D] (hcard : fe.card ≤ 62)
    (l : List D) (acc : UInt64) (hacc : acc.toNat < 2 ^ max 1 fe.card) :
    (encodeFinList l acc).toNat < 2 ^ max 1 fe.card := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a t ih =>
    apply ih
    have ha := (fe.equiv a).isLt
    rw [UInt64.toNat_or, one_shiftLeft_toNat (by omega)]
    exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by decide) (by omega))

theorem encodeFinList_testBit {D : Type} [fe : Veil.FinEncodable D] (hcard : fe.card ≤ 62)
    (l : List D) (acc : UInt64) (x : D) :
    (encodeFinList l acc).toNat.testBit (fe.equiv x).val = true ↔
      acc.toNat.testBit (fe.equiv x).val = true ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp [encodeFinList]
  | cons a t ih =>
    simp only [encodeFinList, ih, List.mem_cons]
    have hlt63 : (fe.equiv a).val < 63 := Nat.lt_of_lt_of_le (fe.equiv a).isLt (by omega)
    rw [UInt64.toNat_or, one_shiftLeft_toNat hlt63, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq]
    have heq : ((fe.equiv a).val = (fe.equiv x).val) ↔ (x = a) :=
      ⟨fun h => (fe.equiv.injective (Fin.ext h)).symm, fun h => h ▸ rfl⟩
    rw [heq, or_assoc]

@[inline] def decodeOrdListGo {D : Type} [Ord D] [Std.TransOrd D] [Std.LawfulEqOrd D]
    [fe : Veil.FinEncodable D] (u : UInt64) : (i : Nat) → i ≤ fe.card → OrdList D → OrdList D
  | 0, _, acc => acc
  | i + 1, hi, acc =>
    let acc' :=
      if getBit u i.toUInt64 then
        let a := fe.equiv.symm ⟨i, by omega⟩
        ⟨OrdList.sortedInsertNoDup a acc.val, OrdList.sortedInsertNoDup_sorted a acc.val acc.property⟩
      else acc
    decodeOrdListGo u i (by omega) acc'

theorem decodeOrdListGo_mem {D : Type} [Ord D] [Std.TransOrd D] [Std.LawfulEqOrd D]
    [fe : Veil.FinEncodable D] (hcard : fe.card ≤ 62) (u : UInt64) :
    ∀ (i : Nat) (hi : i ≤ fe.card) (acc : OrdList D) (x : D),
      x ∈ (decodeOrdListGo u i hi acc).val ↔
        x ∈ acc.val ∨ ((fe.equiv x).val < i ∧ u.toNat.testBit (fe.equiv x).val = true)
  | 0, _, acc, x => by simp [decodeOrdListGo]
  | i + 1, hi, acc, x => by
    unfold decodeOrdListGo
    rw [decodeOrdListGo_mem hcard u i (by omega), getBit_eq_testBit u (by omega)]
    have hsymm : (x = fe.equiv.symm ⟨i, by omega⟩) ↔ (fe.equiv x).val = i :=
      ⟨fun h => by subst h; simp, fun h => fe.equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext h)⟩
    cases hb : u.toNat.testBit i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hm | ⟨hlt, ht⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨by omega, ht⟩
      · rintro (hm | ⟨hlt, ht⟩)
        · exact Or.inl hm
        · have : (fe.equiv x).val ≠ i := fun h => by rw [h, hb] at ht; cases ht
          exact Or.inr ⟨by omega, ht⟩
    · simp only [↓reduceIte, OrdList.sortedInsertNoDup_mem, hsymm]
      constructor
      · rintro ((heq | hm) | ⟨hlt, ht⟩)
        · exact Or.inr ⟨by omega, heq ▸ hb⟩
        · exact Or.inl hm
        · exact Or.inr ⟨by omega, ht⟩
      · rintro (hm | ⟨hlt, ht⟩)
        · exact Or.inl (Or.inr hm)
        · by_cases heq : (fe.equiv x).val = i
          · exact Or.inl (Or.inl heq)
          · exact Or.inr ⟨by omega, ht⟩

/-- Canonical `card D`-bit mask `BitCodec` for `OrdList D` (`card D ≤ 62`). -/
@[inline, instance_reducible] def BitCodec.ofOrdList (D : Type)
    [Ord D] [Std.TransOrd D] [Std.LawfulEqOrd D] [fe : Veil.FinEncodable D]
    (hcard : fe.card ≤ 62) : BitCodec (OrdList D) where
  width := max 1 fe.card
  hwidth := by omega
  encode s := encodeFinList s.val 0
  decode u := decodeOrdListGo u fe.card (Nat.le_refl _) OrdList.empty
  encode_lt s := encodeFinList_lt hcard s.val 0 (Nat.two_pow_pos _)
  decode_encode s := by
    apply OrdList.ext
    apply OrdList.sorted_unique (decodeOrdListGo _ _ _ _).property s.property
    intro x
    rw [decodeOrdListGo_mem hcard]
    simp only [OrdList.empty, List.not_mem_nil, false_or, (fe.equiv x).isLt, true_and]
    rw [encodeFinList_testBit hcard]
    simp

/-- Canonical `card D`-bit mask `BitCodec` for `OrdArray D` (`card D ≤ 62`). -/
@[inline, instance_reducible] def BitCodec.ofOrdArray (D : Type)
    [Ord D] [Std.TransOrd D] [Std.LawfulEqOrd D] [fe : Veil.FinEncodable D]
    (hcard : fe.card ≤ 62) : BitCodec (OrdArray D) :=
  @BitCodec.ofEquiv (OrdArray D) (OrdList D) (BitCodec.ofOrdList D hcard)
    OrdArray.toOrdList OrdArray.ofOrdList
    (fun ⟨_, _⟩ => by apply OrdArray.ext; simp [OrdArray.ofOrdList, OrdArray.toOrdList])

end Veil.ModelChecker.Packed

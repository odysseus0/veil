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
Every finite Veil value type (`Bool`, `Unit`, `Fin n`, and any `FinEncodable α` with
`card ≤ 2^62`) gets a proved `encode`/`decode` round-trip into an unboxed `UInt64` slice.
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

/-! ## Core `BitCodec` Instances -/

@[inline] instance : BitCodec Bool where
  width := 1
  hwidth := by decide
  encode b := if b then 1 else 0
  decode u := (u &&& 1) != 0
  encode_lt b := by cases b <;> decide
  decode_encode b := by cases b <;> decide

@[inline] instance : BitCodec Unit where
  width := 1
  hwidth := by decide
  encode _ := 0
  decode _ := ()
  encode_lt _ := by decide
  decode_encode u := by cases u; rfl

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
  decode_encode s := by
    rw [c.decode_encode, hround]

theorem lt_two_pow_bitWidthOfCard {n c : Nat} (h : n < c) :
    n < 2 ^ bitWidthOfCard c := by
  unfold bitWidthOfCard
  split
  · omega
  · have hc : c - 1 ≠ 0 := by omega
    have hpow : c - 1 < 2 ^ (Nat.log2 (c - 1) + 1) :=
      (Nat.log2_lt hc).mp (Nat.lt_succ_self _)
    omega

/-- Generic `BitCodec` from any Veil `FinEncodable α` (covers all Veil enums, `Fin n`,
    and finite product/record types automatically). -/
@[inline, instance_reducible] def BitCodec.ofFinEncodable (α : Type) [fe : Veil.FinEncodable α] [Inhabited α]
    (hcard : bitWidthOfCard fe.card ≤ 62) : BitCodec α where
  width := bitWidthOfCard fe.card
  hwidth := hcard
  encode a := (fe.equiv a).val.toUInt64
  decode u :=
    if h : u.toNat < fe.card then
      fe.equiv.invFun ⟨u.toNat, h⟩
    else default
  encode_lt a := by
    have hlt : (fe.equiv a).val < 2 ^ bitWidthOfCard fe.card :=
      lt_two_pow_bitWidthOfCard (fe.equiv a).isLt
    have h64 : 2 ^ bitWidthOfCard fe.card < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hval : (fe.equiv a).val < 2 ^ 64 := Nat.lt_trans hlt h64
    simpa [UInt64.toNat_ofNat', Nat.toUInt64, Nat.mod_eq_of_lt hval] using hlt
  decode_encode a := by
    have hlt : (fe.equiv a).val < 2 ^ bitWidthOfCard fe.card :=
      lt_two_pow_bitWidthOfCard (fe.equiv a).isLt
    have h64 : 2 ^ bitWidthOfCard fe.card < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hval : (fe.equiv a).val < 2 ^ 64 := Nat.lt_trans hlt h64
    have htoNat : ((fe.equiv a).val.toUInt64).toNat = (fe.equiv a).val := by
      simp [UInt64.toNat_ofNat', Nat.toUInt64, Nat.mod_eq_of_lt hval]
    have hcond : ((fe.equiv a).val.toUInt64).toNat < fe.card := by
      rw [htoNat]; exact (fe.equiv a).isLt
    simp only [hcond, ↓reduceDIte]
    have hfin : (⟨((fe.equiv a).val.toUInt64).toNat, hcond⟩ : Fin fe.card) = fe.equiv a := by
      ext; exact htoNat
    rw [hfin]
    exact fe.equiv.left_inv a

/-- O(1) zero-allocation `BitCodec` for a 2-field product/record via bit concatenation
    `encode (a, b) = c1.encode a ||| (c2.encode b <<< c1.width)`. -/
@[inline, instance_reducible] def BitCodec.ofProd2 {S α β : Type}
    [c1 : BitCodec α] [c2 : BitCodec β]
    (toProd : S → α × β) (ofProd : α → β → S)
    (hround : ∀ s, ofProd (toProd s).1 (toProd s).2 = s)
    (hw : c1.width + c2.width ≤ 62) : BitCodec S where
  width := c1.width + c2.width
  hwidth := hw
  encode s :=
    let (a, b) := toProd s
    c1.encode a ||| (c2.encode b <<< c1.width.toUInt64)
  decode u :=
    let m1 : UInt64 := ((1 : UInt64) <<< c1.width.toUInt64) - 1
    let a := c1.decode (u &&& m1)
    let b := c2.decode (u >>> c1.width.toUInt64)
    ofProd a b
  encode_lt s := by
    let (a, b) := toProd s
    have ha := c1.encode_lt a
    have hb := c2.encode_lt b
    have hw1 : c1.width < 64 := by omega
    have hsum : c1.width + c2.width < 64 := by omega
    have hmod1 : c1.width % 64 = c1.width := Nat.mod_eq_of_lt hw1
    have hsh : ((c2.encode b <<< c1.width.toUInt64).toNat) =
        (c2.encode b).toNat * 2 ^ c1.width := by
      have hmul : (c2.encode b).toNat * 2 ^ c1.width < 2 ^ 64 := by
        have h1 : (c2.encode b).toNat * 2 ^ c1.width < 2 ^ c2.width * 2 ^ c1.width :=
          Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
        have h2 : 2 ^ c2.width * 2 ^ c1.width = 2 ^ (c1.width + c2.width) := by
          rw [Nat.pow_add, Nat.mul_comm]
        have h3 : 2 ^ (c1.width + c2.width) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsum
        omega
      rw [UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (Nat.lt_trans hw1 (by decide)), hmod1, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt hmul]
    rw [UInt64.toNat_or, hsh]
    exact Nat.or_lt_two_pow
      (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
      (by
        have h1 : (c2.encode b).toNat * 2 ^ c1.width < 2 ^ c2.width * 2 ^ c1.width :=
          Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
        rw [Nat.pow_add, Nat.mul_comm (2 ^ c1.width)]; exact h1)
  decode_encode s := by
    let a := (toProd s).1
    let b := (toProd s).2
    have ha := c1.encode_lt a
    have hb := c2.encode_lt b
    have hw1 : c1.width < 64 := by omega
    have hsum : c1.width + c2.width < 64 := by omega
    have hmod1 : c1.width % 64 = c1.width := Nat.mod_eq_of_lt hw1
    have hshNat : (c2.encode b <<< c1.width.toUInt64).toNat =
        (c2.encode b).toNat * 2 ^ c1.width := by
      have hmul : (c2.encode b).toNat * 2 ^ c1.width < 2 ^ 64 := by
        have h1 : (c2.encode b).toNat * 2 ^ c1.width < 2 ^ c2.width * 2 ^ c1.width :=
          Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
        have h2 : 2 ^ c2.width * 2 ^ c1.width = 2 ^ (c1.width + c2.width) := by
          rw [Nat.pow_add, Nat.mul_comm]
        have h3 : 2 ^ (c1.width + c2.width) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsum
        omega
      rw [UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (Nat.lt_trans hw1 (by decide)), hmod1, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt hmul]
    have hadd : (c1.encode a).toNat ||| (c2.encode b).toNat * 2 ^ c1.width =
        (c1.encode a).toNat + (c2.encode b).toNat * 2 ^ c1.width := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or]
      by_cases hk : k < c1.width
      · have hzero : ((c2.encode b).toNat * 2 ^ c1.width).testBit k = false := by
          rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [Nat.not_le.mpr hk]
        have h1 : ((c1.encode a).toNat + (c2.encode b).toNat * 2 ^ c1.width).testBit k =
            (c1.encode a).toNat.testBit k := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ ha]; simp [hk]
        rw [hzero, Bool.or_false, h1]
      · have hle : c1.width ≤ k := Nat.le_of_not_lt hk
        have hzero : (c1.encode a).toNat.testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
        have h1 : ((c1.encode a).toNat + (c2.encode b).toNat * 2 ^ c1.width).testBit k =
            (c2.encode b).toNat.testBit (k - c1.width) := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ ha]; simp [hk]
        rw [hzero, Bool.false_or, h1, Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [hle]
    have hlow : ((c1.encode a ||| (c2.encode b <<< c1.width.toUInt64)) &&&
        (((1 : UInt64) <<< c1.width.toUInt64) - 1)) = c1.encode a := by
      apply UInt64.toNat_inj.mp
      have hmask : (((1 : UInt64) <<< c1.width.toUInt64) - 1).toNat = 2 ^ c1.width - 1 := by
        have hpow : 1 * 2 ^ c1.width < 2 ^ 64 := by
          simpa using Nat.pow_lt_pow_right (by decide) hw1
        have h1sh : ((1 : UInt64) <<< c1.width.toUInt64).toNat = 2 ^ c1.width := by
          rw [UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_trans hw1 (by decide)), hmod1, Nat.shiftLeft_eq]
          simpa using Nat.mod_eq_of_lt hpow
        have hge : (1 : UInt64).toNat ≤ ((1 : UInt64) <<< c1.width.toUInt64).toNat := by
          rw [h1sh]; exact Nat.one_le_two_pow
        rw [UInt64.toNat_sub_of_le _ _ hge, h1sh]; rfl
      rw [UInt64.toNat_and, UInt64.toNat_or, hshNat, hmask, hadd,
          Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have hhigh : ((c1.encode a ||| (c2.encode b <<< c1.width.toUInt64)) >>> c1.width.toUInt64) =
        c2.encode b := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, UInt64.toNat_or, hshNat, hadd,
          Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hw1 (by decide)),
          hmod1, Nat.shiftRight_eq_div_pow,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    dsimp only
    rw [hlow, hhigh, c1.decode_encode, c2.decode_encode]
    exact hround s

/-- O(1) zero-allocation `BitCodec` for a pair `α × β` given explicit codecs `c1` and `c2`. -/
@[inline, instance_reducible] def BitCodec.prod {α β : Type}
    (c1 : BitCodec α) (c2 : BitCodec β)
    (hw : c1.width + c2.width ≤ 62) : BitCodec (α × β) :=
  @BitCodec.ofProd2 (α × β) α β c1 c2 id Prod.mk (fun ⟨_, _⟩ => rfl) hw

/-! ## Finite-Set Codomain `BitCodec` Instances (`BitVecAsFinset`, `ArrayAsFinset`, `OrdList`, `OrdArray`) -/

/-- O(1) zero-allocation `BitCodec` for `Veil.BitVecAsFinset D` (`card D ≤ 62`),
    encoding the subset directly as its `card D`-bit mask in `UInt64`. -/
@[inline, instance_reducible] def BitCodec.ofBitVecAsFinset (D : Type) [fe : Veil.FinEncodable D]
    (hcard : fe.card ≤ 62) : BitCodec (Veil.BitVecAsFinset D) where
  width := max 1 fe.card
  hwidth := by omega
  encode s := s.bits.toNat.toUInt64
  decode u := ⟨BitVec.ofNat fe.card u.toNat⟩
  encode_lt s := by
    have hlt : s.bits.toNat < 2 ^ fe.card := s.bits.isLt
    have hle : 2 ^ fe.card ≤ 2 ^ max 1 fe.card :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have h64 : 2 ^ max 1 fe.card < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hval : s.bits.toNat < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_lt_of_le hlt hle) h64
    simpa [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hval] using
      Nat.lt_of_lt_of_le hlt hle
  decode_encode s := by
    have hlt : s.bits.toNat < 2 ^ fe.card := s.bits.isLt
    have h64 : 2 ^ fe.card < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hval : s.bits.toNat < 2 ^ 64 := Nat.lt_trans hlt h64
    apply Veil.BitVecAsFinset.ext
    apply BitVec.eq_of_toNat_eq
    simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hval]

/-- O(1) zero-allocation `BitCodec` for `Veil.ArrayAsFinset D` (`card D ≤ 62`),
    encoding the subset directly as its `card D`-bit mask in `UInt64`. -/
@[inline, instance_reducible] def BitCodec.ofArrayAsFinset (D : Type) [fe : Veil.FinEncodable D]
    (hcard : fe.card ≤ 62) : BitCodec (Veil.ArrayAsFinset D) where
  width := max 1 fe.card
  hwidth := by omega
  encode s := s.val.bits.toNat.toUInt64
  decode u := ⟨⟨BitVec.ofNat fe.card u.toNat⟩, trivial⟩
  encode_lt s := by
    have hlt : s.val.bits.toNat < 2 ^ fe.card := s.val.bits.isLt
    have hle : 2 ^ fe.card ≤ 2 ^ max 1 fe.card :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have h64 : 2 ^ max 1 fe.card < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hval : s.val.bits.toNat < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_lt_of_le hlt hle) h64
    simpa [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hval] using
      Nat.lt_of_lt_of_le hlt hle
  decode_encode s := by
    have hlt : s.val.bits.toNat < 2 ^ fe.card := s.val.bits.isLt
    have h64 : 2 ^ fe.card < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hval : s.val.bits.toNat < 2 ^ 64 := Nat.lt_trans hlt h64
    apply Veil.ArrayAsFinset.ext
    apply PackedBitVec.ext
    apply BitVec.eq_of_toNat_eq
    simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hval]

private theorem one_shiftLeft_toNat {k : Nat} (hk : k < 64) :
    ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  have hpow : 1 * 2 ^ k < 2 ^ 64 := by simpa using Nat.pow_lt_pow_right (by decide) hk
  rw [UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk, UInt64.toNat_one, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hpow, Nat.one_mul]

private theorem getBit_eq_testBit (u : UInt64) {k : Nat} (hk : k < 64) :
    getBit u k.toUInt64 = u.toNat.testBit k := by
  unfold getBit
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  have hsh : ((u >>> k.toUInt64) &&& 1).toNat = (u.toNat >>> k) &&& 1 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.toUInt64, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk, UInt64.toNat_one]
  have htb : u.toNat.testBit k = ((u.toNat >>> k) &&& 1 != 0) := by
    rw [Nat.testBit, Nat.and_comm]
  rw [htb]
  cases h : ((u >>> k.toUInt64) &&& 1 == 0)
  · have hne : ((u >>> k.toUInt64) &&& 1) ≠ 0 := by simpa using h
    have hne' : (u.toNat >>> k) &&& 1 ≠ 0 := by
      intro heq; apply hne; apply UInt64.toNat_inj.mp; rw [hsh, heq]; rfl
    have hneBool : ((u.toNat >>> k) &&& 1 != 0) = true := bne_iff_ne.mpr hne'
    rw [hneBool]; simp [bne, h]
  · have heq : ((u >>> k.toUInt64) &&& 1) = 0 := by simpa using h
    have heq' : (u.toNat >>> k) &&& 1 = 0 := by rw [← hsh, heq]; rfl
    rw [heq']; simp [bne, h]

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
    have ha : (fe.equiv a).val < fe.card := (fe.equiv a).isLt
    have hlt64 : (fe.equiv a).val < 64 := by omega
    have hpow : 2 ^ (fe.equiv a).val < 2 ^ max 1 fe.card :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    rw [UInt64.toNat_or, one_shiftLeft_toNat hlt64]
    exact Nat.or_lt_two_pow hacc hpow

theorem encodeFinList_testBit {D : Type} [fe : Veil.FinEncodable D] (hcard : fe.card ≤ 62)
    (l : List D) (acc : UInt64) (x : D) :
    (encodeFinList l acc).toNat.testBit (fe.equiv x).val = true ↔
      acc.toNat.testBit (fe.equiv x).val = true ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp [encodeFinList]
  | cons a t ih =>
    simp only [encodeFinList, ih, List.mem_cons]
    have hlt64 : (fe.equiv a).val < 64 := Nat.lt_of_lt_of_le (fe.equiv a).isLt (by omega)
    rw [UInt64.toNat_or, one_shiftLeft_toNat hlt64, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq]
    have heq : ((fe.equiv a).val = (fe.equiv x).val) ↔ (x = a) := by
      constructor
      · intro h; exact (fe.equiv.injective (Fin.ext h)).symm
      · intro h; subst h; rfl
    rw [heq, or_assoc]

@[inline] def decodeOrdListGo {D : Type} [Ord D] [Std.TransOrd D] [Std.LawfulEqOrd D]
    [fe : Veil.FinEncodable D] (u : UInt64) : (i : Nat) → i ≤ fe.card → OrdList D → OrdList D
  | 0, _, acc => acc
  | i + 1, hi, acc =>
    let acc' :=
      if getBit u i.toUInt64 then
        let a := fe.equiv.symm ⟨i, by omega⟩
        ⟨OrdList.sortedInsertNoDup a acc.val,
         OrdList.sortedInsertNoDup_sorted a acc.val acc.property⟩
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
    rw [decodeOrdListGo_mem hcard u i (by omega)]
    have hi64 : i < 64 := by omega
    rw [getBit_eq_testBit u hi64]
    have hsymm : (x = fe.equiv.symm ⟨i, by omega⟩) ↔ (fe.equiv x).val = i := by
      constructor
      · intro h; subst h; simp
      · intro h
        apply fe.equiv.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext h
    cases hb : u.toNat.testBit i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hm | ⟨hlt, ht⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨by omega, ht⟩
      · rintro (hm | ⟨hlt, ht⟩)
        · exact Or.inl hm
        · have hne : (fe.equiv x).val ≠ i := by
            intro heq; rw [heq, hb] at ht; cases ht
          exact Or.inr ⟨by omega, ht⟩
    · simp only [↓reduceIte, OrdList.sortedInsertNoDup_mem, hsymm]
      constructor
      · rintro ((heq | hm) | ⟨hlt, ht⟩)
        · exact Or.inr ⟨by omega, by rw [heq]; exact hb⟩
        · exact Or.inl hm
        · exact Or.inr ⟨by omega, ht⟩
      · rintro (hm | ⟨hlt, ht⟩)
        · exact Or.inl (Or.inr hm)
        · by_cases heq : (fe.equiv x).val = i
          · exact Or.inl (Or.inl heq)
          · exact Or.inr ⟨by omega, ht⟩

/-- Canonical `card D`-bit mask `BitCodec` for `OrdList D` (`card D ≤ 62`),
    enabling unmodified `TSet`-based Veil modules (e.g. `BcastByz`) to pack directly into
    `Packed1`/`PackedK` with zero boilerplate. -/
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

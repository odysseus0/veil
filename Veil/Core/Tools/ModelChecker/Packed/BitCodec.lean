module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Frontend.DSL.State.Types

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

end Veil.ModelChecker.Packed

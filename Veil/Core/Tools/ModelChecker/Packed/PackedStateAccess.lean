module

public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec

/-!
# Generic `Packed1` / `Packed2` Field Combinators for `StateAccess`

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms.
Provides `@[inline]` arity-0 (individual) and arity-1 (relation/function) bit-slice
getters and setters matching Veil's `CanonicalField` / `FieldUpdatePat` directly,
so any finite-domain Veil module's `State.Label` can implement `StateAccess ... UInt64`
or `StateAccess ... Packed2` in ~1 line per field (generated automatically from `Layout.lean`).
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-! ## Arity-0 (Individual) Field Accessors on a 62-bit `UInt64` Lane -/

@[inline] def packedGet0 {V : Type} [BitCodec V] (off : UInt64) (w : UInt64) :
    Veil.CanonicalField [] V :=
  BitCodec.getAt (α := V) w off

@[inline] def packedSet0 {V : Type} [BitCodec V] (off : UInt64)
    (_fa : Veil.FieldUpdatePat []) (v : Veil.CanonicalField [] V) (w : UInt64) : UInt64 :=
  BitCodec.setAt (α := V) w off v

@[inline] def packedGetBool0 (off : UInt64) (w : UInt64) : Veil.CanonicalField [] Bool :=
  getBit w off

@[inline] def packedSetBool0 (off : UInt64)
    (_fa : Veil.FieldUpdatePat []) (v : Veil.CanonicalField [] Bool) (w : UInt64) : UInt64 :=
  setBit w off v

/-! ## Arity-1 (Relation / 1-Arg Function `D → V`) Field Accessors on a 62-bit `UInt64` Lane -/

@[inline] def packedGet1 {D V : Type} [fe : Veil.FinEncodable D] [c : BitCodec V]
    (off : UInt64) (w : UInt64) : Veil.CanonicalField [D] V :=
  fun d =>
    let idx := (fe.equiv d).val.toUInt64
    BitCodec.getAt (α := V) w (off + idx * c.width.toUInt64)

@[inline] def packedSet1 {D V : Type} [fe : Veil.FinEncodable D] [c : BitCodec V]
    (off : UInt64) (fa : Veil.FieldUpdatePat [D]) (v : Veil.CanonicalField [D] V) (w : UInt64) : UInt64 :=
  match fa with
  | (some d, ()) =>
    let idx := (fe.equiv d).val.toUInt64
    BitCodec.setAt (α := V) w (off + idx * c.width.toUInt64) (v d)
  | (none, ()) =>
    let rec go (rem i : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h : i < fe.card then
          let d := fe.equiv.invFun ⟨i, h⟩
          let w' := BitCodec.setAt (α := V) w (off + i.toUInt64 * c.width.toUInt64) (v d)
          go rem' (i + 1) w'
        else w
    go fe.card 0 w

@[inline] def packedGetRel1 {D : Type} [fe : Veil.FinEncodable D]
    (off : UInt64) (w : UInt64) : Veil.CanonicalField [D] Bool :=
  fun d =>
    let idx := (fe.equiv d).val.toUInt64
    getBit w (off + idx)

@[inline] def packedSetRel1 {D : Type} [fe : Veil.FinEncodable D]
    (off : UInt64) (fa : Veil.FieldUpdatePat [D]) (v : Veil.CanonicalField [D] Bool) (w : UInt64) : UInt64 :=
  match fa with
  | (some d, ()) =>
    let idx := (fe.equiv d).val.toUInt64
    setBit w (off + idx) (v d)
  | (none, ()) =>
    let rec go (rem i : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h : i < fe.card then
          let d := fe.equiv.invFun ⟨i, h⟩
          let w' := setBit w (off + i.toUInt64) (v d)
          go rem' (i + 1) w'
        else w
    go fe.card 0 w

/-! ## Arity-2 (`D₁ → D₂ → V`) Field Accessors on a 62-bit `UInt64` Lane -/

@[inline] def packedGet2 {D₁ D₂ V : Type} [fe1 : Veil.FinEncodable D₁] [fe2 : Veil.FinEncodable D₂] [c : BitCodec V]
    (off : UInt64) (w : UInt64) : Veil.CanonicalField [D₁, D₂] V :=
  fun d1 d2 =>
    let idx := ((fe1.equiv d1).val * fe2.card + (fe2.equiv d2).val).toUInt64
    BitCodec.getAt (α := V) w (off + idx * c.width.toUInt64)

@[inline] def packedSet2 {D₁ D₂ V : Type} [fe1 : Veil.FinEncodable D₁] [fe2 : Veil.FinEncodable D₂] [c : BitCodec V]
    (off : UInt64) (fa : Veil.FieldUpdatePat [D₁, D₂]) (v : Veil.CanonicalField [D₁, D₂] V) (w : UInt64) : UInt64 :=
  let card2 := fe2.card
  let width := c.width.toUInt64
  match fa with
  | (some d1, some d2, ()) =>
    let idx := ((fe1.equiv d1).val * card2 + (fe2.equiv d2).val).toUInt64
    BitCodec.setAt (α := V) w (off + idx * width) (v d1 d2)
  | (some d1, none, ()) =>
    let base := (fe1.equiv d1).val * card2
    let rec go2 (rem j : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h2 : j < card2 then
          let d2 := fe2.equiv.invFun ⟨j, h2⟩
          let w' := BitCodec.setAt (α := V) w (off + (base + j).toUInt64 * width) (v d1 d2)
          go2 rem' (j + 1) w'
        else w
    go2 card2 0 w
  | (none, some d2, ()) =>
    let j := (fe2.equiv d2).val
    let rec go1 (rem i : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h1 : i < fe1.card then
          let d1 := fe1.equiv.invFun ⟨i, h1⟩
          let w' := BitCodec.setAt (α := V) w (off + (i * card2 + j).toUInt64 * width) (v d1 d2)
          go1 rem' (i + 1) w'
        else w
    go1 fe1.card 0 w
  | (none, none, ()) =>
    let rec goAll2 (d1 : D₁) (base rem j : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h2 : j < card2 then
          let d2 := fe2.equiv.invFun ⟨j, h2⟩
          let w' := BitCodec.setAt (α := V) w (off + (base + j).toUInt64 * width) (v d1 d2)
          goAll2 d1 base rem' (j + 1) w'
        else w
    let rec goAll1 (rem i : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h1 : i < fe1.card then
          let d1 := fe1.equiv.invFun ⟨i, h1⟩
          let w' := goAll2 d1 (i * card2) card2 0 w
          goAll1 rem' (i + 1) w'
        else w
    goAll1 fe1.card 0 w

@[inline] def packedGetRel2 {D₁ D₂ : Type} [fe1 : Veil.FinEncodable D₁] [fe2 : Veil.FinEncodable D₂]
    (off : UInt64) (w : UInt64) : Veil.CanonicalField [D₁, D₂] Bool :=
  fun d1 d2 =>
    let idx := ((fe1.equiv d1).val * fe2.card + (fe2.equiv d2).val).toUInt64
    getBit w (off + idx)

@[inline] def packedSetRel2 {D₁ D₂ : Type} [fe1 : Veil.FinEncodable D₁] [fe2 : Veil.FinEncodable D₂]
    (off : UInt64) (fa : Veil.FieldUpdatePat [D₁, D₂]) (v : Veil.CanonicalField [D₁, D₂] Bool) (w : UInt64) : UInt64 :=
  let card2 := fe2.card
  match fa with
  | (some d1, some d2, ()) =>
    let idx := ((fe1.equiv d1).val * card2 + (fe2.equiv d2).val).toUInt64
    setBit w (off + idx) (v d1 d2)
  | (some d1, none, ()) =>
    let base := (fe1.equiv d1).val * card2
    let rec go2 (rem j : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h2 : j < card2 then
          let d2 := fe2.equiv.invFun ⟨j, h2⟩
          let w' := setBit w (off + (base + j).toUInt64) (v d1 d2)
          go2 rem' (j + 1) w'
        else w
    go2 card2 0 w
  | (none, some d2, ()) =>
    let j := (fe2.equiv d2).val
    let rec go1 (rem i : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h1 : i < fe1.card then
          let d1 := fe1.equiv.invFun ⟨i, h1⟩
          let w' := setBit w (off + (i * card2 + j).toUInt64) (v d1 d2)
          go1 rem' (i + 1) w'
        else w
    go1 fe1.card 0 w
  | (none, none, ()) =>
    let rec goAll2 (d1 : D₁) (base rem j : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h2 : j < card2 then
          let d2 := fe2.equiv.invFun ⟨j, h2⟩
          let w' := setBit w (off + (base + j).toUInt64) (v d1 d2)
          goAll2 d1 base rem' (j + 1) w'
        else w
    let rec goAll1 (rem i : Nat) (w : UInt64) : UInt64 :=
      match rem with
      | 0 => w
      | rem' + 1 =>
        if h1 : i < fe1.card then
          let d1 := fe1.equiv.invFun ⟨i, h1⟩
          let w' := goAll2 d1 (i * card2) card2 0 w
          goAll1 rem' (i + 1) w'
        else w
    goAll1 fe1.card 0 w

/-! ## O(1) Generic Bitmask Combinators for Arity-1 Relations (3-Axiom SWAR Primitives) -/

/-- Bitmask `((1 <<< count) - 1)` for a contiguous `count`-bit relation (`count ≤ 62`). -/
@[inline] def rel1Mask (count : UInt64) : UInt64 :=
  ((1 : UInt64) <<< count) - 1

/-- O(1) universal check: all `count` bits starting at `off` in `w` are `1`. -/
@[inline] def allRel1 (off count : UInt64) (w : UInt64) : Bool :=
  let m := rel1Mask count
  ((w >>> off) &&& m) == m

/-- O(1) existential check: at least one of the `count` bits starting at `off` in `w` is `1`. -/
@[inline] def anyRel1 (off count : UInt64) (w : UInt64) : Bool :=
  ((w >>> off) &&& rel1Mask count) != 0

/-- O(1) bulk copy of a `count`-bit relation from `srcOff` to `dstOff` within `w`. -/
@[inline] def copyRel1 (srcOff dstOff count : UInt64) (w : UInt64) : UInt64 :=
  let m := rel1Mask count
  let bits := (w >>> srcOff) &&& m
  (w &&& (~~~(m <<< dstOff))) ||| (bits <<< dstOff)

/-- O(1) bulk fill of a `count`-bit relation starting at `off` with constant `b`. -/
@[inline] def setAllRel1 (off count : UInt64) (b : Bool) (w : UInt64) : UInt64 :=
  let m := (rel1Mask count) <<< off
  if b then w ||| m else w &&& (~~~m)

/-! ## `Packed2` & `Packed4` Lane Lift Helpers -/

@[inline] def onW0 (f : UInt64 → UInt64) (p : Packed2) : Packed2 :=
  ⟨f p.w0, p.w1⟩

@[inline] def onW1 (f : UInt64 → UInt64) (p : Packed2) : Packed2 :=
  ⟨p.w0, f p.w1⟩

@[inline] def Packed4.onW0 (f : UInt64 → UInt64) (p : Packed4) : Packed4 :=
  ⟨f p.w0, p.w1, p.w2, p.w3⟩

@[inline] def Packed4.onW1 (f : UInt64 → UInt64) (p : Packed4) : Packed4 :=
  ⟨p.w0, f p.w1, p.w2, p.w3⟩

@[inline] def Packed4.onW2 (f : UInt64 → UInt64) (p : Packed4) : Packed4 :=
  ⟨p.w0, p.w1, f p.w2, p.w3⟩

@[inline] def Packed4.onW3 (f : UInt64 → UInt64) (p : Packed4) : Packed4 :=
  ⟨p.w0, p.w1, p.w2, f p.w3⟩

@[inline] def onW2 (f : UInt64 → UInt64) (p : Packed4) : Packed4 :=
  Packed4.onW2 f p

@[inline] def onW3 (f : UInt64 → UInt64) (p : Packed4) : Packed4 :=
  Packed4.onW3 f p

end Veil.ModelChecker.Packed

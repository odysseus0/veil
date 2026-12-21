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

/-! ## `Packed2` Lane Lift Helpers -/

@[inline] def onW0 (f : UInt64 → UInt64) (p : Packed2) : Packed2 :=
  ⟨f p.w0, p.w1⟩

@[inline] def onW1 (f : UInt64 → UInt64) (p : Packed2) : Packed2 :=
  ⟨p.w0, f p.w1⟩

end Veil.ModelChecker.Packed

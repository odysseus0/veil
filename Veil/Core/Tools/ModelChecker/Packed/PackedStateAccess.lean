module

public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec

/-!
# Arity-Generic & Multi-Chunk `PackedK` Field Combinators for `StateAccess`

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms.
Provides `@[macro_inline]` arity-generic (`0, 1, 2, 3, 4, ...`) bit-slice getters and setters
matching Veil's `CanonicalField doms cod` / `FieldUpdatePat doms` directly on universal `PackedK`
(all `K ≥ 1`), including multi-chunk (`> 62b` wide field) accessors with zero heap allocation on reads.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Structural unboxed loop over `0 .. n - 1` with `@[specialize]` body (strictly 3 axioms). -/
@[inline] def foldFinIdx {S : Type} (n : Nat) (s : S) (f : (i : Nat) → i < n → S → S) : S :=
  let rec @[specialize] go (rem i : Nat) (s : S) : S :=
    match rem with
    | 0 => s
    | rem' + 1 =>
      if hi : i < n then go rem' (i + 1) (f i hi s) else s
  go n 0 s

/-- Recursive finite-domain flattening for arbitrary arity `doms : List Type` over Veil's
    `CanonicalField doms V` and `FieldUpdatePat doms`. Expands via `@[macro_inline]` into
    straight-line Horner index arithmetic with zero allocations on point reads/writes. -/
class FinDomain (doms : List Type) where
  card    : Nat
  get     : {V : Type} → (Nat → V) → Veil.CanonicalField doms V
  getFrom : {V : Type} → (Nat → V) → Nat → Veil.CanonicalField doms V
  set     : {V S : Type} → (Nat → V → S → S) → Veil.FieldUpdatePat doms → Veil.CanonicalField doms V → S → S
  setFrom : {V S : Type} → (Nat → V → S → S) → Nat → Veil.FieldUpdatePat doms → Veil.CanonicalField doms V → S → S

@[macro_inline] instance : FinDomain [] where
  card := 1
  get read := read 0
  getFrom read base := read base
  set write _ v s := write 0 v s
  setFrom write base _ v s := write base v s

@[macro_inline] instance {D : Type} {ds : List Type} [fe : Veil.FinEncodable D] [rest : FinDomain ds] :
    FinDomain (D :: ds) where
  card := fe.card * rest.card
  get read := fun d => rest.getFrom read (fe.equiv d).val
  getFrom read base := fun d => rest.getFrom read (base * fe.card + (fe.equiv d).val)
  set write fa v s :=
    match fa with
    | (some d, fa') => rest.setFrom write (fe.equiv d).val fa' (v d) s
    | (none, fa') =>
      foldFinIdx fe.card s fun i hi s' =>
        rest.setFrom write i fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s'
  setFrom write base fa v s :=
    match fa with
    | (some d, fa') => rest.setFrom write (base * fe.card + (fe.equiv d).val) fa' (v d) s
    | (none, fa') =>
      let b := base * fe.card
      foldFinIdx fe.card s fun i hi s' =>
        rest.setFrom write (b + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s'

/-! ## Single-Lane (`≤ 62b`) Arity-Generic Field Accessors on `PackedK` -/

@[macro_inline] def packedGet {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (lane : USize) (off : UInt64) (p : @& PackedK) : Veil.CanonicalField doms V :=
  let w := p.getWord lane
  fd.get fun idx => BitCodec.getAt (α := V) w (off + idx.toUInt64 * c.width.toUInt64)

@[macro_inline] def packedSet {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (lane : USize) (off : UInt64) (fa : Veil.FieldUpdatePat doms)
    (v : Veil.CanonicalField doms V) (p : PackedK) : PackedK :=
  p.modifyWord lane fun w =>
    fd.set (fun idx val w' => BitCodec.setAt (α := V) w' (off + idx.toUInt64 * c.width.toUInt64) val) fa v w

/-! ## Multi-Chunk Wide-Field (`> 62b`) Arity-Generic Accessors on `PackedK` -/

/-- Register fast path for 2-chunk wide fields (no division or table load). -/
@[macro_inline] def packedGetChunked2 {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (p : @& PackedK) : Veil.CanonicalField doms V :=
  fd.get fun idx =>
    let i := idx.toUInt64
    if i < epc then BitCodec.getAt (α := V) (p.getWord lane0) (off0 + i * c.width.toUInt64)
    else BitCodec.getAt (α := V) (p.getWord lane1) (off1 + (i - epc) * c.width.toUInt64)

@[macro_inline] def packedSetChunked2 {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK) : PackedK :=
  fd.set (fun idx val p' =>
    let i := idx.toUInt64
    if i < epc then
      p'.modifyWord lane0 fun w => BitCodec.setAt (α := V) w (off0 + i * c.width.toUInt64) val
    else
      p'.modifyWord lane1 fun w => BitCodec.setAt (α := V) w (off1 + (i - epc) * c.width.toUInt64) val)
    fa v p

/-- General N-chunk (`N ≥ 3`) wide-field accessors using a hoisted static table of `(wordIdx <<< 6) ||| bitOff`. -/
@[macro_inline] def packedGetChunked {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (chunks : @& Array Nat) (epc : UInt64) (p : @& PackedK) : Veil.CanonicalField doms V :=
  fd.get fun idx =>
    let i := idx.toUInt64
    let ci := (i / epc).toUSize
    if h : ci.toNat < chunks.size then
      let loc := (chunks.uget ci h).toUInt64
      BitCodec.getAt (α := V) (p.getWord (loc >>> 6).toUSize) ((loc &&& 63) + (i % epc) * c.width.toUInt64)
    else c.decode 0

@[macro_inline] def packedSetChunked {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (chunks : @& Array Nat) (epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK) : PackedK :=
  fd.set (fun idx val p' =>
    let i := idx.toUInt64
    let ci := (i / epc).toUSize
    if h : ci.toNat < chunks.size then
      let loc := (chunks.uget ci h).toUInt64
      let off := (loc &&& 63) + (i % epc) * c.width.toUInt64
      p'.modifyWord (loc >>> 6).toUSize fun w => BitCodec.setAt (α := V) w off val
    else p') fa v p

end Veil.ModelChecker.Packed

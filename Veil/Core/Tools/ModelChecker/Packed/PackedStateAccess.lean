module

public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec

/-!
# Arity-Generic & Multi-Chunk `Packed1` / `PackedK` Field Combinators for `StateAccess`

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms.
Provides `@[macro_inline]` / `@[inline]` arity-generic (`0, 1, 2, 3, 4, ...`) bit-slice
getters and setters matching Veil's `CanonicalField doms cod` / `FieldUpdatePat doms` directly,
plus multi-chunk (`> 62b` wide field) accessors on `PackedK` with zero heap allocation on reads,
so any finite-domain Veil module's `State.Label` can implement `StateAccess ... UInt64` (`K = 1`)
or `StateAccess ... PackedK` (arbitrary `K ≥ 2`).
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

/-! ## Arity-Generic Finite-Domain Flattening (`0, 1, 2, 3, 4, ...`) -/

/-- Structural unboxed loop over `0 .. n - 1` with `@[specialize]` body (strictly 3 axioms). -/
@[inline] def foldFinIdx {S : Type} (n : Nat) (s : S) (f : (i : Nat) → i < n → S → S) : S :=
  let rec @[specialize] go (rem i : Nat) (s : S) : S :=
    match rem with
    | 0 => s
    | rem' + 1 =>
      if hi : i < n then
        go rem' (i + 1) (f i hi s)
      else s
  go n 0 s

/-- Recursive finite-domain flattening for arbitrary arity `doms : List Type` over Veil's
    `CanonicalField doms V` and `FieldUpdatePat doms`. Expands via `@[macro_inline]` into
    straight-line Horner index arithmetic with zero allocations on point reads/writes and
    zero intermediate list allocations on wildcard `(none, ...)` updates. -/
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
  get read := fun d =>
    rest.getFrom read (fe.equiv d).val
  getFrom read base := fun d =>
    rest.getFrom read (base * fe.card + (fe.equiv d).val)
  set write fa v s :=
    match fa with
    | (some d, fa') =>
      rest.setFrom write (fe.equiv d).val fa' (v d) s
    | (none, fa') =>
      foldFinIdx fe.card s fun i hi s' =>
        rest.setFrom write i fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s'
  setFrom write base fa v s :=
    match fa with
    | (some d, fa') =>
      rest.setFrom write (base * fe.card + (fe.equiv d).val) fa' (v d) s
    | (none, fa') =>
      let b := base * fe.card
      foldFinIdx fe.card s fun i hi s' =>
        rest.setFrom write (b + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s'

/-! ## Arity-Generic Single-Lane (`≤ 62b`) Field Accessors on `UInt64` -/

@[macro_inline] def packedGet {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (off : UInt64) (w : UInt64) : Veil.CanonicalField doms V :=
  fd.get (fun idx => BitCodec.getAt (α := V) w (off + idx.toUInt64 * c.width.toUInt64))

@[macro_inline] def packedSet {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (off : UInt64) (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (w : UInt64) : UInt64 :=
  fd.set (fun idx val w' => BitCodec.setAt (α := V) w' (off + idx.toUInt64 * c.width.toUInt64) val) fa v w

@[macro_inline] def packedGetRel {doms : List Type} [fd : FinDomain doms]
    (off : UInt64) (w : UInt64) : Veil.CanonicalField doms Bool :=
  fd.get (fun idx => getBit w (off + idx.toUInt64))

@[macro_inline] def packedSetRel {doms : List Type} [fd : FinDomain doms]
    (off : UInt64) (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms Bool) (w : UInt64) : UInt64 :=
  fd.set (fun idx val w' => setBit w' (off + idx.toUInt64) val) fa v w

/-! ## Arity-Generic Multi-Chunk Wide-Field (`> 62b`) Accessors on `PackedK` -/

/-- Pack `(wordIdx, bitOff)` into a single unboxed tagged `Nat` scalar (`bitOff < 62 < 64`). -/
@[inline] def encodeChunkLoc (wordIdx bitOff : Nat) : Nat :=
  (wordIdx <<< 6) ||| bitOff

@[inline] def chunkWordIdx (loc : UInt64) : USize := (loc >>> 6).toUSize
@[inline] def chunkBitOff (loc : UInt64) : UInt64 := loc &&& 63

@[inline] def readChunked2 {V : Type} [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (p : @& PackedK) (idx : Nat) : V :=
  let idx64 := idx.toUInt64
  if idx64 < epc then
    BitCodec.getAt (α := V) (PackedK.getWord p lane0) (off0 + idx64 * c.width.toUInt64)
  else
    BitCodec.getAt (α := V) (PackedK.getWord p lane1) (off1 + (idx64 - epc) * c.width.toUInt64)

@[inline] def writeChunked2 {V : Type} [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (idx : Nat) (val : V) (p : PackedK) : PackedK :=
  let idx64 := idx.toUInt64
  if idx64 < epc then
    let off := off0 + idx64 * c.width.toUInt64
    PackedK.modifyWord lane0 (fun w => BitCodec.setAt (α := V) w off val) p
  else
    let off := off1 + (idx64 - epc) * c.width.toUInt64
    PackedK.modifyWord lane1 (fun w => BitCodec.setAt (α := V) w off val) p

@[inline] def readRelChunked2
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (p : @& PackedK) (idx : Nat) : Bool :=
  let idx64 := idx.toUInt64
  if idx64 < epc then
    getBit (PackedK.getWord p lane0) (off0 + idx64)
  else
    getBit (PackedK.getWord p lane1) (off1 + (idx64 - epc))

@[inline] def writeRelChunked2
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (idx : Nat) (val : Bool) (p : PackedK) : PackedK :=
  let idx64 := idx.toUInt64
  if idx64 < epc then
    let off := off0 + idx64
    PackedK.modifyWord lane0 (fun w => setBit w off val) p
  else
    let off := off1 + (idx64 - epc)
    PackedK.modifyWord lane1 (fun w => setBit w off val) p

@[macro_inline] def packedGetKChunked2 {doms : List Type} {V : Type} [fd : FinDomain doms] [BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (p : @& PackedK) : Veil.CanonicalField doms V :=
  fd.get (fun idx => readChunked2 (V := V) lane0 lane1 off0 off1 epc p idx)

@[macro_inline] def packedSetKChunked2 {doms : List Type} {V : Type} [fd : FinDomain doms] [BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK) : PackedK :=
  fd.set (fun idx val p' => writeChunked2 (V := V) lane0 lane1 off0 off1 epc idx val p') fa v p

@[macro_inline] def packedGetRelKChunked2 {doms : List Type} [fd : FinDomain doms]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (p : @& PackedK) : Veil.CanonicalField doms Bool :=
  fd.get (fun idx => readRelChunked2 lane0 lane1 off0 off1 epc p idx)

@[macro_inline] def packedSetRelKChunked2 {doms : List Type} [fd : FinDomain doms]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms Bool) (p : PackedK) : PackedK :=
  fd.set (fun idx val p' => writeRelChunked2 lane0 lane1 off0 off1 epc idx val p') fa v p

@[inline] def readChunked {V : Type} [c : BitCodec V]
    (chunks : @& Array Nat) (elemsPerChunk : UInt64) (p : @& PackedK) (idx : Nat) : V :=
  let idx64 := idx.toUInt64
  let ci := (idx64 / elemsPerChunk).toUSize
  let localIdx := idx64 % elemsPerChunk
  if h : ci.toNat < chunks.size then
    let loc := (chunks.uget ci h).toUInt64
    let w := PackedK.getWord p (chunkWordIdx loc)
    BitCodec.getAt (α := V) w (chunkBitOff loc + localIdx * c.width.toUInt64)
  else
    c.decode 0

@[inline] def writeChunked {V : Type} [c : BitCodec V]
    (chunks : @& Array Nat) (elemsPerChunk : UInt64) (idx : Nat) (val : V) (p : PackedK) : PackedK :=
  let idx64 := idx.toUInt64
  let ci := (idx64 / elemsPerChunk).toUSize
  let localIdx := idx64 % elemsPerChunk
  if h : ci.toNat < chunks.size then
    let loc := (chunks.uget ci h).toUInt64
    let off := chunkBitOff loc + localIdx * c.width.toUInt64
    PackedK.modifyWord (chunkWordIdx loc) (fun w => BitCodec.setAt (α := V) w off val) p
  else p

@[inline] def readRelChunked
    (chunks : @& Array Nat) (elemsPerChunk : UInt64) (p : @& PackedK) (idx : Nat) : Bool :=
  let idx64 := idx.toUInt64
  let ci := (idx64 / elemsPerChunk).toUSize
  let localIdx := idx64 % elemsPerChunk
  if h : ci.toNat < chunks.size then
    let loc := (chunks.uget ci h).toUInt64
    let w := PackedK.getWord p (chunkWordIdx loc)
    getBit w (chunkBitOff loc + localIdx)
  else
    false

@[inline] def writeRelChunked
    (chunks : @& Array Nat) (elemsPerChunk : UInt64) (idx : Nat) (val : Bool) (p : PackedK) : PackedK :=
  let idx64 := idx.toUInt64
  let ci := (idx64 / elemsPerChunk).toUSize
  let localIdx := idx64 % elemsPerChunk
  if h : ci.toNat < chunks.size then
    let loc := (chunks.uget ci h).toUInt64
    let off := chunkBitOff loc + localIdx
    PackedK.modifyWord (chunkWordIdx loc) (fun w => setBit w off val) p
  else p

/-- Arity-generic wide-field (`> 62b`) getter on `PackedK` (zero heap allocation on reads). -/
@[macro_inline] def packedGetKChunked {doms : List Type} {V : Type} [fd : FinDomain doms] [BitCodec V]
    (chunks : @& Array Nat) (elemsPerChunk : UInt64) (p : @& PackedK) : Veil.CanonicalField doms V :=
  fd.get (fun idx => readChunked (V := V) chunks elemsPerChunk p idx)

/-- Arity-generic wide-field (`> 62b`) setter on `PackedK`. -/
@[macro_inline] def packedSetKChunked {doms : List Type} {V : Type} [fd : FinDomain doms] [BitCodec V]
    (chunks : @& Array Nat) (elemsPerChunk : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK) : PackedK :=
  fd.set (fun idx val p' => writeChunked (V := V) chunks elemsPerChunk idx val p') fa v p

/-- Arity-generic wide-relation (`> 62b`, codomain `Bool`) getter on `PackedK` (zero heap allocation on reads). -/
@[macro_inline] def packedGetRelKChunked {doms : List Type} [fd : FinDomain doms]
    (chunks : @& Array Nat) (elemsPerChunk : UInt64) (p : @& PackedK) : Veil.CanonicalField doms Bool :=
  fd.get (fun idx => readRelChunked chunks elemsPerChunk p idx)

/-- Arity-generic wide-relation (`> 62b`, codomain `Bool`) setter on `PackedK`. -/
@[macro_inline] def packedSetRelKChunked {doms : List Type} [fd : FinDomain doms]
    (chunks : @& Array Nat) (elemsPerChunk : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms Bool) (p : PackedK) : PackedK :=
  fd.set (fun idx val p' => writeRelChunked chunks elemsPerChunk idx val p') fa v p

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

/-! ## Universal `PackedK` Lane Update Helper -/

/-- Apply a 62-bit lane update `f` to lane `lane` of a `PackedK` state (mutates in-place when RC=1). -/
@[inline] def onLane (lane : USize) (f : UInt64 → UInt64) (p : PackedK) : PackedK :=
  PackedK.modifyWord lane f p

end Veil.ModelChecker.Packed

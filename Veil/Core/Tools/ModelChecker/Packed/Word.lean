module

/-!
# Unboxed Packed State Words (`PackedK` for all `K ≥ 1`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Every finite-domain Veil state (`K ∈ 1..32`, up to `1,984` bits) is represented uniformly as
`PackedK`: a contiguous `Array Nat` of `K` unboxed 62-bit lanes (`< 2^62 < 2^63`).
Because every stored `Nat` (including `+ 1` occupied tags) is `< 2^63`, Lean 4 stores unboxed
tagged scalars inline in `Array Nat` with zero heap allocation and zero atomic RC traffic.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Fast 64-bit SplitMix64 avalanche mixer. -/
@[inline] def mix64 (h : UInt64) : UInt64 :=
  let h := (h ^^^ (h >>> 30)) * 0xbf58476d1ce4e5b9
  let h := (h ^^^ (h >>> 27)) * 0x94d049bb133111eb
  h ^^^ (h >>> 31)

/-- Universal packed state (`K ≥ 1` lanes of 62 bits stored as unboxed tagged `Nat` scalars).
    Single-field structure compiles with zero wrapper allocation while owning SplitMix64 `Hashable`. -/
structure PackedK where
  words : Array Nat
  deriving DecidableEq, Inhabited

theorem usize_sub_succ_lt (j k : USize) (hj : j < k) :
    k.toNat - (j + 1).toNat < k.toNat - j.toNat := by
  have h1 := USize.lt_iff_toNat_lt.mp hj
  have h2 : k.toNat < 2 ^ System.Platform.numBits := by simpa [USize.size] using k.toNat_lt_size
  have h3 : (j + 1).toNat = j.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Hash lanes `j .. k-1` starting at `base` in `arr` (pure unboxed `USize` loop). -/
@[inline] def hashSliceGo (arr : @& Array Nat) (base k j : USize) (h : UInt64) : UInt64 :=
  if hj : j < k then
    let idx := base + j
    if hlt : idx.toNat < arr.size then
      let w := (arr.uget idx hlt).toUInt64
      hashSliceGo arr base k (j + 1) (mix64 (h ^^^ (w + 0x9e3779b97f4a7c15)))
    else h
  else h
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

/-- Hash `k` raw `w.toNat` words starting at `base` in `arr` (unrolled lane 0 for zero-call `K=1`). -/
@[inline] def hashSlice (arr : @& Array Nat) (base k : USize) : UInt64 :=
  if h0 : base.toNat < arr.size then
    let w0 := (arr.uget base h0).toUInt64
    let h1 := mix64 (0x9e3779b97f4a7c15 ^^^ (w0 + 0x9e3779b97f4a7c15))
    if k == 1 then h1 else hashSliceGo arr base k 1 h1
  else 0x9e3779b97f4a7c15

/-- Hash an occupied `FlatPackedKSet` slot (lane `0` stores `w0 + 1`; lanes `1..k-1` store `w_j`). -/
@[inline] def hashSlotOccupied (slots : @& Array Nat) (base k : USize) : UInt64 :=
  if h0 : base.toNat < slots.size then
    let w0 := (slots.uget base h0 - 1).toUInt64
    let h1 := mix64 (0x9e3779b97f4a7c15 ^^^ (w0 + 0x9e3779b97f4a7c15))
    if k == 1 then h1 else hashSliceGo slots base k 1 h1
  else 0

/-- Copy lanes `j .. k-1` from `src[srcOff + j]` into an RC=1 scratch buffer `dst` in-place. -/
@[inline] def copySliceGo (dst : Array Nat) (src : @& Array Nat) (srcOff k j : USize) : Array Nat :=
  if hj : j < k then
    let sIdx := srcOff + j
    if hd : j.toNat < dst.size then
      if hs : sIdx.toNat < src.size then
        copySliceGo (dst.uset j (src.uget sIdx hs) hd) src srcOff k (j + 1)
      else dst
    else dst
  else dst
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

@[inline] def copySlice (dst : Array Nat) (src : @& Array Nat) (srcOff k : USize) : Array Nat :=
  if hd : 0 < dst.size then
    if hs : srcOff.toNat < src.size then
      let d1 := dst.uset 0 (src.uget srcOff hs) hd
      if k == 1 then d1 else copySliceGo d1 src srcOff k 1
    else dst
  else dst

/-- Append lanes `j .. k-1` from `src[srcOff + j]` onto a flat stride-`k` `Array Nat`. -/
@[inline] def pushSliceGo (dst : Array Nat) (src : @& Array Nat) (srcOff k j : USize) : Array Nat :=
  if hj : j < k then
    let sIdx := srcOff + j
    if hs : sIdx.toNat < src.size then
      pushSliceGo (dst.push (src.uget sIdx hs)) src srcOff k (j + 1)
    else dst
  else dst
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

@[inline] def pushSlice (dst : Array Nat) (src : @& Array Nat) (srcOff k : USize) : Array Nat :=
  if hs : srcOff.toNat < src.size then
    let d1 := dst.push (src.uget srcOff hs)
    if k == 1 then d1 else pushSliceGo d1 src srcOff k 1
  else dst

namespace PackedK

/-- Zero-initialized `K`-word packed state. -/
@[inline] def zero (k : Nat) : PackedK :=
  ⟨Array.replicate k 0⟩

/-- Read 62-bit lane `lane` from a borrowed `PackedK` state. -/
@[inline] def getWord (p : @& PackedK) (lane : USize) : UInt64 :=
  if h : lane.toNat < p.words.size then (p.words.uget lane h).toUInt64 else 0

/-- Update 62-bit lane `lane` of a `PackedK` state (mutates in-place when RC=1). -/
@[inline] def modifyWord (lane : USize) (f : UInt64 → UInt64) (p : PackedK) : PackedK :=
  let arr := p.words
  if h : lane.toNat < arr.size then
    let w := (arr.uget lane h).toUInt64
    ⟨arr.uset lane (f w).toNat h⟩
  else p

/-- Encode all `K` words into a single deterministic `Nat` fingerprint (violation path only). -/
def toFpNat (p : @& PackedK) : Nat :=
  p.words.foldr (fun w acc => (acc <<< 64) + w) 0

end PackedK

instance : Hashable PackedK where
  hash p := hashSlice p.words 0 p.words.size.toUSize

/-! ## Bit-Slice Accessors on a 62-bit `UInt64` Lane -/

/-- Read `width` bits starting at `off` from `w` (`mask = (1 <<< width) - 1`). -/
@[inline] def getSlice (w : UInt64) (off mask : UInt64) : UInt64 :=
  (w >>> off) &&& mask

/-- Write `val` (assumed `val &&& mask == val`) into `width` bits starting at `off`. -/
@[inline] def setSlice (w : UInt64) (off mask val : UInt64) : UInt64 :=
  (w &&& (~~~(mask <<< off))) ||| ((val &&& mask) <<< off)

/-- Read a single bit at `off`. -/
@[inline] def getBit (w : UInt64) (off : UInt64) : Bool :=
  ((w >>> off) &&& 1) != 0

end Veil.ModelChecker.Packed

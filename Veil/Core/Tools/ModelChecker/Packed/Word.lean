module

/-!
# Unboxed Packed State Words (`Packed1` for `K = 1`, `PackedK` for all `K ≥ 2`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Supports finite-domain Veil states with two clean representations:
- `Packed1`: `K = 1` (`≤ 62` bits), a single unboxed `UInt64` in one CPU register.
- `PackedK`: `K ≥ 2` (arbitrary `K × 62` bits), a contiguous `Array Nat` of `K` unboxed
  tagged scalars (`< 2^62 < 2^63`).

Each lane uses at most 62 bits so `lane.toNat + 1 < 2^63` is ALWAYS an unboxed tagged
scalar in Lean 4's `Array Nat` with zero heap allocation and zero atomic RC traffic.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Fast 64-bit SplitMix64 avalanche mixer. -/
@[inline] def mix64 (h : UInt64) : UInt64 :=
  let h := (h ^^^ (h >>> 30)) * 0xbf58476d1ce4e5b9
  let h := (h ^^^ (h >>> 27)) * 0x94d049bb133111eb
  h ^^^ (h >>> 31)

/-- 1-word packed state (`≤ 62` bits). -/
abbrev Packed1 := UInt64

@[inline] def Packed1.hash (w : Packed1) : UInt64 := mix64 w

/-- Arbitrary-width multi-word packed state (`K ≥ 2` lanes of 62 bits each, stored as unboxed
    tagged `Nat` scalars in a contiguous `Array Nat` of length `K`). Single-field structure
    compiles with zero wrapper allocation while owning a dedicated SplitMix64 `Hashable`. -/
structure PackedK where
  words : Array Nat
  deriving DecidableEq, Inhabited

theorem usize_sub_succ_lt (j k : USize) (hj : j < k) :
    k.toNat - (j + 1).toNat < k.toNat - j.toNat := by
  have h1 : j.toNat < k.toNat := USize.lt_iff_toNat_lt.mp hj
  have h2 : k.toNat < 2 ^ System.Platform.numBits := by
    simpa [USize.size] using k.toNat_lt_size
  have h3 : (j + 1).toNat = j.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Hash `k` raw `w.toNat` words starting at `base` in `arr` (pure unboxed `USize` loop). -/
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

/-- Hash `k` raw `w.toNat` words starting at `base` in `arr`. -/
@[inline] def hashSlice (arr : @& Array Nat) (base k : USize) : UInt64 :=
  hashSliceGo arr base k 0 0x9e3779b97f4a7c15

/-- Hash an occupied `FlatPackedKSet` slot (where lane `0` stores `w0 + 1` and lanes `1..k-1` store `w_j`). -/
@[inline] def hashSlotOccupied (slots : @& Array Nat) (base k : USize) : UInt64 :=
  if h0 : base.toNat < slots.size then
    let w0 := (slots.uget base h0 - 1).toUInt64
    let h1 := mix64 (0x9e3779b97f4a7c15 ^^^ (w0 + 0x9e3779b97f4a7c15))
    hashSliceGo slots base k 1 h1
  else 0

/-- Copy `k` words from `src[srcOff .. srcOff + k - 1]` into an RC=1 scratch buffer `dst` in-place. -/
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
  copySliceGo dst src srcOff k 0

/-- Append `k` words from `src[srcOff .. srcOff + k - 1]` onto a flat stride-`k` `Array Nat`. -/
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
  pushSliceGo dst src srcOff k 0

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

@[inline] def hash (p : @& PackedK) : UInt64 :=
  hashSlice p.words 0 p.words.size.toUSize

/-- Encode all `K` words into a single deterministic `Nat` fingerprint (violation path only). -/
def toFpNat (p : @& PackedK) : Nat :=
  let rec go (i shift acc : Nat) : Nat :=
    if hi : i < p.words.size then
      go (i + 1) (shift + 64) (acc + (p.words[i] <<< shift))
    else acc
  termination_by p.words.size - i
  go 0 0 0

end PackedK

instance : Hashable PackedK where
  hash := PackedK.hash

/-! ## Proved Bit-Slice Accessors on a 62-bit `UInt64` Lane -/

/-- Read `width` bits starting at `off` from `w` (`mask = (1 <<< width) - 1`). -/
@[inline] def getSlice (w : UInt64) (off mask : UInt64) : UInt64 :=
  (w >>> off) &&& mask

/-- Write `val` (assumed `val &&& mask == val`) into `width` bits starting at `off`. -/
@[inline] def setSlice (w : UInt64) (off mask val : UInt64) : UInt64 :=
  (w &&& (~~~(mask <<< off))) ||| ((val &&& mask) <<< off)

/-- Read a single bit at `off`. -/
@[inline] def getBit (w : UInt64) (off : UInt64) : Bool :=
  ((w >>> off) &&& 1) != 0

/-- Set or clear a single bit at `off`. -/
@[inline] def setBit (w : UInt64) (off : UInt64) (b : Bool) : UInt64 :=
  if b then w ||| (1 <<< off) else w &&& (~~~(1 <<< off))

end Veil.ModelChecker.Packed

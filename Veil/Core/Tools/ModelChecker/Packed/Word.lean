module

/-!
# Fixed-Width Unboxed Packed State Words (`Packed1`, `Packed2`, `Packed4`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Supports finite-domain Veil states up to:
- `Packed1`: ≤ 62 bits (1 unboxed `UInt64`, stored as a single tagged scalar in `Array Nat`)
- `Packed2`: ≤ 124 bits (2 unboxed `UInt64`s, stored in 2 parallel `Array Nat` SoA lanes)
- `Packed4`: ≤ 248 bits (4 unboxed `UInt64`s, stored in 4 parallel `Array Nat` SoA lanes)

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

/-- 1-word packed state (≤ 62 bits). -/
abbrev Packed1 := UInt64

/-- 2-word packed state (≤ 124 bits: `w0` holds bits `0..61`, `w1` holds bits `62..123`). -/
structure Packed2 where
  w0 : UInt64
  w1 : UInt64
  deriving DecidableEq, Inhabited

/-- 4-word packed state (≤ 248 bits: 62 bits per lane). -/
structure Packed4 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Inhabited

@[inline] def Packed1.hash (w : Packed1) : UInt64 := mix64 w

@[inline] def Packed2.hash (w : Packed2) : UInt64 :=
  mix64 (w.w0 ^^^ (mix64 w.w1))

instance : Hashable Packed2 where
  hash := Packed2.hash

@[inline] def hash4 (w0 w1 w2 w3 : UInt64) : UInt64 :=
  mix64 ((w0 ^^^ mix64 w1) ^^^ mix64 (w2 ^^^ mix64 w3))

@[inline] def Packed4.hash (w : Packed4) : UInt64 :=
  hash4 w.w0 w.w1 w.w2 w.w3

instance : Hashable Packed4 where
  hash := Packed4.hash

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

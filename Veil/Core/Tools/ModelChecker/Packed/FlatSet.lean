module

public import Veil.Core.Tools.ModelChecker.Packed.Word

/-!
# Unboxed Open-Addressed Hash Set (`FlatPackedKSet` for all `K ≥ 1`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Stores `K`-word states in 1 flat `Array Nat` of stride `K`:
`slots[slot * K + 0]` stores `0` (empty) or `w0.toNat + 1` (occupied), and
`slots[slot * K + j]` stores `w_j.toNat` for `1 ≤ j < K`.
Every element is `< 2^63` (unboxed tagged scalar, zero heap allocation, zero atomic RC),
with a 3-axiom proved capacity invariant `slots.size = (mask.toNat + 1) * k`.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

structure FlatPackedKSet where
  k     : Nat
  kUS   : USize
  slots : Array Nat
  mask  : USize
  count : Nat
  hk    : k > 0
  hcap  : slots.size = (mask.toNat + 1) * k

namespace FlatPackedKSet

def fallbackEmpty : FlatPackedKSet :=
  { k := 1, kUS := 1, slots := Array.replicate 1 0, mask := 0, count := 0,
    hk := by decide, hcap := by simp }

def empty (k : Nat) (pow2 : Nat := 16) : FlatPackedKSet :=
  let k' := max k 1
  let cap := 1 <<< pow2
  let slots := Array.replicate (cap * k') 0
  let mask : USize := (cap - 1).toUSize
  if hk : k' > 0 then
    if hcap : slots.size = (mask.toNat + 1) * k' then
      { k := k', kUS := k'.toUSize, slots, mask, count := 0, hk, hcap }
    else fallbackEmpty
  else fallbackEmpty

instance : Inhabited FlatPackedKSet := ⟨fallbackEmpty⟩

/-- Compare tail lanes `1 .. k-1` between `slots[dstBase + j]` and `src[srcBase + j]`. -/
@[inline] def eqTailGo (slots src : @& Array Nat) (dstBase srcBase k j : USize) : Bool :=
  if hj : j < k then
    let di := dstBase + j
    let si := srcBase + j
    if hd : di.toNat < slots.size then
      if hs : si.toNat < src.size then
        if slots.uget di hd == src.uget si hs then
          eqTailGo slots src dstBase srcBase k (j + 1)
        else false
      else false
    else false
  else true
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

@[inline] def containsAux (slots src : @& Array Nat) (mask kUS srcOff : USize) (k0 : Nat)
    (idx : USize) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let base := idx * kUS
    if h0 : base.toNat < slots.size then
      let v0 := slots.uget base h0
      if v0 == 0 then false
      else if v0 == k0 && (kUS == 1 || eqTailGo slots src base srcOff kUS 1) then true
      else containsAux slots src mask kUS srcOff k0 ((idx + 1) &&& mask) fuel'
    else false

/-- Zero-allocation membership test reading `K` contiguous words from `src[srcOff ..]` with hash `h`. -/
@[inline] def containsSliceH (t : @& FlatPackedKSet) (src : @& Array Nat) (srcOff : USize) (h : UInt64) : Bool :=
  if hs0 : srcOff.toNat < src.size then
    containsAux t.slots src t.mask t.kUS srcOff (src.uget srcOff hs0 + 1)
      (h.toUSize &&& t.mask) (t.mask.toNat + 1)
  else false

/-- Write tail lanes `1 .. k-1` from `src[srcBase + j]` into `slots[dstBase + j]` in-place. -/
@[inline] def writeTailAux (slots : Array Nat) (src : @& Array Nat) (dstBase srcBase : USize)
    (rem : Nat) (j : USize) : Array Nat :=
  match rem with
  | 0 => slots
  | rem' + 1 =>
    let di := dstBase + j
    let si := srcBase + j
    if hd : di.toNat < slots.size then
      if hs : si.toNat < src.size then
        writeTailAux (slots.uset di (src.uget si hs) hd) src dstBase srcBase rem' (j + 1)
      else slots
    else slots

theorem writeTailAux_size (slots src : Array Nat) (dstBase srcBase : USize)
    (rem : Nat) (j : USize) :
    (writeTailAux slots src dstBase srcBase rem j).size = slots.size := by
  induction rem generalizing slots j with
  | zero => rfl
  | succ rem' ih =>
    unfold writeTailAux; dsimp only
    split
    · split
      · rw [ih, Array.size_uset]
      · rfl
    · rfl

@[inline] def probeInsertAux (slots : Array Nat) (src : @& Array Nat)
    (mask kUS srcOff : USize) (k k0 : Nat) (idx : USize) (fuel : Nat) : Array Nat × Bool :=
  match fuel with
  | 0 => (slots, false)
  | fuel' + 1 =>
    let base := idx * kUS
    if h0 : base.toNat < slots.size then
      let v0 := slots.uget base h0
      if v0 == 0 then
        let s1 := slots.uset base k0 h0
        (if k == 1 then s1 else writeTailAux s1 src base srcOff (k - 1) 1, true)
      else if v0 == k0 && (kUS == 1 || eqTailGo slots src base srcOff kUS 1) then
        (slots, false)
      else
        probeInsertAux slots src mask kUS srcOff k k0 ((idx + 1) &&& mask) fuel'
    else (slots, false)

theorem probeInsertAux_size (slots src : Array Nat)
    (mask kUS srcOff : USize) (k k0 : Nat) (idx : USize) (fuel : Nat) :
    (probeInsertAux slots src mask kUS srcOff k k0 idx fuel).1.size = slots.size := by
  induction fuel generalizing idx with
  | zero => rfl
  | succ fuel' ih =>
    unfold probeInsertAux; dsimp only
    split
    · split
      · split <;> simp [writeTailAux_size]
      · split
        · rfl
        · exact ih ((idx + 1) &&& mask)
    · rfl

@[noinline] def grow (t : FlatPackedKSet) : FlatPackedKSet :=
  let oldCap := t.mask.toNat + 1
  let newCap := oldCap * 2
  let newMask : USize := (newCap - 1).toUSize
  let newSlots := Array.replicate (newCap * t.k) 0
  if hnew : newSlots.size = (newMask.toNat + 1) * t.k then
    let rec rehash (rem : Nat) (oldBase : USize) (dst : Array Nat)
        (hdst : dst.size = (newMask.toNat + 1) * t.k) :
        { a : Array Nat // a.size = (newMask.toNat + 1) * t.k } :=
      match rem with
      | 0 => ⟨dst, hdst⟩
      | rem' + 1 =>
        if h0 : oldBase.toNat < t.slots.size then
          let k0 := t.slots.uget oldBase h0
          if k0 == 0 then
            rehash rem' (oldBase + t.kUS) dst hdst
          else
            let h := hashSlotOccupied t.slots oldBase t.kUS
            let res := probeInsertAux dst t.slots newMask t.kUS oldBase t.k k0 (h.toUSize &&& newMask) newCap
            rehash rem' (oldBase + t.kUS) res.1 (by rw [probeInsertAux_size, hdst])
        else ⟨dst, hdst⟩
    let ⟨finalSlots, hfinal⟩ := rehash oldCap 0 newSlots hnew
    { t with slots := finalSlots, mask := newMask, hcap := hfinal }
  else t

/-- Insert `K` contiguous words from `src[srcOff ..]` with precomputed hash `h`. -/
@[inline] def insertSliceH (t : FlatPackedKSet) (src : @& Array Nat) (srcOff : USize) (h : UInt64) :
    FlatPackedKSet × Bool :=
  let t := if t.count * 2 >= t.mask.toNat + 1 then t.grow else t
  let ⟨k, kUS, slots, mask, count, hk, hcap⟩ := t
  if hs0 : srcOff.toNat < src.size then
    let k0 := src.uget srcOff hs0 + 1
    let res := probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)
    ({ k, kUS, slots := res.1, mask, count := if res.2 then count + 1 else count,
       hk, hcap := by rw [probeInsertAux_size, hcap] }, res.2)
  else
    ({ k, kUS, slots, mask, count, hk, hcap }, false)

@[inline] def insert (t : FlatPackedKSet) (p : @& PackedK) : FlatPackedKSet × Bool :=
  insertSliceH t p.words 0 (hashSlice p.words 0 t.kUS)

end FlatPackedKSet

end Veil.ModelChecker.Packed

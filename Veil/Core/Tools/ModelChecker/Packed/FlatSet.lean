module

public import Veil.Core.Tools.ModelChecker.Packed.Word

/-!
# Unboxed Open-Addressed Hash Set (`FlatPackedKSet` for all `K ≥ 1`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Stores `K`-word states in 1 flat `Array Nat` of stride `K`:
`slots[slot * K + 0]` stores `0` (empty) or `w0.toNat + 1` (occupied), and
`slots[slot * K + j]` stores `w_j.toNat` for `1 ≤ j < K`.
Every element is `< 2^63` (unboxed tagged scalar, zero heap allocation, zero atomic RC),
with a 3-axiom proved capacity invariant `slots.size = (mask.toNat + 1) * k` and full
kernel-checked membership specification (`contains_empty`, `contains_insert_self`,
`contains_insert_of_contains`, `of_contains_insert`).
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

private theorem one_lt_usize_size : 1 < USize.size := by
  cases System.Platform.numBits_eq with
  | inl h32 => simp [USize.size, h32]
  | inr h64 => simp [USize.size, h64]

structure FlatPackedKSet where
  k     : Nat
  kUS   : USize
  slots : Array Nat
  mask  : USize
  count : Nat
  hk    : k > 0
  hcap  : slots.size = (mask.toNat + 1) * k
  hsz   : slots.size < USize.size

namespace FlatPackedKSet

def fallbackEmpty : FlatPackedKSet :=
  { k := 1, kUS := 1, slots := Array.replicate 1 0, mask := 0, count := 0,
    hk := by decide, hcap := by simp, hsz := by simpa using one_lt_usize_size }

def empty (k : Nat) (pow2 : Nat := 16) : FlatPackedKSet :=
  let k' := max k 1
  let cap := 1 <<< pow2
  let slots := Array.replicate (cap * k') 0
  let mask : USize := (cap - 1).toUSize
  if hk : k' > 0 then
    if hcap : slots.size = (mask.toNat + 1) * k' then
      if hsz : slots.size < USize.size then
        { k := k', kUS := k'.toUSize, slots, mask, count := 0, hk, hcap, hsz }
      else fallbackEmpty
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

/-- Membership test for a `PackedK` state. -/
@[inline] def contains (t : @& FlatPackedKSet) (p : @& PackedK) : Bool :=
  containsSliceH t p.words 0 (hashSlice p.words 0 t.kUS)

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

/-- Rehash `rem` consecutive stride-`k` slots starting at `oldBase` from `oldSlots` into `dst`. -/
def rehashAux (oldSlots : @& Array Nat) (newMask kUS : USize) (k newCap : Nat)
    (rem : Nat) (oldBase : USize) (dst : Array Nat) : Array Nat :=
  match rem with
  | 0 => dst
  | rem' + 1 =>
    if h0 : oldBase.toNat < oldSlots.size then
      let k0 := oldSlots.uget oldBase h0
      if k0 == 0 then
        rehashAux oldSlots newMask kUS k newCap rem' (oldBase + kUS) dst
      else
        let h := hashSlotOccupied oldSlots oldBase kUS
        let res := probeInsertAux dst oldSlots newMask kUS oldBase k k0 (h.toUSize &&& newMask) newCap
        rehashAux oldSlots newMask kUS k newCap rem' (oldBase + kUS) res.1
    else dst

theorem rehashAux_size (oldSlots : Array Nat) (newMask kUS : USize) (k newCap : Nat)
    (rem : Nat) (oldBase : USize) (dst : Array Nat) :
    (rehashAux oldSlots newMask kUS k newCap rem oldBase dst).size = dst.size := by
  induction rem generalizing oldBase dst with
  | zero => rfl
  | succ rem' ih =>
    unfold rehashAux; dsimp only
    split
    · split
      · exact ih _ _
      · rw [ih, probeInsertAux_size]
    · rfl

@[noinline] def grow (t : FlatPackedKSet) : FlatPackedKSet :=
  let oldCap := t.mask.toNat + 1
  let newCap := oldCap * 2
  let newMask : USize := (newCap - 1).toUSize
  let newSlots := Array.replicate (newCap * t.k) 0
  if hnew : newSlots.size = (newMask.toNat + 1) * t.k then
    if hsz : newSlots.size < USize.size then
      let finalSlots := rehashAux t.slots newMask t.kUS t.k newCap oldCap 0 newSlots
      have hfinal : finalSlots.size = (newMask.toNat + 1) * t.k := by
        rw [rehashAux_size, hnew]
      have hfsz : finalSlots.size < USize.size := by
        rw [rehashAux_size]; exact hsz
      { t with slots := finalSlots, mask := newMask, hcap := hfinal, hsz := hfsz }
    else t
  else t

/-- Insert `K` contiguous words from `src[srcOff ..]` without resizing. -/
@[inline] def insertSliceHNoGrow (t : FlatPackedKSet) (src : @& Array Nat) (srcOff : USize) (h : UInt64) :
    FlatPackedKSet × Bool :=
  let ⟨k, kUS, slots, mask, count, hk, hcap, hsz⟩ := t
  if hs0 : srcOff.toNat < src.size then
    let k0 := src.uget srcOff hs0 + 1
    let res := probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)
    ({ k, kUS, slots := res.1, mask, count := if res.2 then count + 1 else count,
       hk, hcap := by rw [probeInsertAux_size, hcap],
       hsz := by rw [probeInsertAux_size]; exact hsz }, res.2)
  else
    ({ k, kUS, slots, mask, count, hk, hcap, hsz }, false)

/-- Insert `K` contiguous words from `src[srcOff ..]` with precomputed hash `h`. -/
@[inline] def insertSliceH (t : FlatPackedKSet) (src : @& Array Nat) (srcOff : USize) (h : UInt64) :
    FlatPackedKSet × Bool :=
  let t := if t.count * 2 >= t.mask.toNat + 1 then t.grow else t
  insertSliceHNoGrow t src srcOff h

@[inline] def insert (t : FlatPackedKSet) (p : @& PackedK) : FlatPackedKSet × Bool :=
  insertSliceH t p.words 0 (hashSlice p.words 0 t.kUS)

/-! ## Membership Specification & Invariant Proofs (Strictly 3 Axioms) -/

section Proofs

/-- Two `k`-word slices in `a` at `aOff` and `b` at `bOff` are equal word-for-word. -/
def SliceEq (a : Array Nat) (aOff : Nat) (b : Array Nat) (bOff : Nat) (k : Nat) : Prop :=
  ∀ j, j < k → a[aOff + j]! = b[bOff + j]!

/-- Slot `idx` in `slots` (stride `k`) is occupied and stores the exact `k` words at `src[srcOff ..]`. -/
def SlotMatches (slots : Array Nat) (idx k : Nat) (src : Array Nat) (srcOff : Nat) : Prop :=
  slots[idx * k]! = src[srcOff]! + 1 ∧
  ∀ j, 1 ≤ j → j < k → slots[idx * k + j]! = src[srcOff + j]!

/-- Slot `idx` in `slots` (stride `k`) is occupied (`v0 ≠ 0`) and matches `src` with head `k0`. -/
def SlotMatchesK0 (slots : Array Nat) (idx k : Nat) (src : Array Nat) (srcOff k0 : Nat) : Prop :=
  k0 ≠ 0 ∧ slots[idx * k]! = k0 ∧
  ∀ j, 1 ≤ j → j < k → slots[idx * k + j]! = src[srcOff + j]!

/-- Number of occupied slots among `0 .. n - 1` in `slots` of stride `k`. -/
def numOccupied (slots : Array Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => numOccupied slots k n + (if slots[n * k]! == 0 then 0 else 1)

/-- `step`-th probe index starting from `start` under `mask`. -/
def probeStep (mask start : USize) : Nat → USize
  | 0 => start
  | n + 1 => (probeStep mask start n + 1) &&& mask

/-- Well-formedness invariant for `FlatPackedKSet`. -/
structure WF (t : FlatPackedKSet) : Prop where
  kUS_eq     : t.kUS = t.k.toUSize
  pow2       : ∃ e, t.mask.toNat + 1 = 2 ^ e
  occ_le_cnt : numOccupied t.slots t.k (t.mask.toNat + 1) ≤ t.count
  noOrphan   : ∀ idx, idx < t.mask.toNat + 1 →
    t.slots[idx * t.k]! ≠ 0 →
    containsAux t.slots t.slots t.mask t.kUS (idx * t.k).toUSize t.slots[idx * t.k]!
      ((hashSlotOccupied t.slots (idx * t.k).toUSize t.kUS).toUSize &&& t.mask)
      (t.mask.toNat + 1) = true

private theorem usize_toNat_of_lt (n : Nat) (h : n < USize.size) :
    n.toUSize.toNat = n := by
  exact USize.toNat_ofNat_of_lt h

private theorem usize_add1_toNat {j : USize} (h : j.toNat + 1 < USize.size) :
    (j + 1).toNat = j.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt h]

private theorem usize_mul_toNat {a b : USize} (h : a.toNat * b.toNat < USize.size) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [USize.toNat_mul, Nat.mod_eq_of_lt h]

private theorem usize_and_pow2_sub_one (x mask : USize) {e : Nat} (he : mask.toNat + 1 = 2 ^ e) :
    (x &&& mask).toNat = x.toNat % (mask.toNat + 1) := by
  have hm : mask.toNat = 2 ^ e - 1 := by omega
  rw [USize.toNat_and, he, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem usize_and_lt (x mask : USize) {e : Nat} (he : mask.toNat + 1 = 2 ^ e) :
    (x &&& mask).toNat < mask.toNat + 1 := by
  rw [usize_and_pow2_sub_one x mask he]
  exact Nat.mod_lt _ (by omega)

private theorem probeStep_toNat (mask start : USize) {e : Nat}
    (he : mask.toNat + 1 = 2 ^ e) (hsz : mask.toNat + 1 < USize.size)
    (hstart : start.toNat < mask.toNat + 1) (n : Nat) :
    (probeStep mask start n).toNat = (start.toNat + n) % (mask.toNat + 1) := by
  induction n with
  | zero => simp [probeStep, Nat.mod_eq_of_lt hstart]
  | succ n ih =>
    simp only [probeStep]
    have hlt : (probeStep mask start n).toNat < mask.toNat + 1 := by
      rw [ih]; exact Nat.mod_lt _ (by omega)
    rw [usize_and_pow2_sub_one _ mask he, usize_add1_toNat (by omega), ih]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod, Nat.add_assoc]

private theorem probeStep_succ_eq (mask start : USize) (n : Nat) :
    probeStep mask ((start + 1) &&& mask) n = probeStep mask start (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [probeStep, ih]

private theorem k_lt_usize_size {k cap : Nat} (hsz : cap * k < USize.size) (hcap : cap > 0) :
    k < USize.size := by
  have : k ≤ cap * k := Nat.le_mul_of_pos_left k hcap
  omega

private theorem cap_lt_usize_size {k cap : Nat} (hk : k > 0)
    (hsz : cap * k < USize.size) : cap < USize.size := by
  have : cap ≤ cap * k := Nat.le_mul_of_pos_right cap hk
  omega

private theorem slot_end_le {idx cap k sz : Nat} (hidx : idx < cap) (hcap : sz = cap * k) :
    idx * k + k ≤ sz := by
  have : (idx + 1) * k ≤ cap * k := Nat.mul_le_mul_right k hidx
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem hashSlotOccupied_eq_hashSlice! (slots src : Array Nat) (base srcOff k : USize)
    (hk : 0 < k.toNat)
    (h1 : base.toNat + k.toNat ≤ slots.size) (h2 : srcOff.toNat + k.toNat ≤ src.size)
    (hb1 : base.toNat + k.toNat < USize.size) (hb2 : srcOff.toNat + k.toNat < USize.size)
    (h0 : slots[base.toNat]! = src[srcOff.toNat]! + 1)
    (htail : ∀ i, 1 ≤ i → i < k.toNat → slots[base.toNat + i]! = src[srcOff.toNat + i]!) :
    hashSlotOccupied slots base k = hashSlice src srcOff k := by
  apply hashSlotOccupied_eq_hashSlice slots src base srcOff k hk h1 h2 hb1 hb2
  · rw [← getElem!_pos slots _ (by omega), ← getElem!_pos src _ (by omega)]; exact h0
  · intro i hi1 hi2
    rw [← getElem!_pos slots _ (by omega), ← getElem!_pos src _ (by omega)]
    exact htail i hi1 hi2

private theorem hashSlotOccupied_congr! (slots1 slots2 : Array Nat) (b1 b2 k : USize)
    (hk : 0 < k.toNat)
    (h1 : b1.toNat + k.toNat ≤ slots1.size) (h2 : b2.toNat + k.toNat ≤ slots2.size)
    (hb1 : b1.toNat + k.toNat < USize.size) (hb2 : b2.toNat + k.toNat < USize.size)
    (h0 : slots1[b1.toNat]! = slots2[b2.toNat]!)
    (htail : ∀ i, 1 ≤ i → i < k.toNat → slots1[b1.toNat + i]! = slots2[b2.toNat + i]!) :
    hashSlotOccupied slots1 b1 k = hashSlotOccupied slots2 b2 k := by
  unfold hashSlotOccupied
  have hlt1 : b1.toNat < slots1.size := by omega
  have hlt2 : b2.toNat < slots2.size := by omega
  simp only [hlt1, hlt2, ↓reduceDIte]
  have hv0 : slots1.uget b1 hlt1 = slots2.uget b2 hlt2 := by
    simp only [Array.uget]
    rw [← getElem!_pos slots1 _ hlt1, ← getElem!_pos slots2 _ hlt2]
    exact h0
  rw [hv0]
  split
  · rfl
  · apply hashSliceGo_congr slots1 slots2 b1 b2 k 1 _ h1 h2 hb1 hb2
    intro i hi1 hi2
    rw [← getElem!_pos slots1 _ (by omega), ← getElem!_pos slots2 _ (by omega)]
    exact htail i (by simpa [USize.toNat_one] using hi1) hi2

/-! ### `eqTailGo` and `writeTailAux` Characterization -/

private theorem eqTailGo_iff (slots src : Array Nat) (dstBase srcBase kUS j : USize)
    (hdst : dstBase.toNat + kUS.toNat ≤ slots.size)
    (hsrc : srcBase.toNat + kUS.toNat ≤ src.size)
    (hdstU : dstBase.toNat + kUS.toNat < USize.size)
    (hsrcU : srcBase.toNat + kUS.toNat < USize.size) :
    eqTailGo slots src dstBase srcBase kUS j = true ↔
      ∀ i, j.toNat ≤ i → i < kUS.toNat → slots[dstBase.toNat + i]! = src[srcBase.toNat + i]! := by
  induction hrem : kUS.toNat - j.toNat generalizing j with
  | zero =>
    have hge : kUS.toNat ≤ j.toNat := by omega
    have hnj : ¬ (j < kUS) := by rw [USize.lt_iff_toNat_lt]; omega
    unfold eqTailGo
    simp only [hnj, ↓reduceDIte, true_iff]
    intro i hi1 hi2; omega
  | succ rem ih =>
    have hjlt : j.toNat < kUS.toNat := by omega
    have hj : j < kUS := (USize.lt_iff_toNat_lt).mpr hjlt
    have hdiNat : (dstBase + j).toNat = dstBase.toNat + j.toNat := usize_add_toNat (by omega)
    have hsiNat : (srcBase + j).toNat = srcBase.toNat + j.toNat := usize_add_toNat (by omega)
    have hd : (dstBase + j).toNat < slots.size := by omega
    have hs : (srcBase + j).toNat < src.size := by omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := usize_add1_toNat (by omega)
    unfold eqTailGo
    simp only [hj, hd, hs, ↓reduceDIte]
    simp only [Array.uget, hdiNat, hsiNat, beq_iff_eq]
    have hge1 : slots[dstBase.toNat + j.toNat]'(by omega) = slots[dstBase.toNat + j.toNat]! :=
      (getElem!_pos slots _ (by omega)).symm
    have hge2 : src[srcBase.toNat + j.toNat]'(by omega) = src[srcBase.toNat + j.toNat]! :=
      (getElem!_pos src _ (by omega)).symm
    rw [hge1, hge2]
    split
    · rename_i heq
      rw [ih (j + 1) (by omega)]
      constructor
      · intro h i hi1 hi2
        by_cases hji : i = j.toNat
        · subst hji; exact heq
        · exact h i (by omega) hi2
      · intro h i hi1 hi2
        exact h i (by omega) hi2
    · rename_i hne
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hne (hall j.toNat (Nat.le_refl _) hjlt)

private theorem eqTailGo_congr (slots1 slots2 src1 src2 : Array Nat)
    (dst1 dst2 srcOff1 srcOff2 kUS j : USize)
    (h1 : ∀ i, j.toNat ≤ i → i < kUS.toNat → slots1[dst1.toNat + i]! = slots2[dst2.toNat + i]!)
    (h2 : ∀ i, j.toNat ≤ i → i < kUS.toNat → src1[srcOff1.toNat + i]! = src2[srcOff2.toNat + i]!)
    (hdst1 : dst1.toNat + kUS.toNat ≤ slots1.size) (hdst2 : dst2.toNat + kUS.toNat ≤ slots2.size)
    (hsrc1 : srcOff1.toNat + kUS.toNat ≤ src1.size) (hsrc2 : srcOff2.toNat + kUS.toNat ≤ src2.size)
    (hdst1U : dst1.toNat + kUS.toNat < USize.size) (hdst2U : dst2.toNat + kUS.toNat < USize.size)
    (hsrc1U : srcOff1.toNat + kUS.toNat < USize.size) (hsrc2U : srcOff2.toNat + kUS.toNat < USize.size) :
    eqTailGo slots1 src1 dst1 srcOff1 kUS j = eqTailGo slots2 src2 dst2 srcOff2 kUS j := by
  apply Bool.eq_iff_iff.mpr
  rw [eqTailGo_iff slots1 src1 dst1 srcOff1 kUS j hdst1 hsrc1 hdst1U hsrc1U,
      eqTailGo_iff slots2 src2 dst2 srcOff2 kUS j hdst2 hsrc2 hdst2U hsrc2U]
  constructor
  · intro h i hi1 hi2; rw [← h1 i hi1 hi2, ← h2 i hi1 hi2]; exact h i hi1 hi2
  · intro h i hi1 hi2; rw [h1 i hi1 hi2, h2 i hi1 hi2]; exact h i hi1 hi2

private theorem writeTailAux_getElem!_other (slots src : Array Nat) (dstBase srcBase : USize)
    (rem : Nat) (j : USize) (pos : Nat)
    (hdst : dstBase.toNat + j.toNat + rem ≤ slots.size)
    (hdstU : dstBase.toNat + j.toNat + rem < USize.size)
    (hout : pos < dstBase.toNat + j.toNat ∨ dstBase.toNat + j.toNat + rem ≤ pos) :
    (writeTailAux slots src dstBase srcBase rem j)[pos]! = slots[pos]! := by
  induction rem generalizing slots j with
  | zero => rfl
  | succ rem' ih =>
    unfold writeTailAux; dsimp only
    have hdiNat : (dstBase + j).toNat = dstBase.toNat + j.toNat := usize_add_toNat (by omega)
    have hd : (dstBase + j).toNat < slots.size := by omega
    simp only [hd, ↓reduceDIte]
    split
    · have hj1 : (j + 1).toNat = j.toNat + 1 := usize_add1_toNat (by omega)
      rw [ih _ (j + 1) (by rw [Array.size_uset]; omega) (by omega) (by omega)]
      by_cases hlt : pos < slots.size
      · have hne : pos ≠ dstBase.toNat + j.toNat := by omega
        rw [getElem!_pos _ pos (by rw [Array.size_uset]; exact hlt),
            getElem!_pos slots pos hlt]
        simp only [Array.uset, Array.getElem_set, show (dstBase + j).toNat ≠ pos by omega, ↓reduceIte]
      · rw [getElem!_neg _ pos (by rw [Array.size_uset]; omega), getElem!_neg slots pos (by omega)]
    · rfl

private theorem writeTailAux_getElem!_in (slots src : Array Nat) (dstBase srcBase : USize)
    (rem : Nat) (j : USize) (i : Nat)
    (hdst : dstBase.toNat + j.toNat + rem ≤ slots.size)
    (hsrc : srcBase.toNat + j.toNat + rem ≤ src.size)
    (hdstU : dstBase.toNat + j.toNat + rem < USize.size)
    (hsrcU : srcBase.toNat + j.toNat + rem < USize.size)
    (hlo : j.toNat ≤ i) (hhi : i < j.toNat + rem) :
    (writeTailAux slots src dstBase srcBase rem j)[dstBase.toNat + i]! = src[srcBase.toNat + i]! := by
  induction rem generalizing slots j with
  | zero => omega
  | succ rem' ih =>
    unfold writeTailAux; dsimp only
    have hdiNat : (dstBase + j).toNat = dstBase.toNat + j.toNat := usize_add_toNat (by omega)
    have hsiNat : (srcBase + j).toNat = srcBase.toNat + j.toNat := usize_add_toNat (by omega)
    have hd : (dstBase + j).toNat < slots.size := by omega
    have hs : (srcBase + j).toNat < src.size := by omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := usize_add1_toNat (by omega)
    simp only [hd, hs, ↓reduceDIte]
    by_cases heq : i = j.toNat
    · subst heq
      rw [writeTailAux_getElem!_other _ _ _ _ rem' (j + 1) (dstBase.toNat + j.toNat)
            (by rw [Array.size_uset]; omega) (by omega) (Or.inl (by omega))]
      rw [getElem!_pos _ (dstBase.toNat + j.toNat) (by rw [Array.size_uset]; omega)]
      simp only [Array.uset, hdiNat, Array.getElem_set_self, Array.uget, hsiNat,
        getElem!_pos src (srcBase.toNat + j.toNat) (by omega)]
    · exact ih _ (j + 1) (by rw [Array.size_uset]; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)

/-! ### `containsAux` Structural Lemmas -/

private theorem containsAux_congr_src (slots src1 src2 : Array Nat)
    (mask kUS srcOff1 srcOff2 : USize) (k0 : Nat) (idx : USize) (fuel : Nat)
    (hcap : slots.size = (mask.toNat + 1) * kUS.toNat)
    (hsz : slots.size < USize.size) (hk : kUS.toNat > 0)
    (hpow : ∃ e, mask.toNat + 1 = 2 ^ e)
    (hidx : idx.toNat < mask.toNat + 1)
    (hsrc1 : srcOff1.toNat + kUS.toNat ≤ src1.size) (hsrc2 : srcOff2.toNat + kUS.toNat ≤ src2.size)
    (hsrc1U : srcOff1.toNat + kUS.toNat < USize.size) (hsrc2U : srcOff2.toNat + kUS.toNat < USize.size)
    (htail : ∀ j, 1 ≤ j → j < kUS.toNat → src1[srcOff1.toNat + j]! = src2[srcOff2.toNat + j]!) :
    containsAux slots src1 mask kUS srcOff1 k0 idx fuel =
      containsAux slots src2 mask kUS srcOff2 k0 idx fuel := by
  obtain ⟨e, he⟩ := hpow
  induction fuel generalizing idx with
  | zero => rfl
  | succ fuel' ih =>
    have hbaseEnd : idx.toNat * kUS.toNat + kUS.toNat ≤ slots.size := slot_end_le hidx hcap
    have hbaseNat : (idx * kUS).toNat = idx.toNat * kUS.toNat := usize_mul_toNat (by omega)
    have h0 : (idx * kUS).toNat < slots.size := by omega
    unfold containsAux; dsimp only
    simp only [h0, ↓reduceDIte]
    split
    · rfl
    · have heqT : eqTailGo slots src1 (idx * kUS) srcOff1 kUS 1 =
                  eqTailGo slots src2 (idx * kUS) srcOff2 kUS 1 := by
        apply eqTailGo_congr slots slots src1 src2 (idx * kUS) (idx * kUS) srcOff1 srcOff2 kUS 1
        · intro _ _ _; rfl
        · intro i hi1 hi2
          have hi1' : 1 ≤ i := by simpa [USize.toNat_one] using hi1
          exact htail i hi1' hi2
        · omega
        · omega
        · exact hsrc1
        · exact hsrc2
        · omega
        · omega
        · exact hsrc1U
        · exact hsrc2U
      rw [heqT]
      split
      · rfl
      · exact ih ((idx + 1) &&& mask) (usize_and_lt _ mask he)

/-- If `slots'` agrees with `slots` on every slot that was already occupied in `slots`,
    then `containsAux` returning `true` on `slots` still returns `true` on `slots'`. -/
private theorem containsAux_mono (slots slots' src : Array Nat)
    (mask kUS srcOff : USize) (k0 : Nat) (idx : USize) (fuel : Nat)
    (hcap : slots.size = (mask.toNat + 1) * kUS.toNat)
    (hsizeEq : slots'.size = slots.size)
    (hsz : slots.size < USize.size) (hk : kUS.toNat > 0)
    (hpow : ∃ e, mask.toNat + 1 = 2 ^ e)
    (hidx : idx.toNat < mask.toNat + 1)
    (hsrc : srcOff.toNat + kUS.toNat ≤ src.size)
    (hsrcU : srcOff.toNat + kUS.toNat < USize.size)
    (hpres : ∀ s, s < mask.toNat + 1 → slots[s * kUS.toNat]! ≠ 0 →
      ∀ j, j < kUS.toNat → slots'[s * kUS.toNat + j]! = slots[s * kUS.toNat + j]!)
    (hct : containsAux slots src mask kUS srcOff k0 idx fuel = true) :
    containsAux slots' src mask kUS srcOff k0 idx fuel = true := by
  obtain ⟨e, he⟩ := hpow
  induction fuel generalizing idx with
  | zero => simp [containsAux] at hct
  | succ fuel' ih =>
    have hbaseEnd : idx.toNat * kUS.toNat + kUS.toNat ≤ slots.size := slot_end_le hidx hcap
    have hbaseNat : (idx * kUS).toNat = idx.toNat * kUS.toNat := usize_mul_toNat (by omega)
    have h0 : (idx * kUS).toNat < slots.size := by omega
    have h0' : (idx * kUS).toNat < slots'.size := by omega
    unfold containsAux at hct ⊢; dsimp only at hct ⊢
    simp only [h0, h0', ↓reduceDIte] at hct ⊢
    by_cases hv0z : slots.uget (idx * kUS) h0 = 0
    · simp only [hv0z, beq_self_eq_true, ↓reduceIte] at hct; contradiction
    · have hv0b : (slots.uget (idx * kUS) h0 == 0) = false := beq_false_of_ne hv0z
      have hne0' : slots[idx.toNat * kUS.toNat]! ≠ 0 := by
        rw [getElem!_pos slots _ (by omega)]
        intro hz; exact hv0z (by simp only [Array.uget, hbaseNat]; exact hz)
      have hv0Eq : slots'.uget (idx * kUS) h0' = slots.uget (idx * kUS) h0 := by
        simp only [Array.uget, hbaseNat]
        rw [← getElem!_pos slots' _ (by omega), ← getElem!_pos slots _ (by omega)]
        simpa using hpres idx.toNat hidx hne0' 0 hk
      rw [hv0Eq]
      simp only [hv0b, Bool.false_eq_true, ↓reduceIte] at hct ⊢
      have heqT : eqTailGo slots' src (idx * kUS) srcOff kUS 1 =
                  eqTailGo slots src (idx * kUS) srcOff kUS 1 := by
        apply eqTailGo_congr slots' slots src src (idx * kUS) (idx * kUS) srcOff srcOff kUS 1
        · intro i _ hi2; rw [hbaseNat]; exact hpres idx.toNat hidx hne0' i hi2
        · intro _ _ _; rfl
        · omega
        · omega
        · exact hsrc
        · exact hsrc
        · omega
        · omega
        · exact hsrcU
        · exact hsrcU
      rw [heqT]
      cases hm : (slots.uget (idx * kUS) h0 == k0 && (kUS == 1 || eqTailGo slots src (idx * kUS) srcOff kUS 1))
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hct ⊢
        exact ih ((idx + 1) &&& mask) (usize_and_lt _ mask he) hct
      · simp only [↓reduceIte]

/-- If `containsAux` returns `true`, then some slot `s < mask + 1` satisfies `SlotMatchesK0`. -/
private theorem containsAux_exists_slot (slots src : Array Nat)
    (mask kUS srcOff : USize) (k0 : Nat) (idx : USize) (fuel : Nat)
    (hcap : slots.size = (mask.toNat + 1) * kUS.toNat)
    (hsz : slots.size < USize.size) (hk : kUS.toNat > 0)
    (hpow : ∃ e, mask.toNat + 1 = 2 ^ e)
    (hidx : idx.toNat < mask.toNat + 1)
    (hsrc : srcOff.toNat + kUS.toNat ≤ src.size)
    (hsrcU : srcOff.toNat + kUS.toNat < USize.size)
    (hct : containsAux slots src mask kUS srcOff k0 idx fuel = true) :
    ∃ s, s < mask.toNat + 1 ∧ SlotMatchesK0 slots s kUS.toNat src srcOff.toNat k0 := by
  obtain ⟨e, he⟩ := hpow
  induction fuel generalizing idx with
  | zero => simp [containsAux] at hct
  | succ fuel' ih =>
    have hbaseEnd : idx.toNat * kUS.toNat + kUS.toNat ≤ slots.size := slot_end_le hidx hcap
    have hbaseNat : (idx * kUS).toNat = idx.toNat * kUS.toNat := usize_mul_toNat (by omega)
    have h0 : (idx * kUS).toNat < slots.size := by omega
    unfold containsAux at hct; dsimp only at hct
    simp only [h0, ↓reduceDIte] at hct
    split at hct
    · contradiction
    · rename_i hne0
      split at hct
      · rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hmatch
        obtain ⟨hv0Eq, htail⟩ := hmatch
        refine ⟨idx.toNat, hidx, ?_, ?_, ?_⟩
        · intro hk0z; subst hk0z
          exact hne0 (beq_iff_eq.mpr hv0Eq)
        · rw [getElem!_pos slots _ (by omega)]
          simpa [Array.uget, hbaseNat] using hv0Eq
        · intro j hj1 hj2
          rcases htail with hk1 | heqT
          · have : kUS.toNat = 1 := by simpa [USize.toNat_one] using congrArg USize.toNat hk1
            omega
          · have hiff := (eqTailGo_iff slots src (idx * kUS) srcOff kUS 1
              (by omega) hsrc (by omega) hsrcU).mp heqT
            have hres := hiff j (by simpa [USize.toNat_one] using hj1) hj2
            rwa [hbaseNat] at hres
      · exact ih ((idx + 1) &&& mask) (usize_and_lt _ mask he) hct

/-! ### `probeInsertAux` Characterization -/

/-- `probeInsertAux` only ever overwrites at most ONE previously-empty slot `t`, with `k0` and `src`. -/
private theorem probeInsertAux_spec (slots src : Array Nat)
    (mask kUS srcOff : USize) (k k0 : Nat) (idx : USize) (fuel : Nat)
    (hk : k > 0) (hkUS : kUS = k.toUSize)
    (hcap : slots.size = (mask.toNat + 1) * k)
    (hsz : slots.size < USize.size)
    (hpow : ∃ e, mask.toNat + 1 = 2 ^ e)
    (hidx : idx.toNat < mask.toNat + 1)
    (hsrc : srcOff.toNat + k ≤ src.size)
    (hsrcU : srcOff.toNat + k < USize.size)
    (hk0 : k0 ≠ 0) :
    let res := probeInsertAux slots src mask kUS srcOff k k0 idx fuel
    (res.2 = false → res.1 = slots) ∧
    (res.2 = true →
      (∃ t, t < mask.toNat + 1 ∧ slots[t * k]! = 0 ∧
        SlotMatchesK0 res.1 t k src srcOff.toNat k0 ∧
        (∀ s, s < mask.toNat + 1 → s ≠ t → ∀ j, j < k → res.1[s * k + j]! = slots[s * k + j]!)) ∧
      containsAux res.1 src mask kUS srcOff k0 idx fuel = true) := by
  obtain ⟨e, he⟩ := hpow
  have hkNat : kUS.toNat = k := by
    rw [hkUS]; exact usize_toNat_of_lt k (k_lt_usize_size (by rw [← hcap]; exact hsz) (by omega))
  induction fuel generalizing idx with
  | zero =>
    simp [probeInsertAux]
  | succ fuel' ih =>
    have hbaseEnd : idx.toNat * k + k ≤ slots.size := slot_end_le hidx hcap
    have hbaseNat : (idx * kUS).toNat = idx.toNat * k := by
      have := usize_mul_toNat (a := idx) (b := kUS) (by rw [hkNat]; omega)
      rwa [hkNat] at this
    have h0 : (idx * kUS).toNat < slots.size := by omega
    unfold probeInsertAux; dsimp only
    simp only [h0, ↓reduceDIte]
    split
    · rename_i hv0z
      have hv0Eq0 : slots[idx.toNat * k]! = 0 := by
        rw [getElem!_pos slots _ (by omega)]
        simpa [Array.uget, hbaseNat] using hv0z
      refine ⟨fun h => by contradiction, fun _ => ?_⟩
      let s1 := slots.uset (idx * kUS) k0 h0
      let res1 := if k == 1 then s1 else writeTailAux s1 src (idx * kUS) srcOff (k - 1) 1
      have hs1Size : s1.size = slots.size := Array.size_uset _
      have hres1Size : res1.size = slots.size := by
        dsimp only [res1]; split
        · exact hs1Size
        · rw [writeTailAux_size, hs1Size]
      have hres1Head : res1[idx.toNat * k]! = k0 := by
        dsimp only [res1]; split
        · rw [getElem!_pos s1 _ (by omega)]
          simp only [s1, Array.uset, hbaseNat, Array.getElem_set_self]
        · have h1 : (1 : USize).toNat = 1 := USize.toNat_one
          rw [writeTailAux_getElem!_other s1 src (idx * kUS) srcOff (k - 1) 1 (idx.toNat * k)
                (by rw [hs1Size, hbaseNat, h1]; omega) (by rw [hbaseNat, h1]; omega)
                (Or.inl (by rw [hbaseNat, h1]; omega))]
          rw [getElem!_pos s1 _ (by omega)]
          simp only [s1, Array.uset, hbaseNat, Array.getElem_set_self]
      have hres1Tail : ∀ j, 1 ≤ j → j < k → res1[idx.toNat * k + j]! = src[srcOff.toNat + j]! := by
        intro j hj1 hj2
        dsimp only [res1]; split
        · rename_i hk1; simp only [beq_iff_eq] at hk1; omega
        · have h1 : (1 : USize).toNat = 1 := USize.toNat_one
          have hw := writeTailAux_getElem!_in s1 src (idx * kUS) srcOff (k - 1) 1 j
            (by rw [hs1Size, hbaseNat, h1]; omega) (by rw [h1]; omega)
            (by rw [hbaseNat, h1]; omega) (by rw [h1]; omega) (by omega) (by omega)
          rwa [hbaseNat] at hw
      have hres1Other : ∀ s, s < mask.toNat + 1 → s ≠ idx.toNat → ∀ j, j < k →
          res1[s * k + j]! = slots[s * k + j]! := by
        intro s hs hne j hj
        have hposOut : s * k + j < idx.toNat * k ∨ idx.toNat * k + k ≤ s * k + j := by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · left
            have : (s + 1) * k ≤ idx.toNat * k := Nat.mul_le_mul_right k hlt
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · right
            have : (idx.toNat + 1) * k ≤ s * k := Nat.mul_le_mul_right k hgt
            rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hposNe : s * k + j ≠ idx.toNat * k := by omega
        have hposLt : s * k + j < slots.size := by
          have : (s + 1) * k ≤ (mask.toNat + 1) * k := Nat.mul_le_mul_right k hs
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hs1At : s1[s * k + j]! = slots[s * k + j]! := by
          rw [getElem!_pos s1 _ (by omega), getElem!_pos slots _ hposLt]
          simp only [s1, Array.uset, Array.getElem_set, show (idx * kUS).toNat ≠ s * k + j by omega, ↓reduceIte]
        dsimp only [res1]; split
        · exact hs1At
        · have h1 : (1 : USize).toNat = 1 := USize.toNat_one
          rw [writeTailAux_getElem!_other s1 src (idx * kUS) srcOff (k - 1) 1 (s * k + j)
                (by rw [hs1Size, hbaseNat, h1]; omega) (by rw [hbaseNat, h1]; omega)
                (by rw [hbaseNat, h1]; omega), hs1At]
      constructor
      · exact ⟨idx.toNat, hidx, hv0Eq0, ⟨hk0, hres1Head, hres1Tail⟩, hres1Other⟩
      · change containsAux res1 src mask kUS srcOff k0 idx (fuel' + 1) = true
        unfold containsAux; dsimp only
        have h0' : (idx * kUS).toNat < res1.size := by omega
        simp only [h0', ↓reduceDIte]
        have hv0New : res1.uget (idx * kUS) h0' = k0 := by
          simp only [Array.uget, hbaseNat]
          rw [← getElem!_pos res1 _ (by omega)]
          exact hres1Head
        rw [hv0New]
        have hne0 : (k0 == 0) = false := beq_false_of_ne hk0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
        have heqT : eqTailGo res1 src (idx * kUS) srcOff kUS 1 = true := by
          rw [eqTailGo_iff res1 src (idx * kUS) srcOff kUS 1
                (by omega) (by omega) (by omega) (by omega)]
          intro i hi1 hi2
          rw [hbaseNat]
          exact hres1Tail i (by simpa [USize.toNat_one] using hi1) (by omega)
        simp [heqT]
    · rename_i hne0
      split
      · exact ⟨fun _ => rfl, fun h => by contradiction⟩
      · rename_i hnomatch
        have hih := ih ((idx + 1) &&& mask) (usize_and_lt _ mask he)
        refine ⟨hih.1, fun htrue => ?_⟩
        obtain ⟨⟨t, ht, ht0, htMatch, htOther⟩, hctNext⟩ := hih.2 htrue
        refine ⟨⟨t, ht, ht0, htMatch, htOther⟩, ?_⟩
        have hidxNeT : idx.toNat ≠ t := by
          intro hEq; subst hEq
          have : slots[idx.toNat * k]! ≠ 0 := by
            rw [getElem!_pos slots _ (by omega)]
            simpa [Array.uget, hbaseNat] using hne0
          exact this ht0
        let res1 := (probeInsertAux slots src mask kUS srcOff k k0 ((idx + 1) &&& mask) fuel').1
        have hres1Size : res1.size = slots.size := probeInsertAux_size ..
        have h0' : (idx * kUS).toNat < res1.size := by omega
        change containsAux res1 src mask kUS srcOff k0 idx (fuel' + 1) = true
        unfold containsAux; dsimp only
        simp only [h0', ↓reduceDIte]
        have hv0Eq : res1.uget (idx * kUS) h0' = slots.uget (idx * kUS) h0 := by
          simp only [Array.uget, hbaseNat]
          rw [← getElem!_pos res1 _ (by omega), ← getElem!_pos slots _ (by omega)]
          simpa using htOther idx.toNat hidx hidxNeT 0 hk
        rw [hv0Eq]
        simp only [hne0]
        have heqT : eqTailGo res1 src (idx * kUS) srcOff kUS 1 =
                    eqTailGo slots src (idx * kUS) srcOff kUS 1 := by
          apply eqTailGo_congr res1 slots src src (idx * kUS) (idx * kUS) srcOff srcOff kUS 1
          · intro i _ hi2; rw [hbaseNat]; exact htOther idx.toNat hidx hidxNeT i (by omega)
          · intro _ _ _; rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        rw [heqT]
        simp only [hnomatch]
        exact hctNext

private theorem numOccupied_eq_of_eq (slots slots' : Array Nat) (k n : Nat)
    (heq : ∀ s, s < n → slots'[s * k]! = slots[s * k]!) :
    numOccupied slots' k n = numOccupied slots k n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [numOccupied]
    rw [ih (fun s hs => heq s (Nat.lt_succ_of_lt hs)), heq m (Nat.lt_succ_self m)]

private theorem numOccupied_le_of_eq_or_one_new (slots slots' : Array Nat) (k n t : Nat)
    (ht0 : slots[t * k]! = 0)
    (hother : ∀ s, s < n → s ≠ t → slots'[s * k]! = slots[s * k]!) :
    numOccupied slots' k n ≤ numOccupied slots k n + 1 := by
  induction n with
  | zero => simp [numOccupied]
  | succ m ih =>
    simp only [numOccupied]
    by_cases hmt : m = t
    · subst hmt
      have hprev : numOccupied slots' k m = numOccupied slots k m :=
        numOccupied_eq_of_eq slots slots' k m (fun s hs => hother s (by omega) (by omega))
      rw [hprev, ht0]
      split <;> simp
    · have heq := hother m (Nat.lt_succ_self m) hmt
      have ih' := ih (fun s hs hst => hother s (Nat.lt_succ_of_lt hs) hst)
      rw [heq]; omega

private theorem numOccupied_replicate_zero (n k m : Nat) :
    numOccupied (Array.replicate n 0) k m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [numOccupied, ih, Nat.zero_add]
    by_cases h : m * k < n
    · rw [getElem!_pos (Array.replicate n 0) _ (by simpa using h)]; simp
    · rw [getElem!_neg (Array.replicate n 0) _ (by simpa using h)]; simp

private theorem exists_empty_of_numOccupied_lt (slots : Array Nat) (k n : Nat)
    (hlt : numOccupied slots k n < n) :
    ∃ s, s < n ∧ slots[s * k]! = 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [numOccupied] at hlt
    by_cases hz : (slots[m * k]! == 0) = true
    · exact ⟨m, Nat.lt_succ_self m, beq_iff_eq.mp hz⟩
    · simp [hz] at hlt
      obtain ⟨s, hs, hsz⟩ := ih (by omega)
      exact ⟨s, Nat.lt_succ_of_lt hs, hsz⟩

/-- If an empty slot is reachable within `t < fuel` probe steps from `idx`, then `probeInsertAux`
    is guaranteed to either find the key already present or insert it, making `containsAux` return `true`. -/
private theorem probeInsertAux_contains_of_empty_within (slots src : Array Nat)
    (mask kUS srcOff : USize) (k k0 : Nat) (idx : USize) (fuel t : Nat)
    (hk : k > 0) (hkUS : kUS = k.toUSize)
    (hcap : slots.size = (mask.toNat + 1) * k)
    (hsz : slots.size < USize.size)
    (hpow : ∃ e, mask.toNat + 1 = 2 ^ e)
    (hidx : idx.toNat < mask.toNat + 1)
    (hsrc : srcOff.toNat + k ≤ src.size)
    (hsrcU : srcOff.toNat + k < USize.size)
    (hk0 : k0 ≠ 0)
    (htLt : t < fuel)
    (hempty : slots[(probeStep mask idx t).toNat * k]! = 0) :
    containsAux (probeInsertAux slots src mask kUS srcOff k k0 idx fuel).1
      src mask kUS srcOff k0 idx fuel = true := by
  obtain ⟨e, he⟩ := hpow
  have hkNat : kUS.toNat = k := by
    rw [hkUS]; exact usize_toNat_of_lt k (k_lt_usize_size (by rw [← hcap]; exact hsz) (by omega))
  induction t generalizing idx fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hspec := probeInsertAux_spec slots src mask kUS srcOff k k0 idx (fuel' + 1)
        hk hkUS hcap hsz ⟨e, he⟩ hidx hsrc hsrcU hk0
      have hbaseEnd : idx.toNat * k + k ≤ slots.size := slot_end_le hidx hcap
      have hbaseNat : (idx * kUS).toNat = idx.toNat * k := by
        have := usize_mul_toNat (a := idx) (b := kUS) (by rw [hkNat]; omega)
        rwa [hkNat] at this
      have h0 : (idx * kUS).toNat < slots.size := by omega
      have htrue : (probeInsertAux slots src mask kUS srcOff k k0 idx (fuel' + 1)).2 = true := by
        unfold probeInsertAux; dsimp only
        simp only [h0, ↓reduceDIte]
        have hv0 : slots.uget (idx * kUS) h0 = 0 := by
          simp only [Array.uget, hbaseNat]
          rw [← getElem!_pos slots _ (by omega)]
          simpa [probeStep] using hempty
        rw [hv0]; simp
      exact (hspec.2 htrue).2
  | succ t' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hspec := probeInsertAux_spec slots src mask kUS srcOff k k0 idx (fuel' + 1)
        hk hkUS hcap hsz ⟨e, he⟩ hidx hsrc hsrcU hk0
      by_cases hadded : (probeInsertAux slots src mask kUS srcOff k k0 idx (fuel' + 1)).2 = true
      · exact (hspec.2 hadded).2
      · have hfalse : (probeInsertAux slots src mask kUS srcOff k k0 idx (fuel' + 1)).2 = false := by
          cases h : (probeInsertAux slots src mask kUS srcOff k k0 idx (fuel' + 1)).2 <;> simp_all
        rw [hspec.1 hfalse]
        have hbaseEnd : idx.toNat * k + k ≤ slots.size := slot_end_le hidx hcap
        have hbaseNat : (idx * kUS).toNat = idx.toNat * k := by
          have := usize_mul_toNat (a := idx) (b := kUS) (by rw [hkNat]; omega)
          rwa [hkNat] at this
        have h0 : (idx * kUS).toNat < slots.size := by omega
        unfold probeInsertAux at hfalse; dsimp only at hfalse
        simp only [h0, ↓reduceDIte] at hfalse
        unfold containsAux; dsimp only
        simp only [h0, ↓reduceDIte]
        by_cases hv0z : slots.uget (idx * kUS) h0 = 0
        · simp only [hv0z, beq_self_eq_true, ↓reduceIte] at hfalse; contradiction
        · have hv0b : (slots.uget (idx * kUS) h0 == 0) = false := beq_false_of_ne hv0z
          simp only [hv0b, Bool.false_eq_true, ↓reduceIte] at hfalse ⊢
          cases hm : (slots.uget (idx * kUS) h0 == k0 && (kUS == 1 || eqTailGo slots src (idx * kUS) srcOff kUS 1))
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hfalse ⊢
            have hempty' : slots[(probeStep mask ((idx + 1) &&& mask) t').toNat * k]! = 0 := by
              rwa [probeStep_succ_eq]
            have hnext := ih ((idx + 1) &&& mask) fuel' (usize_and_lt _ mask he) (by omega) hempty'
            have hnextSpec := probeInsertAux_spec slots src mask kUS srcOff k k0
              ((idx + 1) &&& mask) fuel' hk hkUS hcap hsz ⟨e, he⟩ (usize_and_lt _ mask he)
              hsrc hsrcU hk0
            rw [hnextSpec.1 hfalse] at hnext
            exact hnext
          · simp only [↓reduceIte]

/-- If `numOccupied slots k (mask + 1) < mask + 1`, then `probeInsertAux` with full fuel `mask + 1`
    always leaves the inserted key found by `containsAux`. -/
private theorem probeInsertAux_contains_of_not_full (slots src : Array Nat)
    (mask kUS srcOff : USize) (k k0 : Nat) (idx : USize)
    (hk : k > 0) (hkUS : kUS = k.toUSize)
    (hcap : slots.size = (mask.toNat + 1) * k)
    (hsz : slots.size < USize.size)
    (hpow : ∃ e, mask.toNat + 1 = 2 ^ e)
    (hidx : idx.toNat < mask.toNat + 1)
    (hsrc : srcOff.toNat + k ≤ src.size)
    (hsrcU : srcOff.toNat + k < USize.size)
    (hk0 : k0 ≠ 0)
    (hnotFull : numOccupied slots k (mask.toNat + 1) < mask.toNat + 1) :
    containsAux (probeInsertAux slots src mask kUS srcOff k k0 idx (mask.toNat + 1)).1
      src mask kUS srcOff k0 idx (mask.toNat + 1) = true := by
  obtain ⟨e, he⟩ := hpow
  obtain ⟨s, hs, hs0⟩ := exists_empty_of_numOccupied_lt slots k (mask.toNat + 1) hnotFull
  let cap := mask.toNat + 1
  let t := (s + cap - idx.toNat) % cap
  have htLt : t < cap := Nat.mod_lt _ (by omega)
  have hstep : (probeStep mask idx t).toNat = s := by
    rw [probeStep_toNat mask idx he (cap_lt_usize_size hk (by omega)) hidx t]
    dsimp only [t]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
    have hsum : idx.toNat + (s + cap - idx.toNat) = s + cap := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  exact probeInsertAux_contains_of_empty_within slots src mask kUS srcOff k k0 idx cap t
    hk hkUS hcap hsz ⟨e, he⟩ hidx hsrc hsrcU hk0 htLt (by rwa [hstep])

/-- `probeInsertAux` preserves the `noOrphan` invariant whenever `idx = (hashSlice ...).toUSize &&& mask`. -/
private theorem probeInsertAux_preserves_noOrphan (slots src : Array Nat)
    (mask kUS srcOff : USize) (k : Nat) (h : UInt64)
    (hk : k > 0) (hkUS : kUS = k.toUSize)
    (hcap : slots.size = (mask.toNat + 1) * k)
    (hsz : slots.size < USize.size)
    (hpow : ∃ e, mask.toNat + 1 = 2 ^ e)
    (hsrc : srcOff.toNat + k ≤ src.size)
    (hsrcU : srcOff.toNat + k < USize.size)
    (hs0 : srcOff.toNat < src.size)
    (hh : h = hashSlice src srcOff kUS)
    (hno : ∀ idx, idx < mask.toNat + 1 → slots[idx * k]! ≠ 0 →
      containsAux slots slots mask kUS (idx * k).toUSize slots[idx * k]!
        ((hashSlotOccupied slots (idx * k).toUSize kUS).toUSize &&& mask) (mask.toNat + 1) = true) :
    let k0 := src.uget srcOff hs0 + 1
    let res := probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)
    ∀ idx, idx < mask.toNat + 1 → res.1[idx * k]! ≠ 0 →
      containsAux res.1 res.1 mask kUS (idx * k).toUSize res.1[idx * k]!
        ((hashSlotOccupied res.1 (idx * k).toUSize kUS).toUSize &&& mask) (mask.toNat + 1) = true := by
  obtain ⟨e, he⟩ := hpow
  have hkNat : kUS.toNat = k := by
    rw [hkUS]; exact usize_toNat_of_lt k (k_lt_usize_size (by rw [← hcap]; exact hsz) (by omega))
  dsimp only
  let k0 := src.uget srcOff hs0 + 1
  have hk0 : k0 ≠ 0 := Nat.succ_ne_zero _
  have hspec := probeInsertAux_spec slots src mask kUS srcOff k k0
    (h.toUSize &&& mask) (mask.toNat + 1) hk hkUS hcap hsz ⟨e, he⟩
    (usize_and_lt _ mask he) hsrc hsrcU hk0
  by_cases hadded : (probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)).2 = true
  · obtain ⟨⟨t, ht, ht0, htMatch, htOther⟩, hctNew⟩ := hspec.2 hadded
    let slots' := (probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)).1
    have hsz' : slots'.size = slots.size := probeInsertAux_size ..
    have hpres : ∀ s, s < mask.toNat + 1 → slots[s * k]! ≠ 0 →
        ∀ j, j < k → slots'[s * k + j]! = slots[s * k + j]! := by
      intro s hs hsne j hj
      have hne : s ≠ t := fun heq => hsne (heq ▸ ht0)
      exact htOther s hs hne j hj
    intro idx hidx hidxNe0
    have hidxEnd : idx * k + k ≤ slots.size := by
      have : (idx + 1) * k ≤ (mask.toNat + 1) * k := Nat.mul_le_mul_right k hidx
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hidxUS : (idx * k).toUSize.toNat = idx * k := usize_toNat_of_lt _ (by omega)
    by_cases hEqT : idx = t
    · subst hEqT
      have hhashEq : hashSlotOccupied slots' (idx * k).toUSize kUS = hashSlice src srcOff kUS := by
        apply hashSlotOccupied_eq_hashSlice! slots' src (idx * k).toUSize srcOff kUS (by omega)
          (by omega) (by omega) (by omega) (by omega)
        · rw [hidxUS, htMatch.2.1]; simp [k0, Array.uget, getElem!_pos src srcOff.toNat hs0]
        · intro j hj1 hj2; rw [hidxUS]; exact htMatch.2.2 j hj1 (by omega)
      rw [hhashEq, ← hh, htMatch.2.1]
      rw [containsAux_congr_src slots' slots' src mask kUS (idx * k).toUSize srcOff k0
            (h.toUSize &&& mask) (mask.toNat + 1) (by rw [hsz', hkNat]; exact hcap) (by omega) (by omega) ⟨e, he⟩
            (usize_and_lt _ mask he) (by omega) (by omega) (by omega) (by omega)]
      · exact hctNew
      · intro j hj1 hj2; rw [hidxUS]; exact htMatch.2.2 j hj1 (by omega)
    · have hidxOldEq : ∀ j, j < k → slots'[idx * k + j]! = slots[idx * k + j]! :=
        htOther idx hidx hEqT
      have hidxOld0 : slots'[idx * k]! = slots[idx * k]! := by simpa using hidxOldEq 0 hk
      have hidxOldNe0 : slots[idx * k]! ≠ 0 := by rwa [← hidxOld0]
      have hhashEq : hashSlotOccupied slots' (idx * k).toUSize kUS =
                     hashSlotOccupied slots (idx * k).toUSize kUS := by
        apply hashSlotOccupied_congr! slots' slots (idx * k).toUSize (idx * k).toUSize kUS
          (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [hidxUS]; exact hidxOld0
        · intro j hj1 hj2; rw [hidxUS]; exact hidxOldEq j (by omega)
      rw [hhashEq, hidxOld0]
      rw [containsAux_congr_src slots' slots' slots mask kUS (idx * k).toUSize (idx * k).toUSize
            slots[idx * k]! ((hashSlotOccupied slots (idx * k).toUSize kUS).toUSize &&& mask)
            (mask.toNat + 1) (by rw [hsz', hkNat]; exact hcap) (by omega) (by omega) ⟨e, he⟩
            (usize_and_lt _ mask he) (by omega) (by omega) (by omega) (by omega)
            (fun j _ hj2 => by rw [hidxUS]; exact hidxOldEq j (by omega))]
      exact containsAux_mono slots slots' slots mask kUS (idx * k).toUSize slots[idx * k]!
        ((hashSlotOccupied slots (idx * k).toUSize kUS).toUSize &&& mask) (mask.toNat + 1)
        (by rw [hkNat]; exact hcap) hsz' hsz (by omega) ⟨e, he⟩ (usize_and_lt _ mask he) (by omega) (by omega)
        (by simpa [hkNat] using hpres) (hno idx hidx hidxOldNe0)
  · have hfalse : (probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)).2 = false := by
      cases hh2 : (probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)).2 <;> simp_all
    rw [hspec.1 hfalse]
    exact hno

/-! ### `rehashAux` and `grow` Characterization -/

private theorem numOccupied_le (slots : Array Nat) (k n : Nat) :
    numOccupied slots k n ≤ n := by
  induction n with
  | zero => simp [numOccupied]
  | succ m ih => simp only [numOccupied]; split <;> omega

private theorem rehashAux_inv (oldSlots : Array Nat) (newMask kUS : USize) (k : Nat)
    (oldCap rem startIdx : Nat) (dst : Array Nat)
    (hk : k > 0) (hkUS : kUS = k.toUSize)
    (holdCap : oldSlots.size = oldCap * k)
    (holdSz : oldSlots.size < USize.size)
    (hnewCap : dst.size = (newMask.toNat + 1) * k)
    (hnewSz : dst.size < USize.size)
    (hpow : ∃ e, newMask.toNat + 1 = 2 ^ e)
    (hrem : startIdx + rem = oldCap)
    (hroom : numOccupied dst k (newMask.toNat + 1) + rem < newMask.toNat + 1)
    (hno : ∀ idx, idx < newMask.toNat + 1 → dst[idx * k]! ≠ 0 →
      containsAux dst dst newMask kUS (idx * k).toUSize dst[idx * k]!
        ((hashSlotOccupied dst (idx * k).toUSize kUS).toUSize &&& newMask) (newMask.toNat + 1) = true)
    (hsub : ∀ s, s < newMask.toNat + 1 → dst[s * k]! ≠ 0 →
      ∃ oi, oi < oldCap ∧ oldSlots[oi * k]! ≠ 0 ∧
        ∀ j, j < k → dst[s * k + j]! = oldSlots[oi * k + j]!) :
    let final := rehashAux oldSlots newMask kUS k (newMask.toNat + 1) rem (startIdx * k).toUSize dst
    numOccupied final k (newMask.toNat + 1) + numOccupied oldSlots k startIdx ≤
      numOccupied dst k (newMask.toNat + 1) + numOccupied oldSlots k oldCap ∧
    (∀ idx, idx < newMask.toNat + 1 → final[idx * k]! ≠ 0 →
      containsAux final final newMask kUS (idx * k).toUSize final[idx * k]!
        ((hashSlotOccupied final (idx * k).toUSize kUS).toUSize &&& newMask) (newMask.toNat + 1) = true) ∧
    (∀ s, s < newMask.toNat + 1 → final[s * k]! ≠ 0 →
      ∃ oi, oi < oldCap ∧ oldSlots[oi * k]! ≠ 0 ∧
        ∀ j, j < k → final[s * k + j]! = oldSlots[oi * k + j]!) ∧
    (∀ s, s < newMask.toNat + 1 → dst[s * k]! ≠ 0 →
      ∀ j, j < k → final[s * k + j]! = dst[s * k + j]!) ∧
    (∀ oi, startIdx ≤ oi → oi < oldCap → oldSlots[oi * k]! ≠ 0 →
      containsAux final oldSlots newMask kUS (oi * k).toUSize oldSlots[oi * k]!
        ((hashSlotOccupied oldSlots (oi * k).toUSize kUS).toUSize &&& newMask) (newMask.toNat + 1) = true) := by
  obtain ⟨e, he⟩ := hpow
  have hkNat : kUS.toNat = k := by
    rw [hkUS]; exact usize_toNat_of_lt k (k_lt_usize_size (by rw [← hnewCap]; exact hnewSz) (by omega))
  induction rem generalizing startIdx dst with
  | zero =>
    have hEq : startIdx = oldCap := by omega
    subst hEq
    unfold rehashAux
    refine ⟨by omega, hno, hsub, fun _ _ _ _ _ => rfl, fun oi ho1 ho2 _ => by omega⟩
  | succ rem' ih =>
    have hsiLt : startIdx < oldCap := by omega
    have hsiEnd : startIdx * k + k ≤ oldSlots.size := by
      have : (startIdx + 1) * k ≤ oldCap * k := Nat.mul_le_mul_right k hsiLt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hbaseUS : (startIdx * k).toUSize.toNat = startIdx * k := usize_toNat_of_lt _ (by omega)
    have hnextUS : (startIdx * k).toUSize + kUS = ((startIdx + 1) * k).toUSize := by
      apply USize.toNat_inj.mp
      rw [usize_add_toNat (by rw [hbaseUS, hkNat]; omega), hbaseUS, hkNat,
          usize_toNat_of_lt _ (by rw [Nat.add_mul, Nat.one_mul]; omega), Nat.add_mul, Nat.one_mul]
    have h0 : (startIdx * k).toUSize.toNat < oldSlots.size := by omega
    have hget0 : oldSlots.uget (startIdx * k).toUSize h0 = oldSlots[startIdx * k]! := by
      rw [getElem!_pos oldSlots (startIdx * k) (by omega)]
      simp only [Array.uget, hbaseUS]
    unfold rehashAux; dsimp only
    simp only [h0, ↓reduceDIte, hnextUS]
    split
    · rename_i hk0z
      have hsiZero : oldSlots[startIdx * k]! = 0 := by
        rw [hget0] at hk0z; exact beq_iff_eq.mp hk0z
      have hoccSucc : numOccupied oldSlots k (startIdx + 1) = numOccupied oldSlots k startIdx := by
        simp [numOccupied, hsiZero]
      have ⟨hocc, hno', hsub', hpres', hcov'⟩ :=
        ih (startIdx + 1) dst hnewCap hnewSz (by omega) (by omega) hno hsub
      rw [hoccSucc] at hocc
      refine ⟨hocc, hno', hsub', hpres', ?_⟩
      intro oi ho1 ho2 hoNe0
      by_cases heq : oi = startIdx
      · subst heq; exact absurd hsiZero hoNe0
      · exact hcov' oi (by omega) ho2 hoNe0
    · rename_i hk0ne
      have hsiNe0 : oldSlots[startIdx * k]! ≠ 0 := by
        rw [hget0] at hk0ne; intro hz; exact hk0ne (beq_iff_eq.mpr hz)
      have hoccSucc : numOccupied oldSlots k (startIdx + 1) = numOccupied oldSlots k startIdx + 1 := by
        simp [numOccupied, beq_false_of_ne hsiNe0]
      let k0 := oldSlots.uget (startIdx * k).toUSize h0
      have hk0Eq : k0 = oldSlots[startIdx * k]! := hget0
      have hk0Ne0 : k0 ≠ 0 := by rw [hk0Eq]; exact hsiNe0
      let h := hashSlotOccupied oldSlots (startIdx * k).toUSize kUS
      let res := probeInsertAux dst oldSlots newMask kUS (startIdx * k).toUSize k k0
        (h.toUSize &&& newMask) (newMask.toNat + 1)
      have hspec := probeInsertAux_spec dst oldSlots newMask kUS (startIdx * k).toUSize k k0
        (h.toUSize &&& newMask) (newMask.toNat + 1) hk hkUS hnewCap hnewSz ⟨e, he⟩
        (usize_and_lt _ newMask he) (by omega) (by omega) hk0Ne0
      have hresSz : res.1.size = dst.size := probeInsertAux_size ..
      have hoccStep : numOccupied res.1 k (newMask.toNat + 1) ≤ numOccupied dst k (newMask.toNat + 1) + 1 := by
        by_cases ha : res.2 = true
        · obtain ⟨⟨t, _, ht0, _, htOther⟩, _⟩ := hspec.2 ha
          exact numOccupied_le_of_eq_or_one_new dst res.1 k (newMask.toNat + 1) t ht0
            (fun s hs hne => by have := htOther s hs hne 0 hk; rwa [Nat.add_zero] at this)
        · have hf : res.2 = false := by cases h2 : res.2 <;> simp_all
          rw [hspec.1 hf]; omega
      have hpresStep : ∀ s, s < newMask.toNat + 1 → dst[s * k]! ≠ 0 →
          ∀ j, j < k → res.1[s * k + j]! = dst[s * k + j]! := by
        intro s hs hsne j hj
        by_cases ha : res.2 = true
        · obtain ⟨⟨t, _, ht0, _, htOther⟩, _⟩ := hspec.2 ha
          exact htOther s hs (fun heq => hsne (heq ▸ ht0)) j hj
        · have hf : res.2 = false := by cases h2 : res.2 <;> simp_all
          rw [hspec.1 hf]
      have hsubStep : ∀ s, s < newMask.toNat + 1 → res.1[s * k]! ≠ 0 →
          ∃ oi, oi < oldCap ∧ oldSlots[oi * k]! ≠ 0 ∧
            ∀ j, j < k → res.1[s * k + j]! = oldSlots[oi * k + j]! := by
        intro s hs hsne
        by_cases ha : res.2 = true
        · obtain ⟨⟨t, _, ht0, htMatch, htOther⟩, _⟩ := hspec.2 ha
          by_cases hst : s = t
          · subst hst
            refine ⟨startIdx, hsiLt, hsiNe0, fun j hj => ?_⟩
            by_cases hj0 : j = 0
            · subst hj0; rw [Nat.add_zero, Nat.add_zero, htMatch.2.1, hk0Eq]
            · rw [htMatch.2.2 j (by omega) hj, hbaseUS]
          · have heq := htOther s hs hst
            have hdstNe : dst[s * k]! ≠ 0 := by
              have h0eq : res.1[s * k]! = dst[s * k]! := by
                have := heq 0 hk; rwa [Nat.add_zero] at this
              rwa [← h0eq]
            obtain ⟨oi, hoi, hoiNe, hoiEq⟩ := hsub s hs hdstNe
            exact ⟨oi, hoi, hoiNe, fun j hj => by rw [heq j hj, hoiEq j hj]⟩
        · have hf : res.2 = false := by cases h2 : res.2 <;> simp_all
          rw [hspec.1 hf] at hsne ⊢
          exact hsub s hs hsne
      have hctCur : containsAux res.1 oldSlots newMask kUS (startIdx * k).toUSize k0
          (h.toUSize &&& newMask) (newMask.toNat + 1) = true :=
        probeInsertAux_contains_of_not_full dst oldSlots newMask kUS (startIdx * k).toUSize k k0
          (h.toUSize &&& newMask) hk hkUS hnewCap hnewSz ⟨e, he⟩
          (usize_and_lt _ newMask he) (by omega) (by omega) hk0Ne0 (by omega)
      have hnoStep : ∀ idx, idx < newMask.toNat + 1 → res.1[idx * k]! ≠ 0 →
          containsAux res.1 res.1 newMask kUS (idx * k).toUSize res.1[idx * k]!
            ((hashSlotOccupied res.1 (idx * k).toUSize kUS).toUSize &&& newMask) (newMask.toNat + 1) = true := by
        intro idx hidx hidxNe0
        by_cases ha : res.2 = true
        · obtain ⟨⟨t, _, ht0, htMatch, htOther⟩, _⟩ := hspec.2 ha
          have hidxEnd : idx * k + k ≤ dst.size := slot_end_le hidx hnewCap
          have hidxUS : (idx * k).toUSize.toNat = idx * k := usize_toNat_of_lt _ (by omega)
          by_cases hEqT : idx = t
          · subst hEqT
            have hhashEq : hashSlotOccupied res.1 (idx * k).toUSize kUS = h := by
              dsimp only [h]
              apply hashSlotOccupied_congr! res.1 oldSlots (idx * k).toUSize (startIdx * k).toUSize kUS
                (by omega) (by omega) (by omega) (by omega) (by omega)
              · rw [hidxUS, hbaseUS, htMatch.2.1, hk0Eq]
              · intro j hj1 hj2
                rw [hidxUS, hbaseUS]
                have htmp := htMatch.2.2 j hj1 (by omega)
                rwa [hbaseUS] at htmp
            rw [hhashEq, htMatch.2.1]
            rw [containsAux_congr_src res.1 res.1 oldSlots newMask kUS (idx * k).toUSize
                  (startIdx * k).toUSize k0 (h.toUSize &&& newMask) (newMask.toNat + 1)
                  (by rw [hresSz, hkNat]; exact hnewCap) (by omega) (by omega) ⟨e, he⟩
                  (usize_and_lt _ newMask he) (by omega) (by omega) (by omega) (by omega)
                  (fun j hj1 hj2 => by rw [hidxUS]; exact htMatch.2.2 j hj1 (by omega))]
            exact hctCur
          · have hidxOldEq := htOther idx hidx hEqT
            have hidxOld0 : res.1[idx * k]! = dst[idx * k]! := by
              have := hidxOldEq 0 hk; rwa [Nat.add_zero] at this
            have hidxOldNe0 : dst[idx * k]! ≠ 0 := by rwa [← hidxOld0]
            have hhashEq : hashSlotOccupied res.1 (idx * k).toUSize kUS =
                           hashSlotOccupied dst (idx * k).toUSize kUS := by
              apply hashSlotOccupied_congr! res.1 dst (idx * k).toUSize (idx * k).toUSize kUS
                (by omega) (by omega) (by omega) (by omega) (by omega)
              · rw [hidxUS]; exact hidxOld0
              · intro j hj1 hj2; rw [hidxUS]; exact hidxOldEq j (by omega)
            rw [hhashEq, hidxOld0]
            rw [containsAux_congr_src res.1 res.1 dst newMask kUS (idx * k).toUSize (idx * k).toUSize
                  dst[idx * k]! ((hashSlotOccupied dst (idx * k).toUSize kUS).toUSize &&& newMask)
                  (newMask.toNat + 1) (by rw [hresSz, hkNat]; exact hnewCap) (by omega) (by omega)
                  ⟨e, he⟩ (usize_and_lt _ newMask he) (by omega) (by omega) (by omega) (by omega)
                  (fun j _ hj2 => by rw [hidxUS]; exact hidxOldEq j (by omega))]
            exact containsAux_mono dst res.1 dst newMask kUS (idx * k).toUSize dst[idx * k]!
              ((hashSlotOccupied dst (idx * k).toUSize kUS).toUSize &&& newMask) (newMask.toNat + 1)
              (by rw [hkNat]; exact hnewCap) hresSz hnewSz (by omega) ⟨e, he⟩
              (usize_and_lt _ newMask he) (by omega) (by omega)
              (by simpa [hkNat] using hpresStep) (hno idx hidx hidxOldNe0)
        · have hf : res.2 = false := by cases h2 : res.2 <;> simp_all
          rw [hspec.1 hf] at hidxNe0 ⊢
          exact hno idx hidx hidxNe0
      have ⟨hocc, hno', hsub', hpres', hcov'⟩ :=
        ih (startIdx + 1) res.1 (by omega) (by omega) (by omega) (by omega) hnoStep hsubStep
      rw [hoccSucc] at hocc
      have hoccFinal : numOccupied (rehashAux oldSlots newMask kUS k (newMask.toNat + 1) rem'
          ((startIdx + 1) * k).toUSize res.1) k (newMask.toNat + 1) + numOccupied oldSlots k startIdx ≤
          numOccupied dst k (newMask.toNat + 1) + numOccupied oldSlots k oldCap := by
        omega
      refine ⟨hoccFinal, hno', hsub', ?_, ?_⟩
      · intro s hs hdstNe j hj
        have hresNe : res.1[s * k]! ≠ 0 := by
          have := hpresStep s hs hdstNe 0 hk; simp only [Nat.add_zero] at this; rwa [this]
        rw [hpres' s hs hresNe j hj, hpresStep s hs hdstNe j hj]
      · intro oi ho1 ho2 hoNe0
        by_cases heq : oi = startIdx
        · subst heq
          have hfinSz : (rehashAux oldSlots newMask kUS k (newMask.toNat + 1) rem'
              ((oi + 1) * k).toUSize res.1).size = res.1.size := rehashAux_size ..
          rw [← hk0Eq]
          exact containsAux_mono res.1 _ oldSlots newMask kUS (oi * k).toUSize k0
            (h.toUSize &&& newMask) (newMask.toNat + 1)
            (by rw [hresSz, hkNat]; exact hnewCap) hfinSz (by omega) (by omega) ⟨e, he⟩
            (usize_and_lt _ newMask he) (by omega) (by omega)
            (fun s hs hne j hj => by rw [hkNat] at hne hj ⊢; exact hpres' s hs hne j hj) hctCur
        · exact hcov' oi (by omega) ho2 hoNe0

private theorem grow_spec (t : FlatPackedKSet) (hwf : t.WF) :
    let g := t.grow
    g.WF ∧ g.k = t.k ∧ g.kUS = t.kUS ∧ g.count = t.count ∧
    ((t.mask.toNat + 1) * 2 * t.k < USize.size →
      numOccupied g.slots g.k (g.mask.toNat + 1) < g.mask.toNat + 1) ∧
    (∀ src srcOff, srcOff.toNat + t.k ≤ src.size → srcOff.toNat + t.k < USize.size →
      t.containsSliceH src srcOff (hashSlice src srcOff t.kUS) = true →
      g.containsSliceH src srcOff (hashSlice src srcOff g.kUS) = true) ∧
    (∀ src srcOff, srcOff.toNat + t.k ≤ src.size → srcOff.toNat + t.k < USize.size →
      g.containsSliceH src srcOff (hashSlice src srcOff g.kUS) = true →
      t.containsSliceH src srcOff (hashSlice src srcOff t.kUS) = true) := by
  obtain ⟨e, he⟩ := hwf.pow2
  have hkPos : t.k > 0 := t.hk
  have hts : t.slots.size < USize.size := t.hsz
  have hkNat : t.kUS.toNat = t.k := by
    rw [hwf.kUS_eq]; exact usize_toNat_of_lt t.k (k_lt_usize_size (by rw [← t.hcap]; exact t.hsz) (by omega))
  unfold grow; dsimp only
  let oldCap := t.mask.toNat + 1
  let newCap := oldCap * 2
  let newMask : USize := (newCap - 1).toUSize
  let newSlots := Array.replicate (newCap * t.k) 0
  have hnewSlotsSz : newSlots.size = newCap * t.k := Array.size_replicate
  split
  · rename_i hnew
    split
    · rename_i hsz
      have hnewCapEq : newCap = newMask.toNat + 1 := by
        have : newCap * t.k = (newMask.toNat + 1) * t.k := by rw [← hnewSlotsSz, hnew]
        exact Nat.eq_of_mul_eq_mul_right t.hk this
      have hnewPow : newMask.toNat + 1 = 2 ^ (e + 1) := by
        rw [← hnewCapEq, Nat.pow_succ]; dsimp only [newCap, oldCap]; omega
      have hocc0 : numOccupied newSlots t.k (newMask.toNat + 1) = 0 :=
        numOccupied_replicate_zero ..
      have hno0 : ∀ idx, idx < newMask.toNat + 1 → newSlots[idx * t.k]! ≠ 0 →
          containsAux newSlots newSlots newMask t.kUS (idx * t.k).toUSize newSlots[idx * t.k]!
            ((hashSlotOccupied newSlots (idx * t.k).toUSize t.kUS).toUSize &&& newMask)
            (newMask.toNat + 1) = true := by
        intro idx hidx hne
        have hlt : idx * t.k < newCap * t.k := by
          have : idx * t.k + t.k ≤ newCap * t.k := slot_end_le (by omega) rfl
          have := t.hk; omega
        rw [getElem!_pos newSlots _ (by rw [hnewSlotsSz]; exact hlt)] at hne
        simp [newSlots] at hne
      have hsub0 : ∀ s, s < newMask.toNat + 1 → newSlots[s * t.k]! ≠ 0 →
          ∃ oi, oi < oldCap ∧ t.slots[oi * t.k]! ≠ 0 ∧
            ∀ j, j < t.k → newSlots[s * t.k + j]! = t.slots[oi * t.k + j]! := by
        intro s hs hne
        have hlt : s * t.k < newCap * t.k := by
          have : s * t.k + t.k ≤ newCap * t.k := slot_end_le (by omega) rfl
          have := t.hk; omega
        rw [getElem!_pos newSlots _ (by rw [hnewSlotsSz]; exact hlt)] at hne
        simp [newSlots] at hne
      have hreh := rehashAux_inv t.slots newMask t.kUS t.k oldCap oldCap 0 newSlots
        t.hk hwf.kUS_eq t.hcap t.hsz hnew hsz ⟨e + 1, hnewPow⟩ (by omega)
        (by rw [hocc0]; omega) hno0 hsub0
      have hrehEq : rehashAux t.slots newMask t.kUS t.k (newMask.toNat + 1) oldCap (0 * t.k).toUSize newSlots =
                    rehashAux t.slots newMask t.kUS t.k newCap oldCap 0 newSlots := by
        rw [← hnewCapEq, Nat.zero_mul]; rfl
      dsimp only at hreh
      rw [hrehEq] at hreh
      obtain ⟨hoccFin, hnoFin, hsubFin, _, hcovFin⟩ := hreh
      let finalSlots := rehashAux t.slots newMask t.kUS t.k newCap oldCap 0 newSlots
      have hoccLe : numOccupied finalSlots t.k (newMask.toNat + 1) ≤ numOccupied t.slots t.k oldCap := by
        have h1 : numOccupied t.slots t.k 0 = 0 := rfl
        have h2 : numOccupied newSlots t.k (newMask.toNat + 1) = 0 := hocc0
        dsimp only [finalSlots]
        omega
      have hfinSz : finalSlots.size = (newMask.toNat + 1) * t.k := by
        dsimp only [finalSlots]; rw [rehashAux_size, hnew]
      have hfinSzU : finalSlots.size < USize.size := by
        dsimp only [finalSlots]; rw [rehashAux_size]; exact hsz
      refine ⟨⟨hwf.kUS_eq, ⟨e + 1, hnewPow⟩, Nat.le_trans hoccLe hwf.occ_le_cnt, hnoFin⟩,
              rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro _
        change numOccupied finalSlots t.k (newMask.toNat + 1) < newMask.toNat + 1
        have hle := numOccupied_le t.slots t.k oldCap
        omega
      · intro src srcOff hsrc hsrcU hct
        have hs0 : srcOff.toNat < src.size := by omega
        unfold containsSliceH at hct ⊢
        simp only [hs0, ↓reduceDIte] at hct ⊢
        obtain ⟨s, hs, hsm⟩ := containsAux_exists_slot t.slots src t.mask t.kUS srcOff
          (src.uget srcOff hs0 + 1) ((hashSlice src srcOff t.kUS).toUSize &&& t.mask)
          (t.mask.toNat + 1) (by rw [hkNat]; exact t.hcap) t.hsz (by omega) ⟨e, he⟩
          (usize_and_lt _ t.mask he) (by omega) (by omega) hct
        have hsEnd : s * t.k + t.k ≤ t.slots.size := slot_end_le hs t.hcap
        have hsUS : (s * t.k).toUSize.toNat = s * t.k := usize_toNat_of_lt _ (by omega)
        have hsm0 : t.slots[s * t.k]! = src.uget srcOff hs0 + 1 := by
          simpa [hkNat] using hsm.2.1
        have hsmTail : ∀ j, 1 ≤ j → j < t.k → t.slots[s * t.k + j]! = src[srcOff.toNat + j]! := by
          intro j hj1 hj2; simpa [hkNat] using hsm.2.2 j hj1 (by omega)
        have hsNe0 : t.slots[s * t.k]! ≠ 0 := by rw [hsm0]; exact Nat.succ_ne_zero _
        have hhashEq : hashSlotOccupied t.slots (s * t.k).toUSize t.kUS = hashSlice src srcOff t.kUS := by
          apply hashSlotOccupied_eq_hashSlice! t.slots src (s * t.k).toUSize srcOff t.kUS (by omega)
            (by omega) (by omega) (by omega) (by omega)
          · rw [hsUS, hsm0]; simp [Array.uget, getElem!_pos src srcOff.toNat hs0]
          · intro j hj1 hj2; rw [hsUS]; exact hsmTail j hj1 (by omega)
        have hcovS := hcovFin s (Nat.zero_le s) hs hsNe0
        rw [hhashEq, hsm0] at hcovS
        rw [containsAux_congr_src finalSlots src t.slots newMask t.kUS srcOff (s * t.k).toUSize
              (src.uget srcOff hs0 + 1) ((hashSlice src srcOff t.kUS).toUSize &&& newMask)
              (newMask.toNat + 1) (by rw [hkNat]; exact hfinSz) hfinSzU (by omega)
              ⟨e + 1, hnewPow⟩ (usize_and_lt _ newMask hnewPow) (by omega) (by omega)
              (by omega) (by omega)
              (fun j hj1 hj2 => by rw [hsUS]; exact (hsmTail j hj1 (by omega)).symm)]
        exact hcovS
      · intro src srcOff hsrc hsrcU hct
        have hs0 : srcOff.toNat < src.size := by omega
        unfold containsSliceH at hct ⊢
        simp only [hs0, ↓reduceDIte] at hct ⊢
        obtain ⟨s, hs, hsm⟩ := containsAux_exists_slot finalSlots src newMask t.kUS srcOff
          (src.uget srcOff hs0 + 1) ((hashSlice src srcOff t.kUS).toUSize &&& newMask)
          (newMask.toNat + 1) (by rw [hkNat]; exact hfinSz) hfinSzU (by omega)
          ⟨e + 1, hnewPow⟩ (usize_and_lt _ newMask hnewPow) (by omega) (by omega) hct
        have hsm0 : finalSlots[s * t.k]! = src.uget srcOff hs0 + 1 := by
          simpa [hkNat] using hsm.2.1
        have hsmTail : ∀ j, 1 ≤ j → j < t.k → finalSlots[s * t.k + j]! = src[srcOff.toNat + j]! := by
          intro j hj1 hj2; simpa [hkNat] using hsm.2.2 j hj1 (by omega)
        have hsNe0 : finalSlots[s * t.k]! ≠ 0 := by rw [hsm0]; exact Nat.succ_ne_zero _
        obtain ⟨oi, hoi, hoiNe0, hoiEq⟩ := hsubFin s hs hsNe0
        have hoi0 : t.slots[oi * t.k]! = src.uget srcOff hs0 + 1 := by
          have := hoiEq 0 t.hk; simp only [Nat.add_zero] at this; rw [← this, hsm0]
        have hoiTail : ∀ j, 1 ≤ j → j < t.k → t.slots[oi * t.k + j]! = src[srcOff.toNat + j]! := by
          intro j hj1 hj2; rw [← hoiEq j hj2, hsmTail j hj1 hj2]
        have hoiEnd : oi * t.k + t.k ≤ t.slots.size := slot_end_le hoi t.hcap
        have hoiUS : (oi * t.k).toUSize.toNat = oi * t.k := usize_toNat_of_lt _ (by omega)
        have hhashEq : hashSlotOccupied t.slots (oi * t.k).toUSize t.kUS = hashSlice src srcOff t.kUS := by
          apply hashSlotOccupied_eq_hashSlice! t.slots src (oi * t.k).toUSize srcOff t.kUS (by omega)
            (by omega) (by omega) (by omega) (by omega)
          · rw [hoiUS, hoi0]; simp [Array.uget, getElem!_pos src srcOff.toNat hs0]
          · intro j hj1 hj2; rw [hoiUS]; exact hoiTail j hj1 (by omega)
        have hnoOi := hwf.noOrphan oi hoi hoiNe0
        rw [hhashEq, hoi0] at hnoOi
        rw [containsAux_congr_src t.slots src t.slots t.mask t.kUS srcOff (oi * t.k).toUSize
              (src.uget srcOff hs0 + 1) ((hashSlice src srcOff t.kUS).toUSize &&& t.mask)
              (t.mask.toNat + 1) (by rw [hkNat]; exact t.hcap) t.hsz (by omega)
              ⟨e, he⟩ (usize_and_lt _ t.mask he) (by omega) (by omega)
              (by omega) (by omega)
              (fun j hj1 hj2 => by rw [hoiUS]; exact (hoiTail j hj1 (by omega)).symm)]
        exact hnoOi
    · rename_i hnsz
      refine ⟨hwf, rfl, rfl, rfl, fun hfit => absurd (by rw [hnewSlotsSz]; exact hfit) hnsz,
              fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  · rename_i hnnew
    refine ⟨hwf, rfl, rfl, rfl, ?_, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
    intro hfit
    exfalso
    apply hnnew
    have hnewCapLt : newCap < USize.size := cap_lt_usize_size t.hk hfit
    have hmToNat : newMask.toNat = newCap - 1 := usize_toNat_of_lt (newCap - 1) (by omega)
    rw [hnewSlotsSz, hmToNat]
    have : newCap - 1 + 1 = newCap := by dsimp only [newCap, oldCap]; omega
    rw [this]

/-! ### Public Membership & Invariant Theorems -/

theorem empty_wf (k : Nat) (pow2 : Nat := 16) : (FlatPackedKSet.empty k pow2).WF := by
  have hfb : fallbackEmpty.WF := by
    refine ⟨rfl, ⟨0, by decide⟩, ?_, ?_⟩
    · simp [fallbackEmpty, numOccupied]
    · intro idx hidx hne
      have : idx = 0 := by simp [fallbackEmpty] at hidx; omega
      subst this; simp [fallbackEmpty] at hne
  unfold FlatPackedKSet.empty; dsimp only
  split
  · split
    · split
      · rename_i hk hcap hsz
        have hcapLt : 1 <<< pow2 < USize.size := by
          have h1 : (Array.replicate ((1 <<< pow2) * max k 1) 0).size = (1 <<< pow2) * max k 1 :=
            Array.size_replicate
          rw [h1] at hsz
          exact cap_lt_usize_size hk hsz
        have hpowPos : 1 <<< pow2 > 0 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos pow2
        have hmaskEq : ((1 <<< pow2 - 1).toUSize).toNat + 1 = 2 ^ pow2 := by
          rw [usize_toNat_of_lt _ (by omega), Nat.sub_add_cancel hpowPos, Nat.shiftLeft_eq, Nat.one_mul]
        refine ⟨rfl, ⟨pow2, hmaskEq⟩, ?_, ?_⟩
        · rw [numOccupied_replicate_zero]; exact Nat.zero_le _
        · intro idx hidx hne
          have hlt : idx * max k 1 < (1 <<< pow2) * max k 1 := by
            have h1 : idx < 1 <<< pow2 := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]
              rw [hmaskEq] at hidx
              exact hidx
            have hmul : idx * max k 1 + max k 1 ≤ (1 <<< pow2) * max k 1 :=
              slot_end_le h1 rfl
            omega
          rw [getElem!_pos (Array.replicate _ 0) _ (by rw [Array.size_replicate]; exact hlt)] at hne
          simp at hne
      · exact hfb
    · exact hfb
  · exact hfb

private theorem containsAux_replicate_zero (n : Nat) (src : Array Nat) (mask kUS srcOff : USize)
    (k0 : Nat) (idx : USize) (fuel : Nat) :
    containsAux (Array.replicate n 0) src mask kUS srcOff k0 idx fuel = false := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    unfold containsAux; dsimp only
    split
    · rename_i h0
      simp [Array.uget]
    · rfl

theorem containsSliceH_empty (k pow2 : Nat) (src : Array Nat) (srcOff : USize) (h : UInt64) :
    (FlatPackedKSet.empty k pow2).containsSliceH src srcOff h = false := by
  have hfb : fallbackEmpty.containsSliceH src srcOff h = false := by
    unfold containsSliceH fallbackEmpty; dsimp only
    split
    · exact containsAux_replicate_zero ..
    · rfl
  unfold FlatPackedKSet.empty; dsimp only
  split
  · split
    · split
      · unfold containsSliceH; dsimp only
        split
        · exact containsAux_replicate_zero ..
        · rfl
      · exact hfb
    · exact hfb
  · exact hfb

theorem contains_empty (k pow2 : Nat) (p : PackedK) :
    (FlatPackedKSet.empty k pow2).contains p = false :=
  containsSliceH_empty k pow2 p.words 0 _

theorem insertSliceHNoGrow_k (u : FlatPackedKSet) (src : Array Nat) (srcOff : USize) (h : UInt64) :
    (u.insertSliceHNoGrow src srcOff h).1.k = u.k := by
  rcases u with ⟨k, kUS, slots, mask, count, hk, hcap, hsz⟩
  unfold insertSliceHNoGrow; dsimp only; split <;> rfl

theorem insertSliceHNoGrow_kUS (u : FlatPackedKSet) (src : Array Nat) (srcOff : USize) (h : UInt64) :
    (u.insertSliceHNoGrow src srcOff h).1.kUS = u.kUS := by
  rcases u with ⟨k, kUS, slots, mask, count, hk, hcap, hsz⟩
  unfold insertSliceHNoGrow; dsimp only; split <;> rfl

theorem insertSliceH_k (t : FlatPackedKSet) (src : Array Nat) (srcOff : USize) (h : UInt64) :
    (t.insertSliceH src srcOff h).1.k = t.k := by
  unfold insertSliceH; dsimp only; rw [insertSliceHNoGrow_k]
  have hgk : t.grow.k = t.k := by
    unfold grow; dsimp only
    split
    · split <;> rfl
    · rfl
  split
  · exact hgk
  · rfl

theorem insertSliceH_kUS (t : FlatPackedKSet) (src : Array Nat) (srcOff : USize) (h : UInt64) :
    (t.insertSliceH src srcOff h).1.kUS = t.kUS := by
  unfold insertSliceH; dsimp only; rw [insertSliceHNoGrow_kUS]
  have hgk : t.grow.kUS = t.kUS := by
    unfold grow; dsimp only
    split
    · split <;> rfl
    · rfl
  split
  · exact hgk
  · rfl

private theorem insertSliceHNoGrow_wf (u : FlatPackedKSet) (src : Array Nat) (srcOff : USize) (h : UInt64)
    (huwf : u.WF) (hsrc : srcOff.toNat + u.k ≤ src.size) (hsrcU : srcOff.toNat + u.k < USize.size)
    (hh : h = hashSlice src srcOff u.kUS) :
    (u.insertSliceHNoGrow src srcOff h).1.WF := by
  rcases u with ⟨k, kUS, slots, mask, count, hk, hcap, hsz⟩
  dsimp only at huwf hsrc hsrcU hh ⊢
  have hs0 : srcOff.toNat < src.size := by omega
  unfold insertSliceHNoGrow; dsimp only
  simp only [hs0, ↓reduceDIte]
  obtain ⟨e, he⟩ := huwf.pow2
  let k0 := src.uget srcOff hs0 + 1
  let res := probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)
  have hspec := probeInsertAux_spec slots src mask kUS srcOff k k0
    (h.toUSize &&& mask) (mask.toNat + 1) hk huwf.kUS_eq hcap hsz ⟨e, he⟩
    (usize_and_lt _ mask he) hsrc hsrcU (Nat.succ_ne_zero _)
  refine ⟨huwf.kUS_eq, ⟨e, he⟩, ?_, ?_⟩
  · change numOccupied res.1 k (mask.toNat + 1) ≤ if res.2 = true then count + 1 else count
    by_cases ha : res.2 = true
    · simp only [ha, ↓reduceIte]
      obtain ⟨⟨slotIdx, _, ht0, _, htOther⟩, _⟩ := hspec.2 ha
      have hle := numOccupied_le_of_eq_or_one_new slots res.1 k (mask.toNat + 1) slotIdx ht0
        (fun s hs hne => by have := htOther s hs hne 0 hk; rwa [Nat.add_zero] at this)
      exact Nat.le_trans hle (Nat.add_le_add_right huwf.occ_le_cnt 1)
    · have hf : res.2 = false := by cases h2 : res.2 <;> simp_all
      have hresEq : res.1 = slots := hspec.1 hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [hresEq]
      exact huwf.occ_le_cnt
  · exact probeInsertAux_preserves_noOrphan slots src mask kUS srcOff k h
      hk huwf.kUS_eq hcap hsz ⟨e, he⟩ hsrc hsrcU hs0 hh huwf.noOrphan

theorem insertSliceH_wf (t : FlatPackedKSet) (src : Array Nat) (srcOff : USize) (h : UInt64)
    (hwf : t.WF) (hsrc : srcOff.toNat + t.k ≤ src.size) (hsrcU : srcOff.toNat + t.k < USize.size)
    (hh : h = hashSlice src srcOff t.kUS) :
    (t.insertSliceH src srcOff h).1.WF := by
  unfold insertSliceH; dsimp only
  by_cases hg : t.count * 2 ≥ t.mask.toNat + 1
  · simp only [hg, ↓reduceIte]
    have hgs := grow_spec t hwf
    exact insertSliceHNoGrow_wf t.grow src srcOff h hgs.1 (by rw [hgs.2.1]; exact hsrc)
      (by rw [hgs.2.1]; exact hsrcU) (by rw [hgs.2.2.1]; exact hh)
  · simp only [hg, ↓reduceIte]
    exact insertSliceHNoGrow_wf t src srcOff h hwf hsrc hsrcU hh

theorem insert_wf (t : FlatPackedKSet) (p : PackedK)
    (hwf : t.WF) (hp : p.words.size = t.k) :
    (t.insert p).1.WF := by
  have hkU : t.k < USize.size := k_lt_usize_size (by rw [← t.hcap]; exact t.hsz) (by omega)
  exact insertSliceH_wf t p.words 0 (hashSlice p.words 0 t.kUS) hwf
    (by simp [hp]) (by simp [hkU]) rfl

private theorem containsSliceH_insertSliceHNoGrow_of_contains (u : FlatPackedKSet)
    (src : Array Nat) (srcOff : USize) (h : UInt64) (q : Array Nat) (qOff : USize)
    (huwf : u.WF)
    (hsrc : srcOff.toNat + u.k ≤ src.size) (hsrcU : srcOff.toNat + u.k < USize.size)
    (hq : qOff.toNat + u.k ≤ q.size) (hqU : qOff.toNat + u.k < USize.size)
    (huct : u.containsSliceH q qOff (hashSlice q qOff u.kUS) = true) :
    (u.insertSliceHNoGrow src srcOff h).1.containsSliceH q qOff (hashSlice q qOff u.kUS) = true := by
  rcases u with ⟨k, kUS, slots, mask, count, hk, hcap, hsz⟩
  dsimp only at huwf hsrc hsrcU hq hqU huct ⊢
  have hs0 : srcOff.toNat < src.size := by omega
  have hq0 : qOff.toNat < q.size := by omega
  unfold insertSliceHNoGrow; dsimp only
  simp only [hs0, ↓reduceDIte]
  unfold containsSliceH at huct ⊢
  simp only [hq0, ↓reduceDIte] at huct ⊢
  obtain ⟨e, he⟩ := huwf.pow2
  have hkNat : kUS.toNat = k := by
    have hkUS : kUS = k.toUSize := huwf.kUS_eq
    rw [hkUS]; exact usize_toNat_of_lt k (k_lt_usize_size (by rw [← hcap]; exact hsz) (by omega))
  let k0 := src.uget srcOff hs0 + 1
  let res := probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)
  have hspec := probeInsertAux_spec slots src mask kUS srcOff k k0
    (h.toUSize &&& mask) (mask.toNat + 1) hk huwf.kUS_eq hcap hsz ⟨e, he⟩
    (usize_and_lt _ mask he) hsrc hsrcU (Nat.succ_ne_zero _)
  by_cases ha : res.2 = true
  · obtain ⟨⟨slotIdx, _, ht0, _, htOther⟩, _⟩ := hspec.2 ha
    exact containsAux_mono slots res.1 q mask kUS qOff (q.uget qOff hq0 + 1)
      ((hashSlice q qOff kUS).toUSize &&& mask) (mask.toNat + 1)
      (by rw [hkNat]; exact hcap) (probeInsertAux_size ..) hsz (by omega) ⟨e, he⟩
      (usize_and_lt _ mask he) (by omega) (by omega)
      (fun s hs hsne j hj => by
        rw [hkNat] at hsne hj ⊢
        exact htOther s hs (fun heq => hsne (heq ▸ ht0)) j hj)
      huct
  · have hf : res.2 = false := by cases h2 : res.2 <;> simp_all
    rw [hspec.1 hf]; exact huct

theorem containsSliceH_insertSliceH_of_contains (t : FlatPackedKSet)
    (src : Array Nat) (srcOff : USize) (h : UInt64)
    (q : Array Nat) (qOff : USize)
    (hwf : t.WF)
    (hsrc : srcOff.toNat + t.k ≤ src.size) (hsrcU : srcOff.toNat + t.k < USize.size)
    (hq : qOff.toNat + t.k ≤ q.size) (hqU : qOff.toNat + t.k < USize.size)
    (hct : t.containsSliceH q qOff (hashSlice q qOff t.kUS) = true) :
    (t.insertSliceH src srcOff h).1.containsSliceH q qOff
      (hashSlice q qOff (t.insertSliceH src srcOff h).1.kUS) = true := by
  rw [insertSliceH_kUS]
  unfold insertSliceH; dsimp only
  by_cases hg : t.count * 2 ≥ t.mask.toNat + 1
  · simp only [hg, ↓reduceIte]
    have hgs := grow_spec t hwf
    rw [← hgs.2.2.1]
    exact containsSliceH_insertSliceHNoGrow_of_contains t.grow src srcOff h q qOff
      hgs.1 (by rw [hgs.2.1]; exact hsrc) (by rw [hgs.2.1]; exact hsrcU)
      (by rw [hgs.2.1]; exact hq) (by rw [hgs.2.1]; exact hqU)
      (hgs.2.2.2.2.2.1 q qOff hq hqU hct)
  · simp only [hg, ↓reduceIte]
    exact containsSliceH_insertSliceHNoGrow_of_contains t src srcOff h q qOff
      hwf hsrc hsrcU hq hqU hct

theorem contains_insert_of_contains (t : FlatPackedKSet) (p q : PackedK)
    (hwf : t.WF) (hp : p.words.size = t.k) (hq : q.words.size = t.k)
    (hct : t.contains q = true) :
    (t.insert p).1.contains q = true := by
  have hkU : t.k < USize.size := k_lt_usize_size (by rw [← t.hcap]; exact t.hsz) (by omega)
  exact containsSliceH_insertSliceH_of_contains t p.words 0 (hashSlice p.words 0 t.kUS)
    q.words 0 hwf (by simp [hp]) (by simp [hkU]) (by simp [hq]) (by simp [hkU]) hct

private theorem containsSliceH_insertSliceHNoGrow_self_of_added (u : FlatPackedKSet)
    (src : Array Nat) (srcOff : USize) (h : UInt64)
    (huwf : u.WF)
    (hsrc : srcOff.toNat + u.k ≤ src.size) (hsrcU : srcOff.toNat + u.k < USize.size)
    (hadded : (u.insertSliceHNoGrow src srcOff h).2 = true) :
    (u.insertSliceHNoGrow src srcOff h).1.containsSliceH src srcOff h = true := by
  rcases u with ⟨k, kUS, slots, mask, count, hk, hcap, hsz⟩
  dsimp only at huwf hsrc hsrcU hadded ⊢
  have hs0 : srcOff.toNat < src.size := by omega
  unfold insertSliceHNoGrow at hadded ⊢; dsimp only at hadded ⊢
  simp only [hs0, ↓reduceDIte] at hadded ⊢
  unfold containsSliceH; dsimp only
  simp only [hs0, ↓reduceDIte]
  obtain ⟨e, he⟩ := huwf.pow2
  have hspec := probeInsertAux_spec slots src mask kUS srcOff k (src.uget srcOff hs0 + 1)
    (h.toUSize &&& mask) (mask.toNat + 1) hk huwf.kUS_eq hcap hsz ⟨e, he⟩
    (usize_and_lt _ mask he) hsrc hsrcU (Nat.succ_ne_zero _)
  exact (hspec.2 hadded).2

theorem containsSliceH_insertSliceH_self_of_added (t : FlatPackedKSet)
    (src : Array Nat) (srcOff : USize) (h : UInt64)
    (hwf : t.WF)
    (hsrc : srcOff.toNat + t.k ≤ src.size) (hsrcU : srcOff.toNat + t.k < USize.size)
    (hadded : (t.insertSliceH src srcOff h).2 = true) :
    (t.insertSliceH src srcOff h).1.containsSliceH src srcOff h = true := by
  unfold insertSliceH at hadded ⊢; dsimp only at hadded ⊢
  by_cases hg : t.count * 2 ≥ t.mask.toNat + 1
  · simp only [hg, ↓reduceIte] at hadded ⊢
    have hgs := grow_spec t hwf
    exact containsSliceH_insertSliceHNoGrow_self_of_added t.grow src srcOff h hgs.1
      (by rw [hgs.2.1]; exact hsrc) (by rw [hgs.2.1]; exact hsrcU) hadded
  · simp only [hg, ↓reduceIte] at hadded ⊢
    exact containsSliceH_insertSliceHNoGrow_self_of_added t src srcOff h hwf hsrc hsrcU hadded

private theorem containsSliceH_insertSliceHNoGrow_self (u : FlatPackedKSet)
    (src : Array Nat) (srcOff : USize) (h : UInt64)
    (huwf : u.WF)
    (hsrc : srcOff.toNat + u.k ≤ src.size) (hsrcU : srcOff.toNat + u.k < USize.size)
    (hnf : numOccupied u.slots u.k (u.mask.toNat + 1) < u.mask.toNat + 1) :
    (u.insertSliceHNoGrow src srcOff h).1.containsSliceH src srcOff h = true := by
  rcases u with ⟨k, kUS, slots, mask, count, hk, hcap, hsz⟩
  dsimp only at huwf hsrc hsrcU hnf ⊢
  have hs0 : srcOff.toNat < src.size := by omega
  unfold insertSliceHNoGrow; dsimp only
  simp only [hs0, ↓reduceDIte]
  unfold containsSliceH; dsimp only
  simp only [hs0, ↓reduceDIte]
  obtain ⟨e, he⟩ := huwf.pow2
  exact probeInsertAux_contains_of_not_full slots src mask kUS srcOff k (src.uget srcOff hs0 + 1)
    (h.toUSize &&& mask) hk huwf.kUS_eq hcap hsz ⟨e, he⟩ (usize_and_lt _ mask he)
    hsrc hsrcU (Nat.succ_ne_zero _) hnf

theorem containsSliceH_insertSliceH_self (t : FlatPackedKSet)
    (src : Array Nat) (srcOff : USize) (h : UInt64)
    (hwf : t.WF)
    (hsrc : srcOff.toNat + t.k ≤ src.size) (hsrcU : srcOff.toNat + t.k < USize.size)
    (hroom : t.count * 2 < t.mask.toNat + 1 ∨ (t.mask.toNat + 1) * 2 * t.k < USize.size) :
    (t.insertSliceH src srcOff h).1.containsSliceH src srcOff h = true := by
  unfold insertSliceH; dsimp only
  by_cases hg : t.count * 2 ≥ t.mask.toNat + 1
  · simp only [hg, ↓reduceIte]
    have hfit : (t.mask.toNat + 1) * 2 * t.k < USize.size := by
      rcases hroom with hlt | hfit
      · omega
      · exact hfit
    have hgs := grow_spec t hwf
    exact containsSliceH_insertSliceHNoGrow_self t.grow src srcOff h hgs.1
      (by rw [hgs.2.1]; exact hsrc) (by rw [hgs.2.1]; exact hsrcU) (hgs.2.2.2.2.1 hfit)
  · simp only [hg, ↓reduceIte]
    have hnf : numOccupied t.slots t.k (t.mask.toNat + 1) < t.mask.toNat + 1 := by
      have := hwf.occ_le_cnt; omega
    exact containsSliceH_insertSliceHNoGrow_self t src srcOff h hwf hsrc hsrcU hnf

theorem contains_insert_self (t : FlatPackedKSet) (p : PackedK)
    (hwf : t.WF) (hp : p.words.size = t.k)
    (hroom : t.count * 2 < t.mask.toNat + 1 ∨ (t.mask.toNat + 1) * 2 * t.k < USize.size) :
    (t.insert p).1.contains p = true := by
  have hkU : t.k < USize.size := k_lt_usize_size (by rw [← t.hcap]; exact t.hsz) (by omega)
  unfold contains insert
  rw [insertSliceH_kUS]
  exact containsSliceH_insertSliceH_self t p.words 0 (hashSlice p.words 0 t.kUS)
    hwf (by simp [hp]) (by simp [hkU]) hroom

private theorem of_containsSliceH_insertSliceHNoGrow (u : FlatPackedKSet)
    (src : Array Nat) (srcOff : USize) (h : UInt64) (q : Array Nat) (qOff : USize)
    (huwf : u.WF)
    (hsrc : srcOff.toNat + u.k ≤ src.size) (hsrcU : srcOff.toNat + u.k < USize.size)
    (hq : qOff.toNat + u.k ≤ q.size) (hqU : qOff.toNat + u.k < USize.size)
    (huct : (u.insertSliceHNoGrow src srcOff h).1.containsSliceH q qOff (hashSlice q qOff u.kUS) = true) :
    u.containsSliceH q qOff (hashSlice q qOff u.kUS) = true ∨
      SliceEq q qOff.toNat src srcOff.toNat u.k := by
  rcases u with ⟨k, kUS, slots, mask, count, hk, hcap, hsz⟩
  dsimp only at huwf hsrc hsrcU hq hqU huct ⊢
  have hs0 : srcOff.toNat < src.size := by omega
  have hq0 : qOff.toNat < q.size := by omega
  unfold insertSliceHNoGrow at huct; dsimp only at huct
  simp only [hs0, ↓reduceDIte] at huct
  unfold containsSliceH at huct ⊢
  simp only [hq0, ↓reduceDIte] at huct ⊢
  obtain ⟨e, he⟩ := huwf.pow2
  have hkNat : kUS.toNat = k := by
    have hkUS : kUS = k.toUSize := huwf.kUS_eq
    rw [hkUS]; exact usize_toNat_of_lt k (k_lt_usize_size (by rw [← hcap]; exact hsz) (by omega))
  let k0 := src.uget srcOff hs0 + 1
  let res := probeInsertAux slots src mask kUS srcOff k k0 (h.toUSize &&& mask) (mask.toNat + 1)
  have hspec := probeInsertAux_spec slots src mask kUS srcOff k k0
    (h.toUSize &&& mask) (mask.toNat + 1) hk huwf.kUS_eq hcap hsz ⟨e, he⟩
    (usize_and_lt _ mask he) hsrc hsrcU (Nat.succ_ne_zero _)
  by_cases ha : res.2 = true
  · obtain ⟨⟨slotIdx, _, _, htMatch, htOther⟩, _⟩ := hspec.2 ha
    have hresSz : res.1.size = (mask.toNat + 1) * k := by rw [probeInsertAux_size, hcap]
    have hresSzU : res.1.size < USize.size := by rw [probeInsertAux_size]; exact hsz
    obtain ⟨s, hs, hsm⟩ := containsAux_exists_slot res.1 q mask kUS qOff (q.uget qOff hq0 + 1)
      ((hashSlice q qOff kUS).toUSize &&& mask) (mask.toNat + 1)
      (by rw [hkNat]; exact hresSz) hresSzU (by omega) ⟨e, he⟩
      (usize_and_lt _ mask he) (by omega) (by omega) huct
    have hsm0 : res.1[s * k]! = q.uget qOff hq0 + 1 := by simpa [hkNat] using hsm.2.1
    have hsmTail : ∀ j, 1 ≤ j → j < k → res.1[s * k + j]! = q[qOff.toNat + j]! := by
      intro j hj1 hj2; simpa [hkNat] using hsm.2.2 j hj1 (by omega)
    by_cases hst : s = slotIdx
    · subst hst
      right
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        have h0eq : q.uget qOff hq0 + 1 = src.uget srcOff hs0 + 1 := by
          rw [← hsm0, htMatch.2.1]
        have hq0v : q.uget qOff hq0 = src.uget srcOff hs0 := by omega
        simpa [Array.uget, getElem!_pos q qOff.toNat hq0, getElem!_pos src srcOff.toNat hs0] using hq0v
      · rw [← hsmTail j (by omega) hj, htMatch.2.2 j (by omega) hj]
    · left
      have heq := htOther s hs hst
      have hs0Eq : slots[s * k]! = q.uget qOff hq0 + 1 := by
        have := heq 0 hk; simp only [Nat.add_zero] at this; rw [← this, hsm0]
      have hsTail : ∀ j, 1 ≤ j → j < k → slots[s * k + j]! = q[qOff.toNat + j]! := by
        intro j hj1 hj2; rw [← heq j hj2, hsmTail j hj1 hj2]
      have hsNe0 : slots[s * k]! ≠ 0 := by rw [hs0Eq]; exact Nat.succ_ne_zero _
      have hsEnd : s * k + k ≤ slots.size := slot_end_le hs hcap
      have hsUS : (s * k).toUSize.toNat = s * k := usize_toNat_of_lt _ (by omega)
      have hhashEq : hashSlotOccupied slots (s * k).toUSize kUS = hashSlice q qOff kUS := by
        apply hashSlotOccupied_eq_hashSlice! slots q (s * k).toUSize qOff kUS (by omega)
          (by omega) (by omega) (by omega) (by omega)
        · rw [hsUS, hs0Eq]; simp [Array.uget, getElem!_pos q qOff.toNat hq0]
        · intro j hj1 hj2; rw [hsUS]; exact hsTail j hj1 (by omega)
      have hnoS := huwf.noOrphan s hs hsNe0
      rw [hhashEq, hs0Eq] at hnoS
      rw [containsAux_congr_src slots q slots mask kUS qOff (s * k).toUSize
            (q.uget qOff hq0 + 1) ((hashSlice q qOff kUS).toUSize &&& mask)
            (mask.toNat + 1) (by rw [hkNat]; exact hcap) hsz (by omega)
            ⟨e, he⟩ (usize_and_lt _ mask he) (by omega) (by omega)
            (by omega) (by omega)
            (fun j hj1 hj2 => by rw [hsUS]; exact (hsTail j hj1 (by omega)).symm)]
      exact hnoS
  · have hf : res.2 = false := by cases h2 : res.2 <;> simp_all
    left; rw [hspec.1 hf] at huct; exact huct

theorem of_containsSliceH_insertSliceH (t : FlatPackedKSet)
    (src : Array Nat) (srcOff : USize) (h : UInt64)
    (q : Array Nat) (qOff : USize)
    (hwf : t.WF)
    (hsrc : srcOff.toNat + t.k ≤ src.size) (hsrcU : srcOff.toNat + t.k < USize.size)
    (hq : qOff.toNat + t.k ≤ q.size) (hqU : qOff.toNat + t.k < USize.size)
    (hct : (t.insertSliceH src srcOff h).1.containsSliceH q qOff
      (hashSlice q qOff (t.insertSliceH src srcOff h).1.kUS) = true) :
    t.containsSliceH q qOff (hashSlice q qOff t.kUS) = true ∨
      SliceEq q qOff.toNat src srcOff.toNat t.k := by
  rw [insertSliceH_kUS] at hct
  unfold insertSliceH at hct; dsimp only at hct
  by_cases hg : t.count * 2 ≥ t.mask.toNat + 1
  · simp only [hg, ↓reduceIte] at hct
    have hgs := grow_spec t hwf
    rw [← hgs.2.2.1] at hct
    rcases of_containsSliceH_insertSliceHNoGrow t.grow src srcOff h q qOff hgs.1
        (by rw [hgs.2.1]; exact hsrc) (by rw [hgs.2.1]; exact hsrcU)
        (by rw [hgs.2.1]; exact hq) (by rw [hgs.2.1]; exact hqU) hct with hgrow | heq
    · exact Or.inl (hgs.2.2.2.2.2.2 q qOff hq hqU hgrow)
    · rw [hgs.2.1] at heq; exact Or.inr heq
  · simp only [hg, ↓reduceIte] at hct
    exact of_containsSliceH_insertSliceHNoGrow t src srcOff h q qOff hwf hsrc hsrcU hq hqU hct

theorem of_contains_insert (t : FlatPackedKSet) (p q : PackedK)
    (hwf : t.WF) (hp : p.words.size = t.k) (hq : q.words.size = t.k)
    (hct : (t.insert p).1.contains q = true) :
    t.contains q = true ∨ q = p := by
  have hkU : t.k < USize.size := k_lt_usize_size (by rw [← t.hcap]; exact t.hsz) (by omega)
  rcases of_containsSliceH_insertSliceH t p.words 0 (hashSlice p.words 0 t.kUS) q.words 0
      hwf (by simp [hp]) (by simp [hkU]) (by simp [hq]) (by simp [hkU]) hct with h | heq
  · exact Or.inl h
  · right
    rcases p with ⟨pw⟩; rcases q with ⟨qw⟩
    dsimp only at hp hq heq
    congr 1
    apply Array.ext
    · omega
    · intro i hi1 hi2
      have := heq i (by omega)
      simpa [getElem!_pos qw i hi1, getElem!_pos pw i hi2] using this

end Proofs

end FlatPackedKSet

end Veil.ModelChecker.Packed

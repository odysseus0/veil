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

/-- Cold out-of-bounds extension path for `PackedK.modifyWord` (unreachable for well-sized
    `PackedK` states; kept `@[noinline]` and independent of `f` so `f` is invoked once and
    always 100% inlined with zero closures and zero boxing). -/
@[noinline] def ensureLane (arr : Array Nat) (lane : USize) :
    { a : Array Nat // lane.toNat < a.size } :=
  let arr' := arr ++ Array.replicate (lane.toNat + 1 - arr.size) 0
  ⟨arr', by simp [arr']; omega⟩

/-- Update 62-bit lane `lane` of a `PackedK` state (mutates in-place when RC=1).
    In the cold out-of-bounds fallback (unreachable for well-sized `PackedK` states), extends
    with zero lanes so `getWord_modifyWord_same` / `getWord_modifyWord_other` hold unconditionally. -/
@[inline] def modifyWord (lane : USize) (f : UInt64 → UInt64) (p : PackedK) : PackedK :=
  let arr := p.words
  let ⟨arr, h⟩ : { a : Array Nat // lane.toNat < a.size } :=
    if h : lane.toNat < arr.size then ⟨arr, h⟩ else ensureLane arr lane
  let w := (arr.uget lane h).toUInt64
  ⟨arr.uset lane (f w).toNat h⟩

private theorem nat_toUInt64_of_toNat (u : UInt64) : u.toNat.toUInt64 = u := by
  apply UInt64.toNat_inj.mp
  simp

theorem getWord_modifyWord_same (p : PackedK) (lane : USize) (f : UInt64 → UInt64) :
    (p.modifyWord lane f).getWord lane = f (p.getWord lane) := by
  unfold modifyWord ensureLane getWord
  by_cases h : lane.toNat < p.words.size
  · simp only [h, ↓reduceDIte, Array.uset, Array.size_set, Array.uget, Array.getElem_set_self,
      nat_toUInt64_of_toNat]
  · simp only [h, ↓reduceDIte, Array.uset, Array.size_set, Array.uget]
    have hsz : (p.words ++ Array.replicate (lane.toNat + 1 - p.words.size) 0).size = lane.toNat + 1 := by
      simp; omega
    have hge : p.words.size ≤ lane.toNat := Nat.le_of_not_lt h
    have hlt : lane.toNat < (p.words ++ Array.replicate (lane.toNat + 1 - p.words.size) 0).size := by
      omega
    have h0 : (p.words ++ Array.replicate (lane.toNat + 1 - p.words.size) 0)[lane.toNat]'hlt = 0 := by
      rw [Array.getElem_append_right hge, Array.getElem_replicate]
    simp only [hlt, ↓reduceDIte, Array.getElem_set_self, h0, nat_toUInt64_of_toNat]
    rfl

theorem getWord_modifyWord_other (p : PackedK) (l1 l2 : USize) (f : UInt64 → UInt64)
    (hne : l1 ≠ l2) :
    (p.modifyWord l1 f).getWord l2 = p.getWord l2 := by
  have hneNat : l1.toNat ≠ l2.toNat := fun heq => hne (USize.toNat_inj.mp heq)
  unfold modifyWord ensureLane getWord
  by_cases h1 : l1.toNat < p.words.size
  · simp only [h1, ↓reduceDIte, Array.uset, Array.size_set]
    by_cases h2 : l2.toNat < p.words.size
    · simp only [h2, ↓reduceDIte, Array.uget, Array.getElem_set, hneNat, ↓reduceIte]
    · simp only [h2, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte, Array.uset, Array.size_set, Array.uget]
    have hsz : (p.words ++ Array.replicate (l1.toNat + 1 - p.words.size) 0).size = l1.toNat + 1 := by
      simp; omega
    by_cases h2 : l2.toNat < p.words.size
    · have h2' : l2.toNat < (p.words ++ Array.replicate (l1.toNat + 1 - p.words.size) 0).size := by
        omega
      simp only [h2, h2', ↓reduceDIte, Array.getElem_set, hneNat, ↓reduceIte,
        Array.getElem_append_left h2]
    · have hge : p.words.size ≤ l2.toNat := Nat.le_of_not_lt h2
      by_cases h2' : l2.toNat < (p.words ++ Array.replicate (l1.toNat + 1 - p.words.size) 0).size
      · simp only [h2, h2', ↓reduceDIte, Array.getElem_set, hneNat, ↓reduceIte,
          Array.getElem_append_right hge, Array.getElem_replicate]
        rfl
      · simp only [h2, h2', ↓reduceDIte]

theorem modifyWord_size_of_lt (p : PackedK) (lane : USize) (f : UInt64 → UInt64)
    (h : lane.toNat < p.words.size) :
    (p.modifyWord lane f).words.size = p.words.size := by
  simp [modifyWord, h]

/-- Well-sized `K`-word `PackedK` state whose lanes all hold `UInt64`-range `Nat`s (`< 2^64`). -/
def ValidWords (K : Nat) (p : PackedK) : Prop :=
  p.words.size = K ∧ ∀ (i : Nat) (hi : i < p.words.size), p.words[i] < 2 ^ 64

theorem zero_validWords (K : Nat) : (PackedK.zero K).ValidWords K := by
  refine ⟨by simp [zero], fun i hi => ?_⟩
  simp [zero]

theorem modifyWord_validWords {K : Nat} {p : PackedK} (hp : p.ValidWords K)
    (lane : USize) (f : UInt64 → UInt64) (h : lane.toNat < K) :
    (p.modifyWord lane f).ValidWords K := by
  have hlt : lane.toNat < p.words.size := hp.1 ▸ h
  refine ⟨by rw [modifyWord_size_of_lt p lane f hlt, hp.1], fun i hi => ?_⟩
  unfold modifyWord at hi ⊢
  simp only [hlt, ↓reduceDIte, Array.uset, Array.size_set] at hi ⊢
  by_cases heq : lane.toNat = i
  · subst heq
    simp only [Array.getElem_set_self]
    exact UInt64.toNat_lt_size _
  · simp only [Array.getElem_set, heq, ↓reduceIte]
    exact hp.2 i hi

theorem modifyWord_modifyWord_same (p : PackedK) (lane : USize) (f1 f2 : UInt64 → UInt64)
    (h : lane.toNat < p.words.size) :
    (p.modifyWord lane f1).modifyWord lane f2 = p.modifyWord lane (fun w => f2 (f1 w)) := by
  unfold modifyWord
  simp only [h, ↓reduceDIte, Array.uset, Array.uget, Array.size_set, Array.getElem_set_self,
    nat_toUInt64_of_toNat]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases heq : lane.toNat = i
    · subst heq; simp
    · simp [Array.getElem_set, heq]

theorem modifyWord_modifyWord_comm (p : PackedK) (l1 l2 : USize) (f1 f2 : UInt64 → UInt64)
    (h1 : l1.toNat < p.words.size) (h2 : l2.toNat < p.words.size) (hne : l1 ≠ l2) :
    (p.modifyWord l1 f1).modifyWord l2 f2 = (p.modifyWord l2 f2).modifyWord l1 f1 := by
  have hneNat : l1.toNat ≠ l2.toNat := fun heq => hne (USize.toNat_inj.mp heq)
  unfold modifyWord
  simp only [h1, h2, ↓reduceDIte, Array.uset, Array.uget, Array.size_set]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases heq2 : l2.toNat = i
    · subst heq2
      simp [Array.getElem_set, hneNat, Ne.symm hneNat]
    · by_cases heq1 : l1.toNat = i
      · subst heq1
        simp [Array.getElem_set, heq2]
      · simp [Array.getElem_set, heq1, heq2]

theorem ext_of_valid {K : Nat} {p1 p2 : PackedK} (hK : K < 2 ^ 32)
    (h1 : p1.ValidWords K) (h2 : p2.ValidWords K)
    (hbits : ∀ (lane : Nat), lane < K → ∀ (bit : Nat), bit < 64 →
      (p1.getWord lane.toUSize).toBitVec.getLsbD bit =
      (p2.getWord lane.toUSize).toBitVec.getLsbD bit) :
    p1 = p2 := by
  rcases p1 with ⟨w1⟩; rcases p2 with ⟨w2⟩
  congr 1
  apply Array.ext
  · exact h1.1.trans h2.1.symm
  · intro i hi1 hi2
    have hiK : i < K := h1.1 ▸ hi1
    have hi32 : i < 2 ^ 32 := Nat.lt_trans hiK hK
    have hbits32 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    have hiUS : i.toUSize.toNat = i := by
      have hlt : i < 2 ^ System.Platform.numBits :=
        Nat.lt_of_lt_of_le hi32 (Nat.pow_le_pow_right (by decide) hbits32)
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    have hEqU : PackedK.getWord ⟨w1⟩ i.toUSize = PackedK.getWord ⟨w2⟩ i.toUSize :=
      UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq (fun b hb => hbits i hiK b hb))
    unfold PackedK.getWord at hEqU
    simp only [hiUS, hi1, hi2, ↓reduceDIte, Array.uget] at hEqU
    have hEqNat := congrArg UInt64.toNat hEqU
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (h1.2 i hi1), Nat.mod_eq_of_lt (h2.2 i hi2)] at hEqNat
    exact hEqNat

/-- Encode all `K` words into a single deterministic `Nat` fingerprint (violation path only). -/
def toFpNat (p : @& PackedK) : Nat :=
  p.words.foldr (fun w acc => (acc <<< 64) + w) 0

end PackedK

/-! ## Slice Operation Laws (Pure Lean, 3 Axioms) -/

theorem usize_add_toNat {a b : USize} (h : a.toNat + b.toNat < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  have h' : a.toNat + b.toNat < 2 ^ System.Platform.numBits := by simpa [USize.size] using h
  rw [USize.toNat_add, Nat.mod_eq_of_lt h']

theorem usize_succ_toNat {j k : USize} (hj : j < k) : (j + 1).toNat = j.toNat + 1 := by
  have h1 := USize.lt_iff_toNat_lt.mp hj
  have h2 : k.toNat < 2 ^ System.Platform.numBits := by simpa [USize.size] using k.toNat_lt_size
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]

theorem hashSliceGo_congr (a1 a2 : Array Nat) (b1 b2 k j : USize) (h : UInt64)
    (h1 : b1.toNat + k.toNat ≤ a1.size) (h2 : b2.toNat + k.toNat ≤ a2.size)
    (hb1 : b1.toNat + k.toNat < USize.size) (hb2 : b2.toNat + k.toNat < USize.size)
    (heq : ∀ (i : Nat), j.toNat ≤ i → (hi2 : i < k.toNat) →
      a1[b1.toNat + i]'(by omega) = a2[b2.toNat + i]'(by omega)) :
    hashSliceGo a1 b1 k j h = hashSliceGo a2 b2 k j h := by
  unfold hashSliceGo
  by_cases hj : j < k
  · have hjNat : j.toNat < k.toNat := USize.lt_iff_toNat_lt.mp hj
    have ha1 : (b1 + j).toNat = b1.toNat + j.toNat := usize_add_toNat (by omega)
    have ha2 : (b2 + j).toNat = b2.toNat + j.toNat := usize_add_toNat (by omega)
    have hlt1 : (b1 + j).toNat < a1.size := by omega
    have hlt2 : (b2 + j).toNat < a2.size := by omega
    simp only [hj, hlt1, hlt2, ↓reduceDIte, Array.uget]
    have hw : a1[(b1 + j).toNat]'hlt1 = a2[(b2 + j).toNat]'hlt2 := by
      simpa [ha1, ha2] using heq j.toNat (Nat.le_refl _) hjNat
    rw [hw]
    have hj1 := usize_succ_toNat hj
    exact hashSliceGo_congr a1 a2 b1 b2 k (j + 1) _ h1 h2 hb1 hb2 (fun i hi1 hi2 => heq i (by omega) hi2)
  · simp only [hj, ↓reduceDIte]
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

theorem hashSlice_congr (a1 a2 : Array Nat) (b1 b2 k : USize)
    (hk : 0 < k.toNat)
    (h1 : b1.toNat + k.toNat ≤ a1.size) (h2 : b2.toNat + k.toNat ≤ a2.size)
    (hb1 : b1.toNat + k.toNat < USize.size) (hb2 : b2.toNat + k.toNat < USize.size)
    (heq : ∀ (i : Nat) (hi : i < k.toNat), a1[b1.toNat + i]'(by omega) = a2[b2.toNat + i]'(by omega)) :
    hashSlice a1 b1 k = hashSlice a2 b2 k := by
  unfold hashSlice
  have hlt1 : b1.toNat < a1.size := by omega
  have hlt2 : b2.toNat < a2.size := by omega
  simp only [hlt1, hlt2, ↓reduceDIte, Array.uget]
  have hw0 : a1[b1.toNat]'hlt1 = a2[b2.toNat]'hlt2 := by simpa using heq 0 hk
  rw [hw0]
  split
  · rfl
  · exact hashSliceGo_congr a1 a2 b1 b2 k 1 _ h1 h2 hb1 hb2 (fun i _ hi2 => heq i hi2)

theorem hashSlotOccupied_eq_hashSlice (slots src : Array Nat) (base srcOff k : USize)
    (hk : 0 < k.toNat)
    (h1 : base.toNat + k.toNat ≤ slots.size) (h2 : srcOff.toNat + k.toNat ≤ src.size)
    (hb1 : base.toNat + k.toNat < USize.size) (hb2 : srcOff.toNat + k.toNat < USize.size)
    (h0 : slots[base.toNat]'(by omega) = src[srcOff.toNat]'(by omega) + 1)
    (htail : ∀ (i : Nat), 1 ≤ i → (hi2 : i < k.toNat) →
      slots[base.toNat + i]'(by omega) = src[srcOff.toNat + i]'(by omega)) :
    hashSlotOccupied slots base k = hashSlice src srcOff k := by
  unfold hashSlotOccupied hashSlice
  have hlt1 : base.toNat < slots.size := by omega
  have hlt2 : srcOff.toNat < src.size := by omega
  simp only [hlt1, hlt2, ↓reduceDIte, Array.uget]
  have hw0 : slots[base.toNat]'hlt1 - 1 = src[srcOff.toNat]'hlt2 := by omega
  rw [hw0]
  split
  · rfl
  · exact hashSliceGo_congr slots src base srcOff k 1 _ h1 h2 hb1 hb2
      (fun i hi1 hi2 => htail i (by simpa using hi1) hi2)

theorem copySliceGo_size (dst src : Array Nat) (srcOff k j : USize) :
    (copySliceGo dst src srcOff k j).size = dst.size := by
  unfold copySliceGo
  by_cases hj : j < k
  · simp only [hj, ↓reduceDIte]
    by_cases hd : j.toNat < dst.size
    · simp only [hd, ↓reduceDIte]
      by_cases hs : (srcOff + j).toNat < src.size
      · simp only [hs, ↓reduceDIte]
        rw [copySliceGo_size, Array.size_uset]
      · simp only [hs, ↓reduceDIte]
    · simp only [hd, ↓reduceDIte]
  · simp only [hj, ↓reduceDIte]
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

theorem copySlice_size (dst src : Array Nat) (srcOff k : USize) :
    (copySlice dst src srcOff k).size = dst.size := by
  simp only [copySlice]
  by_cases hd : 0 < dst.size
  · simp only [hd, ↓reduceDIte]
    by_cases hs : srcOff.toNat < src.size
    · simp only [hs, ↓reduceDIte]
      by_cases hk1 : (k == 1) = true
      · simp only [hk1, ↓reduceIte]; exact Array.size_uset _
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte, copySliceGo_size]; exact Array.size_uset _
    · simp only [hs, ↓reduceDIte]
  · simp only [hd, ↓reduceDIte]

theorem copySliceGo_getElem (dst src : Array Nat) (srcOff k j : USize)
    (hd : k.toNat ≤ dst.size) (hs : srcOff.toNat + k.toNat ≤ src.size)
    (hso : srcOff.toNat + k.toNat < USize.size) :
    ∀ (i : Nat) (hi : i < dst.size),
      (copySliceGo dst src srcOff k j)[i]'(by rw [copySliceGo_size]; exact hi) =
        if hrange : j.toNat ≤ i ∧ i < k.toNat then src[srcOff.toNat + i]'(by omega) else dst[i]'hi := by
  intro i hi
  by_cases hj : j < k
  · have hjNat : j.toNat < k.toNat := USize.lt_iff_toNat_lt.mp hj
    have hdj : j.toNat < dst.size := by omega
    have hsjNat : (srcOff + j).toNat = srcOff.toNat + j.toNat := usize_add_toNat (by omega)
    have hsj : (srcOff + j).toNat < src.size := by omega
    have hj1 := usize_succ_toNat hj
    have hstep : copySliceGo dst src srcOff k j =
        copySliceGo (dst.uset j (src.uget (srcOff + j) hsj) hdj) src srcOff k (j + 1) := by
      rw [copySliceGo]; simp only [hj, hdj, hsj, ↓reduceDIte]
    simp only [hstep]
    rw [copySliceGo_getElem (dst.uset j (src.uget (srcOff + j) hsj) hdj) src srcOff k (j + 1)
      (by simpa using hd) hs hso i (by simpa using hi)]
    split <;> split
    · rfl
    · omega
    · rename_i h1 h2
      have heq : i = j.toNat := by omega
      subst heq
      simp only [Array.uset, Array.uget, Array.getElem_set_self, hsjNat]
    · rename_i h1 h2
      have hne : j.toNat ≠ i := by omega
      simp only [Array.uset, Array.getElem_set, hne, ↓reduceIte]
  · have hjGe : k.toNat ≤ j.toNat := Nat.le_of_not_lt (fun hlt => hj (USize.lt_iff_toNat_lt.mpr hlt))
    have hstep : copySliceGo dst src srcOff k j = dst := by
      rw [copySliceGo]; simp only [hj, ↓reduceDIte]
    simp only [hstep]
    have hnot : ¬ (j.toNat ≤ i ∧ i < k.toNat) := by omega
    simp only [hnot, ↓reduceDIte]
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

theorem copySlice_getElem (dst src : Array Nat) (srcOff k : USize)
    (hk : 0 < k.toNat) (hd : k.toNat ≤ dst.size) (hs : srcOff.toNat + k.toNat ≤ src.size)
    (hso : srcOff.toNat + k.toNat < USize.size) :
    ∀ (i : Nat) (hi : i < k.toNat),
      (copySlice dst src srcOff k)[i]'(by rw [copySlice_size]; omega) =
        src[srcOff.toNat + i]'(by omega) := by
  have hd0 : (0 : USize).toNat < dst.size := by simp; omega
  have hs0 : srcOff.toNat < src.size := by omega
  intro i hi
  by_cases hk1 : (k == 1) = true
  · have hkEq : k.toNat = 1 := by
      have : k = 1 := by simpa using hk1
      subst this; exact USize.toNat_one
    have hstep : copySlice dst src srcOff k = dst.uset 0 (src.uget srcOff hs0) hd0 := by
      simp only [copySlice, show 0 < dst.size by simpa using hd0, hs0, hk1, ↓reduceDIte, ↓reduceIte]
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [hstep, Array.uset, Array.uget, USize.toNat_zero, Array.getElem_set_self, Nat.add_zero]
  · have hstep : copySlice dst src srcOff k =
        copySliceGo (dst.uset 0 (src.uget srcOff hs0) hd0) src srcOff k 1 := by
      simp only [copySlice, show 0 < dst.size by simpa using hd0, hs0, hk1, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    simp only [hstep]
    rw [copySliceGo_getElem (dst.uset 0 (src.uget srcOff hs0) hd0) src srcOff k 1
      (by simpa using hd) hs hso i (by simp only [Array.size_uset]; omega)]
    split
    · rfl
    · rename_i hnot
      have hi0 : i = 0 := by simp at hnot; omega
      subst hi0
      simp only [Array.uset, Array.uget, USize.toNat_zero, Array.getElem_set_self, Nat.add_zero]

theorem pushSliceGo_size (dst src : Array Nat) (srcOff k j : USize)
    (hs : srcOff.toNat + k.toNat ≤ src.size) (hso : srcOff.toNat + k.toNat < USize.size) :
    (pushSliceGo dst src srcOff k j).size = dst.size + (k.toNat - j.toNat) := by
  unfold pushSliceGo
  by_cases hj : j < k
  · have hjNat : j.toNat < k.toNat := USize.lt_iff_toNat_lt.mp hj
    have hsjNat : (srcOff + j).toNat = srcOff.toNat + j.toNat := usize_add_toNat (by omega)
    have hsj : (srcOff + j).toNat < src.size := by omega
    have hj1 := usize_succ_toNat hj
    simp only [hj, hsj, ↓reduceDIte]
    rw [pushSliceGo_size _ src srcOff k (j + 1) hs hso, Array.size_push]
    omega
  · have hjGe : k.toNat ≤ j.toNat := Nat.le_of_not_lt (fun hlt => hj (USize.lt_iff_toNat_lt.mpr hlt))
    simp only [hj, ↓reduceDIte]
    omega
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

theorem pushSlice_size (dst src : Array Nat) (srcOff k : USize)
    (hk : 0 < k.toNat) (hs : srcOff.toNat + k.toNat ≤ src.size) (hso : srcOff.toNat + k.toNat < USize.size) :
    (pushSlice dst src srcOff k).size = dst.size + k.toNat := by
  unfold pushSlice
  have hs0 : srcOff.toNat < src.size := by omega
  simp only [hs0, ↓reduceDIte]
  split
  · rename_i hk1
    have hkEq : k.toNat = 1 := by
      have : k = 1 := by simpa using hk1
      subst this; exact USize.toNat_one
    simp [hkEq]
  · rw [pushSliceGo_size _ src srcOff k 1 hs hso, Array.size_push]
    simp; omega

theorem pushSliceGo_getElem (dst src : Array Nat) (srcOff k j : USize)
    (hs : srcOff.toNat + k.toNat ≤ src.size) (hso : srcOff.toNat + k.toNat < USize.size) :
    ∀ (i : Nat) (hi : i < (pushSliceGo dst src srcOff k j).size),
      (pushSliceGo dst src srcOff k j)[i]'hi =
        if hlt : i < dst.size then dst[i]'hlt
        else src[srcOff.toNat + j.toNat + (i - dst.size)]'(by
          have := pushSliceGo_size dst src srcOff k j hs hso; omega) := by
  intro i hi
  by_cases hj : j < k
  · have hjNat : j.toNat < k.toNat := USize.lt_iff_toNat_lt.mp hj
    have hsjNat : (srcOff + j).toNat = srcOff.toNat + j.toNat := usize_add_toNat (by omega)
    have hsj : (srcOff + j).toNat < src.size := by omega
    have hj1 := usize_succ_toNat hj
    have hstep : pushSliceGo dst src srcOff k j =
        pushSliceGo (dst.push (src.uget (srcOff + j) hsj)) src srcOff k (j + 1) := by
      rw [pushSliceGo]; simp only [hj, hsj, ↓reduceDIte]
    have hi' : i < (pushSliceGo (dst.push (src.uget (srcOff + j) hsj)) src srcOff k (j + 1)).size := by
      simpa [hstep] using hi
    have ih := pushSliceGo_getElem (dst.push (src.uget (srcOff + j) hsj)) src srcOff k (j + 1) hs hso i hi'
    have hLHS : (pushSliceGo dst src srcOff k j)[i]'hi =
        (pushSliceGo (dst.push (src.uget (srcOff + j) hsj)) src srcOff k (j + 1))[i]'hi' := by
      simp only [hstep]
    rw [hLHS, ih]
    by_cases hlt : i < dst.size
    · have hlt' : i < (dst.push (src.uget (srcOff + j) hsj)).size := by simp; omega
      simp only [hlt, hlt', ↓reduceDIte]
      exact Array.getElem_push_lt hlt
    · by_cases heq : i = dst.size
      · subst heq
        have hlt' : dst.size < (dst.push (src.uget (srcOff + j) hsj)).size := by simp
        simp only [hlt, hlt', ↓reduceDIte]
        simp only [Array.getElem_push_eq, Array.uget, hsjNat, Nat.sub_self, Nat.add_zero]
      · have hlt' : ¬ i < (dst.push (src.uget (srcOff + j) hsj)).size := by simp; omega
        simp only [hlt, hlt', ↓reduceDIte]
        congr 1; simp [Array.size_push, hj1]; omega
  · have hstep : pushSliceGo dst src srcOff k j = dst := by
      rw [pushSliceGo]; simp only [hj, ↓reduceDIte]
    have hlt : i < dst.size := by simpa [hstep] using hi
    simp only [hstep, hlt, ↓reduceDIte]
termination_by k.toNat - j.toNat
decreasing_by exact usize_sub_succ_lt j k hj

theorem pushSlice_getElem_lt (dst src : Array Nat) (srcOff k : USize)
    (hk : 0 < k.toNat) (hs : srcOff.toNat + k.toNat ≤ src.size) (hso : srcOff.toNat + k.toNat < USize.size)
    (i : Nat) (hi : i < dst.size) :
    (pushSlice dst src srcOff k)[i]'(by rw [pushSlice_size dst src srcOff k hk hs hso]; omega) = dst[i]'hi := by
  have hs0 : srcOff.toNat < src.size := by omega
  by_cases hk1 : (k == 1) = true
  · have hstep : pushSlice dst src srcOff k = dst.push (src.uget srcOff hs0) := by
      simp only [pushSlice, hs0, hk1, ↓reduceDIte, ↓reduceIte]
    simp only [hstep, Array.getElem_push_lt hi]
  · have hstep : pushSlice dst src srcOff k = pushSliceGo (dst.push (src.uget srcOff hs0)) src srcOff k 1 := by
      simp only [pushSlice, hs0, hk1, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    simp only [hstep]
    rw [pushSliceGo_getElem (dst.push (src.uget srcOff hs0)) src srcOff k 1 hs hso i
      (by rw [pushSliceGo_size _ _ _ _ _ hs hso, Array.size_push]; omega)]
    have hi' : i < (dst.push (src.uget srcOff hs0)).size := by simp; omega
    simp only [hi', ↓reduceDIte]
    exact Array.getElem_push_lt hi

theorem pushSlice_getElem_new (dst src : Array Nat) (srcOff k : USize)
    (hk : 0 < k.toNat) (hs : srcOff.toNat + k.toNat ≤ src.size) (hso : srcOff.toNat + k.toNat < USize.size)
    (j : Nat) (hj : j < k.toNat) :
    (pushSlice dst src srcOff k)[dst.size + j]'(by rw [pushSlice_size dst src srcOff k hk hs hso]; omega) =
      src[srcOff.toNat + j]'(by omega) := by
  have hs0 : srcOff.toNat < src.size := by omega
  by_cases hk1 : (k == 1) = true
  · have hkEq : k.toNat = 1 := by
      have : k = 1 := by simpa using hk1
      subst this; exact USize.toNat_one
    have hstep : pushSlice dst src srcOff k = dst.push (src.uget srcOff hs0) := by
      simp only [pushSlice, hs0, hk1, ↓reduceDIte, ↓reduceIte]
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [hstep, Nat.add_zero, Array.getElem_push_eq, Array.uget]
  · have hstep : pushSlice dst src srcOff k = pushSliceGo (dst.push (src.uget srcOff hs0)) src srcOff k 1 := by
      simp only [pushSlice, hs0, hk1, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    simp only [hstep]
    rw [pushSliceGo_getElem (dst.push (src.uget srcOff hs0)) src srcOff k 1 hs hso (dst.size + j)
      (by rw [pushSliceGo_size _ _ _ _ _ hs hso, Array.size_push]; simp; omega)]
    by_cases hj0 : j = 0
    · subst hj0
      have hlt : dst.size + 0 < (dst.push (src.uget srcOff hs0)).size := by simp
      simp only [hlt, ↓reduceDIte]
      simp only [Nat.add_zero, Array.getElem_push_eq, Array.uget]
    · have hnot : ¬ dst.size + j < (dst.push (src.uget srcOff hs0)).size := by simp; omega
      simp only [hnot, ↓reduceDIte]
      congr 1; simp [Array.size_push]; omega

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

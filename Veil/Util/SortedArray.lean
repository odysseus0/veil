module

import all Init.Data.Array.Basic
import all Init.Data.Array.BinSearch
import all Init.Data.Array.Subarray
import all Batteries.Data.Array.Merge
import all Batteries.Data.Array.Pairwise

public import Std
public import Batteries.Data.Array.Merge
public import Batteries.Data.Array.Pairwise
public import Veil.Frontend.DSL.State.Types
public import Veil.Frontend.DSL.State.Instances
public import Veil.Util.SortedList

@[expose] public section

/-! # Sorted Array

This file provides `OrdArray`, a sorted array container backed by `Array`,
together with efficient operations and the lemmas required to instantiate `TSet`.
-/

namespace Array

section binSearchAuxProofs

variable {α : Type u} {β : Type v} {lt : α → α → Bool} {as : Array α} {k : α}
  {lo : Fin (as.size + 1)} {hi : Fin as.size} {h : lo.1 ≤ hi.1}

set_option maxHeartbeats 800000 in
include h in
theorem binSearchAux_found_continuation :
  as.binSearchAux lt found k lo hi h = found (as.binSearchAux lt id k lo hi h) := by
  induction lo, hi, h using binSearchAux.induct lt as k with
  | case1 lo hi h _m _a hlt hm _ ih =>
    show binSearchAux lt found as k lo hi h = _
    rw [binSearchAux.eq_1]; rw [ite_eq_left hlt, dite_eq_left hm]
    show binSearchAux lt found as k ⟨_m + 1, _⟩ hi hm = found (binSearchAux lt id as k lo hi h)
    rw [show binSearchAux lt id as k lo hi h = binSearchAux lt id as k ⟨_m + 1, _⟩ hi hm from by
      rw [binSearchAux.eq_1]; rw [ite_eq_left hlt, dite_eq_left hm]]
    exact ih
  | case2 lo hi h _m _a hlt hm _ =>
    show binSearchAux lt found as k lo hi h = _
    rw [binSearchAux.eq_1]; rw [ite_eq_left hlt, dite_eq_right hm]
    show found none = found (binSearchAux lt id as k lo hi h)
    congr 1; rw [binSearchAux.eq_1]; simp only [id_eq]; rw [ite_eq_left hlt, dite_eq_right hm]
  | case3 lo hi h _m _a hlt hltk hm _ =>
    show binSearchAux lt found as k lo hi h = _
    rw [binSearchAux.eq_1]; rw [ite_eq_right hlt, ite_eq_left hltk, dite_eq_left hm]
    show found none = found (binSearchAux lt id as k lo hi h)
    congr 1; rw [binSearchAux.eq_1]; simp only [id_eq]; rw [ite_eq_right hlt, ite_eq_left hltk, dite_eq_left hm]
  | case4 lo hi h _m _a hlt hltk hm _ ih =>
    show binSearchAux lt found as k lo hi h = _
    rw [binSearchAux.eq_1]; rw [ite_eq_right hlt, ite_eq_left hltk, dite_eq_right hm]
    show binSearchAux lt found as k lo ⟨_m - 1, _⟩ _ = found (binSearchAux lt id as k lo hi h)
    rw [show binSearchAux lt id as k lo hi h = binSearchAux lt id as k lo ⟨_m - 1, _⟩ _ from by
      rw [binSearchAux.eq_1]; rw [ite_eq_right hlt, ite_eq_left hltk, dite_eq_right hm]]
    exact ih
  | case5 lo hi h _m _a hlt hltk _ =>
    show binSearchAux lt found as k lo hi h = _
    rw [binSearchAux.eq_1]; rw [ite_eq_right hlt, ite_eq_right hltk]
    show found (some _a) = found (binSearchAux lt id as k lo hi h)
    congr 1; rw [binSearchAux.eq_1]; simp only [id_eq]; rw [ite_eq_right hlt, ite_eq_right hltk]

set_option maxHeartbeats 1600000 in
include h in
theorem binSearchAux_some_then_found :
  as.binSearchAux lt id k lo hi h = some a →
    ∃ i : Fin as.size, lo.val ≤ i.val ∧ i ≤ hi ∧ as[i] = a ∧ lt k a = false ∧ lt a k = false := by
  induction lo, hi, h using binSearchAux.induct lt as k with
  | case1 lo hi h _m _a hlt hm _ ih =>
    show binSearchAux lt id as k lo hi h = some a → _
    rw [binSearchAux.eq_1, id_eq, ite_eq_left hlt, dite_eq_left hm]
    intro heq
    obtain ⟨i, hli, hri, heqi, hltk, hlta⟩ := ih heq
    refine ⟨i, ?_, hri, heqi, hltk, hlta⟩
    show lo.val ≤ i.val
    have hm_def : _m = (lo.val + hi.val) / 2 := rfl
    have hli_nat : _m + 1 ≤ i.val := hli
    omega
  | case2 lo hi h _m _a hlt hm _ =>
    show binSearchAux lt id as k lo hi h = some a → _
    rw [binSearchAux.eq_1, id_eq, ite_eq_left hlt, dite_eq_right hm]
    intro heq; exact absurd heq (by simp)
  | case3 lo hi h _m _a hlt hltk hm _ =>
    show binSearchAux lt id as k lo hi h = some a → _
    rw [binSearchAux.eq_1, id_eq, ite_eq_right hlt, ite_eq_left hltk, dite_eq_left hm]
    intro heq; exact absurd heq (by simp)
  | case4 lo hi h _m _a hlt hltk hm _ ih =>
    show binSearchAux lt id as k lo hi h = some a → _
    rw [binSearchAux.eq_1, id_eq, ite_eq_right hlt, ite_eq_left hltk, dite_eq_right hm]
    intro heq
    obtain ⟨i, hli, hri, heqi, hltk', hlta⟩ := ih heq
    refine ⟨i, hli, ?_, heqi, hltk', hlta⟩
    show i.val ≤ hi.val
    have hm_def : _m = (lo.val + hi.val) / 2 := rfl
    have hri_nat : i.val ≤ _m - 1 := hri
    omega
  | case5 lo hi h _m _a hlt hltk _ =>
    show binSearchAux lt id as k lo hi h = some a → _
    rw [binSearchAux.eq_1, id_eq, ite_eq_right hlt, ite_eq_right hltk]
    intro heq
    have := Option.some.inj heq; subst this
    have hm_lt : _m < as.size := by omega
    refine ⟨⟨_m, hm_lt⟩, ?_, ?_, rfl, Bool.eq_false_iff.mpr hltk, Bool.eq_false_iff.mpr hlt⟩
    · dsimp ; omega
    · cases hi ; simp ; grind

set_option maxHeartbeats 1600000 in
include h in
theorem binSearchAux_none_then_not_found
    (htr : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (hs : as.Pairwise (fun x y => lt x y = true)) :
  as.binSearchAux lt id k lo hi h = none →
    ∀ i : Fin as.size, lo.val ≤ i.val → i ≤ hi → lt (as[i]) k ∨ lt k (as[i]) := by
  have hpw := Array.pairwise_iff_getElem.mp hs
  induction lo, hi, h using binSearchAux.induct lt as k with
  | case1 lo hi h _m _a hlt hm _ ih =>
    show binSearchAux lt id as k lo hi h = none → _
    rw [binSearchAux.eq_1, id_eq, ite_eq_left hlt, dite_eq_left hm]
    intro heq i hli hri
    by_cases hle : _m + 1 ≤ i.val
    · exact ih heq i hle hri
    · left
      show lt as[i.val] k = true
      by_cases hieqm : i.val = _m
      · simp only [hieqm]; exact hlt
      · have : i.val < _m := by omega
        exact htr _ _ _ (hpw i.val _m i.isLt (by omega) this) hlt
  | case2 lo hi h _m _a hlt hm _ =>
    intro _ i hli hri
    left; show lt as[i.val] k = true
    have : i.val = _m := by omega
    simp only [this]; exact hlt
  | case3 lo hi h _m _a hlt hltk hm _ =>
    intro _ i hli hri
    right; show lt k as[i.val] = true
    by_cases hieqm : i.val = _m
    · simp only [hieqm]; exact hltk
    · have : _m < i.val := by omega
      exact htr _ _ _ hltk (hpw _m i.val (by omega) i.isLt this)
  | case4 lo hi h _m _a hlt hltk hm _ ih =>
    show binSearchAux lt id as k lo hi h = none → _
    rw [binSearchAux.eq_1, id_eq, ite_eq_right hlt, ite_eq_left hltk, dite_eq_right hm]
    intro heq i hli hri
    by_cases hle : i.val ≤ _m - 1
    · exact ih heq i hli hle
    · right; show lt k as[i.val] = true
      by_cases hieqm : i.val = _m
      · simp only [hieqm]; exact hltk
      · have : _m < i.val := by omega
        exact htr _ _ _ hltk (hpw _m i.val (by omega) i.isLt this)
  | case5 lo hi h _m _a hlt hltk _ =>
    show binSearchAux lt id as k lo hi h = none → _
    rw [binSearchAux.eq_1, id_eq, ite_eq_right hlt, ite_eq_right hltk]
    intro heq; exact absurd heq (by simp)

end binSearchAuxProofs

section binSearchIdxProofs

/-- Just `binSearchContains` with `α` universe polymorphic. -/
@[inline] def binSearchContainsUP {α : Type u} (as : Array α) (k : α) (lt : α → α → Bool) (lo := 0) (hi := as.size - 1) : Bool :=
  if h : lo < as.size then
    let hi := if hi < as.size then hi else as.size - 1
    if w : lo ≤ hi then
      binSearchAux lt Option.isSome as k ⟨lo, by omega⟩ ⟨hi, by simp [hi]; split <;> omega⟩ (by simp [hi]; omega)
    else
      false
  else
    false

/-- Binary search returning the index of the found element, if any. -/
@[specialize] def binSearchIdxAux {α : Type u} (lt : α → α → Bool) (as : Array α) (k : α) :
    (lo : Fin (as.size + 1)) → (hi : Fin as.size) → (lo.1 ≤ hi.1) → Option (Fin as.size)
  | lo, hi, h =>
    let m := (lo.1 + hi.1) / 2
    let a := as[m]
    if lt a k then
      if h' : m + 1 ≤ hi.1 then
        binSearchIdxAux lt as k ⟨m+1, by omega⟩ hi h'
      else none
    else if lt k a then
      if h' : m = 0 ∨ m - 1 < lo.1 then none
      else binSearchIdxAux lt as k lo ⟨m-1, by omega⟩ (by simp; omega)
    else some ⟨m, by omega⟩
termination_by lo hi => hi.1 - lo.1

/-- O(log n) binary search returning the index. -/
@[inline] def binSearchIdx {α : Type u} (as : Array α) (k : α) (lt : α → α → Bool) :
    Option (Fin as.size) :=
  if h : 0 < as.size then
    binSearchIdxAux lt as k ⟨0, by omega⟩ ⟨as.size - 1, by omega⟩ (Nat.zero_le _)
  else none

variable {α : Type u} {lt : α → α → Bool} {as : Array α} {k : α}
  {lo : Fin (as.size + 1)} {hi : Fin as.size} {h : lo.1 ≤ hi.1}

set_option maxHeartbeats 800000 in
include h in
theorem binSearchIdxAux_some :
    binSearchIdxAux lt as k lo hi h = some i →
    lo.1 ≤ i.1 ∧ i.1 ≤ hi.1 ∧ lt as[i] k = false ∧ lt k as[i] = false := by
  induction lo, hi, h using binSearchIdxAux.induct lt as k with
  | case1 lo hi h _m _a hlt hm _ ih =>
    show binSearchIdxAux lt as k lo hi h = some i → _
    rw [binSearchIdxAux.eq_1, ite_eq_left hlt, dite_eq_left hm]
    intro heq; obtain ⟨h1, h2, h3, h4⟩ := ih heq
    refine ⟨?_, h2, h3, h4⟩; show lo.1 ≤ i.1
    have hm_def : _m = (lo.1 + hi.1) / 2 := rfl
    have h1' : _m + 1 ≤ i.1 := h1; omega
  | case2 lo hi h _m _a hlt hm =>
    show binSearchIdxAux lt as k lo hi h = some i → _
    rw [binSearchIdxAux.eq_1, ite_eq_left hlt, dite_eq_right hm]
    intro heq; exact absurd heq (by simp)
  | case3 lo hi h _m _a hlt hltk hm =>
    show binSearchIdxAux lt as k lo hi h = some i → _
    rw [binSearchIdxAux.eq_1, ite_eq_right hlt, ite_eq_left hltk, dite_eq_left hm]
    intro heq; exact absurd heq (by simp)
  | case4 lo hi h _m _a hlt hltk hm _ ih =>
    show binSearchIdxAux lt as k lo hi h = some i → _
    rw [binSearchIdxAux.eq_1, ite_eq_right hlt, ite_eq_left hltk, dite_eq_right hm]
    intro heq; obtain ⟨h1, h2, h3, h4⟩ := ih heq
    refine ⟨h1, ?_, h3, h4⟩; show i.1 ≤ hi.1
    have hm_def : _m = (lo.1 + hi.1) / 2 := rfl
    have h2' : i.1 ≤ _m - 1 := h2; omega
  | case5 lo hi h _m _a hlt hltk =>
    show binSearchIdxAux lt as k lo hi h = some i → _
    rw [binSearchIdxAux.eq_1, ite_eq_right hlt, ite_eq_right hltk]
    intro heq; have := Option.some.inj heq; subst this
    have hm_def : _m = (lo.1 + hi.1) / 2 := rfl
    refine ⟨?_, ?_, Bool.eq_false_iff.mpr hlt, Bool.eq_false_iff.mpr hltk⟩
    · show lo.1 ≤ _m; omega
    · show _m ≤ hi.1; omega

set_option maxHeartbeats 1600000 in
include h in
theorem binSearchIdxAux_none
    (htr : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (hs : as.Pairwise (fun x y => lt x y = true)) :
    binSearchIdxAux lt as k lo hi h = none →
    ∀ i : Fin as.size, lo.1 ≤ i.1 → i.1 ≤ hi.1 → lt as[i] k ∨ lt k as[i] := by
  have hpw := Array.pairwise_iff_getElem.mp hs
  induction lo, hi, h using binSearchIdxAux.induct lt as k with
  | case1 lo hi h _m _a hlt hm _ ih =>
    show binSearchIdxAux lt as k lo hi h = none → _
    rw [binSearchIdxAux.eq_1, ite_eq_left hlt, dite_eq_left hm]
    intro heq i hli hri
    by_cases hle : _m + 1 ≤ i.1
    · exact ih heq i hle hri
    · left; show lt as[i.1] k = true
      by_cases hieqm : i.1 = _m
      · simp only [hieqm]; exact hlt
      · exact htr _ _ _ (hpw i.1 _m i.isLt (by omega) (by omega)) hlt
  | case2 lo hi h _m _a hlt hm =>
    intro _ i hli hri
    left; show lt as[i.1] k = true
    have : i.1 = _m := by omega
    simp only [this]; exact hlt
  | case3 lo hi h _m _a hlt hltk hm =>
    intro _ i hli hri
    right; show lt k as[i.1] = true
    by_cases hieqm : i.1 = _m
    · simp only [hieqm]; exact hltk
    · have : _m < i.1 := by omega
      exact htr _ _ _ hltk (hpw _m i.1 (by omega) i.isLt this)
  | case4 lo hi h _m _a hlt hltk hm _ ih =>
    show binSearchIdxAux lt as k lo hi h = none → _
    rw [binSearchIdxAux.eq_1, ite_eq_right hlt, ite_eq_left hltk, dite_eq_right hm]
    intro heq i hli hri
    by_cases hle : i.1 ≤ _m - 1
    · exact ih heq i hli hle
    · right; show lt k as[i.1] = true
      by_cases hieqm : i.1 = _m
      · simp only [hieqm]; exact hltk
      · exact htr _ _ _ hltk (hpw _m i.1 (by omega) i.isLt (by omega))
  | case5 lo hi h _m _a hlt hltk =>
    show binSearchIdxAux lt as k lo hi h = none → _
    rw [binSearchIdxAux.eq_1, ite_eq_right hlt, ite_eq_right hltk]
    intro heq; exact absurd heq (by simp)

end binSearchIdxProofs

theorem binSearchIdx_some_spec {α : Type u} {lt : α → α → Bool} {as : Array α} {k : α}
    {i : Fin as.size} (h : binSearchIdx as k lt = some i) :
    lt as[i] k = false ∧ lt k as[i] = false := by
  unfold binSearchIdx at h; split at h
  · have ⟨_, _, h3, h4⟩ := binSearchIdxAux_some h; exact ⟨h3, h4⟩
  · exact absurd h (by simp)

theorem binSearchIdx_none_spec {α : Type u} {lt : α → α → Bool} {as : Array α} {k : α}
    (htr : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (hs : as.Pairwise (fun x y => lt x y = true))
    (h : binSearchIdx as k lt = none) :
    ∀ i : Fin as.size, lt as[i] k ∨ lt k as[i] := by
  unfold binSearchIdx at h; split at h
  · intro i; exact binSearchIdxAux_none htr hs h i (by simp) (by simp; omega)
  · intro i; exact absurd i.isLt (by omega)

/-- `O(|xs| + |ys|)`. Set difference of sorted arrays `xs` and `ys` with no duplicates. -/
@[inline] def mergeDiff [ord : Ord α] (xs ys : Array α) : Array α :=
  go (Array.mkEmpty xs.size) 0 0
where
  /-- Auxiliary definition for `mergeDiff`. -/
  @[specialize] go (acc : Array α) (i j : Nat) : Array α :=
    if hi : i ≥ xs.size then
      acc
    else if hj : j ≥ ys.size then
      acc ++ xs[i:]
    else
      let x := xs[i]
      let y := ys[j]
      match compare x y with
      | .lt => go (acc.push x) (i + 1) j
      | .gt => go acc i (j + 1)
      | .eq => go acc (i + 1) (j + 1)
  termination_by xs.size + ys.size - (i + j)

/-- `O(|xs| + |ys|)`. Intersection of sorted arrays `xs` and `ys` with no duplicates. -/
@[inline] def mergeIntersect [ord : Ord α] (xs ys : Array α) : Array α :=
  go (Array.mkEmpty (min xs.size ys.size)) 0 0
where
  /-- Auxiliary definition for `mergeIntersect`. -/
  @[specialize] go (acc : Array α) (i j : Nat) : Array α :=
    if hi : i ≥ xs.size then
      acc
    else if hj : j ≥ ys.size then
      acc
    else
      let x := xs[i]
      let y := ys[j]
      match compare x y with
      | .lt => go acc (i + 1) j
      | .gt => go acc i (j + 1)
      | .eq => go (acc.push x) (i + 1) (j + 1)
  termination_by xs.size + ys.size - (i + j)

end Array

/-! ## Type definition -/

/-- A strictly sorted array, used as a set representation. -/
def OrdArray (α : Type u) [Ord α] : Type u :=
  { arr : Array α // arr.toList.Pairwise (OrdList.cmpLt (α := α)) }

veil_derive_wrapper_instances OrdArray

@[ext] theorem OrdArray.ext [Ord α] {a b : OrdArray α} (h : a.val = b.val) : a = b := Subtype.ext h

namespace OrdArray

open Std OrdList

/-! ## Comparison helper -/

/-- Boolean "less than" for binary search APIs that expect `α → α → Bool`. -/
@[inline] abbrev cmpLtBool [Ord α] (a b : α) : Bool := compare a b == .lt

/-! ## Efficient operations -/

section Operations
variable {α : Type u} [Ord α]

theorem usize_mid_toNat {lo hi : USize} (hlt : lo < hi) :
    (lo + ((hi - lo) >>> 1)).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
  have hlt' : lo.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
  have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
    USize.toNat_sub_of_le hi lo (Nat.le_of_lt hlt')
  have hshr : ((hi - lo) >>> 1).toNat = (hi.toNat - lo.toNat) / 2 := by
    rw [USize.toNat_shiftRight, hsub, USize.toNat_one]
    have hnb : 1 < System.Platform.numBits := by
      cases System.Platform.numBits_eq <;> omega
    simp [Nat.mod_eq_of_lt hnb, Nat.shiftRight_eq_div_pow]
  have hlt_size : lo.toNat + ((hi - lo) >>> 1).toNat < USize.size := by
    have := hi.toNat_lt_size; omega
  rw [USize.toNat_add, Nat.mod_eq_of_lt hlt_size, hshr]

theorem usize_succ_mid_toNat {lo hi : USize} (hlt : lo < hi) :
    ((lo + ((hi - lo) >>> 1)) + 1).toNat = (lo + ((hi - lo) >>> 1)).toNat + 1 := by
  have hlt' : lo.toNat < hi.toNat := USize.lt_iff_toNat_lt.mp hlt
  have hmid := usize_mid_toNat hlt
  have hlt_size : (lo + ((hi - lo) >>> 1)).toNat + 1 < USize.size := by
    have := hi.toNat_lt_size; omega
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hlt_size]

theorem array_usize_toNat {α : Type u} (arr : Array α) (h : arr.size < USize.size) :
    arr.usize.toNat = arr.size := by
  simpa [Array.usize] using Nat.mod_eq_of_lt h

/-- Unboxed `USize` 3-way binary search on half-open `[lo, hi)` (1 `compare` per step,
    zero `Nat` boxing/unboxing, zero allocations). -/
@[specialize] def ordArrayContainsAux (arr : Array α) (a : α)
    (lo hi : USize) (hhi : hi.toNat ≤ arr.size) : Bool :=
  if hlt : lo < hi then
    let m : USize := lo + ((hi - lo) >>> 1)
    have hm : m.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := usize_mid_toNat hlt
    have hm_lt : m.toNat < arr.size := by
      have := USize.lt_iff_toNat_lt.mp hlt; omega
    match compare a (arr.uget m hm_lt) with
    | .eq => true
    | .lt => ordArrayContainsAux arr a lo m (by omega)
    | .gt => ordArrayContainsAux arr a (m + 1) hi hhi
  else
    false
termination_by hi.toNat - lo.toNat
decreasing_by
  · have := USize.lt_iff_toNat_lt.mp hlt; have := usize_mid_toNat hlt; omega
  · have := USize.lt_iff_toNat_lt.mp hlt; have := usize_mid_toNat hlt
    have := usize_succ_mid_toNat hlt; omega

/-- O(log n) membership test using unboxed `USize` 3-way binary search on a sorted array. -/
@[inline] def ordArrayContains (a : α) (arr : Array α) : Bool :=
  if h : arr.size < USize.size then
    ordArrayContainsAux arr a 0 arr.usize (by rw [array_usize_toNat arr h]; exact Nat.le_refl _)
  else
    sortedContains a arr.toList

/-- Unboxed `USize` 3-way binary search for insertion index in a sorted array.
    Returns `none` if `a` is already present (enabling zero-copy duplicate insert),
    or `some pos` where `pos ≤ arr.size` is the exact insertion position. -/
@[specialize] def ordArrayInsertPosAux (arr : Array α) (a : α)
    (lo hi : USize) (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ arr.size) :
    Option (Fin (arr.size + 1)) :=
  if hlt : lo < hi then
    let m : USize := lo + ((hi - lo) >>> 1)
    have hm : m.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := usize_mid_toNat hlt
    have hm_lt : m.toNat < arr.size := by
      have := USize.lt_iff_toNat_lt.mp hlt; omega
    match compare a (arr.uget m hm_lt) with
    | .eq => none
    | .lt => ordArrayInsertPosAux arr a lo m
      (by have := USize.lt_iff_toNat_lt.mp hlt; omega) (by omega)
    | .gt => ordArrayInsertPosAux arr a (m + 1) hi
      (by have hsucc : (m + 1).toNat = m.toNat + 1 := usize_succ_mid_toNat hlt
          have := USize.lt_iff_toNat_lt.mp hlt; omega) hhi
  else
    some ⟨lo.toNat, by omega⟩
termination_by hi.toNat - lo.toNat
decreasing_by
  · have := USize.lt_iff_toNat_lt.mp hlt; have := usize_mid_toNat hlt; omega
  · have := USize.lt_iff_toNat_lt.mp hlt; have := usize_mid_toNat hlt
    have := usize_succ_mid_toNat hlt; omega

/-- 3-way binary search returning the index of `a` in a sorted array, if present. -/
@[specialize] def ordArrayFindIdxAux (arr : Array α) (a : α)
    (lo hi : Nat) (hhi : hi ≤ arr.size) : Option (Fin arr.size) :=
  if hlt : lo < hi then
    let m := (lo + hi) / 2
    match compare a (arr[m]'(by omega)) with
    | .eq => some ⟨m, by omega⟩
    | .lt => ordArrayFindIdxAux arr a lo m (by omega)
    | .gt => ordArrayFindIdxAux arr a (m + 1) hi hhi
  else
    none
termination_by hi - lo

/-- Insert `a` into a sorted array using 3-way binary search (zero-copy on duplicate). -/
@[inline] def ordArrayInsert (a : α) (arr : Array α) : Array α :=
  if h : arr.size < USize.size then
    match ordArrayInsertPosAux arr a 0 arr.usize (Nat.zero_le _)
        (by rw [array_usize_toNat arr h]; exact Nat.le_refl _) with
    | none => arr
    | some idx => arr.insertIdx idx.val a (by omega)
  else
    (sortedInsertNoDup a arr.toList).toArray

/-- Remove `a` from a sorted array using 3-way binary search. -/
@[inline] def ordArrayRemove (a : α) (arr : Array α) : Array α :=
  match ordArrayFindIdxAux arr a 0 arr.size (Nat.le_refl _) with
  | some idx => arr.eraseIdx idx.val idx.isLt
  | none => arr

end Operations

/-! ## Bridging lemmas -/

section Bridge
variable {α : Type u} [Ord α] [TransOrd α] [LawfulEqOrd α]

private theorem ordArrayContainsAux_iff (a : α) (arr : Array α)
    (hs : arr.Pairwise (cmpLt (α := α))) (lo hi : USize) (hhi : hi.toNat ≤ arr.size) :
    ordArrayContainsAux arr a lo hi hhi = true ↔
      ∃ i : Nat, lo.toNat ≤ i ∧ i < hi.toNat ∧ ∃ hi' : i < arr.size, arr[i]'hi' = a := by
  have hpw := Array.pairwise_iff_getElem.mp hs
  induction lo, hi, hhi using ordArrayContainsAux.induct (α := α) arr a with
  | case1 lo hi hhi hlt m hm hm_lt hcmp =>
    unfold ordArrayContainsAux
    rw [dite_eq_left hlt]; simp only [m, hcmp]
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have ha : arr[m.toNat]'hm_lt = a := by
      simpa [Array.uget] using (LawfulEqOrd.eq_of_compare hcmp).symm
    exact ⟨fun _ => ⟨m.toNat, by omega, by omega, hm_lt, ha⟩, fun _ => trivial⟩
  | case2 lo hi hhi hlt m hm hm_lt hcmp ih =>
    unfold ordArrayContainsAux
    rw [dite_eq_left hlt]; simp only [m, hcmp, ih]
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hmid := usize_mid_toNat hlt
    have hcmp' : compare a (arr[m.toNat]'hm_lt) = .lt := by simpa [Array.uget] using hcmp
    constructor
    · rintro ⟨i, hlo, hlt_m, hi', heq⟩
      exact ⟨i, hlo, by omega, hi', heq⟩
    · rintro ⟨i, hlo, hlt_hi, hi', rfl⟩
      have hlt_i : i < m.toNat := by
        by_contra hge
        have hge' : m.toNat ≤ i := Nat.le_of_not_lt hge
        rcases Nat.eq_or_lt_of_le hge' with rfl | hgt
        · simp [ReflOrd.compare_self] at hcmp'
        · have hlt_pw := hpw m.toNat i hm_lt hi' hgt
          have := OrientedCmp.gt_of_lt hlt_pw
          rw [this] at hcmp'; cases hcmp'
      exact ⟨i, hlo, by simpa [m] using hlt_i, hi', rfl⟩
  | case3 lo hi hhi hlt m hm hm_lt hcmp ih =>
    unfold ordArrayContainsAux
    rw [dite_eq_left hlt]; simp only [m, hcmp, ih]
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hmid := usize_mid_toNat hlt
    have hsucc := usize_succ_mid_toNat hlt
    have hcmp' : compare a (arr[m.toNat]'hm_lt) = .gt := by simpa [Array.uget] using hcmp
    constructor
    · rintro ⟨i, hlo', hlt_hi, hi', heq⟩
      exact ⟨i, by omega, hlt_hi, hi', heq⟩
    · rintro ⟨i, hlo, hlt_hi, hi', rfl⟩
      have hgt_i : m.toNat < i := by
        by_contra hle_m
        have hle_m' : i ≤ m.toNat := Nat.le_of_not_lt hle_m
        rcases Nat.eq_or_lt_of_le hle_m' with rfl | hlt_im
        · simp [ReflOrd.compare_self] at hcmp'
        · have hlt_pw := hpw i m.toNat hi' hm_lt hlt_im
          rw [hlt_pw] at hcmp'; cases hcmp'
      have hgt_i' : (lo + ((hi - lo) >>> 1)).toNat < i := hgt_i
      exact ⟨i, by omega, hlt_hi, hi', rfl⟩
  | case4 lo hi hhi hlt =>
    unfold ordArrayContainsAux
    rw [dite_eq_right hlt]
    have hge : hi.toNat ≤ lo.toNat := Nat.le_of_not_lt (fun h => hlt (USize.lt_iff_toNat_lt.mpr h))
    constructor
    · intro h; cases h
    · rintro ⟨i, hlo, hlt_hi, _, _⟩; omega

theorem ordArrayContains_iff (a : α) (arr : Array α)
    (hs : arr.Pairwise (cmpLt (α := α))) :
    ordArrayContains a arr = true ↔ a ∈ arr := by
  unfold ordArrayContains
  split
  · rename_i hlt
    rw [ordArrayContainsAux_iff a arr hs 0 arr.usize (by rw [array_usize_toNat arr hlt]; exact Nat.le_refl _),
        Array.mem_iff_getElem, array_usize_toNat arr hlt]
    simp only [USize.toNat_ofNat, Nat.zero_mod]
    constructor
    · rintro ⟨i, _, _, hi, heq⟩; exact ⟨i, hi, heq⟩
    · rintro ⟨i, hi, heq⟩; exact ⟨i, Nat.zero_le _, hi, hi, heq⟩
  · rw [sortedContains_iff a arr.toList (by simpa [Array.Pairwise] using hs), Array.mem_toList_iff]

theorem ordArrayContains_eq_sortedContains (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α))) :
    ordArrayContains a arr = sortedContains a arr.toList := by
  rw [Bool.eq_iff_iff, ordArrayContains_iff a arr (by simp [Array.Pairwise]; exact hs),
      sortedContains_iff a arr.toList hs, Array.mem_toList_iff]

/-! ### Helpers for `binInsertAux` proofs -/

omit [Ord α] [TransOrd α] [LawfulEqOrd α] in
private theorem cmpLt_of_cmpLtBool' [Ord α] {a b : α}
    (h : cmpLtBool a b = true) : cmpLt (α := α) a b := by
  simp [cmpLtBool, beq_iff_eq] at h; exact h

omit [LawfulEqOrd α] in
private theorem cmpLt_irrefl' (a : α) : ¬cmpLt (α := α) a a := by
  simp [cmpLt, ReflOrd.compare_self]

omit [LawfulEqOrd α] in
private theorem cmpLt_asymm' {a b : α} (h1 : cmpLt (α := α) a b) : ¬cmpLt (α := α) b a := by
  intro h2; simp [cmpLt] at h1 h2
  have : compare b a = .gt := OrientedCmp.gt_of_lt h1
  rw [this] at h2; exact absurd h2 (by decide)

omit [LawfulEqOrd α] in
private theorem cmpLt_trans' {a b c : α}
    (h1 : cmpLt (α := α) a b) (h2 : cmpLt (α := α) b c) : cmpLt (α := α) a c := by
  simp [cmpLt] at *; exact TransCmp.lt_trans h1 h2

private theorem eq_of_not_cmpLtBool' {a b : α}
    (h1 : ¬(cmpLtBool a b = true)) (h2 : ¬(cmpLtBool b a = true)) : a = b := by
  simp only [cmpLtBool, beq_iff_eq] at h1 h2
  have h1' : (compare a b).isGE := by rwa [Ordering.ne_lt_iff_isGE] at h1
  have h2' : (compare b a).isGE := by rwa [Ordering.ne_lt_iff_isGE] at h2
  rw [OrientedCmp.isGE_iff_isLE] at h1'
  exact (LawfulEqOrd.eq_of_compare (Ordering.eq_eq_of_isLE_of_isGE h1' h2')).symm

omit [Ord α] [TransOrd α] [LawfulEqOrd α] in
private theorem sorted_arr_cmpLt {α : Type u} [Ord α] {arr : Array α}
    (hs : arr.toList.Pairwise (cmpLt (α := α)))
    {i j : Nat} (hi : i < arr.size) (hj : j < arr.size) (hij : i < j) :
    cmpLt (α := α) arr[i] arr[j] := by
  have : arr.toList.Pairwise (cmpLt (α := α)) := hs
  rw [show arr.toList.Pairwise (cmpLt (α := α)) =
    (Array.Pairwise (cmpLt (α := α)) arr) from by simp [Array.Pairwise]] at this
  exact (Array.pairwise_iff_getElem.mp this) i j hi hj hij

omit [Ord α] [TransOrd α] [LawfulEqOrd α] in
private theorem insertIdx_eq_take_cons_drop {α : Type u} {l : List α} {i : Nat} {x : α} (h : i ≤ l.length) :
    l.insertIdx i x = l.take i ++ (x :: l.drop i) := by
  induction l generalizing i with
  | nil =>
    simp at h; subst h; simp [List.insertIdx]
  | cons hd tl ih =>
    cases i with
    | zero => simp [List.insertIdx]
    | succ i =>
      simp at h
      simp [List.insertIdx_succ_cons, ih h]

/-! ### `binInsertAux` correctness theorems -/

set_option maxHeartbeats 6400000 in
open private Array.binInsertAux in Array.binInsertM in
private theorem binInsertAux_intact_if_in
    (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α)))
    (hmem : a ∈ arr.toList)
    (lo hi : Fin arr.size) (hlh : lo.1 ≤ hi.1)
    (w : cmpLtBool arr[lo] a = true)
    (hhi : cmpLtBool a arr[hi] = true) :
    (Array.binInsertAux cmpLtBool (fun (_ : α) => (a : Id α)) (fun (_ : Unit) => (a : Id α))
      arr a lo hi hlh w : Id (Array α)).toList = arr.toList := by
  suffices ∀ n (lo hi : Fin arr.size) (hlh : lo.1 ≤ hi.1)
      (w : cmpLtBool arr[lo] a = true) (hhi : cmpLtBool a arr[hi] = true),
      hi.1 - lo.1 ≤ n →
      (Array.binInsertAux cmpLtBool (fun (_ : α) => (a : Id α)) (fun (_ : Unit) => (a : Id α))
        arr a lo hi hlh w : Id (Array α)).toList = arr.toList by
    exact this (hi.1 - lo.1) lo hi hlh w hhi (Nat.le_refl _)
  intro n; induction n with
  | zero =>
    intro lo hi hlh w hhi hle
    exfalso
    have hlohi : lo.1 = hi.1 := by omega
    have hw : cmpLt (α := α) arr[lo] a := cmpLt_of_cmpLtBool' w
    have hh : cmpLt (α := α) a arr[hi] := cmpLt_of_cmpLtBool' hhi
    have : cmpLt (α := α) a arr[lo] := by
      have : arr[hi.1] = arr[lo.1] := by simp [show hi.1 = lo.1 from hlohi.symm]
      simp [this] at hh; exact hh
    exact cmpLt_asymm' hw this
  | succ n ih =>
    intro lo hi hlh w hhi hle
    show (Array.binInsertAux cmpLtBool (fun _ => a) (fun _ => a) arr a lo hi hlh w : Id (Array α)).toList = _
    rw [Array.binInsertAux.eq_def]; dsimp only
    split
    · -- arr[mid] < a
      rename_i w₁; split
      · -- mid = lo: insertIdx. Impossible since a ∈ arr and lo < j < hi = lo+1.
        rename_i h'
        exfalso
        have hhi_eq : hi.1 = lo.1 + 1 := by
          let a := hi.val - lo.val
          have ha : hi.val = lo.val + a := by simp [a, hlh]
          clear_value a
          rw [ha] at h'
          cases a with
          | zero => simp at ha ; simp [cmpLtBool, ha] at w hhi ; have := OrientedCmp.gt_of_lt hhi ; grind
          | succ a =>
            cases a with
            | zero => exact ha
            | succ _ => grind
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj, heqj⟩ := hmem
        simp only [Array.length_toList] at hj
        have heqj' : arr[j] = a := by simp at heqj; exact heqj
        have hjlo : lo.1 < j := by
          rcases Nat.lt_or_ge j lo.1 with hjl | hjge
          · exact absurd (cmpLt_of_cmpLtBool' w)
              (cmpLt_asymm' (heqj' ▸ sorted_arr_cmpLt hs hj lo.isLt hjl))
          · rcases Nat.eq_or_lt_of_le hjge with rfl | h
            · exact absurd (cmpLt_of_cmpLtBool' w) (heqj' ▸ cmpLt_irrefl' a)
            · exact h
        have hjhi : j < hi.1 := by
          rcases Nat.lt_or_ge hi.1 j with h | hhge
          · exact absurd (cmpLt_of_cmpLtBool' hhi)
              (cmpLt_asymm' (heqj' ▸ sorted_arr_cmpLt hs hi.isLt hj h))
          · rcases Nat.eq_or_lt_of_le hhge with rfl | h
            · exact absurd (cmpLt_of_cmpLtBool' hhi) (heqj' ▸ cmpLt_irrefl' a)
            · exact h
        omega
      · -- mid ≠ lo: recurse with lo' = mid
        exact ih ⟨(lo.1 + hi.1) / 2, by omega⟩ hi (by simp; omega) _ hhi (by simp; omega)
    · -- ¬(arr[mid] < a)
      rename_i w₁; split
      · -- a < arr[mid]: recurse with hi' = mid
        exact ih lo ⟨(lo.1 + hi.1) / 2, by omega⟩ (by simp; omega) w (by grind) (by simp; omega)
      · -- arr[mid] = a: modify, list unchanged
        rename_i w₂
        have heq_mid : arr[(lo.1 + hi.1) / 2] = a := eq_of_not_cmpLtBool' w₁ w₂
        -- modifyM in Id is modify
        show (arr.modify ((lo.1 + hi.1) / 2) (fun _ => a)).toList = arr.toList
        rw [Array.toList_modify]
        apply List.ext_getElem (by simp)
        intro j hj hj'
        simp only [List.getElem_modify]
        split
        · rename_i heqj; subst heqj; simp [heq_mid]
        · rfl

set_option maxHeartbeats 6400000 in
open private Array.binInsertAux in Array.binInsertM in
private theorem binInsertAux_new_in
    (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α)))
    (hmem : a ∉ arr.toList)
    (lo hi : Fin arr.size) (hlh : lo.1 ≤ hi.1)
    (w : cmpLtBool arr[lo] a = true)
    (hhi : cmpLtBool a arr[hi] = true) :
    ∃ pre suf, arr.toList = pre ++ suf ∧
      (Array.binInsertAux cmpLtBool (fun (_ : α) => (a : Id α)) (fun (_ : Unit) => (a : Id α))
        arr a lo hi hlh w : Id (Array α)).toList = pre ++ (a :: suf) ∧
      (∀ x ∈ pre, cmpLt (α := α) x a) ∧ (∀ x ∈ suf, cmpLt (α := α) a x) := by
  suffices ∀ n (lo hi : Fin arr.size) (hlh : lo.1 ≤ hi.1)
      (w : cmpLtBool arr[lo] a = true) (hhi : cmpLtBool a arr[hi] = true),
      hi.1 - lo.1 ≤ n →
      ∃ pre suf, arr.toList = pre ++ suf ∧
        (Array.binInsertAux cmpLtBool (fun (_ : α) => (a : Id α)) (fun (_ : Unit) => (a : Id α))
          arr a lo hi hlh w : Id (Array α)).toList = pre ++ (a :: suf) ∧
        (∀ x ∈ pre, cmpLt (α := α) x a) ∧ (∀ x ∈ suf, cmpLt (α := α) a x) by
    exact this (hi.1 - lo.1) lo hi hlh w hhi (Nat.le_refl _)
  intro n; induction n with
  | zero =>
    intro lo hi hlh w hhi hle
    exfalso
    have hlohi : lo.1 = hi.1 := by omega
    have hw : cmpLt (α := α) arr[lo] a := cmpLt_of_cmpLtBool' w
    have hh : cmpLt (α := α) a arr[hi] := cmpLt_of_cmpLtBool' hhi
    have : arr[hi.1] = arr[lo.1] := by simp [show hi.1 = lo.1 from hlohi.symm]
    have : cmpLt (α := α) a arr[lo] := by simp [this] at hh; exact hh
    exact cmpLt_asymm' hw this
  | succ n ih =>
    intro lo hi hlh w hhi hle
    show ∃ pre suf, arr.toList = pre ++ suf ∧
      (Array.binInsertAux cmpLtBool (fun _ => a) (fun _ => a) arr a lo hi hlh w : Id (Array α)).toList
        = pre ++ (a :: suf) ∧ _
    rw [Array.binInsertAux.eq_def]; dsimp only
    split
    · -- arr[mid] < a
      rename_i w₁; split
      · -- mid = lo (base): insertIdx at lo+1
        rename_i h'
        have hhi_eq : hi.1 = lo.1 + 1 := by
          let a := hi.val - lo.val
          have ha : hi.val = lo.val + a := by simp [a, hlh]
          clear_value a; rw [ha] at h'
          cases a with
          | zero => simp at ha; simp [cmpLtBool, ha] at w hhi; have := OrientedCmp.gt_of_lt hhi; grind
          | succ a => cases a with
            | zero => exact ha
            | succ _ => grind
        -- Result: arr.insertIdx (lo+1) a
        -- arr.toList = take (lo+1) ++ drop (lo+1)
        refine ⟨arr.toList.take (lo.1 + 1), arr.toList.drop (lo.1 + 1), ?_, ?_, ?_, ?_⟩
        · simp [List.take_append_drop]
        · -- insertIdx result
          show (arr.insertIdx (lo.1 + 1) a (by omega)).toList = _
          rw [Array.toList_insertIdx]
          exact insertIdx_eq_take_cons_drop (by simp; omega)
        · -- ∀ x ∈ take (lo+1), cmpLt x a
          intro x hx
          rw [List.mem_take_iff_getElem] at hx
          obtain ⟨j, hj, _, rfl⟩ := hx
          simp only [Array.length_toList] at hj
          have hj' : j < arr.size := by omega
          show cmpLt (α := α) arr[j] a
          rcases Nat.lt_or_ge j lo.1 with hjl | hjge
          · exact cmpLt_trans' (sorted_arr_cmpLt hs hj' lo.isLt hjl) (cmpLt_of_cmpLtBool' w)
          · rcases Nat.eq_or_lt_of_le hjge with rfl | h
            · exact cmpLt_of_cmpLtBool' w
            · omega -- j ≥ lo+1 contradicts j < lo+1
        · -- ∀ x ∈ drop (lo+1), cmpLt a x
          intro x hx
          rw [List.mem_drop_iff_getElem] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          simp only [Array.length_toList] at hj
          have hj' : lo.1 + 1 + j < arr.size := by omega
          show cmpLt (α := α) a arr.toList[lo.1 + 1 + j]
          simp only [Array.getElem_toList]
          have hh := cmpLt_of_cmpLtBool' hhi
          rcases Nat.eq_or_lt_of_le (show hi.1 ≤ lo.1 + 1 + j by omega) with heq | hjgt
          · have : arr[lo.1 + 1 + j] = arr[hi] := by congr 1; omega
            rw [this]; exact hh
          · exact cmpLt_trans' hh (sorted_arr_cmpLt hs hi.isLt hj' hjgt)
      · -- mid ≠ lo: recurse with lo' = mid
        exact ih ⟨(lo.1 + hi.1) / 2, by omega⟩ hi (by simp; omega) _ hhi (by simp; omega)
    · -- ¬(arr[mid] < a)
      rename_i w₁; split
      · -- a < arr[mid]: recurse with hi' = mid
        exact ih lo ⟨(lo.1 + hi.1) / 2, by omega⟩ (by simp; omega) w (by grind) (by simp; omega)
      · -- arr[mid] = a: impossible since a ∉ arr
        rename_i w₂
        exfalso; apply hmem
        have heq_mid : arr[(lo.1 + hi.1) / 2] = a := eq_of_not_cmpLtBool' w₁ w₂
        have hmid_lt : (lo.1 + hi.1) / 2 < arr.size := by omega
        rw [List.mem_iff_getElem]
        exact ⟨(lo.1 + hi.1) / 2, by simp; exact hmid_lt, by simp [heq_mid]⟩

-- open private Array.binInsertAux in Array.binInsertM in
theorem binInsert_toList_eq (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α))) :
    (arr.binInsert cmpLtBool a).toList = sortedInsertNoDup a arr.toList := by
  dsimp [Array.binInsert, Array.binInsertM, pure, bind, Id.run]
  split <;> rename_i h1
  on_goal 1=> rw [← Array.eq_empty_iff_size_eq_zero] at h1 ; subst arr ; dsimp [sortedInsertNoDup]
  rename_i h1
  rw [Array.size_eq_length_toList] at h1
  rcases heq : arr.toList with _ | ⟨x, l⟩
  on_goal 1=> grind
  have htmp := Array.getElem_toList (xs := arr) (i := 0) (by grind)
  simp [heq] at htmp ; simp only [← htmp]
  simp [cmpLtBool]
  split <;> rename_i h2
  on_goal 1=> simp [sortedInsertNoDup, h2, heq]
  rw [Ordering.ne_lt_iff_isGE] at h2
  split <;> rename_i h3
  on_goal 2=>
    rw [Ordering.ne_lt_iff_isGE, Std.OrientedCmp.isGE_eq_isLE] at h3
    have : a = x := by grind [Ordering.eq_eq_of_isLE_of_isGE]
    subst a ; simp [sortedInsertNoDup, Array.modifyM, pure, bind]
    split
    on_goal 2=> grind
    simp [heq]
  rw [← heq] ; clear heq h2
  split <;> rename_i h4
  on_goal 1=>
    simp ; rw [← OrientedCmp.gt_iff_lt] at h4
    have hnotin : a ∉ arr.toList := by
      intro hin ; rw [List.mem_iff_getElem] at hin
      obtain ⟨j, hj, hjeq⟩ := hin
      by_cases hjend : j = arr.size - 1
      · subst j ; subst a ; simp at h4
      · rw [List.pairwise_iff_getElem] at hs
        simp at hj
        specialize hs j (arr.size - 1) hj (by simp; omega) (by omega)
        whnf at hs ; grind
    obtain ⟨pf, sf, heq, hafter, hpf, hsf⟩ := sortedInsertNoDup_new_in (a := a) hs hnotin
    rw [hafter, heq]
    cases sf with
    | nil => simp
    | cons b sf =>
      simp at hsf ; have hsf' := hsf.left
      cases sf with
      | nil =>
        have htmp : b = arr[arr.size - 1] := by simp [← Array.getElem_toList, heq] ; grind
        simp [← htmp] at h4 ; grind
      | cons c _ =>
        rw [List.pairwise_iff_getElem] at hs
        specialize hs pf.length (arr.size - 1) (by simp [heq]) (by simp; omega) (by simp [Array.size_eq_length_toList, heq])
        grind
  split <;> rename_i h5
  on_goal 2=>
    rw [Ordering.ne_lt_iff_isGE] at h4
    rw [Ordering.ne_lt_iff_isGE, Std.OrientedCmp.isGE_eq_isLE] at h5
    have : arr[arr.size - 1] = a := by grind [Ordering.eq_eq_of_isLE_of_isGE]
    subst a ; simp [Array.modifyM, pure, bind]
    rw [sortedInsertNoDup_intact_if_in] <;> grind
  by_cases hin : a ∈ arr.toList
  · rw [binInsertAux_intact_if_in] <;> try assumption
    · rw [sortedInsertNoDup_intact_if_in] <;> grind
    · unfold cmpLtBool ; simp ; assumption
  · obtain ⟨pre, suf, heq_arr, hres, hpre, hsuf⟩ :=
      binInsertAux_new_in a arr hs hin ⟨0, by omega⟩ ⟨arr.size - 1, by omega⟩ (Nat.zero_le _)
        (by simp [cmpLtBool]; rw [htmp] at h3; exact h3)
        (by simp [cmpLtBool]; exact h5)
    rw [hres]; symm
    apply sorted_unique (sortedInsertNoDup_sorted a arr.toList hs)
    · have hps : (pre ++ suf).Pairwise (cmpLt (α := α)) := heq_arr ▸ hs
      rw [List.pairwise_append] at hps ⊢
      refine ⟨hps.1, ?_, ?_⟩
      · rw [List.pairwise_cons]; exact ⟨hsuf, hps.2.1⟩
      · intro x hx y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hpre x hx
        · exact hps.2.2 x hx y hy
    · intro x; rw [sortedInsertNoDup_mem]
      simp only [List.mem_append, List.mem_cons, heq_arr]; aesop

private theorem ordArrayInsertPosAux_spec (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α)))
    (lo hi : USize) (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ arr.size)
    (hleft : ∀ j, j < lo.toNat → ∃ hj : j < arr.size, cmpLt (α := α) (arr[j]'hj) a)
    (hright : ∀ j (hj : j < arr.size), hi.toNat ≤ j → cmpLt (α := α) a (arr[j]'hj)) :
    match ordArrayInsertPosAux arr a lo hi hlo hhi with
    | none => a ∈ arr.toList
    | some idx =>
        (∀ j, j < idx.val → ∃ hj : j < arr.size, cmpLt (α := α) (arr[j]'hj) a) ∧
        (∀ j (hj : j < arr.size), idx.val ≤ j → cmpLt (α := α) a (arr[j]'hj)) := by
  induction lo, hi, hlo, hhi using ordArrayInsertPosAux.induct (α := α) arr a with
  | case1 lo hi hlo hhi hlt m hm hm_lt hcmp =>
    unfold ordArrayInsertPosAux
    rw [dite_eq_left hlt]; simp only [m, hcmp]
    have ha : arr[m.toNat]'hm_lt = a := by
      simpa [Array.uget] using (LawfulEqOrd.eq_of_compare hcmp).symm
    rw [List.mem_iff_getElem]
    exact ⟨m.toNat, by simp; omega, by simp [ha]⟩
  | case2 lo hi hlo hhi hlt m hm hm_lt hcmp ih =>
    unfold ordArrayInsertPosAux
    rw [dite_eq_left hlt]; simp only [m, hcmp]
    have hcmp' : compare a (arr[m.toNat]'hm_lt) = .lt := by simpa [Array.uget] using hcmp
    apply ih hleft
    intro j hj hmj
    rcases Nat.eq_or_lt_of_le hmj with rfl | hgt
    · exact hcmp'
    · exact cmpLt_trans' hcmp' (sorted_arr_cmpLt hs hm_lt hj hgt)
  | case3 lo hi hlo hhi hlt m hm hm_lt hcmp ih =>
    unfold ordArrayInsertPosAux
    rw [dite_eq_left hlt]; simp only [m, hcmp]
    have hsucc : (m + 1).toNat = m.toNat + 1 := usize_succ_mid_toNat hlt
    have hcmp' : compare a (arr[m.toNat]'hm_lt) = .gt := by simpa [Array.uget] using hcmp
    apply ih _ hright
    intro j hj
    have hj' : j < arr.size := by omega
    refine ⟨hj', ?_⟩
    rcases Nat.lt_or_ge j m.toNat with hjm | hge
    · exact cmpLt_trans' (sorted_arr_cmpLt hs hj' hm_lt hjm) (OrientedCmp.lt_of_gt hcmp')
    · have : j = m.toNat := by omega
      subst this; exact OrientedCmp.lt_of_gt hcmp'
  | case4 lo hi hlo hhi hlt =>
    unfold ordArrayInsertPosAux
    rw [dite_eq_right hlt]
    have hge : hi.toNat ≤ lo.toNat := Nat.le_of_not_lt (fun h => hlt (USize.lt_iff_toNat_lt.mpr h))
    have heq : lo.toNat = hi.toNat := by omega
    exact ⟨hleft, fun j hj hle => hright j hj (by dsimp at hle; omega)⟩

/-- `ordArrayInsert` produces the same list as `sortedInsertNoDup`. -/
theorem ordArrayInsert_toList (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α))) :
    (ordArrayInsert a arr).toList = sortedInsertNoDup a arr.toList := by
  unfold ordArrayInsert
  split
  · rename_i hlt
    have hspec := ordArrayInsertPosAux_spec a arr hs 0 arr.usize (Nat.zero_le _)
      (by rw [array_usize_toNat arr hlt]; exact Nat.le_refl _)
      (fun _ h => by simp at h)
      (fun _ hj hge => by rw [array_usize_toNat arr hlt] at hge; omega)
    cases hpos : ordArrayInsertPosAux arr a 0 arr.usize (Nat.zero_le _)
        (by rw [array_usize_toNat arr hlt]; exact Nat.le_refl _) with
    | none =>
      rw [hpos] at hspec
      exact (sortedInsertNoDup_intact_if_in hs hspec).symm
    | some idx =>
      rw [hpos] at hspec
      obtain ⟨hleft, hright⟩ := hspec
      rw [Array.toList_insertIdx, insertIdx_eq_take_cons_drop (by simp; omega)]
      have hsorted_res : (arr.toList.take idx.val ++ a :: arr.toList.drop idx.val).Pairwise (cmpLt (α := α)) := by
        have hsplit : arr.toList = arr.toList.take idx.val ++ arr.toList.drop idx.val :=
          (List.take_append_drop idx.val arr.toList).symm
        have hps : (arr.toList.take idx.val ++ arr.toList.drop idx.val).Pairwise (cmpLt (α := α)) :=
          hsplit ▸ hs
        rw [List.pairwise_append] at hps ⊢
        refine ⟨hps.1, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, hps.2.1⟩
          intro x hx
          rw [List.mem_drop_iff_getElem] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          simp only [Array.length_toList] at hj
          simp only [Array.getElem_toList]
          exact hright (idx.val + j) (by omega) (by omega)
        · intro x hx y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · rw [List.mem_take_iff_getElem] at hx
            obtain ⟨j, hj, _, rfl⟩ := hx
            have ⟨hj', hlt⟩ := hleft j (by omega)
            simpa [Array.getElem_toList] using hlt
          · exact hps.2.2 x hx y hy
      apply sorted_unique hsorted_res (sortedInsertNoDup_sorted a arr.toList hs)
      intro x
      rw [sortedInsertNoDup_mem]
      have hsplit : arr.toList = arr.toList.take idx.val ++ arr.toList.drop idx.val :=
        (List.take_append_drop idx.val arr.toList).symm
      conv => rhs; rhs; rw [hsplit]
      simp only [List.mem_append, List.mem_cons]
      grind
  · simp

/-- `ordArrayInsert` maintains sortedness. -/
theorem ordArrayInsert_sorted (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α))) :
    (ordArrayInsert a arr).toList.Pairwise (cmpLt (α := α)) := by
  rw [ordArrayInsert_toList a arr hs]
  exact sortedInsertNoDup_sorted a arr.toList hs

private theorem eq_of_cmpLtBool_false {a b : α}
    (h1 : cmpLtBool a b = false) (h2 : cmpLtBool b a = false) : a = b := by
  unfold cmpLtBool at h1 h2
  have h1' : compare a b ≠ .lt := by intro h; simp [h] at h1
  have h2' : compare b a ≠ .lt := by intro h; simp [h] at h2
  have hge1 : (compare a b).isGE := Ordering.ne_lt_iff_isGE.mp h1'
  have hge2 : (compare b a).isGE := Ordering.ne_lt_iff_isGE.mp h2'
  rw [Std.OrientedCmp.isGE_iff_isLE] at hge1
  exact (Std.LawfulEqOrd.eq_of_compare (Ordering.eq_eq_of_isLE_of_isGE hge1 hge2)).symm

private theorem sortedRemove_eq_eraseIdx {a : α} {l : List α}
    (hs : l.Pairwise (cmpLt (α := α)))
    {i : Nat} (hi : i < l.length) (heq : l[i] = a) :
    sortedRemove a l = l.eraseIdx i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons h t ih =>
    cases i with
    | zero =>
      simp at heq; subst heq
      simp [sortedRemove, Std.ReflOrd.compare_self]
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at heq
      have hpw := List.pairwise_cons.mp hs
      have hlt_ha : cmpLt (α := α) h a := heq ▸ hpw.1 _ (List.getElem_mem hi)
      have hcmp : compare a h = .gt := Std.OrientedCmp.gt_of_lt hlt_ha
      simp [sortedRemove, hcmp, List.eraseIdx_cons_succ]
      exact ih hpw.2 hi heq

private theorem ordArrayFindIdxAux_spec (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α)))
    (lo hi : Nat) (hhi : hi ≤ arr.size) :
    match ordArrayFindIdxAux arr a lo hi hhi with
    | some idx => arr[idx] = a
    | none => ∀ j (hj : j < arr.size), lo ≤ j → j < hi → arr[j]'hj ≠ a := by
  induction lo, hi, hhi using ordArrayFindIdxAux.induct (α := α) arr a with
  | case1 lo hi hhi hlt m hcmp =>
    unfold ordArrayFindIdxAux
    rw [dite_eq_left hlt]; simp only [m, hcmp]
    exact (LawfulEqOrd.eq_of_compare hcmp).symm
  | case2 lo hi hhi hlt m hcmp ih =>
    unfold ordArrayFindIdxAux
    rw [dite_eq_left hlt]; simp only [m, hcmp]
    cases hres : ordArrayFindIdxAux arr a lo m (by omega) with
    | some idx => rw [hres] at ih; exact ih
    | none =>
      rw [hres] at ih
      intro j hj hloj hjhi heq
      subst heq
      rcases Nat.lt_or_ge j m with hjm | hge
      · exact ih j hj hloj hjm rfl
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · simp [ReflOrd.compare_self] at hcmp
        · have hlt' := sorted_arr_cmpLt hs (by omega) hj hgt
          have hgt' := OrientedCmp.gt_of_lt hlt'
          rw [hgt'] at hcmp; cases hcmp
  | case3 lo hi hhi hlt m hcmp ih =>
    unfold ordArrayFindIdxAux
    rw [dite_eq_left hlt]; simp only [m, hcmp]
    cases hres : ordArrayFindIdxAux arr a (m + 1) hi hhi with
    | some idx => rw [hres] at ih; exact ih
    | none =>
      rw [hres] at ih
      intro j hj hloj hjhi heq
      subst heq
      rcases Nat.lt_or_ge m j with hmj | hle
      · exact ih j hj (by omega) hjhi rfl
      · rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
        · simp [ReflOrd.compare_self] at hcmp
        · have hlt'' := sorted_arr_cmpLt hs hj (by omega) hlt'
          rw [hlt''] at hcmp; cases hcmp
  | case4 lo hi hhi hlt =>
    unfold ordArrayFindIdxAux
    rw [dite_eq_right hlt]
    intro j _ hloj hjhi; omega

/-- `ordArrayRemove` produces the same list as `sortedRemove`. -/
theorem ordArrayRemove_toList (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α))) :
    (ordArrayRemove a arr).toList = sortedRemove a arr.toList := by
  unfold ordArrayRemove
  have hspec := ordArrayFindIdxAux_spec a arr hs 0 arr.size (Nat.le_refl _)
  cases hpos : ordArrayFindIdxAux arr a 0 arr.size (Nat.le_refl _) with
  | some idx =>
    rw [hpos] at hspec
    rw [Array.toList_eraseIdx]
    exact (sortedRemove_eq_eraseIdx hs (by simp) (by simp; exact hspec)).symm
  | none =>
    rw [hpos] at hspec
    have hmem : a ∉ arr.toList := by
      intro hmem; rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, hj, hjeq⟩ := hmem
      simp only [Array.length_toList] at hj
      simp only [Array.getElem_toList] at hjeq
      exact hspec j hj (Nat.zero_le _) hj hjeq
    exact (sortedRemove_intact_if_notin hs hmem).symm

/-- `ordArrayRemove` maintains sortedness. -/
theorem ordArrayRemove_sorted (a : α) (arr : Array α)
    (hs : arr.toList.Pairwise (cmpLt (α := α))) :
    (ordArrayRemove a arr).toList.Pairwise (cmpLt (α := α)) := by
  rw [ordArrayRemove_toList a arr hs]
  exact sortedRemove_sorted a arr.toList hs

omit [Ord α] [TransOrd α] [LawfulEqOrd α] in
set_option maxHeartbeats 3200000 in
private theorem append_subarray_toList (acc ys : Array α) (j : Nat) :
    (acc ++ ys[j:]).toList = acc.toList ++ ys.toList.drop j := by
  simp only [Array.toList_append, Subarray.copy_eq_toArray, Subarray.toList_toArray]
  rw [← Array.toList_mkSlice_rci (xs := ys) (lo := j)]
  congr 1
  simp only [Array.toSubarray, Rci.Sliceable.mkSlice, Rci.HasRcoIntersection.intersection]
  split <;> split <;> split <;> congr 1 <;> simp_all
  omega

omit [TransOrd α] [LawfulEqOrd α] in
set_option maxHeartbeats 6400000 in
private theorem mergeDedupWith_go_toList (xs ys : Array α) (acc : Array α) (i j : Nat) :
    (Array.mergeDedupWith.go xs ys (fun x _ => x) acc i j).toList =
    acc.toList ++ sortedMergeNoDup (xs.toList.drop i) (ys.toList.drop j) := by
  induction acc, i, j using Array.mergeDedupWith.go.induct (ord := inferInstance) xs ys (fun x _ => x) with
  | case1 acc i j hi =>
    rw [Array.mergeDedupWith.go, dite_eq_left hi, append_subarray_toList]
    congr 1
    have : xs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this]; simp [sortedMergeNoDup]
  | case2 acc i j hni hj =>
    rw [Array.mergeDedupWith.go, dite_eq_right hni, dite_eq_left hj, append_subarray_toList]
    congr 1
    have : ys.toList.drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this]
    cases h : xs.toList.drop i <;> simp_all
  | case3 acc i j hni hnj x y hlt ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    rw [Array.mergeDedupWith.go, dite_eq_right hni, dite_eq_right hnj]
    have hlt' : compare xs[i] ys[j] = .lt := hlt
    simp only [show x = xs[i] from rfl] at ih
    simp only [hlt']
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedMergeNoDup, hlt']
    simp [Array.toList_push, ← hys, List.append_assoc]
  | case4 acc i j hni hnj x y hgt ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    rw [Array.mergeDedupWith.go, dite_eq_right hni, dite_eq_right hnj]
    have hgt' : compare xs[i] ys[j] = .gt := hgt
    simp only [show y = ys[j] from rfl] at ih
    simp only [hgt']
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedMergeNoDup, hgt']
    simp [Array.toList_push, ← hxs, List.append_assoc]
  | case5 acc i j hni hnj x y heq ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    have hcmp : compare xs[i] ys[j] = .eq := by
      have : x = xs[i] := rfl; have : y = ys[j] := rfl
      cases h : compare xs[i] ys[j] <;> simp_all
    rw [Array.mergeDedupWith.go, dite_eq_right hni, dite_eq_right hnj]
    simp only [show x = xs[i] from rfl] at ih
    simp only [hcmp]
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedMergeNoDup, hcmp]
    simp [Array.toList_push, List.append_assoc]

omit [TransOrd α] [LawfulEqOrd α] in
/-- `mergeDedup` on sorted arrays produces the same list as `sortedMergeNoDup`. -/
theorem mergeDedup_toList (arr1 arr2 : Array α)
    (_ : arr1.toList.Pairwise (cmpLt (α := α)))
    (_ : arr2.toList.Pairwise (cmpLt (α := α))) :
    (Array.mergeDedup arr1 arr2).toList = sortedMergeNoDup arr1.toList arr2.toList := by
  simp only [Array.mergeDedup, Array.mergeDedupWith]
  rw [mergeDedupWith_go_toList]
  simp

/-- `mergeDedup` maintains sortedness. -/
theorem mergeDedup_sorted (arr1 arr2 : Array α)
    (hs₁ : arr1.toList.Pairwise (cmpLt (α := α)))
    (hs₂ : arr2.toList.Pairwise (cmpLt (α := α))) :
    (Array.mergeDedup arr1 arr2).toList.Pairwise (cmpLt (α := α)) := by
  rw [mergeDedup_toList arr1 arr2 hs₁ hs₂]
  exact sortedMergeNoDup_sorted arr1.toList arr2.toList hs₁ hs₂

omit [TransOrd α] [LawfulEqOrd α] in
/-- Filtering an array preserves sortedness. -/
theorem array_filter_sorted (arr : Array α) (p : α → Bool)
    (hs : arr.toList.Pairwise (cmpLt (α := α))) :
    (arr.filter p).toList.Pairwise (cmpLt (α := α)) := by
  rw [Array.toList_filter]; exact List.Pairwise.filter p hs

omit [TransOrd α] [LawfulEqOrd α] in
set_option maxHeartbeats 6400000 in
private theorem mergeDiff_go_toList (xs ys : Array α) (acc : Array α) (i j : Nat) :
    (Array.mergeDiff.go xs ys acc i j).toList =
    acc.toList ++ sortedDiffNoDup (xs.toList.drop i) (ys.toList.drop j) := by
  induction acc, i, j using Array.mergeDiff.go.induct (ord := inferInstance) xs ys with
  | case1 acc i j hi =>
    rw [Array.mergeDiff.go, dite_eq_left hi]
    have : xs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this]; simp [sortedDiffNoDup]
  | case2 acc i j hni hj =>
    rw [Array.mergeDiff.go, dite_eq_right hni, dite_eq_left hj, append_subarray_toList]
    congr 1
    have : ys.toList.drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this]
    cases h : xs.toList.drop i <;> simp_all
  | case3 acc i j hni hnj x y hlt ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    rw [Array.mergeDiff.go, dite_eq_right hni, dite_eq_right hnj]
    have hlt' : compare xs[i] ys[j] = .lt := hlt
    simp only [show x = xs[i] from rfl] at ih
    simp only [hlt']
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedDiffNoDup, hlt']
    simp [Array.toList_push, ← hys, List.append_assoc]
  | case4 acc i j hni hnj x y hgt ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    rw [Array.mergeDiff.go, dite_eq_right hni, dite_eq_right hnj]
    have hgt' : compare xs[i] ys[j] = .gt := hgt
    simp only [hgt']
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedDiffNoDup, hgt']
  | case5 acc i j hni hnj x y heq ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    have hcmp : compare xs[i] ys[j] = .eq := by
      have : x = xs[i] := rfl; have : y = ys[j] := rfl
      cases h : compare xs[i] ys[j] <;> simp_all
    rw [Array.mergeDiff.go, dite_eq_right hni, dite_eq_right hnj]
    simp only [hcmp]
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedDiffNoDup, hcmp]

omit [TransOrd α] [LawfulEqOrd α] in
set_option maxHeartbeats 6400000 in
private theorem mergeIntersect_go_toList (xs ys : Array α) (acc : Array α) (i j : Nat) :
    (Array.mergeIntersect.go xs ys acc i j).toList =
    acc.toList ++ sortedIntersectNoDup (xs.toList.drop i) (ys.toList.drop j) := by
  induction acc, i, j using Array.mergeIntersect.go.induct (ord := inferInstance) xs ys with
  | case1 acc i j hi =>
    rw [Array.mergeIntersect.go, dite_eq_left hi]
    have : xs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this]; simp [sortedIntersectNoDup]
  | case2 acc i j hni hj =>
    rw [Array.mergeIntersect.go, dite_eq_right hni, dite_eq_left hj]
    have : ys.toList.drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this]
    cases h : xs.toList.drop i <;> simp_all
  | case3 acc i j hni hnj x y hlt ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    rw [Array.mergeIntersect.go, dite_eq_right hni, dite_eq_right hnj]
    have hlt' : compare xs[i] ys[j] = .lt := hlt
    simp only [hlt']
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedIntersectNoDup, hlt']
  | case4 acc i j hni hnj x y hgt ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    rw [Array.mergeIntersect.go, dite_eq_right hni, dite_eq_right hnj]
    have hgt' : compare xs[i] ys[j] = .gt := hgt
    simp only [hgt']
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedIntersectNoDup, hgt']
  | case5 acc i j hni hnj x y heq ih =>
    have hi' : i < xs.size := by omega
    have hj' : j < ys.size := by omega
    have hcmp : compare xs[i] ys[j] = .eq := by
      have : x = xs[i] := rfl; have : y = ys[j] := rfl
      cases h : compare xs[i] ys[j] <;> simp_all
    rw [Array.mergeIntersect.go, dite_eq_right hni, dite_eq_right hnj]
    simp only [show x = xs[i] from rfl] at ih
    simp only [hcmp]
    rw [ih]
    have hxs : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]; simp
    have hys : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hj')]; simp
    rw [hxs, hys, sortedIntersectNoDup, hcmp]
    simp [Array.toList_push, List.append_assoc]

/-- Set difference of two sorted arrays. -/
def ordArrayDiff (arr1 arr2 : Array α) : Array α :=
  Array.mergeDiff arr1 arr2

omit [TransOrd α] [LawfulEqOrd α] in
/-- `ordArrayDiff` produces the same list as `sortedDiffNoDup`. -/
theorem ordArrayDiff_toList (arr1 arr2 : Array α) :
    (ordArrayDiff arr1 arr2).toList = sortedDiffNoDup arr1.toList arr2.toList := by
  simp only [ordArrayDiff, Array.mergeDiff]
  rw [mergeDiff_go_toList]
  simp

/-- `ordArrayDiff` maintains sortedness. -/
theorem ordArrayDiff_sorted (arr1 arr2 : Array α)
    (hs₁ : arr1.toList.Pairwise (cmpLt (α := α)))
    (hs₂ : arr2.toList.Pairwise (cmpLt (α := α))) :
    (ordArrayDiff arr1 arr2).toList.Pairwise (cmpLt (α := α)) := by
  rw [ordArrayDiff_toList arr1 arr2]
  exact sortedDiffNoDup_sorted arr1.toList arr2.toList hs₁ hs₂

/-- Intersection of two sorted arrays. -/
def ordArrayIntersect (arr1 arr2 : Array α) : Array α :=
  Array.mergeIntersect arr1 arr2

omit [TransOrd α] [LawfulEqOrd α] in
/-- `ordArrayIntersect` produces the same list as `sortedIntersectNoDup`. -/
theorem ordArrayIntersect_toList (arr1 arr2 : Array α) :
    (ordArrayIntersect arr1 arr2).toList = sortedIntersectNoDup arr1.toList arr2.toList := by
  simp only [ordArrayIntersect, Array.mergeIntersect]
  rw [mergeIntersect_go_toList]
  simp

/-- `ordArrayIntersect` maintains sortedness. -/
theorem ordArrayIntersect_sorted (arr1 arr2 : Array α)
    (hs₁ : arr1.toList.Pairwise (cmpLt (α := α)))
    (hs₂ : arr2.toList.Pairwise (cmpLt (α := α))) :
    (ordArrayIntersect arr1 arr2).toList.Pairwise (cmpLt (α := α)) := by
  rw [ordArrayIntersect_toList arr1 arr2]
  exact sortedIntersectNoDup_sorted arr1.toList arr2.toList hs₁ hs₂

@[inline] def ofOrdList (l : OrdList α) : OrdArray α :=
  ⟨l.val.toArray, by simp; exact l.property⟩

@[inline] def toOrdList (arr : OrdArray α) : OrdList α :=
  ⟨arr.val.toList, arr.property⟩

-- FIXME: Possibly use `Array.sortDedup` in the future?

/-- Build an `OrdArray` from an arbitrary list by sorting and removing duplicates. -/
@[inline] def ofList (l : List α) : OrdArray α :=
  ⟨(OrdList.ofList.inner l).toArray, by simp; exact (OrdList.ofList.inner_spec l).left⟩

/-- The empty `OrdArray`. -/
@[inline] def empty : OrdArray α := ⟨#[], by simp⟩

@[inline] def subarrays (l : OrdArray α) : List (OrdArray α) :=
  l.toOrdList.sublists.map ofOrdList

end Bridge

/-! ## Instances -/

section Instances
variable {α : Type u} [Ord α]

instance : Inhabited (OrdArray α) where
  default := ⟨#[], by simp⟩

instance [Repr α] : Repr (OrdArray α) where
  reprPrec s _ := Veil.ValueDisplay.setFormat s.val.toList

instance [Lean.ToJson α] : Lean.ToJson (OrdArray α) where
  toJson s := Veil.ValueDisplay.setJson Lean.toJson s.val

instance [Veil.Display α] : Veil.Display (OrdArray α) where
  display s := Veil.ValueDisplay.setJson Veil.Display.display s.val

/-! ### Enumeration -/

instance instEnumerationOrdArray [TransOrd α] [LawfulEqOrd α] [DecidableEq α] [Veil.Enumeration α]
    : Veil.Enumeration (OrdArray α) where
  allValues :=
    (OrdList.ofList (Veil.Enumeration.allValues (α := α))).sublists |>.map OrdArray.ofOrdList
  complete := by
    intro a
    exact List.mem_map.mpr ⟨a.toOrdList, Veil.Enumeration.complete _, by
      cases a; simp [ofOrdList, toOrdList]; rfl⟩

end Instances

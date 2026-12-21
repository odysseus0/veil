module

public import Veil.Core.Tools.ModelChecker.Concrete.Core
public import Veil.Core.Tools.ModelChecker.Concrete.FlatKeySet
public import Veil.Core.Tools.ModelChecker.Concrete.MapReduceLemmas
public import Veil.Util.ShardedMapUInt

@[expose] public section

namespace Veil.ModelChecker.Concrete.ParFrontier

open Veil

/-! # Array-Backed Locality-Preserving Parallel Frontier

Zero-copy balanced slicing of chunked `Array` frontiers, worker-side parallel shard bucketing,
multi-worker shard merging, and parallel locality-preserving compaction.
-/

/-! ## Chunked Frontier & Balanced Zero-Copy Slicing -/

/-- A contiguous slice `arr[start..stop)` of an `Array`, carrying its bounds proofs. -/
structure ArraySlice (α : Type) where
  arr : Array α
  start : Nat
  stop : Nat
  h_le : start ≤ stop
  h_stop : stop ≤ arr.size

/-- Spec-only list view of an `ArraySlice`. -/
def ArraySlice.toList (s : ArraySlice α) : List α :=
  (s.arr.toList.drop s.start).take (s.stop - s.start)

theorem ArraySlice.toList_full (arr : Array α) :
    (ArraySlice.mk arr 0 arr.size (Nat.zero_le _) (Nat.le_refl _)).toList = arr.toList := by
  simp [ArraySlice.toList, List.take_of_length_le]

theorem ArraySlice.toList_empty {s : ArraySlice α} (h : s.start = s.stop) :
    s.toList = [] := by
  simp [ArraySlice.toList, h]

theorem ArraySlice.toList_cons {s : ArraySlice α} (hlt : s.start < s.stop) :
    s.toList = s.arr[s.start]'(Nat.lt_of_lt_of_le hlt s.h_stop) ::
      (ArraySlice.mk s.arr (s.start + 1) s.stop hlt s.h_stop).toList := by
  unfold ArraySlice.toList
  have hlt_arr : s.start < s.arr.toList.length := by
    simpa [Array.length_toList] using Nat.lt_of_lt_of_le hlt s.h_stop
  have hdrop : s.arr.toList.drop s.start =
      s.arr.toList[s.start]'hlt_arr :: s.arr.toList.drop (s.start + 1) :=
    List.drop_eq_getElem_cons hlt_arr
  rw [hdrop]
  have hsub : s.stop - s.start = (s.stop - (s.start + 1)) + 1 := by omega
  rw [hsub, List.take_succ_cons]
  rfl

theorem ArraySlice.toList_append (arr : Array α) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ arr.size) :
    (ArraySlice.mk arr a b hab (Nat.le_trans hbc hc)).toList ++
    (ArraySlice.mk arr b c hbc hc).toList =
    (ArraySlice.mk arr a c (Nat.le_trans hab hbc) hc).toList := by
  unfold ArraySlice.toList
  have h1 : arr.toList.drop b = (arr.toList.drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_of_le hab]
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h1, h2, List.take_add]

/-- Spec-only flattening of a chunked `Array` frontier. -/
def flattenChunks (chunks : Array (Array α)) : List α :=
  chunks.toList.flatMap Array.toList

/-- Spec-only flattening of a list of `ArraySlice`s. -/
def flattenSlices (slices : List (ArraySlice α)) : List α :=
  slices.flatMap ArraySlice.toList

/-- Fast `O(N)` conversion of `chunks` to `List α` (used only once at search exit). -/
def chunksToList (chunks : Array (Array α)) : List α :=
  chunks.foldr (init := []) fun arr acc => arr.foldr List.cons acc

theorem chunksToList_eq_flattenChunks (chunks : Array (Array α)) :
    chunksToList chunks = flattenChunks chunks := by
  unfold chunksToList flattenChunks
  rw [← Array.foldr_toList]
  induction chunks.toList with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons, List.flatMap_cons, ih]
    rw [← Array.foldr_toList, List.foldr_cons_eq_append]
    simp

/-- Convert non-empty chunks into full-range `ArraySlice`s. -/
def chunksToSlices (chunks : Array (Array α)) : List (ArraySlice α) :=
  chunks.toList.filterMap fun arr =>
    if 0 < arr.size then some ⟨arr, 0, arr.size, Nat.zero_le _, Nat.le_refl _⟩ else none

theorem flattenSlices_chunksToSlices (chunks : Array (Array α)) :
    flattenSlices (chunksToSlices chunks) = flattenChunks chunks := by
  unfold flattenSlices chunksToSlices flattenChunks
  induction chunks.toList with
  | nil => rfl
  | cons arr rest ih =>
    by_cases h : 0 < arr.size
    · simp only [List.filterMap_cons, h, ↓reduceIte, List.flatMap_cons, ArraySlice.toList_full, ih]
    · simp only [List.filterMap_cons, h, ↓reduceIte, List.flatMap_cons, ih]
      have h0 : arr.size = 0 := by omega
      have hemp : arr.toList = [] := by
        rw [← List.length_eq_zero_iff, Array.length_toList]; exact h0
      rw [hemp, List.nil_append]

/-- Take at most `n` elements from the front of `rem`, returning `(taken, rest)` in `O(rem.length)`. -/
def takeFromSlices (n : Nat) (rem : List (ArraySlice α)) :
    List (ArraySlice α) × List (ArraySlice α) :=
  if n == 0 then ([], rem)
  else match rem with
  | [] => ([], [])
  | s :: rest =>
    let avail := s.stop - s.start
    if h : n < avail then
      let mid := s.start + n
      let left : ArraySlice α := ⟨s.arr, s.start, mid, Nat.le_add_right _ _, by have := s.h_stop; omega⟩
      let right : ArraySlice α := ⟨s.arr, mid, s.stop, by omega, s.h_stop⟩
      ([left], right :: rest)
    else
      let (taken, rem') := takeFromSlices (n - avail) rest
      (s :: taken, rem')

theorem takeFromSlices_flatten (n : Nat) (rem : List (ArraySlice α)) :
    flattenSlices (takeFromSlices n rem).1 ++ flattenSlices (takeFromSlices n rem).2 =
      flattenSlices rem := by
  induction rem generalizing n with
  | nil =>
    unfold takeFromSlices
    split <;> simp [flattenSlices]
  | cons s rest ih =>
    unfold takeFromSlices
    by_cases h0 : n == 0
    · simp [h0, flattenSlices]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : n < s.stop - s.start
      · simp only [hlt, ↓reduceDIte, flattenSlices, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [← List.append_assoc]
        congr 1
        exact ArraySlice.toList_append s.arr s.start (s.start + n) s.stop
          (Nat.le_add_right _ _) (by omega) s.h_stop
      · simp only [hlt, ↓reduceDIte, flattenSlices, List.flatMap_cons]
        rw [List.append_assoc]
        congr 1
        exact ih (n - (s.stop - s.start))

/-- Split `rem` into `numSplits` balanced contiguous slices without copying any elements. -/
def splitSlices (numSplits chunkSize numLarge : Nat) (rem : List (ArraySlice α)) :
    List (List (ArraySlice α)) :=
  match numSplits with
  | 0 => [rem]
  | 1 => [rem]
  | k + 2 =>
    let target := if numLarge > 0 then chunkSize + 1 else chunkSize
    let (hd, rem') := takeFromSlices target rem
    hd :: splitSlices (k + 1) chunkSize (numLarge - 1) rem'

theorem splitSlices_flatten (numSplits chunkSize numLarge : Nat) (rem : List (ArraySlice α)) :
    (splitSlices numSplits chunkSize numLarge rem).flatMap flattenSlices = flattenSlices rem := by
  induction numSplits generalizing numLarge rem with
  | zero => simp [splitSlices]
  | succ k ih =>
    cases k with
    | zero => simp [splitSlices]
    | succ k' =>
      simp only [splitSlices, List.flatMap_cons]
      rw [ih, takeFromSlices_flatten]

/-- Split a chunked frontier into `numSplits` balanced slices. -/
def sliceChunks (numSplits totalLen : Nat) (chunks : Array (Array α)) :
    List (List (ArraySlice α)) :=
  let n := max 1 numSplits
  let chunkSize := totalLen / n
  let numLarge := totalLen % n
  splitSlices n chunkSize numLarge (chunksToSlices chunks)

theorem sliceChunks_flatten (numSplits totalLen : Nat) (chunks : Array (Array α)) :
    (sliceChunks numSplits totalLen chunks).flatMap flattenSlices = flattenChunks chunks := by
  unfold sliceChunks
  rw [splitSlices_flatten, flattenSlices_chunksToSlices]

theorem sliceChunks_mem_iff (numSplits totalLen : Nat) (chunks : Array (Array α)) (x : α) :
    (∃ sl ∈ sliceChunks numSplits totalLen chunks, x ∈ flattenSlices sl) ↔ x ∈ flattenChunks chunks := by
  rw [← sliceChunks_flatten numSplits totalLen chunks, List.mem_flatMap]

/-! ## Worker-Side Parallel Shard Bucketing -/

section WorkerBucketing

variable {σ κ σₕ : Type} [fp : StateFingerprint σ σₕ] {numShards : PosUSize}

/-- Each bucket `s` holds the local indices in `items` whose fingerprint hashes to shard `s`. -/
def WorkerBucketsSpec (items : Array (MapReduceQueueItem σₕ σ κ))
    (buckets : VectorUSize (Array Nat) numShards) : Prop :=
  ∀ (s : USize) (hs : s < numShards) (j : Nat),
    j ∈ buckets.uget s hs ↔
      ∃ x, items[j]? = some x ∧ ShardedSetUInt.shardIdxOfUSize numShards x.fingerprint = s

/-- Bucket a worker's discovered items by shard index, running on the worker thread in parallel. -/
@[inline]
def bucketWorkerItems (numShards : PosUSize) (items : @& Array (MapReduceQueueItem σₕ σ κ)) :
    VectorUSize (Array Nat) numShards :=
  let perShard := items.size / numShards.val.toNat + 16
  let initBuckets : VectorUSize (Array Nat) numShards :=
    ⟨Array.ofFn (n := numShards.val.toNat) fun _ => Array.emptyWithCapacity perShard, by simp⟩
  Nat.fold items.size (init := initBuckets) fun i hi acc =>
    acc.umodifyViaHash (items[i]'hi).fingerprint (·.push i) numShards.property

private theorem bucketWorkerItems_loop_spec (items : Array (MapReduceQueueItem σₕ σ κ))
    (k : Nat) (hk : k ≤ items.size) :
    ∀ (s : USize) (hs : s < numShards) (j : Nat),
      let perShard := items.size / numShards.val.toNat + 16
      let initBuckets : VectorUSize (Array Nat) numShards :=
        ⟨Array.ofFn (n := numShards.val.toNat) fun _ => Array.emptyWithCapacity perShard, by simp⟩
      let res := Nat.fold k (init := initBuckets) fun i hi acc =>
        acc.umodifyViaHash (items[i]'(Nat.lt_of_lt_of_le hi hk)).fingerprint (·.push i) numShards.property
      j ∈ res.uget s hs ↔
        j < k ∧ ∃ x, items[j]? = some x ∧ ShardedSetUInt.shardIdxOfUSize numShards x.fingerprint = s := by
  induction k with
  | zero =>
    intro s hs j
    simp [Nat.fold_zero, VectorUSize.uget, Array.uget]
  | succ m ih =>
    intro s hs j
    have hm : m ≤ items.size := Nat.le_of_succ_le hk
    have hprev := ih hm s hs j
    dsimp only at hprev ⊢
    rw [Nat.fold_succ, VectorUSize.uget_umodifyViaHash]
    split
    · rename_i hshard
      rw [Array.mem_push, hprev]
      constructor
      · rintro (⟨hjm, hx⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt hjm, hx⟩
        · exact ⟨Nat.lt_succ_self _, items[j]'hk, Array.getElem?_eq_getElem hk, hshard⟩
      · rintro ⟨hj, x, hx, hxs⟩
        by_cases hjm : j < m
        · exact .inl ⟨hjm, x, hx, hxs⟩
        · have hjeq : j = m := by omega
          exact .inr hjeq
    · rename_i hne
      rw [hprev]
      constructor
      · rintro ⟨hjm, hx⟩
        exact ⟨Nat.lt_succ_of_lt hjm, hx⟩
      · rintro ⟨hj, x, hx, hxs⟩
        by_cases hjm : j < m
        · exact ⟨hjm, x, hx, hxs⟩
        · have hjm' : j = m := by omega
          subst hjm'
          rw [Array.getElem?_eq_getElem hk] at hx
          have hxm : x = items[j]'hk := (Option.some.inj hx).symm
          subst hxm
          exact absurd hxs hne

theorem bucketWorkerItems_spec (numShards : PosUSize) (items : Array (MapReduceQueueItem σₕ σ κ)) :
    WorkerBucketsSpec (numShards := numShards) items (bucketWorkerItems numShards items) := by
  intro s hs j
  have h := bucketWorkerItems_loop_spec (numShards := numShards) items items.size (Nat.le_refl _) s hs j
  dsimp only at h
  unfold bucketWorkerItems
  rw [h]
  constructor
  · exact fun ⟨_, hx⟩ => hx
  · rintro ⟨x, hx, hsx⟩
    have hj : j < items.size := by
      have := Array.getElem?_eq_some_iff.mp hx
      exact this.1
    exact ⟨hj, x, hx, hsx⟩

theorem WorkerBucketsSpec.lt_size {items : Array (MapReduceQueueItem σₕ σ κ)}
    {buckets : VectorUSize (Array Nat) numShards}
    (hb : WorkerBucketsSpec items buckets) (s : USize) (hs : s < numShards)
    (j : Nat) (hj : j ∈ buckets.uget s hs) : j < items.size := by
  obtain ⟨_, hx, _⟩ := (hb s hs j).mp hj
  exact (Array.getElem?_eq_some_iff.mp hx).1

end WorkerBucketing

/-! ## Parallel Compaction of Kept Worker Items -/

section WorkerCompaction

/-- Set `marks[i] = 1` for every kept index `i` across all shards for a single worker. -/
@[inline]
def markWorkerKept (n : Nat) (keptFromShards : Array (Array Nat))
    (h_lt : ∀ ks ∈ keptFromShards, ∀ i ∈ ks, i < n) :
    { marks : ByteArray // marks.size = n } :=
  keptFromShards.attach.foldl
    (init := ⟨ByteArray.ofFn (n := n) fun _ => (0 : UInt8), ByteArray.size_ofFn _⟩)
    fun marks ⟨ks, hks⟩ =>
      ks.attach.foldl (init := marks) fun ⟨m, hm⟩ ⟨i, hi⟩ =>
        have hlt : i < m.size := hm ▸ h_lt ks hks i hi
        ⟨m.set i (1 : UInt8) hlt, Eq.trans (ByteArray.size_set _ ⟨i, hlt⟩ _) hm⟩

theorem markWorkerKept_spec (n : Nat) (keptFromShards : Array (Array Nat))
    (h_lt : ∀ ks ∈ keptFromShards, ∀ i ∈ ks, i < n) (j : Nat) (hj : j < n) :
    let m := markWorkerKept n keptFromShards h_lt
    m.val.get j (m.property.symm ▸ hj) = (1 : UInt8) ↔ ∃ ks ∈ keptFromShards.toList, j ∈ ks := by
  classical
  have hgen : ∀ (init : { marks : ByteArray // marks.size = n })
      (l : List { ks : Array Nat // ks ∈ keptFromShards }),
      (l.foldl (init := init) fun marks ⟨ks, hks⟩ =>
        ks.attach.foldl (init := marks) fun ⟨m, hm⟩ ⟨i, hi⟩ =>
          have hlt : i < m.size := hm ▸ h_lt ks hks i hi
          ⟨m.set i (1 : UInt8) hlt, Eq.trans (ByteArray.size_set _ ⟨i, hlt⟩ _) hm⟩).val.data[j]? =
      if ∃ x ∈ l, j ∈ x.val then some (1 : UInt8) else init.val.data[j]? := by
    intro init l
    rw [List.foldl_eq_foldr_reverse]
    simp only [← List.mem_reverse (as := l)]
    generalize l.reverse = buckets
    induction buckets with
    | nil => simp
    | cons x buckets ih =>
      rcases x with ⟨ks, hks⟩
      simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
      have hmem : j ∈ ks ↔ ∃ i ∈ ks.attach.toList.reverse, i.val = j := by simp
      rw [← Array.foldl_toList, List.foldl_eq_foldr_reverse]
      simp only [hmem]
      generalize ks.attach.toList.reverse = indices
      induction indices with
      | nil => simpa using ih
      | cons i indices ih' =>
        simp only [List.foldr_cons, ByteArray.data_set, Array.getElem?_set,
          List.mem_cons, exists_eq_or_imp]
        rw [ih']
        grind only
  have hspec := hgen ⟨ByteArray.ofFn (n := n) fun _ => (0 : UInt8), ByteArray.size_ofFn _⟩
    keptFromShards.attach.toList
  have hfold : markWorkerKept n keptFromShards h_lt =
      keptFromShards.attach.toList.foldl
        (init := ⟨ByteArray.ofFn (n := n) fun _ => (0 : UInt8), ByteArray.size_ofFn _⟩)
        (fun marks ⟨ks, hks⟩ =>
          ks.attach.foldl (init := marks) fun ⟨m, hm⟩ ⟨i, hi⟩ =>
            have hlt : i < m.size := hm ▸ h_lt ks hks i hi
            ⟨m.set i (1 : UInt8) hlt, Eq.trans (ByteArray.size_set _ ⟨i, hlt⟩ _) hm⟩) := by
    unfold markWorkerKept
    rw [← Array.foldl_toList]
  rw [← hfold] at hspec
  have hget : (markWorkerKept n keptFromShards h_lt).val.data[j]? =
      some ((markWorkerKept n keptFromShards h_lt).val.get j ((markWorkerKept n keptFromShards h_lt).property.symm ▸ hj)) := by
    rw [Array.getElem?_eq_getElem (by rw [ByteArray.size_data, (markWorkerKept n keptFromShards h_lt).property]; exact hj)]
    rfl
  rw [hget] at hspec
  have hinit : (ByteArray.ofFn (n := n) fun _ => (0 : UInt8)).data[j]? = some (0 : UInt8) := by
    rw [Array.getElem?_eq_getElem (by rw [ByteArray.size_data, ByteArray.size_ofFn]; exact hj)]
    simp
  rw [hinit] at hspec
  have hex : (∃ x ∈ keptFromShards.attach.toList, j ∈ x.val) ↔ ∃ ks ∈ keptFromShards.toList, j ∈ ks := by
    simp
  simp only [hex] at hspec
  dsimp only
  split at hspec
  · rename_i h
    have h1 := Option.some.inj hspec
    exact ⟨fun _ => h, fun _ => h1⟩
  · rename_i h
    have h0 := Option.some.inj hspec
    exact ⟨fun heq => by rw [heq] at h0; exact absurd h0 (by decide), fun h' => absurd h' h⟩

/-- Compact a single worker's items in forward locality order, keeping only indices present in
`keptFromShards`. Includes zero-copy fast paths when 0 or all items are kept. -/
def compactWorkerItems {α : Type} (items : Array α)
    (keptFromShards : Array (Array Nat))
    (h_lt : ∀ ks ∈ keptFromShards, ∀ i ∈ ks, i < items.size) : Array α :=
  if items.isEmpty then #[]
  else
    let totalKept := keptFromShards.foldl (init := 0) fun acc ks => acc + ks.size
    if totalKept == 0 then #[]
    else if totalKept == items.size then items
    else
      let marks := markWorkerKept items.size keptFromShards h_lt
      Nat.fold items.size (init := Array.emptyWithCapacity totalKept) fun i hi acc =>
        if marks.val.get i (marks.property.symm ▸ hi) == (1 : UInt8) then
          acc.push (items[i]'hi)
        else acc

private theorem foldl_add_size_eq_flatMap_length (keptFromShards : Array (Array Nat)) :
    keptFromShards.foldl (init := 0) (fun acc ks => acc + ks.size) =
      (keptFromShards.toList.flatMap Array.toList).length := by
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List (Array Nat)) (init : Nat),
      l.foldl (init := init) (fun acc ks => acc + ks.size) =
        init + (l.flatMap Array.toList).length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons ks rest ih =>
      intro init
      simp only [List.foldl_cons, List.flatMap_cons, List.length_append, Array.length_toList, ih]
      omega
  simpa using hgen keptFromShards.toList 0

private theorem nat_fold_push_filter {α : Type} (items : Array α)
    (p : Fin items.size → Bool) (init : Array α) (k : Nat) (hk : k ≤ items.size) :
    (Nat.fold k (init := init) fun i hi acc =>
      if p ⟨i, Nat.lt_of_lt_of_le hi hk⟩ then acc.push (items[i]'(Nat.lt_of_lt_of_le hi hk)) else acc).toList =
      init.toList ++ ((List.finRange items.size).take k |>.filter p |>.map (items[·])) := by
  induction k with
  | zero => simp [Nat.fold_zero]
  | succ m ih =>
    have hm : m ≤ items.size := Nat.le_of_succ_le hk
    simp only [Nat.fold_succ]
    have htake : (List.finRange items.size).take (m + 1) =
        (List.finRange items.size).take m ++ [⟨m, hk⟩] := by
      have hlen : m < (List.finRange items.size).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    rw [htake, List.filter_append, List.map_append, ← List.append_assoc]
    split
    · rename_i hp
      rw [Array.toList_push, ih hm]
      simp [hp]
    · rename_i hp
      rw [ih hm]
      simp [hp]

/-- Spec-only helper: map a flat list of bounded indices into items. -/
def indicesToItems {α : Type} (items : Array α) (keptFromShards : Array (Array Nat))
    (h_lt : ∀ ks ∈ keptFromShards, ∀ i ∈ ks, i < items.size) : List α :=
  (keptFromShards.toList.flatMap Array.toList).pmap (fun i h => items[i]'h) (fun i hi => by
    obtain ⟨ks, hks, hiks⟩ := List.mem_flatMap.mp hi
    exact h_lt ks (Array.mem_toList_iff.mp hks) i (Array.mem_toList_iff.mp hiks))

theorem compactWorkerItems_perm {α : Type} (items : Array α)
    (keptFromShards : Array (Array Nat))
    (h_lt : ∀ ks ∈ keptFromShards, ∀ i ∈ ks, i < items.size)
    (h_nd : (keptFromShards.toList.flatMap Array.toList).Nodup) :
    (compactWorkerItems items keptFromShards h_lt).toList.Perm
      (indicesToItems items keptFromShards h_lt) := by
  unfold compactWorkerItems indicesToItems
  set flat := keptFromShards.toList.flatMap Array.toList with hflat_def
  have hflat_lt : ∀ i ∈ flat, i < items.size := by
    intro i hi
    obtain ⟨ks, hks, hiks⟩ := List.mem_flatMap.mp hi
    exact h_lt ks (Array.mem_toList_iff.mp hks) i (Array.mem_toList_iff.mp hiks)
  have hpmap : flat.pmap (fun i h => items[i]'h) hflat_lt =
      (flat.pmap (fun i h => (⟨i, h⟩ : Fin items.size)) hflat_lt).map (items[·]) := by
    rw [List.map_pmap]
    rfl
  rw [hpmap]
  set fins : List (Fin items.size) := flat.pmap (fun i h => ⟨i, h⟩) hflat_lt
  have hfins_mem : ∀ j : Fin items.size, j ∈ fins ↔ j.val ∈ flat := by
    intro j; simp [fins, List.mem_pmap, Fin.ext_iff]
  have hfins_nd : fins.Nodup := by
    have hmap : fins.map Fin.val = flat := by simp [fins, List.map_pmap]
    rw [← hmap] at h_nd
    exact List.Pairwise.of_map _ (fun a b h hab => h (congrArg Fin.val hab)) h_nd
  have hfins_len : fins.length = flat.length := List.length_pmap
  have htotal : keptFromShards.foldl (init := 0) (fun acc ks => acc + ks.size) = flat.length :=
    foldl_add_size_eq_flatMap_length keptFromShards
  by_cases hemp : items.isEmpty
  · simp only [hemp, ↓reduceIte, Array.toList_empty]
    have hsz0 : items.size = 0 := by simpa [Array.isEmpty_iff] using hemp
    have hnil : fins = [] := by
      cases h : fins with
      | nil => rfl
      | cons j _ => exact absurd j.isLt (by omega)
    simp [hnil]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : (keptFromShards.foldl (init := 0) fun acc ks => acc + ks.size) == 0
    · simp only [hzero, ↓reduceIte, Array.toList_empty]
      have hlen0 : flat.length = 0 := by rw [← htotal]; exact beq_iff_eq.mp hzero
      have hnil : fins = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hnil]
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : (keptFromShards.foldl (init := 0) fun acc ks => acc + ks.size) == items.size
      · simp only [hall, ↓reduceIte]
        have hlen : fins.length = items.size := by rw [hfins_len, ← htotal]; exact beq_iff_eq.mp hall
        have hitems_eq : items.toList = (List.finRange items.size).map (items[·]) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp
        rw [hitems_eq]
        apply List.Perm.map
        -- Both `List.finRange items.size` and `fins` are Nodup lists of `Fin items.size` of equal length.
        rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _) hfins_nd]
        intro j
        constructor
        · intro _
          by_contra hnot
          have hsub : ∀ x ∈ fins, x ∈ (List.finRange items.size).erase j := fun x hx =>
            (List.mem_erase_of_ne (fun heq => by subst heq; exact hnot hx)).mpr (List.mem_finRange x)
          have hle := List.Subperm.length_le (List.subperm_of_subset hfins_nd hsub)
          rw [List.length_erase_of_mem (List.mem_finRange j), List.length_finRange] at hle
          have hpos : 0 < items.size := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          omega
        · intro _; exact List.mem_finRange j
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        have hfold := nat_fold_push_filter items
          (fun j => (markWorkerKept items.size keptFromShards h_lt).val.get j.val
            ((markWorkerKept items.size keptFromShards h_lt).property.symm ▸ j.isLt) == (1 : UInt8))
          (Array.emptyWithCapacity (keptFromShards.foldl (init := 0) fun acc ks => acc + ks.size))
          items.size (Nat.le_refl _)
        have htake_all : (List.finRange items.size).take items.size = List.finRange items.size :=
          List.take_of_length_le (by simp)
        have hemp_init : (Array.emptyWithCapacity (α := α) (keptFromShards.foldl (init := 0) fun acc ks => acc + ks.size)).toList = [] := by
          simp
        rw [hemp_init, List.nil_append, htake_all] at hfold
        rw [hfold]
        apply List.Perm.map
        rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hfins_nd]
        intro j
        rw [List.mem_filter, hfins_mem]
        simp only [List.mem_finRange, true_and, beq_iff_eq]
        have hmk := markWorkerKept_spec items.size keptFromShards h_lt j.val j.isLt
        dsimp only at hmk
        rw [hmk]
        simp [flat, List.mem_flatMap]

end WorkerCompaction

/-! ## Multi-Worker Shard Merge -/

section WorkerShardMerge

variable {σ κ σₕ : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] [MapShard σₕ (LogEntry σₕ κ) Shard]

/-- Count a kept item as a distinct state using `LabelTable.inc` (no closure allocation). -/
@[inline]
def countDistinctInc (e : LogEntry σₕ κ) (distinctStates : T Nat) : T Nat :=
  match e with
  | .step _ label _ => LabelTable.inc label distinctStates
  | .init _ => distinctStates

/-- Result of merging a single worker's bucket for one shard. -/
structure OneWorkerMerge (Shard : Type) (T : Type → Type) (n : Nat) where
  kept : Array Nat
  h_lt : ∀ i ∈ kept, i < n
  shard : Shard
  distinctStates : T Nat

/-- Spec-only list of items for a bounded index array. -/
def boundedIdxsToList {α : Type} (items : Array α) (idxs : Array Nat)
    (h_lt : ∀ i ∈ idxs, i < items.size) : List α :=
  idxs.toList.pmap (fun i h => items[i]'h) (fun i hi => h_lt i (Array.mem_toList_iff.mp hi))

theorem boundedIdxsToList_push {α : Type} (items : Array α) (idxs : Array Nat)
    (h_lt : ∀ i ∈ idxs, i < items.size) (x : Nat) (hx : x < items.size) :
    boundedIdxsToList items (idxs.push x)
      (fun j hj => (Array.mem_push.mp hj).elim (h_lt j) (· ▸ hx)) =
    boundedIdxsToList items idxs h_lt ++ [items[x]'hx] := by
  unfold boundedIdxsToList
  simp [Array.toList_push, List.pmap_append]

/-- Merge one worker's local-index bucket into `shard`. -/
@[inline]
def mergeOneWorkerBucket (items : @& Array (MapReduceQueueItem σₕ σ κ))
    (idxs : @& Array Nat) (h_lt : ∀ i ∈ idxs, i < items.size)
    (shard : Shard) (distinctStates : T Nat) :
    OneWorkerMerge Shard T items.size :=
  idxs.attach.foldl
    (init := ⟨Array.emptyWithCapacity idxs.size, by simp, shard, distinctStates⟩)
    fun acc ⟨i, hi⟩ =>
      have hlt := h_lt i hi
      let x := items[i]'hlt
      if KeyShard.contains acc.shard x.fingerprint then acc
      else
        ⟨acc.kept.push i,
         fun j hj => (Array.mem_push.mp hj).elim (acc.h_lt j) (· ▸ hlt),
         MapShard.insert acc.shard x.fingerprint x.entry,
         countDistinctInc x.entry acc.distinctStates⟩

theorem mergeOneWorkerBucket_description (items : Array (MapReduceQueueItem σₕ σ κ))
    (idxs : Array Nat) (h_lt : ∀ i ∈ idxs, i < items.size)
    (shard : Shard) (distinctStates : T Nat) :
    DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := fun m : OneWorkerMerge Shard T items.size => (boundedIdxsToList items m.kept m.h_lt).reverse)
      (look := fun m k => MapShard.get? m.shard k)
      (boundedIdxsToList items idxs h_lt)
      ⟨Array.emptyWithCapacity idxs.size, by simp, shard, distinctStates⟩
      (mergeOneWorkerBucket items idxs h_lt shard distinctStates) := by
  have hmap : boundedIdxsToList items idxs h_lt =
      idxs.attach.toList.map (fun ⟨i, hi⟩ => items[i]'(h_lt i hi)) := by
    unfold boundedIdxsToList
    rw [Array.toList_attach, List.map_attachWith_eq_pmap]
    apply List.pmap_congr_left
    intros; rfl
  rw [hmap]
  apply DedupFoldDescriptionWithAcc.map
  unfold mergeOneWorkerBucket
  rw [← Array.foldl_toList]
  apply DedupFoldDescriptionWithAcc.of_foldl <;> intro acc ⟨i, hi⟩ h
  · simp [← MapShard.mem_iff_isSome_get?] at h
    open Classical in simp [KeyShard.contains_iff_mem, h]
  · have hc : KeyShard.contains acc.shard (items[i]'(h_lt i hi)).fingerprint = false := by
      rw [Bool.eq_false_iff, ne_eq, KeyShard.contains_iff_mem, MapShard.mem_iff_isSome_get? (β := LogEntry σₕ κ)]
      simp only [Function.comp_apply] at h; simp [h]
    simp only [hc, Bool.false_eq_true, ite_false, Function.comp_apply, id, MapShard.get?_insert, implies_true, and_true]
    rw [boundedIdxsToList_push, List.reverse_append]
    rfl

/-- Result of merging all workers' buckets for one shard. -/
structure WorkerShardMerge (Shard : Type) (T : Type → Type) (itemSizes : Array Nat) where
  keptPerWorker : Array (Array Nat)
  h_sz : keptPerWorker.size = itemSizes.size
  h_lt : ∀ (w : Nat) (hw : w < keptPerWorker.size), ∀ i ∈ keptPerWorker[w], i < itemSizes[w]'(h_sz ▸ hw)
  shard : Shard
  distinctStates : T Nat

/-- Spec-only list of items referenced by a per-worker array of local index arrays. -/
def workerBucketsToItems {α : Type} (allItems : Array (Array α))
    (buckets : Array (Array Nat)) (h_sz : buckets.size = allItems.size)
    (h_lt : ∀ (w : Nat) (hw : w < buckets.size), ∀ i ∈ buckets[w], i < (allItems[w]'(h_sz ▸ hw)).size) :
    List α :=
  (List.finRange buckets.size).flatMap fun w =>
    boundedIdxsToList (allItems[w.val]'(h_sz ▸ w.isLt)) (buckets[w.val]'w.isLt) (h_lt w.val w.isLt)

/-- Spec-only list of kept items across all workers for one shard, in reverse order. -/
def WorkerShardMerge.keptItems {α : Type} (allItems : Array (Array α))
    (m : WorkerShardMerge Shard T (allItems.map Array.size)) : List α :=
  (workerBucketsToItems allItems m.keptPerWorker (by simpa using m.h_sz)
    (fun w hw i hi => by simpa using m.h_lt w hw i hi)).reverse

private theorem dedupFold_trans {α β γ δ κ' : Type} [BEq κ']
    {key : α → κ'} {val : α → β} {proj : α → γ}
    {lst : δ → List γ} {look : δ → κ' → Option β}
    {l₁ l₂ : List α} {a₀ a₁ a₂ : δ}
    (h1 : DedupFoldDescriptionWithAcc key val proj lst look l₁ a₀ a₁)
    (h2 : DedupFoldDescriptionWithAcc key val proj lst look l₂ a₁ a₂) :
    DedupFoldDescriptionWithAcc key val proj lst look (l₁ ++ l₂) a₀ a₂ := by
  obtain ⟨pfx1, hlst1, hnd1, hcov1, hin1, hcont1⟩ := h1
  obtain ⟨pfx2, hlst2, hnd2, hcov2, hin2, hcont2⟩ := h2
  refine ⟨pfx2 ++ pfx1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlst2, hlst1, List.map_append, List.append_assoc]
  · rw [List.map_append, List.nodup_append]
    refine ⟨hnd2, hnd1, ?_⟩
    intro k hk2 k' hk1 heq
    subst heq
    obtain ⟨a, ha2, rfl⟩ := List.mem_map.mp hk2
    obtain ⟨b, hb1, hkb⟩ := List.mem_map.mp hk1
    have hnone := (hin2 a ha2).2
    have hsome : look a₁ (key a) = some (val b) :=
      (hcont1 (key a) (val b)).mpr (.inr (List.mem_map.mpr ⟨b, hb1, by simp [hkb]⟩))
    rw [hnone] at hsome
    cases hsome
  · intro a ha hnone0
    rw [List.map_append, List.mem_append]
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact .inr (hcov1 a ha1 hnone0)
    · by_cases h1k : look a₁ (key a) = none
      · exact .inl (hcov2 a ha2 h1k)
      · cases hlk : look a₁ (key a) with
        | none => exact absurd hlk h1k
        | some v =>
          rcases (hcont1 (key a) v).mp hlk with h0 | hm1
          · rw [hnone0] at h0; cases h0
          · obtain ⟨b, hb1, hkb⟩ := List.mem_map.mp hm1
            have hk : key b = key a := congrArg Prod.fst hkb
            exact .inr (List.mem_map.mpr ⟨b, hb1, hk⟩)
  · intro a ha
    rcases List.mem_append.mp ha with ha2 | ha1
    · obtain ⟨hl2, hnone1⟩ := hin2 a ha2
      refine ⟨List.mem_append_right _ hl2, ?_⟩
      cases hlk : look a₀ (key a) with
      | none => rfl
      | some v =>
        have h1v := (hcont1 (key a) v).mpr (.inl hlk)
        rw [hnone1] at h1v; cases h1v
    · obtain ⟨hl1, hnone0⟩ := hin1 a ha1
      exact ⟨List.mem_append_left _ hl1, hnone0⟩
  · intro k v
    rw [hcont2, hcont1, List.map_append, List.mem_append]
    grind

/-- Merge all workers' buckets for a single shard in one pass, returning the updated shard,
distinct-state counts, and per-worker arrays of kept local indices. -/
@[inline]
def mergeShardWorkers
    (allItems : @& Array (Array (MapReduceQueueItem σₕ σ κ)))
    (workerBuckets : @& Array (Array Nat))
    (h_sz : workerBuckets.size = allItems.size)
    (h_lt : ∀ (w : Nat) (hw : w < workerBuckets.size), ∀ i ∈ workerBuckets[w], i < (allItems[w]'(h_sz ▸ hw)).size)
    (shard : Shard) :
    WorkerShardMerge Shard T (allItems.map Array.size) :=
  let rec go (w : Nat) (hw : w ≤ workerBuckets.size)
      (keptAcc : Array (Array Nat)) (hacc_sz : keptAcc.size = w)
      (hacc_lt : ∀ (j : Nat) (hj : j < keptAcc.size), ∀ i ∈ keptAcc[j], i < (allItems[j]'(by omega)).size)
      (sh : Shard) (dist : T Nat) :
      WorkerShardMerge Shard T (allItems.map Array.size) :=
    if hlt : w < workerBuckets.size then
      let itemsW := allItems[w]'(h_sz ▸ hlt)
      let bW := workerBuckets[w]'hlt
      let res := mergeOneWorkerBucket itemsW bW (h_lt w hlt) sh dist
      go (w + 1) hlt (keptAcc.push res.kept) (by simp [hacc_sz])
        (fun j hj i hi => by
          rw [Array.getElem_push] at hi
          split at hi
          · exact hacc_lt j ‹_› i hi
          · rename_i hge
            have hjw : j = w := by simp at hj; omega
            subst hjw
            exact res.h_lt i hi)
        res.shard res.distinctStates
    else
      ⟨keptAcc, by simp; omega,
       fun j hj i hi => by simpa using hacc_lt j hj i hi, sh, dist⟩
  termination_by workerBuckets.size - w
  go 0 (Nat.zero_le _) (Array.emptyWithCapacity workerBuckets.size) (by simp)
    (fun j hj => by simp at hj) shard (LabelTable.replicate (κ := κ) 0)

/-- Spec-only prefix of `workerBucketsToItems` from worker `w` onwards. -/
private def workerBucketsSuffix {α : Type} (allItems : Array (Array α))
    (buckets : Array (Array Nat)) (h_sz : buckets.size = allItems.size)
    (h_lt : ∀ (w : Nat) (hw : w < buckets.size), ∀ i ∈ buckets[w], i < (allItems[w]'(h_sz ▸ hw)).size)
    (w : Nat) : List α :=
  ((List.finRange buckets.size).drop w).flatMap fun j =>
    boundedIdxsToList (allItems[j.val]'(h_sz ▸ j.isLt)) (buckets[j.val]'j.isLt) (h_lt j.val j.isLt)

private def prefixKeptItems {α : Type} (allItems : Array (Array α))
    (keptAcc : Array (Array Nat)) (hacc_le : keptAcc.size ≤ allItems.size)
    (hacc_lt : ∀ (j : Nat) (hj : j < keptAcc.size), ∀ i ∈ keptAcc[j], i < (allItems[j]'(Nat.lt_of_lt_of_le hj hacc_le)).size) :
    List α :=
  ((List.finRange keptAcc.size).flatMap fun j =>
    boundedIdxsToList (allItems[j.val]'(Nat.lt_of_lt_of_le j.isLt hacc_le)) (keptAcc[j.val]'j.isLt) (hacc_lt j.val j.isLt)).reverse

private theorem prefixKeptItems_push {α : Type} (allItems : Array (Array α))
    (keptAcc : Array (Array Nat)) (hacc_lt_sz : keptAcc.size < allItems.size)
    (hacc_lt : ∀ (j : Nat) (hj : j < keptAcc.size), ∀ i ∈ keptAcc[j], i < (allItems[j]'(Nat.lt_trans hj hacc_lt_sz)).size)
    (newKept : Array Nat) (hnew_lt : ∀ i ∈ newKept, i < (allItems[keptAcc.size]'hacc_lt_sz).size)
    (hacc_lt' : ∀ (j : Nat) (hj : j < (keptAcc.push newKept).size),
      ∀ i ∈ (keptAcc.push newKept)[j], i < (allItems[j]'(Nat.lt_of_lt_of_le hj (by simp; omega))).size) :
    prefixKeptItems allItems (keptAcc.push newKept) (by simp; omega) hacc_lt' =
      (boundedIdxsToList (allItems[keptAcc.size]'hacc_lt_sz) newKept hnew_lt).reverse ++
      prefixKeptItems allItems keptAcc (Nat.le_of_lt hacc_lt_sz) hacc_lt := by
  unfold prefixKeptItems
  rw [← List.reverse_append]
  congr 1
  have hsz : (keptAcc.push newKept).size = keptAcc.size + 1 := Array.size_push ..
  have hfr : List.finRange (keptAcc.size + 1) =
      (List.finRange keptAcc.size).map Fin.castSucc ++ [Fin.last keptAcc.size] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_finRange] at hi1
      by_cases h : i < keptAcc.size
      · rw [List.getElem_append_left (by simp [h])]
        simp
      · have heq : i = keptAcc.size := by omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp [Fin.ext_iff]
  have heq_flat : ∀ (n : Nat) (hn : n = (keptAcc.push newKept).size)
      (f : Fin n → List α) (g : Fin (keptAcc.push newKept).size → List α),
      (∀ i : Fin n, f i = g ⟨i.val, hn ▸ i.isLt⟩) →
      (List.finRange n).flatMap f = (List.finRange (keptAcc.push newKept).size).flatMap g := by
    intro n hn f g hfg
    subst hn
    congr 1
    funext i
    exact hfg i
  rw [← heq_flat (keptAcc.size + 1) hsz.symm
    (fun j => boundedIdxsToList (allItems[j.val]'(by omega)) ((keptAcc.push newKept)[j.val]'(hsz.symm ▸ j.isLt))
      (hacc_lt' j.val (hsz.symm ▸ j.isLt)))
    _ (fun _ => rfl)]
  rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
  congr 1
  · congr 1
    funext j
    simp only [Fin.val_castSucc]
    unfold boundedIdxsToList
    have hget : (keptAcc.push newKept)[j.val]'(by simp; omega) = keptAcc[j.val]'j.isLt :=
      Array.getElem_push_lt j.isLt
    generalize_proofs hp1 hp2
    simp only [hget]
  · simp only [Fin.val_last]
    unfold boundedIdxsToList
    have hget : (keptAcc.push newKept)[keptAcc.size]'(by simp) = newKept := Array.getElem_push_eq ..
    generalize_proofs hp1 hp2
    simp only [hget]

private theorem mergeShardWorkers_go_description
    (allItems : Array (Array (MapReduceQueueItem σₕ σ κ)))
    (workerBuckets : Array (Array Nat))
    (h_sz : workerBuckets.size = allItems.size)
    (h_lt : ∀ (w : Nat) (hw : w < workerBuckets.size), ∀ i ∈ workerBuckets[w], i < (allItems[w]'(h_sz ▸ hw)).size)
    (w : Nat) (hw : w ≤ workerBuckets.size)
    (keptAcc : Array (Array Nat)) (hacc_sz : keptAcc.size = w)
    (hacc_lt : ∀ (j : Nat) (hj : j < keptAcc.size), ∀ i ∈ keptAcc[j], i < (allItems[j]'(by omega)).size)
    (sh : Shard) (dist : T Nat) :
    let res := mergeShardWorkers.go allItems workerBuckets h_sz h_lt w hw keptAcc hacc_sz hacc_lt sh dist
    DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := fun p : List (MapReduceQueueItem σₕ σ κ) × Shard => p.1)
      (look := fun p k => MapShard.get? p.2 k)
      (workerBucketsSuffix allItems workerBuckets h_sz h_lt w)
      (prefixKeptItems allItems keptAcc (by omega) hacc_lt, sh)
      (res.keptItems allItems, res.shard) := by
  induction hn : workerBuckets.size - w generalizing w keptAcc sh dist with
  | zero =>
    have hge : ¬ w < workerBuckets.size := by omega
    unfold mergeShardWorkers.go
    simp only [hge, ↓reduceDIte]
    have hdrop : (List.finRange workerBuckets.size).drop w = [] := by
      rw [List.drop_eq_nil_iff, List.length_finRange]; omega
    have hsuf : workerBucketsSuffix allItems workerBuckets h_sz h_lt w = [] := by
      unfold workerBucketsSuffix; rw [hdrop]; rfl
    rw [hsuf]
    refine ⟨[], ?_, by simp, by simp, by simp, by simp⟩
    simp only [List.map_nil, List.nil_append]
    unfold WorkerShardMerge.keptItems workerBucketsToItems prefixKeptItems
    rfl
  | succ rem ih =>
    have hlt : w < workerBuckets.size := by omega
    unfold mergeShardWorkers.go
    simp only [hlt, ↓reduceDIte]
    have hdrop : (List.finRange workerBuckets.size).drop w =
        ⟨w, hlt⟩ :: (List.finRange workerBuckets.size).drop (w + 1) := by
      have hlen : w < (List.finRange workerBuckets.size).length := by simp [hlt]
      have h := List.drop_eq_getElem_cons hlen
      simpa using h
    have hsuf : workerBucketsSuffix allItems workerBuckets h_sz h_lt w =
        boundedIdxsToList (allItems[w]'(h_sz ▸ hlt)) (workerBuckets[w]'hlt) (h_lt w hlt) ++
        workerBucketsSuffix allItems workerBuckets h_sz h_lt (w + 1) := by
      unfold workerBucketsSuffix
      rw [hdrop, List.flatMap_cons]
    rw [hsuf]
    set res1 := mergeOneWorkerBucket (allItems[w]'(h_sz ▸ hlt)) (workerBuckets[w]'hlt) (h_lt w hlt) sh dist
    have hstep1 := mergeOneWorkerBucket_description (allItems[w]'(h_sz ▸ hlt)) (workerBuckets[w]'hlt) (h_lt w hlt) sh dist
    have hstep1' : DedupFoldDescriptionWithAcc
        (key := MapReduceQueueItem.fingerprint)
        (val := MapReduceQueueItem.entry)
        (proj := id)
        (lst := fun p : List (MapReduceQueueItem σₕ σ κ) × Shard => p.1)
        (look := fun p k => MapShard.get? p.2 k)
        (boundedIdxsToList (allItems[w]'(h_sz ▸ hlt)) (workerBuckets[w]'hlt) (h_lt w hlt))
        (prefixKeptItems allItems keptAcc (by omega) hacc_lt, sh)
        (prefixKeptItems allItems (keptAcc.push res1.kept) (by simp [hacc_sz]; omega)
          (fun j hj i hi => by
            rw [Array.getElem_push] at hi
            split at hi
            · exact hacc_lt j ‹_› i hi
            · rename_i hge
              have hjw : j = w := by simp at hj; omega
              subst hjw
              exact res1.h_lt i hi), res1.shard) := by
      obtain ⟨pfx, hlst, hnd, hcov, hin, hcont⟩ := hstep1
      have hpush := prefixKeptItems_push allItems keptAcc (by omega) hacc_lt res1.kept
        (by simpa [hacc_sz] using res1.h_lt)
        (fun j hj i hi => by
          rw [Array.getElem_push] at hi
          split at hi
          · exact hacc_lt j ‹_› i hi
          · rename_i hge
            have hjw : j = w := by simp at hj; omega
            subst hjw
            exact res1.h_lt i hi)
      have hemp : (boundedIdxsToList (allItems[w]'(h_sz ▸ hlt)) (Array.emptyWithCapacity (workerBuckets[w]'hlt).size) (by simp)).reverse = [] := by
        simp [boundedIdxsToList]
      simp only [List.map_id, hemp, List.append_nil] at hlst
      refine ⟨pfx, ?_, hnd, hcov, hin, hcont⟩
      dsimp only
      rw [hpush, List.map_id]
      congr 1
      have hheq : boundedIdxsToList (allItems[keptAcc.size]'(by omega)) res1.kept (by simpa [hacc_sz] using res1.h_lt) =
          boundedIdxsToList (allItems[w]'(h_sz ▸ hlt)) res1.kept res1.h_lt := by
        subst hacc_sz; rfl
      rw [hheq, ← hlst]
    have hstep2 := ih (w + 1) hlt (keptAcc.push res1.kept) (by simp [hacc_sz])
      (fun j hj i hi => by
        rw [Array.getElem_push] at hi
        split at hi
        · exact hacc_lt j ‹_› i hi
        · rename_i hge
          have hjw : j = w := by simp at hj; omega
          subst hjw
          exact res1.h_lt i hi)
      res1.shard res1.distinctStates (by omega)
    exact dedupFold_trans hstep1' hstep2

/-- Merging all workers' buckets into a shard is a deduplicating fold over the concatenated
per-worker bucket items. -/
theorem mergeShardWorkers_description
    (allItems : Array (Array (MapReduceQueueItem σₕ σ κ)))
    (workerBuckets : Array (Array Nat))
    (h_sz : workerBuckets.size = allItems.size)
    (h_lt : ∀ (w : Nat) (hw : w < workerBuckets.size), ∀ i ∈ workerBuckets[w], i < (allItems[w]'(h_sz ▸ hw)).size)
    (shard : Shard) :
    let res := mergeShardWorkers allItems workerBuckets h_sz h_lt shard
    DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := fun p : List (MapReduceQueueItem σₕ σ κ) × Shard => p.1)
      (look := fun p k => MapShard.get? p.2 k)
      (workerBucketsToItems allItems workerBuckets h_sz h_lt)
      ([], shard)
      (res.keptItems allItems, res.shard) := by
  have h := mergeShardWorkers_go_description (T := T) allItems workerBuckets h_sz h_lt 0 (Nat.zero_le _)
    (Array.emptyWithCapacity workerBuckets.size) (by simp) (fun j hj => by simp at hj)
    shard (LabelTable.replicate (κ := κ) 0)
  have hsuf0 : workerBucketsSuffix allItems workerBuckets h_sz h_lt 0 =
      workerBucketsToItems allItems workerBuckets h_sz h_lt := by
    unfold workerBucketsSuffix workerBucketsToItems
    simp
  have hpre0 : prefixKeptItems allItems (Array.emptyWithCapacity workerBuckets.size) (by simp)
      (fun j hj => by simp at hj) = [] := by
    unfold prefixKeptItems
    simp; intro x; exact absurd x.isLt (by simp)
  rw [hsuf0, hpre0] at h
  exact h

/-- Transposing a 2D `flatMap` over two lists yields a permutation. -/
theorem flatMap_transpose_perm {α β γ : Type} (l₁ : List α) (l₂ : List β) (f : α → β → List γ) :
    (l₁.flatMap fun a => l₂.flatMap fun b => f a b).Perm
      (l₂.flatMap fun b => l₁.flatMap fun a => f a b) := by
  induction l₁ with
  | nil =>
    simp only [List.flatMap_nil]
    have h : (l₂.flatMap fun _ => ([] : List γ)) = [] := by
      induction l₂ with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [h]
  | cons a l₁ ih =>
    simp only [List.flatMap_cons]
    have hsplit : (l₂.flatMap fun b => f a b ++ l₁.flatMap fun a' => f a' b).Perm
        ((l₂.flatMap fun b => f a b) ++ (l₂.flatMap fun b => l₁.flatMap fun a' => f a' b)) := by
      clear ih
      induction l₂ with
      | nil => simp
      | cons b l₂ ih2 =>
        simp only [List.flatMap_cons]
        have h1 : (f a b ++ (l₁.flatMap fun a' => f a' b) ++
            (l₂.flatMap fun b' => f a b' ++ l₁.flatMap fun a' => f a' b')).Perm
            (f a b ++ ((l₁.flatMap fun a' => f a' b) ++
              ((l₂.flatMap fun b' => f a b') ++ (l₂.flatMap fun b' => l₁.flatMap fun a' => f a' b')))) := by
          rw [List.append_assoc]
          exact List.Perm.append_left _ (List.Perm.append_left _ ih2)
        have h2 : (f a b ++ ((l₁.flatMap fun a' => f a' b) ++
              ((l₂.flatMap fun b' => f a b') ++ (l₂.flatMap fun b' => l₁.flatMap fun a' => f a' b')))).Perm
            ((f a b ++ (l₂.flatMap fun b' => f a b')) ++
              ((l₁.flatMap fun a' => f a' b) ++ (l₂.flatMap fun b' => l₁.flatMap fun a' => f a' b'))) := by
          rw [List.append_assoc]
          apply List.Perm.append_left
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        exact h1.trans h2
    exact (List.Perm.append_left _ ih).trans hsplit.symm

/-! ### Fast-Sidecar Shard Merge (FlatKeySet-Accelerated) -/

/-- Result of merging a single worker's bucket into `(shard, fastShard)`. -/
structure OneWorkerMergeFast (Shard : Type) (σₕ : Type) [BEq σₕ] [Hashable σₕ] [Membership σₕ Shard]
    (T : Type → Type) (n : Nat) where
  kept : Array Nat
  h_lt : ∀ i ∈ kept, i < n
  shard : Shard
  fastShard : FlatKeySet σₕ
  h_wf : fastShard.WF
  h_sync : ∀ k, k ∈ fastShard ↔ k ∈ shard
  distinctStates : T Nat

/-- Merge one worker's local-index bucket using `fastShard.containsThenInsert` as the fast
membership oracle, inserting into `shard` only on new keys. Destructures `acc` before calling
`containsThenInsert` so `fastShard` stays uniquely owned (`RC = 1`) and mutates in-place. -/
@[inline]
def mergeOneWorkerBucketFast
    (items : @& Array (MapReduceQueueItem σₕ σ κ))
    (idxs : @& Array Nat) (h_lt : ∀ i ∈ idxs, i < items.size)
    (shard : Shard) (fastShard : FlatKeySet σₕ)
    (h_wf : fastShard.WF) (h_sync : ∀ k, k ∈ fastShard ↔ k ∈ shard)
    (distinctStates : T Nat) :
    OneWorkerMergeFast Shard σₕ T items.size :=
  idxs.attach.foldl
    (init := ⟨Array.emptyWithCapacity idxs.size, by simp, shard, fastShard, h_wf, h_sync, distinctStates⟩)
    fun acc ⟨i, hi⟩ =>
      let ⟨kept, h_lt_k, sh, fsh, h_wf_k, h_sync_k, dist⟩ := acc
      have hlt := h_lt i hi
      let x := items[i]'hlt
      let res := fsh.containsThenInsert x.fingerprint 1024
      if hp : res.1 then
        ⟨kept, h_lt_k, sh, res.2,
         (FlatKeySet.containsThenInsert_spec fsh h_wf_k x.fingerprint 1024).1,
         fun k => by
           have hspec := FlatKeySet.containsThenInsert_spec fsh h_wf_k x.fingerprint 1024
           have hmem : x.fingerprint ∈ fsh :=
             (FlatKeySet.contains_iff_mem h_wf_k x.fingerprint).mp (hspec.2.1.symm.trans hp)
           rw [hspec.2.2 k, h_sync_k k]
           exact ⟨fun h => h.elim (fun heq => heq ▸ (h_sync_k _).mp hmem) id, Or.inr⟩,
         dist⟩
      else
        ⟨kept.push i,
         fun j hj => (Array.mem_push.mp hj).elim (h_lt_k j) (· ▸ hlt),
         MapShard.insert sh x.fingerprint x.entry,
         res.2,
         (FlatKeySet.containsThenInsert_spec fsh h_wf_k x.fingerprint 1024).1,
         fun k => by
           have hspec := FlatKeySet.containsThenInsert_spec fsh h_wf_k x.fingerprint 1024
           rw [hspec.2.2 k, MapShard.mem_iff_isSome_get? (S := Shard) (β := LogEntry σₕ κ), MapShard.get?_insert]
           split
           · rename_i hkx
             simp only [Option.isSome_some, iff_true]
             exact .inl (Eq.symm (by simpa [beq_iff_eq] using hkx))
           · rename_i hkx
             rw [← MapShard.mem_iff_isSome_get? (S := Shard) (β := LogEntry σₕ κ), ← h_sync_k k]
             have hne : k ≠ x.fingerprint := fun h => hkx (by simp [h])
             simp [hne],
         countDistinctInc x.entry dist⟩

private theorem dedupFold_of_foldl_weak {α β γ K V : Type} [BEq K] [LawfulBEq K]
    {key : α → K} {val : α → V} {proj : α → β} {lst : γ → List β} {look : γ → K → Option V}
    (f : γ → α → γ)
    (h_old : ∀ acc a, (look acc (key a)).isSome → lst (f acc a) = lst acc ∧ ∀ k, look (f acc a) k = look acc k)
    (h_new : ∀ acc a, look acc (key a) = none →
      lst (f acc a) = proj a :: lst acc ∧
      ∀ k, look (f acc a) k = if key a == k then some (val a) else look acc k)
    (l : List α) (acc : γ) :
    DedupFoldDescriptionWithAcc key val proj lst look l acc (l.foldl f acc) := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | cons a l ih =>
    simp only [List.foldl_cons]
    cases hlk : look acc (key a) with
    | some v =>
      obtain ⟨hlst_eq, hlook_eq⟩ := h_old acc a (by rw [hlk]; rfl)
      obtain ⟨pfx, hlst, hnd, hcov, hin, hcont⟩ := ih (f acc a)
      refine ⟨pfx, ?_, hnd, ?_, ?_, ?_⟩
      · rw [hlst, hlst_eq]
      · intro b hb hnone
        rcases List.mem_cons.mp hb with rfl | hb
        · rw [hlk] at hnone; cases hnone
        · exact hcov b hb (by rw [hlook_eq]; exact hnone)
      · intro b hb
        obtain ⟨hbl, hnone⟩ := hin b hb
        exact ⟨List.mem_cons_of_mem _ hbl, by rw [← hlook_eq]; exact hnone⟩
      · intro k w
        rw [hcont, hlook_eq]
    | none =>
      obtain ⟨hlst_eq, hlook_eq⟩ := h_new acc a hlk
      obtain ⟨pfx, hlst, hnd, hcov, hin, hcont⟩ := ih (f acc a)
      refine ⟨pfx ++ [a], ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlst, hlst_eq, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnd, by simp, fun k hk k' hk' heq => ?_⟩
        simp only [List.mem_singleton] at hk'
        subst hk' heq
        obtain ⟨b, hb, hkb⟩ := List.mem_map.mp hk
        have hnone := (hin b hb).2
        simp only [hlook_eq, hkb, beq_self_eq_true, ↓reduceIte] at hnone
        cases hnone
      · intro b hb hnone
        rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
        rcases List.mem_cons.mp hb with rfl | hb
        · exact .inr rfl
        · by_cases hkb : key a = key b
          · exact .inr hkb.symm
          · left
            apply hcov b hb
            rw [hlook_eq]
            have hne : (key a == key b) = false := beq_false_of_ne hkb
            simp [hne, hnone]
      · intro b hb
        rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · obtain ⟨hbl, hnone⟩ := hin b hb
          refine ⟨List.mem_cons_of_mem _ hbl, ?_⟩
          rw [hlook_eq] at hnone
          split at hnone
          · cases hnone
          · exact hnone
        · exact ⟨List.mem_cons_self, hlk⟩
      · intro k w
        rw [hcont, hlook_eq, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
        by_cases hka : key a == k
        · have heq := beq_iff_eq.mp hka
          subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, hlk, reduceCtorEq, false_or]
          grind
        · simp only [hka, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
          have hne : k ≠ key a := fun h => hka (beq_iff_eq.mpr h.symm)
          simp [hne]

theorem mergeOneWorkerBucketFast_description
    (items : Array (MapReduceQueueItem σₕ σ κ))
    (idxs : Array Nat) (h_lt : ∀ i ∈ idxs, i < items.size)
    (shard : Shard) (fastShard : FlatKeySet σₕ)
    (h_wf : fastShard.WF) (h_sync : ∀ k, k ∈ fastShard ↔ k ∈ shard)
    (distinctStates : T Nat) :
    DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := fun m : OneWorkerMergeFast Shard σₕ T items.size => (boundedIdxsToList items m.kept m.h_lt).reverse)
      (look := fun m k => MapShard.get? m.shard k)
      (boundedIdxsToList items idxs h_lt)
      ⟨Array.emptyWithCapacity idxs.size, by simp, shard, fastShard, h_wf, h_sync, distinctStates⟩
      (mergeOneWorkerBucketFast items idxs h_lt shard fastShard h_wf h_sync distinctStates) := by
  have hmap : boundedIdxsToList items idxs h_lt =
      idxs.attach.toList.map (fun ⟨i, hi⟩ => items[i]'(h_lt i hi)) := by
    unfold boundedIdxsToList
    rw [Array.toList_attach, List.map_attachWith_eq_pmap]
    apply List.pmap_congr_left
    intros; rfl
  rw [hmap]
  apply DedupFoldDescriptionWithAcc.map
  unfold mergeOneWorkerBucketFast
  rw [← Array.foldl_toList]
  apply dedupFold_of_foldl_weak <;> intro acc ⟨i, hi⟩ h
  · have hmem_sh : (items[i]'(h_lt i hi)).fingerprint ∈ acc.shard := by
      rw [MapShard.mem_iff_isSome_get? (β := LogEntry σₕ κ)]
      simpa [Function.comp_apply] using h
    have hmem_fs : (items[i]'(h_lt i hi)).fingerprint ∈ acc.fastShard := (acc.h_sync _).mpr hmem_sh
    have hspec := FlatKeySet.containsThenInsert_spec acc.fastShard acc.h_wf (items[i]'(h_lt i hi)).fingerprint 1024
    have hp : (acc.fastShard.containsThenInsert (items[i]'(h_lt i hi)).fingerprint 1024).1 = true :=
      hspec.2.1.trans ((FlatKeySet.contains_iff_mem acc.h_wf _).mpr hmem_fs)
    dsimp only
    simp only [hp, ↓reduceDIte, implies_true, and_self]
  · have hnot_sh : (items[i]'(h_lt i hi)).fingerprint ∉ acc.shard := by
      rw [MapShard.mem_iff_isSome_get? (β := LogEntry σₕ κ)]
      simp only [Function.comp_apply] at h; simp [h]
    have hnot_fs : (items[i]'(h_lt i hi)).fingerprint ∉ acc.fastShard := fun hm => hnot_sh ((acc.h_sync _).mp hm)
    have hspec := FlatKeySet.containsThenInsert_spec acc.fastShard acc.h_wf (items[i]'(h_lt i hi)).fingerprint 1024
    have hp : (acc.fastShard.containsThenInsert (items[i]'(h_lt i hi)).fingerprint 1024).1 = false := by
      cases hc : (acc.fastShard.containsThenInsert (items[i]'(h_lt i hi)).fingerprint 1024).1
      · rfl
      · exact absurd ((FlatKeySet.contains_iff_mem acc.h_wf _).mp (hspec.2.1.symm.trans hc)) hnot_fs
    simp only [hp, Bool.false_eq_true, ↓reduceDIte, Function.comp_apply, id, MapShard.get?_insert, implies_true, and_true]
    rw [boundedIdxsToList_push, List.reverse_append]
    rfl

/-- Result of merging all workers' buckets into `(shard, fastShard)`. -/
structure WorkerShardMergeFast (Shard : Type) (σₕ : Type) [BEq σₕ] [Hashable σₕ] [Membership σₕ Shard]
    (T : Type → Type) (itemSizes : Array Nat) where
  keptPerWorker : Array (Array Nat)
  h_sz : keptPerWorker.size = itemSizes.size
  h_lt : ∀ (w : Nat) (hw : w < keptPerWorker.size), ∀ i ∈ keptPerWorker[w], i < itemSizes[w]'(h_sz ▸ hw)
  shard : Shard
  fastShard : FlatKeySet σₕ
  h_wf : fastShard.WF
  h_sync : ∀ k, k ∈ fastShard ↔ k ∈ shard
  distinctStates : T Nat

def WorkerShardMergeFast.keptItems {α : Type}
    (allItems : Array (Array α))
    (m : WorkerShardMergeFast Shard σₕ T (allItems.map Array.size)) : List α :=
  (workerBucketsToItems allItems m.keptPerWorker (by simpa using m.h_sz)
    (fun w hw i hi => by simpa using m.h_lt w hw i hi)).reverse

@[inline]
def mergeShardWorkersFast
    (allItems : @& Array (Array (MapReduceQueueItem σₕ σ κ)))
    (workerBuckets : @& Array (Array Nat))
    (h_sz : workerBuckets.size = allItems.size)
    (h_lt : ∀ (w : Nat) (hw : w < workerBuckets.size), ∀ i ∈ workerBuckets[w], i < (allItems[w]'(h_sz ▸ hw)).size)
    (shard : Shard) (fastShard : FlatKeySet σₕ)
    (h_wf : fastShard.WF) (h_sync : ∀ k, k ∈ fastShard ↔ k ∈ shard) :
    WorkerShardMergeFast Shard σₕ T (allItems.map Array.size) :=
  let rec go (w : Nat) (hw : w ≤ workerBuckets.size)
      (keptAcc : Array (Array Nat)) (hacc_sz : keptAcc.size = w)
      (hacc_lt : ∀ (j : Nat) (hj : j < keptAcc.size), ∀ i ∈ keptAcc[j], i < (allItems[j]'(by omega)).size)
      (sh : Shard) (fsh : FlatKeySet σₕ) (hwf : fsh.WF) (hsync : ∀ k, k ∈ fsh ↔ k ∈ sh)
      (dist : T Nat) :
      WorkerShardMergeFast Shard σₕ T (allItems.map Array.size) :=
    if hlt : w < workerBuckets.size then
      let itemsW := allItems[w]'(h_sz ▸ hlt)
      let bW := workerBuckets[w]'hlt
      let res := mergeOneWorkerBucketFast itemsW bW (h_lt w hlt) sh fsh hwf hsync dist
      go (w + 1) hlt (keptAcc.push res.kept) (by simp [hacc_sz])
        (fun j hj i hi => by
          rw [Array.getElem_push] at hi
          split at hi
          · exact hacc_lt j ‹_› i hi
          · rename_i hge
            have hjw : j = w := by simp at hj; omega
            subst hjw
            exact res.h_lt i hi)
        res.shard res.fastShard res.h_wf res.h_sync res.distinctStates
    else
      ⟨keptAcc, by simp; omega,
       fun j hj i hi => by simpa using hacc_lt j hj i hi, sh, fsh, hwf, hsync, dist⟩
  termination_by workerBuckets.size - w
  go 0 (Nat.zero_le _) (Array.emptyWithCapacity workerBuckets.size) (by simp)
    (fun j hj => by simp at hj) shard fastShard h_wf h_sync (LabelTable.replicate (κ := κ) 0)

private theorem mergeShardWorkersFast_go_description
    (allItems : Array (Array (MapReduceQueueItem σₕ σ κ)))
    (workerBuckets : Array (Array Nat))
    (h_sz : workerBuckets.size = allItems.size)
    (h_lt : ∀ (w : Nat) (hw : w < workerBuckets.size), ∀ i ∈ workerBuckets[w], i < (allItems[w]'(h_sz ▸ hw)).size)
    (w : Nat) (hw : w ≤ workerBuckets.size)
    (keptAcc : Array (Array Nat)) (hacc_sz : keptAcc.size = w)
    (hacc_lt : ∀ (j : Nat) (hj : j < keptAcc.size), ∀ i ∈ keptAcc[j], i < (allItems[j]'(by omega)).size)
    (sh : Shard) (fsh : FlatKeySet σₕ) (hwf : fsh.WF) (hsync : ∀ k, k ∈ fsh ↔ k ∈ sh)
    (dist : T Nat) :
    let res := mergeShardWorkersFast.go allItems workerBuckets h_sz h_lt w hw keptAcc hacc_sz hacc_lt sh fsh hwf hsync dist
    DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := fun p : List (MapReduceQueueItem σₕ σ κ) × Shard => p.1)
      (look := fun p k => MapShard.get? p.2 k)
      (workerBucketsSuffix allItems workerBuckets h_sz h_lt w)
      (prefixKeptItems allItems keptAcc (by omega) hacc_lt, sh)
      (res.keptItems allItems, res.shard) := by
  induction hn : workerBuckets.size - w generalizing w keptAcc sh fsh hwf hsync dist with
  | zero =>
    have hge : ¬ w < workerBuckets.size := by omega
    unfold mergeShardWorkersFast.go
    simp only [hge, ↓reduceDIte]
    have hdrop : (List.finRange workerBuckets.size).drop w = [] := by
      rw [List.drop_eq_nil_iff, List.length_finRange]; omega
    have hsuf : workerBucketsSuffix allItems workerBuckets h_sz h_lt w = [] := by
      unfold workerBucketsSuffix; rw [hdrop]; rfl
    rw [hsuf]
    refine ⟨[], ?_, by simp, by simp, by simp, by simp⟩
    simp only [List.map_nil, List.nil_append]
    unfold WorkerShardMergeFast.keptItems workerBucketsToItems prefixKeptItems
    rfl
  | succ rem ih =>
    have hlt : w < workerBuckets.size := by omega
    unfold mergeShardWorkersFast.go
    simp only [hlt, ↓reduceDIte]
    have hdrop : (List.finRange workerBuckets.size).drop w =
        ⟨w, hlt⟩ :: (List.finRange workerBuckets.size).drop (w + 1) := by
      have hlen : w < (List.finRange workerBuckets.size).length := by simp [hlt]
      have h := List.drop_eq_getElem_cons hlen
      simpa using h
    have hsuf : workerBucketsSuffix allItems workerBuckets h_sz h_lt w =
        boundedIdxsToList (allItems[w]'(h_sz ▸ hlt)) (workerBuckets[w]'hlt) (h_lt w hlt) ++
        workerBucketsSuffix allItems workerBuckets h_sz h_lt (w + 1) := by
      unfold workerBucketsSuffix
      rw [hdrop, List.flatMap_cons]
    rw [hsuf]
    set res1 := mergeOneWorkerBucketFast (allItems[w]'(h_sz ▸ hlt)) (workerBuckets[w]'hlt) (h_lt w hlt) sh fsh hwf hsync dist
    have hstep1 := mergeOneWorkerBucketFast_description (allItems[w]'(h_sz ▸ hlt)) (workerBuckets[w]'hlt) (h_lt w hlt) sh fsh hwf hsync dist
    have hstep1' : DedupFoldDescriptionWithAcc
        (key := MapReduceQueueItem.fingerprint)
        (val := MapReduceQueueItem.entry)
        (proj := id)
        (lst := fun p : List (MapReduceQueueItem σₕ σ κ) × Shard => p.1)
        (look := fun p k => MapShard.get? p.2 k)
        (boundedIdxsToList (allItems[w]'(h_sz ▸ hlt)) (workerBuckets[w]'hlt) (h_lt w hlt))
        (prefixKeptItems allItems keptAcc (by omega) hacc_lt, sh)
        (prefixKeptItems allItems (keptAcc.push res1.kept) (by simp [hacc_sz]; omega)
          (fun j hj i hi => by
            rw [Array.getElem_push] at hi
            split at hi
            · exact hacc_lt j ‹_› i hi
            · rename_i hge
              have hjw : j = w := by simp at hj; omega
              subst hjw
              exact res1.h_lt i hi), res1.shard) := by
      obtain ⟨pfx, hlst, hnd, hcov, hin, hcont⟩ := hstep1
      have hpush := prefixKeptItems_push allItems keptAcc (by omega) hacc_lt res1.kept
        (by simpa [hacc_sz] using res1.h_lt)
        (fun j hj i hi => by
          rw [Array.getElem_push] at hi
          split at hi
          · exact hacc_lt j ‹_› i hi
          · rename_i hge
            have hjw : j = w := by simp at hj; omega
            subst hjw
            exact res1.h_lt i hi)
      have hemp : (boundedIdxsToList (allItems[w]'(h_sz ▸ hlt)) (Array.emptyWithCapacity (workerBuckets[w]'hlt).size) (by simp)).reverse = [] := by
        simp [boundedIdxsToList]
      simp only [List.map_id, hemp, List.append_nil] at hlst
      refine ⟨pfx, ?_, hnd, hcov, hin, hcont⟩
      dsimp only
      rw [hpush, List.map_id]
      congr 1
      have hheq : boundedIdxsToList (allItems[keptAcc.size]'(by omega)) res1.kept (by simpa [hacc_sz] using res1.h_lt) =
          boundedIdxsToList (allItems[w]'(h_sz ▸ hlt)) res1.kept res1.h_lt := by
        subst hacc_sz; rfl
      rw [hheq, ← hlst]
    have hstep2 := ih (w + 1) hlt (keptAcc.push res1.kept) (by simp [hacc_sz])
      (fun j hj i hi => by
        rw [Array.getElem_push] at hi
        split at hi
        · exact hacc_lt j ‹_› i hi
        · rename_i hge
          have hjw : j = w := by simp at hj; omega
          subst hjw
          exact res1.h_lt i hi)
      res1.shard res1.fastShard res1.h_wf res1.h_sync res1.distinctStates (by omega)
    exact dedupFold_trans hstep1' hstep2

theorem mergeShardWorkersFast_description
    (allItems : Array (Array (MapReduceQueueItem σₕ σ κ)))
    (workerBuckets : Array (Array Nat))
    (h_sz : workerBuckets.size = allItems.size)
    (h_lt : ∀ (w : Nat) (hw : w < workerBuckets.size), ∀ i ∈ workerBuckets[w], i < (allItems[w]'(h_sz ▸ hw)).size)
    (shard : Shard) (fastShard : FlatKeySet σₕ)
    (h_wf : fastShard.WF) (h_sync : ∀ k, k ∈ fastShard ↔ k ∈ shard) :
    let res := mergeShardWorkersFast allItems workerBuckets h_sz h_lt shard fastShard h_wf h_sync
    DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := fun p : List (MapReduceQueueItem σₕ σ κ) × Shard => p.1)
      (look := fun p k => MapShard.get? p.2 k)
      (workerBucketsToItems allItems workerBuckets h_sz h_lt)
      ([], shard)
      (res.keptItems allItems, res.shard) := by
  have h := mergeShardWorkersFast_go_description (T := T) allItems workerBuckets h_sz h_lt 0 (Nat.zero_le _)
    (Array.emptyWithCapacity workerBuckets.size) (by simp) (fun j hj => by simp at hj)
    shard fastShard h_wf h_sync (LabelTable.replicate (κ := κ) 0)
  have hsuf0 : workerBucketsSuffix allItems workerBuckets h_sz h_lt 0 =
      workerBucketsToItems allItems workerBuckets h_sz h_lt := by
    unfold workerBucketsSuffix workerBucketsToItems
    simp
  have hpre0 : prefixKeptItems allItems (Array.emptyWithCapacity workerBuckets.size) (by simp)
      (fun j hj => by simp at hj) = [] := by
    unfold prefixKeptItems
    simp; intro x; exact absurd x.isLt (by simp)
  rw [hsuf0, hpre0] at h
  exact h

end WorkerShardMerge

end Veil.ModelChecker.Concrete.ParFrontier

module

public import Veil.Frontend.DSL.State.WordSet

/-!
# Questions about a set as masks

A condition `p` on the elements is itself a set, `ofPred p`. "Some element of `s` satisfies `p`" is then
`s.meets (ofPred p)`, an `&&&` for each word, filtering is `s.inter (ofPred p)`, and "`s` has all of these" is `s.covers`.
`p` usually depends on more than the element: on an argument of the action, or on a value read from the state. `maskTable`
has a mask for each value of these, and is computed once, before the search. The last section has the rewrites that
`Module/Util/SetMask.lean` applies to the actions and the properties of a model.
-/

@[expose] public section

namespace Veil.WordSet

variable {α : Type u} [fe : FinEncodable α]

/-- A set that fits in one word is numbered by it, so that it can be the key of a table of masks. -/
@[inline, reducible] def finEncodable (hc : fe.card ≤ 62) : FinEncodable (WordSet α) where
  card := 2 ^ fe.card
  equiv := {
    toFun s := ⟨s.words.getD 0 0, Nat.lt_pow_two_of_testBit _ fun r hr => by
      have := s.lt_card 0 r; grind⟩
    invFun i := {
      words := Array.replicate ((fe.card + 61) / 62) i.val
      size_eq := by simp
      lt_card w r h := by
        have hr : r < fe.card := Nat.lt_of_not_le fun hr => by
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) hr))
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h; grind
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h; grind }
    left_inv s := ext_mem fun a => by
      have := (fe.equiv a).isLt
      have h0 : (fe.equiv a).val / 62 = 0 := by omega
      have : 0 < (fe.card + 61) / 62 := by omega
      simp [mem_iff, Array.getD, h0, this]
    right_inv i := Fin.ext <| by
      by_cases h : 0 < (fe.card + 61) / 62
      · simp [Array.getD, h]
      · have := i.isLt; have h0 : fe.card = 0 := by omega
        simp only [h0] at this; simp [Array.getD, h0]; omega }

/-- The set of all elements that satisfy `p`. -/
def ofPred (p : α → Bool) : WordSet α :=
  ofList (((List.finRange fe.card).map fe.equiv.symm).filter p)

theorem mem_ofPred {p : α → Bool} {a : α} : a ∈ ofPred p ↔ p a = true := by
  rw [ofPred, mem_ofList, List.mem_filter, List.mem_map]
  exact ⟨And.right, fun h => ⟨⟨fe.equiv a, List.mem_finRange _, by simp⟩, h⟩⟩

instance : Enumeration (WordSet α) where
  allValues := TSet.subsets (ofPred fun _ => true)
  complete s := (TSet.subsets_iff s _).mpr fun _ _ => decide_eq_true (mem_ofPred.mpr rfl)

/-- A set to compare others with. Only the words from `lo` on, `len` of them, have a bit. -/
structure Mask (α : Type u) [fe : FinEncodable α] where
  set : WordSet α
  lo : Nat
  len : Nat
  le : lo + len ≤ (fe.card + 61) / 62
  out (w : Nat) : w < (fe.card + 61) / 62 → w < lo ∨ lo + len ≤ w → set.words.getD w 0 = 0

namespace Mask

instance : Inhabited (Mask α) := ⟨{ set := empty, lo := 0, len := 0, le := by omega, out := by simp [empty, Array.getD] }⟩

def ofSet (s : WordSet α) : Mask α :=
  let n := (fe.card + 61) / 62
  let zero w := s.words.getD w 0 == 0
  let lo := ((List.range n).takeWhile zero).length
  let len := n - lo - ((List.range n).reverse.takeWhile zero).length
  if h : lo + len ≤ n ∧ ∀ w < n, w < lo ∨ lo + len ≤ w → s.words.getD w 0 = 0 then ⟨s, lo, len, h.1, h.2⟩
  else ⟨s, 0, n, by omega, by omega⟩

theorem set_ofSet (s : WordSet α) : (ofSet s).set = s := by unfold ofSet; dsimp only; split <;> rfl

/-- Word `i` of those that matter. -/
@[inline] def word (m : Mask α) (s : WordSet α) (i : Nat) (h : i < m.len) : Nat :=
  s.words[m.lo + i]'(by have := m.le; rw [s.size_eq]; omega)

theorem forall_word {m : Mask α} {s : WordSet α} {p : Nat → Nat → Prop} (h0 : ∀ x, p x 0) :
    (∀ i h, p (m.word s i h) (m.word m.set i h)) ↔ ∀ w, p (s.words.getD w 0) (m.set.words.getD w 0) := by
  constructor
  · intro h w
    by_cases hw : w < (fe.card + 61) / 62
    · by_cases hr : w < m.lo ∨ m.lo + m.len ≤ w
      · rw [m.out w hw hr]; exact h0 _
      · have := h (w - m.lo) (by omega)
        simpa [word, show m.lo + (w - m.lo) = w by omega, Array.getD, s.size_eq, m.set.size_eq, hw] using this
    · simpa [Array.getD, m.set.size_eq, hw] using h0 _
  · intro h i hi
    have hw : m.lo + i < (fe.card + 61) / 62 := by have := m.le; omega
    simpa [word, Array.getD, s.size_eq, m.set.size_eq, hw] using h (m.lo + i)

end Mask

/-- Some element is in both `s` and `m`. -/
@[inline] def meets (s : WordSet α) (m : Mask α) : Bool :=
  anyLT m.len fun i h => m.word s i h &&& m.word m.set i h != 0

theorem meets_iff {s : WordSet α} {m : Mask α} : s.meets m = true ↔ ∃ a, a ∈ s ∧ a ∈ m.set := by
  classical
  rw [← Decidable.not_iff_not, Bool.not_eq_true, meets, ← Bool.not_eq_true, anyLT_eq_true]
  simp only [bne_iff_ne, not_exists, Classical.not_not, not_and]
  rw [Mask.forall_word (p := fun x y => x &&& y = 0) (by simp)]
  constructor
  · intro h a hs hm
    have := congrArg (Nat.testBit · ((fe.equiv a).val % 62)) (h ((fe.equiv a).val / 62))
    simp only [Nat.testBit_and, Nat.zero_testBit, mem_iff.mp hs, mem_iff.mp hm] at this
    simp at this
  · intro h w
    refine Nat.eq_of_testBit_eq fun r => ?_
    rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true,
      ← Classical.not_and_iff_not_or_not]
    intro ⟨hs, hm⟩
    have ⟨h1, h2⟩ := s.lt_card w r hs
    exact h _ ((mem_symm h1 h2).mpr hs) ((mem_symm h1 h2).mpr hm)

/-- Every element of `m` is in `s`. -/
@[inline] def covers (s : WordSet α) (m : Mask α) : Bool :=
  allLT m.len fun i h => m.word s i h &&& m.word m.set i h == m.word m.set i h

theorem covers_iff {s : WordSet α} {m : Mask α} : s.covers m = true ↔ ∀ a, a ∈ m.set → a ∈ s := by
  simp only [covers, allLT_eq_true, beq_iff_eq]
  rw [Mask.forall_word (p := fun x y => x &&& y = y) (by simp)]
  constructor
  · intro h a hm
    have := congrArg (Nat.testBit · ((fe.equiv a).val % 62)) (h ((fe.equiv a).val / 62))
    exact mem_iff.mpr (by simpa only [Nat.testBit_and, mem_iff.mp hm, Bool.and_true] using this)
  · intro h w
    refine Nat.eq_of_testBit_eq fun r => ?_
    rw [Nat.testBit_and, Bool.and_eq_right_iff_imp]
    intro hm
    have ⟨h1, h2⟩ := m.set.lt_card w r hm
    exact (mem_symm h1 h2).mp (h _ ((mem_symm h1 h2).mpr hm))

/-- One mask for each value of `k`. -/
def maskTable [key : FinEncodable κ] (p : κ → α → Bool) : Array (Mask α) :=
  Array.ofFn (n := key.card) fun i => .ofSet (ofPred (p (key.equiv.symm i)))

/-- The mask for `k`. -/
@[inline] def maskAt [key : FinEncodable κ] (t : Array (Mask α)) (k : κ) : Mask α :=
  t.getD (key.equiv k).val default

theorem maskAt_eq [key : FinEncodable κ] {p : κ → α → Bool} {t : Array (Mask α)}
    (ht : t = maskTable p) (k : κ) : (maskAt t k).set = ofPred (p k) := by
  subst ht; simp [maskAt, maskTable, Mask.set_ofSet]

/-! ## The rewrites

In a model, `a ∈ s` for a set `s` is the membership of `TSet`. -/

section
attribute [-instance] instMembership

variable {κ : Type} {α : Type} [FinEncodable κ] [FinEncodable α] {t : Array (Mask α)}

theorem mem_tset {a : α} {s : WordSet α} : a ∈ s ↔ instMembership.mem s a := by
  show decide (instMembership.mem s a) = true ↔ _
  exact decide_eq_true_iff

theorem exists_mem_eq_meets {q : κ → α → Prop} [∀ k a, Decidable (q k a)]
    (ht : t = maskTable fun k a => decide (q k a)) (s : WordSet α) (k : κ) :
    (∃ x : { a : α // a ∈ s }, q k x.val) = (s.meets (maskAt t k) = true) := by
  rw [meets_iff, maskAt_eq ht, eq_iff_iff]
  simp only [mem_ofPred, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a, h⟩, hq⟩ => ⟨a, mem_tset.mp h, hq⟩, fun ⟨a, h, hq⟩ => ⟨⟨a, mem_tset.mpr h⟩, hq⟩⟩

/-- No element of `s` breaks the condition. -/
theorem forall_mem_eq_not_meets {q : κ → α → Prop} [∀ k a, Decidable (¬ q k a)]
    (ht : t = maskTable fun k a => decide (¬ q k a)) (s : WordSet α) (k : κ) :
    (∀ x : { a : α // a ∈ s }, q k x.val) = (s.meets (maskAt t k) = false) := by
  rw [← Bool.not_eq_true, meets_iff, maskAt_eq ht, eq_iff_iff]
  simp only [mem_ofPred, decide_eq_true_eq, not_exists, not_and, Classical.not_not]
  exact ⟨fun h a ha => h ⟨a, mem_tset.mpr ha⟩, fun h ⟨a, ha⟩ => h a (mem_tset.mp ha)⟩

theorem mem_filter_tset {s : WordSet α} {p : α → Bool} {a : α} : a ∈ TSet.filter s p ↔ a ∈ s ∧ p a = true := by
  rw [mem_tset, mem_tset]
  exact (mem_ofList (α := α)).trans (by rw [List.mem_filter, mem_toList])

theorem exists_mem_filter (s : WordSet α) (p : α → Bool) (q : α → Prop) :
    (∃ x : { a : α // a ∈ TSet.filter s p }, q x.val) = ∃ x : { a : α // a ∈ s }, p x.val = true ∧ q x.val :=
  propext ⟨fun ⟨⟨a, h⟩, hq⟩ => have h := mem_filter_tset.mp h; ⟨⟨a, h.1⟩, h.2, hq⟩,
    fun ⟨⟨a, h⟩, hp, hq⟩ => ⟨⟨a, mem_filter_tset.mpr ⟨h, hp⟩⟩, hq⟩⟩

theorem forall_mem_filter (s : WordSet α) (p : α → Bool) (q : α → Prop) :
    (∀ x : { a : α // a ∈ TSet.filter s p }, q x.val) = ∀ x : { a : α // a ∈ s }, p x.val = true → q x.val :=
  propext ⟨fun h ⟨a, ha⟩ hp => h ⟨a, mem_filter_tset.mpr ⟨ha, hp⟩⟩,
    fun h ⟨a, ha⟩ => have ha := mem_filter_tset.mp ha; h ⟨a, ha.1⟩ ha.2⟩

/-- Ask what doesn't depend on `x` once, and not for every `x`. -/
theorem forall_imp_const {β : Type u} {p : Prop} {q : β → Prop} : (∀ x, p → q x) ↔ (p → ∀ x, q x) :=
  ⟨fun h hp x => h x hp, fun h x hp => h hp x⟩

/-- Everything that `f` makes of an `x` with `r x` is in `s`. `q k` says what that is. -/
theorem forall_imp_contains_eq_covers {q : κ → α → Prop} [∀ k a, Decidable (q k a)]
    (ht : t = maskTable fun k a => decide (q k a)) (s : WordSet α) (k : κ) {β : Sort u} {r : β → Prop} {f : β → α}
    (hq : ∀ a, q k a ↔ ∃ x, r x ∧ f x = a) :
    (∀ x, r x → TSet.contains (f x) s = true) = (s.covers (maskAt t k) = true) := by
  rw [covers_iff, maskAt_eq ht, eq_iff_iff]
  simp only [mem_ofPred, decide_eq_true_eq, hq]
  exact ⟨fun h a ⟨x, hx, e⟩ => e ▸ mem_tset.mp (h x hx), fun h x hx => mem_tset.mpr (h _ ⟨x, hx, rfl⟩)⟩

theorem filter_eq_inter {p : κ → α → Bool} (ht : t = maskTable p) (s : WordSet α) (k : κ) :
    TSet.filter s (p k) = s.inter (maskAt t k).set :=
  ext_mem fun a => by
    rw [maskAt_eq ht, mem_inter, mem_ofPred]
    exact (mem_ofList (α := α)).trans (by rw [List.mem_filter, mem_toList])

theorem toList_inter_ofPred (s : WordSet α) (p : α → Bool) :
    (s.inter (ofPred p)).toList = s.toList.filter p := by
  rw [toList_eq, toList_eq, List.filter_filter]
  apply List.filter_congr
  intro a _
  simp [mem_inter, mem_ofPred, Bool.and_comm]

/-- The elements of `s` that satisfy `q k`, to pick from. -/
@[inline] def maskedValues {q : κ → α → Prop} [∀ k a, Decidable (q k a)]
    (ht : t = maskTable fun k a => decide (q k a)) (s : WordSet α) (k : κ) :
    List { x : { a : α // a ∈ s } // q k x.val } :=
  (s.inter (maskAt t k).set).toList.pmap (P := fun a => a ∈ s ∧ q k a) (fun a h => ⟨⟨a, h.1⟩, h.2⟩) fun a ha => by
    rw [mem_toList, maskAt_eq ht, mem_inter, mem_ofPred, decide_eq_true_eq] at ha
    exact ⟨mem_tset.mpr ha.1, ha.2⟩

theorem allValues_eq_maskedValues {q : κ → α → Prop} [∀ k a, Decidable (q k a)]
    (ht : t = maskTable fun k a => decide (q k a)) (s : WordSet α) (k : κ)
    [DecidablePred fun x : { a : α // a ∈ s } => q k x.val] :
    (Enumeration.allValues : List { x : { a : α // a ∈ s } // q k x.val }) = maskedValues ht s k := by
  apply (List.map_inj_right (f := fun x => x.val.val) fun a b h => Subtype.ext (Subtype.ext h)).mp
  have h1 : (maskedValues ht s k).map (fun x => x.val.val) = s.toList.filter fun a => decide (q k a) := by
    simp only [maskedValues, List.map_pmap, List.pmap_eq_map, List.map_id', maskAt_eq ht, toList_inter_ofPred]
  rw [h1]
  simp only [Enumeration.allValues, TSet.toList]
  have key : ∀ (l : List α) (h : ∀ a ∈ l, a ∈ s),
      List.map (fun x : { x : { a : α // a ∈ s } // q k x.val } => x.val.val)
        (List.filterMap (fun x => if h : q k x.val then some ⟨x, h⟩ else none)
          (l.attachWith (fun a => a ∈ s) h)) = l.filter fun a => decide (q k a) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      rw [List.attachWith_cons, List.filterMap_cons, List.filter_cons]
      by_cases ha : q k a
      · simp only [ha, dite_true, decide_true, ite_true, List.map_cons, this]
      · simp only [ha, dite_false, decide_false, Bool.false_eq_true, ite_false, this]
  exact key _ _

end

end Veil.WordSet

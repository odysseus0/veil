module

public import Veil.Frontend.DSL.State.WordSet

/-!
# Questions about a set as masks

A condition `p` on the elements is itself a set, `ofPred p`. "Some element of `s` satisfies `p`" is then
`s.meets (ofPred p)`, an `&&&` for each word, and filtering is `s.inter (ofPred p)`. `p` usually depends on more
than the element: on an argument of the action, or on a value read from the state. `maskTable` has a mask for
each value of these, and is computed once, before the search. The last section has the rewrites that
`Module/Util/SetMask.lean` applies to the actions of a model.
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

/-- Some element is in both `s` and `m`. -/
@[inline] def meets (s m : WordSet α) : Bool :=
  anyLT ((fe.card + 61) / 62) fun w hw =>
    s.words[w]'(by rw [s.size_eq]; exact hw) &&& m.words[w]'(by rw [m.size_eq]; exact hw) != 0

theorem meets_iff {s m : WordSet α} : s.meets m = true ↔ ∃ a, a ∈ s ∧ a ∈ m := by
  simp only [meets, anyLT_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hr
    have hs : (s.words.getD w 0).testBit r := by simpa [Array.getD, s.size_eq, hw] using hr.1
    have hm : (m.words.getD w 0).testBit r := by simpa [Array.getD, m.size_eq, hw] using hr.2
    have ⟨h1, h2⟩ := s.lt_card w r hs
    exact ⟨_, (mem_symm h1 h2).mpr hs, (mem_symm h1 h2).mpr hm⟩
  · rintro ⟨a, hs, hm⟩
    have hw : (fe.equiv a).val / 62 < (fe.card + 61) / 62 := s.size_eq ▸ div_lt_size s a
    refine ⟨_, hw, fun h0 => ?_⟩
    have := congrArg (Nat.testBit · ((fe.equiv a).val % 62)) h0
    simp only [Nat.testBit_and, Nat.zero_testBit] at this
    rw [mem_iff, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (div_lt_size _ a)] at hs hm
    rw [Option.getD_some] at hs hm
    rw [hs, hm] at this
    simp at this

/-- One mask for each value of `k`. -/
def maskTable [key : FinEncodable κ] (p : κ → α → Bool) : Array (WordSet α) :=
  Array.ofFn (n := key.card) fun i => ofPred (p (key.equiv.symm i))

/-- The mask for `k`. -/
@[inline] def maskAt [key : FinEncodable κ] (t : Array (WordSet α)) (k : κ) : WordSet α :=
  t.getD (key.equiv k).val default

theorem maskAt_eq [key : FinEncodable κ] {p : κ → α → Bool} {t : Array (WordSet α)}
    (ht : t = maskTable p) (k : κ) : maskAt t k = ofPred (p k) := by
  subst ht; simp [maskAt, maskTable]

/-! ## The rewrites

In a model, `a ∈ s` for a set `s` is the membership of `TSet`. -/

section
attribute [-instance] instMembership

variable {κ : Type} {α : Type} [FinEncodable κ] [FinEncodable α] {t : Array (WordSet α)}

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

theorem filter_eq_inter {p : κ → α → Bool} (ht : t = maskTable p) (s : WordSet α) (k : κ) :
    TSet.filter s (p k) = s.inter (maskAt t k) :=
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
  (s.inter (maskAt t k)).toList.pmap (P := fun a => a ∈ s ∧ q k a) (fun a h => ⟨⟨a, h.1⟩, h.2⟩) fun a ha => by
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

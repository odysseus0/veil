module

public import Veil.Frontend.Std

/-!
# Sets as machine words

`WordSet α` stores a set over a finitely encodable type as one bit for each possible element, 62 to a word.
A word is a `Nat` below `2 ^ 62`, which Lean stores unboxed. The bit vector of `BitVecAsFinset` becomes a big
number once the type has more elements than that, and then every operation on it allocates memory.
-/

@[expose] public section

namespace Veil

/-- A subset of `α`. Bit `i % 62` of word `i / 62` says whether the element with number `i` is in it. -/
structure WordSet (α : Type u) [fe : FinEncodable α] where
  words : Array Nat
  size_eq : words.size = (fe.card + 61) / 62
  /-- The other bits are 0. -/
  lt_card : ∀ w r, (words.getD w 0).testBit r → r < 62 ∧ 62 * w + r < fe.card

veil_derive_wrapper_instances WordSet

namespace WordSet

variable {α : Type u} [fe : FinEncodable α]

/-- Is the element with number `i` in `s`? This is `Nat.testBit`, unfolded so that it is compiled inline. -/
@[inline] def test (s : WordSet α) (i : Nat) : Bool := 1 &&& (s.words.getD (i / 62) 0 >>> (i % 62)) != 0

theorem test_eq (s : WordSet α) (i : Nat) : s.test i = (s.words.getD (i / 62) 0).testBit (i % 62) := rfl

instance instMembership : Membership α (WordSet α) where
  mem s a := s.test (fe.equiv a).val = true

@[macro_inline] instance (a : α) (s : WordSet α) : Decidable (a ∈ s) :=
  instDecidableEqBool (s.test (fe.equiv a).val) true

theorem mem_iff {a : α} {s : WordSet α} :
    a ∈ s ↔ (s.words.getD ((fe.equiv a).val / 62) 0).testBit ((fe.equiv a).val % 62) := Iff.rfl

theorem mem_symm {s : WordSet α} {w r : Nat} (hr : r < 62) (h : 62 * w + r < fe.card) :
    fe.equiv.symm ⟨62 * w + r, h⟩ ∈ s ↔ (s.words.getD w 0).testBit r := by
  rw [mem_iff, Equiv.apply_symm_apply, show (62 * w + r) / 62 = w by omega, show (62 * w + r) % 62 = r by omega]

theorem ext_mem {s t : WordSet α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  have hw : ∀ w, s.words.getD w 0 = t.words.getD w 0 := fun w => Nat.eq_of_testBit_eq fun r => by
    rw [Bool.eq_iff_iff]
    exact ⟨fun hs => have ⟨h1, h2⟩ := s.lt_card w r hs; (mem_symm h1 h2).mp ((h _).mp ((mem_symm h1 h2).mpr hs)),
      fun ht => have ⟨h1, h2⟩ := t.lt_card w r ht; (mem_symm h1 h2).mp ((h _).mpr ((mem_symm h1 h2).mpr ht))⟩
  have : s.words = t.words := Array.ext (by rw [s.size_eq, t.size_eq]) fun i h1 h2 => by
    simpa [Array.getD, h1, h2] using hw i
  cases s; cases t; cases this; rfl

/-! ## Operations -/

/-- `2 ^ r`. `Nat` would call into the big number library for it. -/
@[inline] def bit (r : Nat) : Nat := if r < 64 then ((1 : UInt64) <<< r.toUInt64).toNat else 2 ^ r

theorem bit_eq (r : Nat) : bit r = 2 ^ r := by
  unfold bit; split
  · next h =>
    have : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt this]
  · rfl

theorem testBit_bit (r i : Nat) : (bit r).testBit i = decide (r = i) := by rw [bit_eq, Nat.testBit_two_pow]

def empty : WordSet α where
  words := Array.replicate ((fe.card + 61) / 62) 0
  size_eq := by simp
  lt_card w r := by simp [Array.getD]

theorem not_mem_empty (a : α) : a ∉ (empty : WordSet α) := by simp [mem_iff, empty, Array.getD]

theorem getD_modify (ws : Array Nat) (i w : Nat) (f : Nat → Nat) (hi : i < ws.size) :
    (ws.modify i f).getD w 0 = if i = w then f (ws.getD w 0) else ws.getD w 0 := by
  by_cases h : w < ws.size
  · simp only [Array.getD, Array.size_modify, h, dite_true]; exact Array.getElem_modify ..
  · simp [Array.getD, h, show i ≠ w by omega]

theorem getD_zip (ws vs : Array Nat) (w : Nat) (f : Nat → Nat → Nat) (hw : w < ws.size) :
    (ws.mapIdx fun w x => f x (vs.getD w 0)).getD w 0 = f (ws.getD w 0) (vs.getD w 0) := by
  simp [hw]

theorem div_lt_size (s : WordSet α) (a : α) : (fe.equiv a).val / 62 < s.words.size := by
  rw [s.size_eq]; have := (fe.equiv a).isLt; omega

/-- Change the word of `a`. -/
@[inline] def modify (s : WordSet α) (a : α) (f : Nat → Nat)
    (hf : ∀ x r, (f x).testBit r → x.testBit r ∨ r = (fe.equiv a).val % 62) : WordSet α where
  words := s.words.modify ((fe.equiv a).val / 62) f
  size_eq := by simp [s.size_eq]
  lt_card w r h := by
    rw [getD_modify _ _ _ _ (div_lt_size s a)] at h
    split at h
    · next hw =>
      rcases hf _ _ h with h | h
      · exact s.lt_card w r h
      · have := (fe.equiv a).isLt; omega
    · exact s.lt_card w r h

theorem mem_modify {s : WordSet α} {a b : α} {f : Nat → Nat} {hf} : b ∈ s.modify a f hf ↔
    (if (fe.equiv a).val / 62 = (fe.equiv b).val / 62 then f (s.words.getD ((fe.equiv b).val / 62) 0)
      else s.words.getD ((fe.equiv b).val / 62) 0).testBit ((fe.equiv b).val % 62) := by
  rw [mem_iff, modify, getD_modify _ _ _ _ (div_lt_size s a)]

@[inline] def insert (a : α) (s : WordSet α) : WordSet α :=
  s.modify a (· ||| bit ((fe.equiv a).val % 62)) fun x r h => by
    simp only [Nat.testBit_or, testBit_bit] at h; grind

@[inline] def erase (a : α) (s : WordSet α) : WordSet α :=
  s.modify a (fun x => let b := bit ((fe.equiv a).val % 62); (x ||| b) ^^^ b) fun x r h => by
    simp only [Nat.testBit_or, Nat.testBit_xor, testBit_bit] at h; grind

theorem equiv_eq_iff {a b : α} : (fe.equiv a).val / 62 = (fe.equiv b).val / 62 ∧
    (fe.equiv a).val % 62 = (fe.equiv b).val % 62 ↔ b = a :=
  ⟨fun h => (fe.equiv.injective (Fin.ext (by omega))).symm, fun h => by simp [h]⟩

theorem mem_insert {a b : α} {s : WordSet α} : b ∈ s.insert a ↔ b = a ∨ b ∈ s := by
  rw [insert, mem_modify, ← equiv_eq_iff (a := a) (b := b), mem_iff (a := b)]
  split <;> (try simp only [Nat.testBit_or, testBit_bit]) <;> grind

theorem mem_erase {a b : α} {s : WordSet α} : b ∈ s.erase a ↔ b ≠ a ∧ b ∈ s := by
  rw [erase, mem_modify, ne_eq, ← equiv_eq_iff (a := a) (b := b), mem_iff (a := b)]
  split <;> (try simp only [Nat.testBit_or, Nat.testBit_xor, testBit_bit]) <;> grind

/-- Combine two sets word by word. -/
@[inline] def zip (f : Nat → Nat → Nat) (hf : ∀ x y r, (f x y).testBit r → x.testBit r ∨ y.testBit r)
    (s t : WordSet α) : WordSet α where
  words := s.words.mapIdx fun w x => f x (t.words.getD w 0)
  size_eq := by simp [s.size_eq]
  lt_card w r h := by
    by_cases hw : w < s.words.size
    · rw [getD_zip _ _ _ _ hw] at h
      exact (hf _ _ _ h).elim (s.lt_card w r) (t.lt_card w r)
    · simp [Array.getD, hw] at h

theorem mem_zip {f hf} {s t : WordSet α} {a : α} : a ∈ zip f hf s t ↔
    (f (s.words.getD ((fe.equiv a).val / 62) 0) (t.words.getD ((fe.equiv a).val / 62) 0)).testBit
      ((fe.equiv a).val % 62) := by
  rw [mem_iff, zip, getD_zip _ _ _ _ (div_lt_size s a)]

@[inline] def union : WordSet α → WordSet α → WordSet α := zip (· ||| ·) (by simp)
@[inline] def inter : WordSet α → WordSet α → WordSet α := zip (· &&& ·) (by simp +contextual)
@[inline] def diff : WordSet α → WordSet α → WordSet α := zip (fun x y => (x ||| y) ^^^ y) (by
  intro x y r; simp only [Nat.testBit_or, Nat.testBit_xor]; grind)

theorem mem_union {a : α} {s t : WordSet α} : a ∈ s.union t ↔ a ∈ s ∨ a ∈ t := by
  rw [union, mem_zip, Nat.testBit_or, Bool.or_eq_true]; rfl
theorem mem_inter {a : α} {s t : WordSet α} : a ∈ s.inter t ↔ a ∈ s ∧ a ∈ t := by
  rw [inter, mem_zip, Nat.testBit_and, Bool.and_eq_true]; rfl
theorem mem_diff {a : α} {s t : WordSet α} : a ∈ s.diff t ↔ a ∈ s ∧ a ∉ t := by
  rw [diff, mem_zip, mem_iff, mem_iff]; simp only [Nat.testBit_or, Nat.testBit_xor]; grind

@[specialize] def ofList (l : List α) : WordSet α := l.foldl (fun s a => s.insert a) empty

theorem mem_ofList {a : α} {l : List α} : a ∈ ofList l ↔ a ∈ l := by
  have key : ∀ (l : List α) (s : WordSet α), a ∈ l.foldl (fun s a => s.insert a) s ↔ a ∈ l ∨ a ∈ s := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => intro s; rw [List.foldl_cons, ih, mem_insert, List.mem_cons]; grind
  simpa [ofList, not_mem_empty] using key l empty

/-- The bits of word `n / 62` up to bit `n % 62`. -/
@[inline] def upTo (s : WordSet α) (n : Nat) : Nat := s.words.getD (n / 62) 0 % bit (n % 62 + 1)

theorem log2_upTo {s : WordSet α} {n : Nat} (h : s.upTo n ≠ 0) : (s.upTo n).log2 ≤ n % 62 :=
  Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (by rw [upTo, bit_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)))

/-- The elements with a number below `n`, before `acc`. It goes down from one set bit to the next. -/
@[specialize] def toListGo (s : WordSet α) : (n : Nat) → n ≤ fe.card → List α → List α
  | 0, _, acc => acc
  | n + 1, hn, acc =>
    if h : s.upTo n = 0 then toListGo s (62 * (n / 62)) (by omega) acc
    else
      have := log2_upTo h
      let i := 62 * (n / 62) + (s.upTo n).log2
      toListGo s i (by omega) (fe.equiv.symm ⟨i, by omega⟩ :: acc)
termination_by n => n
decreasing_by all_goals (try have := log2_upTo ‹_›); omega

@[inline] def toList (s : WordSet α) : List α := s.toListGo fe.card (Nat.le_refl _) []

/-- The elements with a number below `n`, one at a time. -/
def below (s : WordSet α) (n : Nat) (hn : n ≤ fe.card) : List α :=
  ((List.finRange n).map fun i => fe.equiv.symm (i.castLE hn)).filter fun a => decide (a ∈ s)

theorem below_succ (s : WordSet α) (n : Nat) (hn : n + 1 ≤ fe.card) :
    s.below (n + 1) hn = s.below n (by omega) ++ if s.test n then [fe.equiv.symm ⟨n, hn⟩] else [] := by
  have : fe.equiv.symm ⟨n, hn⟩ ∈ s ↔ s.test n = true := by
    show s.test (fe.equiv (fe.equiv.symm ⟨n, hn⟩)).val = true ↔ _
    rw [Equiv.apply_symm_apply]
  simp only [below, List.finRange_succ_last, List.map_append, List.filter_append, List.map_map, List.map_cons,
    List.map_nil, List.filter_cons, List.filter_nil]
  congr 1
  simp only [show Fin.castLE hn (Fin.last n) = ⟨n, hn⟩ from rfl, this]
  simp

theorem below_skip (s : WordSet α) (m d : Nat) (hn : m + d ≤ fe.card)
    (h : ∀ i, m ≤ i → i < m + d → s.test i = false) : s.below (m + d) hn = s.below m (by omega) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show s.below (m + d + 1) hn = _
    rw [below_succ s (m + d) hn, h _ (by omega) (by omega), ih (by omega) fun i h1 h2 => h i h1 (by omega)]
    simp

theorem test_upTo {s : WordSet α} {n r : Nat} (hr : r ≤ n % 62) :
    s.test (62 * (n / 62) + r) = (s.upTo n).testBit r := by
  rw [test_eq, upTo, bit_eq, Nat.testBit_mod_two_pow, show (62 * (n / 62) + r) / 62 = n / 62 by omega,
    show (62 * (n / 62) + r) % 62 = r by omega]
  simp [show r < n % 62 + 1 by omega]

theorem toListGo_eq (s : WordSet α) (n : Nat) (hn : n ≤ fe.card) (acc : List α) :
    s.toListGo n hn acc = s.below n hn ++ acc := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    match n with
    | 0 => rw [toListGo]; rfl
    | n + 1 =>
      -- no bit is set from `m` to `n`
      have skip : ∀ m, 62 * (n / 62) ≤ m → (hm : m ≤ n + 1) →
          (∀ r, m ≤ 62 * (n / 62) + r → (s.upTo n).testBit r = false) → s.below (n + 1) hn = s.below m (by omega) := by
        intro m h0 hm h
        have := below_skip s m (n + 1 - m) (by omega) fun i h1 h2 => by
          rw [show i = 62 * (n / 62) + i % 62 by omega, test_upTo (by omega)]
          exact h _ (by omega)
        simpa only [show m + (n + 1 - m) = n + 1 by omega] using this
      rw [toListGo]
      split
      · next h => rw [ih _ (by omega), skip (62 * (n / 62)) (by omega) (by omega) fun r _ => by simp [h]]
      · next h =>
        have hl := log2_upTo h
        rw [ih _ (by omega), skip (62 * (n / 62) + (s.upTo n).log2 + 1) (by omega) (by omega) fun r hr =>
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))),
          below_succ, test_upTo hl, Nat.testBit_log2 h]
        simp

theorem toList_eq (s : WordSet α) :
    s.toList = ((List.finRange fe.card).map fe.equiv.symm).filter fun a => decide (a ∈ s) := by
  rw [toList, toListGo_eq, List.append_nil]; rfl

instance [Repr α] : Repr (WordSet α) where
  reprPrec s _ := Veil.ValueDisplay.setFormat s.toList

instance [Lean.ToJson α] : Lean.ToJson (WordSet α) where
  toJson s := Veil.ValueDisplay.setJson Lean.toJson s.toList.toArray

instance [Veil.Display α] : Veil.Display (WordSet α) where
  display s := Veil.ValueDisplay.setJson Veil.Display.display s.toList.toArray

theorem mem_toList {a : α} {s : WordSet α} : a ∈ s.toList ↔ a ∈ s := by
  rw [toList_eq, List.mem_filter, List.mem_map, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨⟨fe.equiv a, List.mem_finRange _, by simp⟩, h⟩⟩

theorem nodup_toList (s : WordSet α) : s.toList.Nodup := by
  rw [toList_eq]
  exact List.Pairwise.filter _ (List.Pairwise.map _ (fun _ _ h e => h (fe.equiv.symm.injective e)) (List.nodup_finRange _))

theorem length_toList_insert (a : α) (s : WordSet α) :
    (s.insert a).toList.length = if a ∈ s then s.toList.length else s.toList.length + 1 := by
  split
  · next h => rw [show s.insert a = s from ext_mem fun b => by rw [mem_insert]; grind]
  · next h =>
    refine List.Perm.length_eq (l₂ := a :: s.toList) ?_
    apply (List.perm_ext_iff_of_nodup (nodup_toList _)
      (List.nodup_cons.mpr ⟨fun hm => h (mem_toList.mp hm), nodup_toList _⟩)).mpr
    intro b; simp [mem_toList, mem_insert]

theorem length_toList_erase (a : α) (s : WordSet α) :
    (s.erase a).toList.length = if a ∈ s then s.toList.length - 1 else s.toList.length := by
  split
  · next h =>
    have hs : (s.erase a).insert a = s := ext_mem fun b => by rw [mem_insert, mem_erase]; grind
    have := length_toList_insert a (s.erase a)
    rw [hs, ite_eq_right (by simp [mem_erase])] at this
    omega
  · next h => rw [show s.erase a = s from ext_mem fun b => by rw [mem_erase]; grind]

@[inline] instance instTSet : TSet α (WordSet α) where
  count s := s.toList.length
  contains a s := decide (a ∈ s)
  empty := empty
  isEmpty s := s.toList.length == 0
  insert := insert
  remove := erase
  ofList := ofList
  toList := toList
  filter s p := ofList (s.toList.filter p)
  union := union
  diff := diff
  intersection := inter
  subsets s := s.toList.sublists.map ofList
  empty_count := by
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro a; rw [mem_toList]; exact not_mem_empty a
  empty_contains a := by simpa using not_mem_empty a
  isEmpty_iff_count_zero := by simp
  contains_insert_self a s := by simp [mem_insert]
  contains_insert_other a b s h := by simp [mem_insert, h]
  insert_idempotent a s := congrArg toList (ext_mem fun b => by simp [mem_insert])
  count_insert a s := by simpa using length_toList_insert a s
  contains_remove_self a s := by simp [mem_erase]
  contains_remove_other a b s h := by simp [mem_erase, h]
  count_remove a s := by simpa using length_toList_erase a s
  contains_union a s t := by simp [mem_union]
  contains_diff a s t := by simp [mem_diff]
  toList_contains_iff a s := by simp [mem_toList]
  subsets_iff s t := by
    simp only [List.mem_map, List.mem_sublists, decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, rfl⟩ a ha
      exact mem_toList.mp (hl.subset (mem_ofList.mp ha))
    · intro h
      refine ⟨t.toList.filter fun a => decide (a ∈ s), List.filter_sublist, ext_mem fun a => ?_⟩
      rw [mem_ofList, List.mem_filter, mem_toList, decide_eq_true_eq]
      exact ⟨And.right, fun ha => ⟨h a ha, ha⟩⟩

instance : Inhabited (WordSet α) := ⟨empty⟩

end WordSet

end Veil

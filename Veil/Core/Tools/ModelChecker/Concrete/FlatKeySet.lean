module

public import Std.Data.HashSet
public import Veil.Core.Tools.ModelChecker.Concrete.Core

@[expose] public section

namespace Veil.ModelChecker.Concrete

/-! # Generic Flat Open-Addressing Key Set (`FlatKeySet`)

A pure-Lean, zero-`unsafe`, 3-axiom open-addressing hash set polymorphic over any
`[BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]`.

- `ctrl : ByteArray`: 1 byte per slot (`0` = empty, `1..255` = 7-bit hash tag `| 1`).
- `keys : Array α`: parallel flat array of keys. When `α = Nat` (< 2^63), Lean stores unboxed
  8-byte tagged scalars directly in `keys` with zero heap allocation and zero RC traffic.
- `overflow : Std.HashSet α`: cold fallback touched only if a single table exceeds `2^29` entries.
-/

/-- Maximum flat slot capacity (`2^29` slots per table, guaranteeing `mask + 2 < 2^32 ≤ USize.size`). -/
abbrev maxFlatKeyCap : Nat := 2 ^ 29

/-- Fast 64-bit SplitMix64-style avalanche mixer. -/
@[inline] def flatMix64 (h : UInt64) : UInt64 :=
  let h := (h ^^^ (h >>> 30)) * 0xbf58476d1ce4e5b9
  h ^^^ (h >>> 27)

/-- Non-zero 8-bit control tag derived from mixed 64-bit hash (`1..255`, never `0`). -/
@[inline] def flatTagOf (h : UInt64) : UInt8 :=
  (h >>> 56).toUInt8 ||| 1

theorem flatTagOf_ne_zero (h : UInt64) : flatTagOf h ≠ 0 := by
  unfold flatTagOf
  intro heq
  have h1 : ((h >>> 56).toUInt8 ||| 1).toBitVec = (0 : UInt8).toBitVec := congrArg UInt8.toBitVec heq
  have h2 := congrArg (fun x : BitVec 8 => x.getLsbD 0) h1
  simp at h2

/-- Round `n` up to a power of 2 in `[256, maxFlatKeyCap]`. -/
def nextPow2Cap (n : Nat) : { c : Nat // 256 ≤ c ∧ c ≤ maxFlatKeyCap ∧ ∃ b, c = 2 ^ b } :=
  let rec go (c b fuel : Nat) (hge : 256 ≤ c) (hle : c ≤ maxFlatKeyCap) (hpow : c = 2 ^ b) :
      { c : Nat // 256 ≤ c ∧ c ≤ maxFlatKeyCap ∧ ∃ b, c = 2 ^ b } :=
    match fuel with
    | 0 => ⟨c, hge, hle, b, hpow⟩
    | fuel' + 1 =>
      if hlt : c < n then
        if h2 : c * 2 ≤ maxFlatKeyCap then
          go (c * 2) (b + 1) fuel' (by omega) h2 (by rw [hpow, Nat.pow_succ])
        else ⟨c, hge, hle, b, hpow⟩
      else ⟨c, hge, hle, b, hpow⟩
  go 256 8 22 (Nat.le_refl _) (by unfold maxFlatKeyCap; omega) (by decide)

private theorem usize_eq_of_toNat_eq {a b : USize} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  congr 1; exact BitVec.eq_of_toNat_eq h

private theorem usize_toNat_sub_one {a : USize} (h : 0 < a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  rw [USize.toNat_sub_of_le a 1 (USize.le_iff_toNat_le.mpr (by simp; omega))]
  simp

private theorem usize_toNat_two : (2 : USize).toNat = 2 := by
  have hlt : 2 < USize.size := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 32) USize.le_size
  exact USize.toNat_ofNat_of_lt' hlt

private theorem usize_numBits_ge : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size

private theorem ba_size_set (bs : ByteArray) (i : Nat) (v : UInt8) (hi : i < bs.size) :
    (bs.set i v hi).size = bs.size := ByteArray.size_set bs ⟨i, hi⟩ v

private theorem ba_get_set (bs : ByteArray) (i j : Nat) (v : UInt8) (hi : i < bs.size)
    (hj : j < (bs.set i v hi).size) :
    (bs.set i v hi).get j hj = if i = j then v else bs.get j (ba_size_set bs i v hi ▸ hj) := by
  change (bs.set i v hi).data[j]'(by rw [ByteArray.size_data]; exact hj) = _
  simp only [ByteArray.data_set, Array.getElem_set]
  split <;> rfl

theorem usize_and_mask_lt {mask : USize} {n : Nat}
    (hsz : mask.toNat + 1 = n) (x : USize) : (x &&& mask).toNat < n := by
  have hle : (x &&& mask).toNat ≤ mask.toNat := by
    rw [USize.toNat_and]; exact Nat.and_le_right
  omega

private theorem usize_step_toNat {mask : USize} {b : Nat}
    (hPow2 : mask.toNat + 1 = 2 ^ b) (hcap : mask.toNat + 1 ≤ maxFlatKeyCap)
    (i : USize) (hi : i.toNat < mask.toNat + 1) :
    ((i + 1) &&& mask).toNat = (i.toNat + 1) % (mask.toNat + 1) := by
  rw [USize.toNat_and, hPow2]
  have hm : mask.toNat = 2 ^ b - 1 := by omega
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, ← hPow2]
  have hlt : i.toNat + 1 < USize.size := by
    have := USize.le_size; unfold maxFlatKeyCap at hcap; omega
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hlt]

private theorem dist_step_eq {cap start i : Nat}
    (hcap : 0 < cap) (hstart : start < cap) (hi : i < cap) :
    ((start + ((i + cap - start) % cap)) % cap) = i := by
  by_cases h : start ≤ i
  · have h1 : (i + cap - start) % cap = i - start := by
      rw [show i + cap - start = (i - start) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show start + (i - start) = i by omega, Nat.mod_eq_of_lt hi]
  · have h1 : (i + cap - start) % cap = i + cap - start := Nat.mod_eq_of_lt (by omega)
    rw [h1, show start + (i + cap - start) = i + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem dist_add_mod {cap start d : Nat}
    (hstart : start < cap) (hd : d < cap) :
    (((start + d) % cap) + cap - start) % cap = d := by
  by_cases h : start + d < cap
  · rw [Nat.mod_eq_of_lt h, show start + d + cap - start = d + cap by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hlt : start + d - cap < cap := by omega
    have hmod : (start + d) % cap = start + d - cap := by
      have h1 : (start + d - cap + cap) % cap = start + d - cap := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rwa [show start + d - cap + cap = start + d by omega] at h1
    rw [hmod, show start + d - cap + cap - start = d by omega, Nat.mod_eq_of_lt hd]

private theorem add_mod_step {cap a d : Nat} :
    (((a + d) % cap) + 1) % cap = (a + (d + 1)) % cap := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Zero-allocation linear probe loop over `(ctrl, keys)`.
    Returns:
    - `pos` (`pos.toNat < ctrl.size`) if an empty slot (`ctrl[pos] == 0`) was found,
    - `mask + 1` if `k` was found,
    - `mask + 2` if `fuel` reached 0 (table full). -/
@[specialize]
def flatProbeLoop {α : Type} [BEq α]
    (ctrl : @& ByteArray) (keys : @& Array α) (mask : USize)
    (hctrl : mask.toNat + 1 = ctrl.size) (hkeys : keys.size = ctrl.size)
    (k : @& α) (tag : UInt8) (fuel i : USize) (hi : i.toNat < ctrl.size) : USize :=
  if hfuel : fuel == 0 then
    mask + 2
  else
    let c := ctrl.get i.toNat hi
    if c == 0 then
      i
    else if c == tag && keys.uget i (hkeys.symm ▸ hi) == k then
      mask + 1
    else
      let nextI := (i + 1) &&& mask
      flatProbeLoop ctrl keys mask hctrl hkeys k tag (fuel - 1) nextI (usize_and_mask_lt hctrl _)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := by
    by_contra h0; apply hfuel
    exact beq_iff_eq.mpr (usize_eq_of_toNat_eq (by simp; omega))
  rw [usize_toNat_sub_one hpos]; omega

/-- Inductive specification of `flatProbeLoop`. -/
private theorem flatProbeLoop_spec {α : Type} [BEq α] [LawfulBEq α]
    (ctrl : ByteArray) (keys : Array α) (mask : USize)
    (hctrl : mask.toNat + 1 = ctrl.size) (hkeys : keys.size = ctrl.size)
    (hPow2 : ∃ b, mask.toNat + 1 = 2 ^ b) (hcap : mask.toNat + 1 ≤ maxFlatKeyCap)
    (k : α) (tag : UInt8)
    (_htag_ne : tag ≠ 0)
    (fuel i : USize) (hi : i.toNat < ctrl.size)
    (start d : Nat) (hi_eq : i.toNat = (start + d) % ctrl.size)
    (hprev : ∀ d', d' < d → ∀ (h' : (start + d') % ctrl.size < ctrl.size),
      ctrl.get ((start + d') % ctrl.size) h' ≠ 0 ∧
      ¬ (ctrl.get ((start + d') % ctrl.size) h' = tag ∧ keys[(start + d') % ctrl.size]'(hkeys.symm ▸ h') = k)) :
    let res := flatProbeLoop ctrl keys mask hctrl hkeys k tag fuel i hi
    (res = mask + 1 → ∃ j, ∃ (hj : j < ctrl.size), ctrl.get j hj = tag ∧ keys[j]'(hkeys.symm ▸ hj) = k) ∧
    (res = mask + 2 → ∀ d', d' < d + fuel.toNat → ∀ (h' : (start + d') % ctrl.size < ctrl.size),
      ctrl.get ((start + d') % ctrl.size) h' ≠ 0 ∧
      ¬ (ctrl.get ((start + d') % ctrl.size) h' = tag ∧ keys[(start + d') % ctrl.size]'(hkeys.symm ▸ h') = k)) ∧
    (res ≠ mask + 1 → res ≠ mask + 2 →
      ∃ (hres : res.toNat < ctrl.size) (dFinal : Nat),
        dFinal < d + fuel.toNat ∧
        res.toNat = (start + dFinal) % ctrl.size ∧
        ctrl.get res.toNat hres = 0 ∧
        (∀ d', d' < dFinal → ∀ (h' : (start + d') % ctrl.size < ctrl.size),
          ctrl.get ((start + d') % ctrl.size) h' ≠ 0 ∧
          ¬ (ctrl.get ((start + d') % ctrl.size) h' = tag ∧ keys[(start + d') % ctrl.size]'(hkeys.symm ▸ h') = k))) := by
  have hne12 : mask + 1 ≠ mask + 2 := by
    intro heq
    have h1 : (mask + 1).toNat = (mask + 2).toNat := congrArg USize.toNat heq
    have hszU := usize_numBits_ge
    unfold maxFlatKeyCap at hcap
    rw [USize.toNat_add, USize.toNat_add, usize_toNat_two, USize.toNat_one,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  induction fuel_val : fuel.toNat generalizing fuel i d with
  | zero =>
    have hf0 : fuel = 0 := usize_eq_of_toNat_eq (by simpa using fuel_val)
    subst hf0
    unfold flatProbeLoop
    simp only [beq_self_eq_true, ↓reduceDIte]
    exact ⟨fun h => absurd h.symm hne12, fun _ d' hd' h' => hprev d' (by simp at hd'; exact hd') h',
           fun _ h2 => absurd rfl h2⟩
  | succ m ih =>
    have hfuel_ne : (fuel == 0) = false := by
      cases h : (fuel == 0)
      · rfl
      · have h0 : fuel.toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
        omega
    unfold flatProbeLoop
    simp only [hfuel_ne, Bool.false_eq_true, ↓reduceDIte]
    by_cases hc0 : ctrl.get i.toNat hi = 0
    · simp only [hc0, beq_self_eq_true, ↓reduceIte]
      have hne1 : i ≠ mask + 1 := by
        intro heq; have h1 := congrArg USize.toNat heq
        have hszU := usize_numBits_ge; unfold maxFlatKeyCap at hcap
        rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hne2 : i ≠ mask + 2 := by
        intro heq; have h1 := congrArg USize.toNat heq
        have hszU := usize_numBits_ge; unfold maxFlatKeyCap at hcap
        rw [USize.toNat_add, usize_toNat_two, Nat.mod_eq_of_lt (by omega)] at h1; omega
      exact ⟨fun h => absurd h hne1, fun h => absurd h hne2,
             fun _ _ => ⟨hi, d, by omega, hi_eq, trivial, hprev⟩⟩
    · have hc0_b : (ctrl.get i.toNat hi == 0) = false := beq_false_of_ne hc0
      simp only [hc0_b, Bool.false_eq_true, ↓reduceIte]
      have huget : keys.uget i (hkeys.symm ▸ hi) = keys[i.toNat]'(hkeys.symm ▸ hi) := rfl
      rw [huget]
      by_cases hhit : ctrl.get i.toNat hi = tag ∧ keys[i.toNat]'(hkeys.symm ▸ hi) = k
      · have hhit_b : ((ctrl.get i.toNat hi == tag) && (keys[i.toNat]'(hkeys.symm ▸ hi) == k)) = true := by
          simp [hhit.1, hhit.2]
        simp only [hhit_b, ↓reduceIte]
        exact ⟨fun _ => ⟨i.toNat, hi, hhit.1, hhit.2⟩, fun h => absurd h hne12, fun h1 _ => absurd rfl h1⟩
      · have hhit_b : ((ctrl.get i.toNat hi == tag) && (keys[i.toNat]'(hkeys.symm ▸ hi) == k)) = false := by
          cases h1 : (ctrl.get i.toNat hi == tag) <;> cases h2 : (keys[i.toNat]'(hkeys.symm ▸ hi) == k) <;> simp_all
        simp only [hhit_b, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨b, hb⟩ := hPow2
        have hnext_eq : ((i + 1) &&& mask).toNat = (start + (d + 1)) % ctrl.size := by
          rw [usize_step_toNat hb hcap i (by omega), hctrl, hi_eq, add_mod_step]
        have hprev' : ∀ d', d' < d + 1 → ∀ (h' : (start + d') % ctrl.size < ctrl.size),
            ctrl.get ((start + d') % ctrl.size) h' ≠ 0 ∧
            ¬ (ctrl.get ((start + d') % ctrl.size) h' = tag ∧ keys[(start + d') % ctrl.size]'(hkeys.symm ▸ h') = k) := by
          intro d' hd' h'
          by_cases hlt : d' < d
          · exact hprev d' hlt h'
          · have heq : d' = d := by omega
            subst d'
            have hidx : (start + d) % ctrl.size = i.toNat := hi_eq.symm
            exact ⟨by simpa only [hidx] using hc0, by simpa only [hidx] using hhit⟩
        have hm : (fuel - 1).toNat = m := by rw [usize_toNat_sub_one (by omega)]; omega
        have hrec := ih (fuel - 1) ((i + 1) &&& mask) (usize_and_mask_lt hctrl _) (d + 1) hnext_eq hprev' hm
        have hadd : d + 1 + m = d + (m + 1) := by omega
        rw [hadd] at hrec
        exact hrec

/-- Generic flat open-addressing hash set. -/
structure FlatKeySet (α : Type) [BEq α] [Hashable α] where
  ctrl : ByteArray
  keys : Array α
  mask : USize
  count : Nat
  overflow : Std.HashSet α
  h_empty_or_pow2 : ctrl.size = 0 ∨
    (mask.toNat + 1 = ctrl.size ∧ (∃ b, mask.toNat + 1 = 2 ^ b) ∧ mask.toNat + 1 ≤ maxFlatKeyCap)
  h_keys : keys.size = ctrl.size

namespace FlatKeySet

variable {α : Type} [BEq α] [Hashable α]

/-- Empty `FlatKeySet` (zero heap allocation). -/
@[inline]
def empty : FlatKeySet α :=
  ⟨ByteArray.empty, #[], 0, 0, {}, .inl rfl, rfl⟩

/-- Semantic membership: `k` is in some occupied slot of `(ctrl, keys)` or in `overflow`. -/
def Mem (s : FlatKeySet α) (k : α) : Prop :=
  (∃ (i : Nat) (hi : i < s.ctrl.size), s.ctrl.get i hi ≠ 0 ∧ s.keys[i]'(s.h_keys.symm ▸ hi) = k) ∨
  k ∈ s.overflow

instance : Membership α (FlatKeySet α) := ⟨Mem⟩

/-- Well-formedness: every occupied slot stores the right `flatTagOf` and has an unbroken
    linear-probe chain from its home slot. -/
def WF (s : FlatKeySet α) : Prop :=
  ∀ (i : Nat) (hi : i < s.ctrl.size),
    s.ctrl.get i hi ≠ 0 →
    let k := s.keys[i]'(s.h_keys.symm ▸ hi)
    let h := flatMix64 (hash k)
    s.ctrl.get i hi = flatTagOf h ∧
    ∀ (d : Nat), d < (i + s.ctrl.size - (h.toUSize &&& s.mask).toNat) % s.ctrl.size →
      ∀ (h' : ((h.toUSize &&& s.mask).toNat + d) % s.ctrl.size < s.ctrl.size),
        s.ctrl.get (((h.toUSize &&& s.mask).toNat + d) % s.ctrl.size) h' ≠ 0

theorem wf_empty : (empty (α := α)).WF := fun _ hi => absurd hi (by simp [empty])

theorem not_mem_empty (k : α) : k ∉ (empty (α := α)) := by
  rintro (⟨i, hi, _, _⟩ | h)
  · simp [empty] at hi
  · simp [empty] at h

/-- O(1) zero-allocation membership test (borrowed `@&` for zero RC traffic). -/
@[inline]
def contains (s : @& FlatKeySet α) (k : @& α) : Bool :=
  if h0 : s.ctrl.size == 0 then
    s.overflow.contains k
  else
    have hne : s.ctrl.size ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    have hpow := s.h_empty_or_pow2.resolve_left hne
    let h := flatMix64 (hash k)
    let tag := flatTagOf h
    let start := h.toUSize &&& s.mask
    let pos := flatProbeLoop s.ctrl s.keys s.mask hpow.1 s.h_keys k tag (s.mask + 1) start
      (usize_and_mask_lt hpow.1 _)
    if pos == s.mask + 1 then true
    else if s.overflow.isEmpty then false
    else s.overflow.contains k

theorem contains_iff_mem [LawfulBEq α] [LawfulHashable α] {s : FlatKeySet α} (hwf : s.WF) (k : α) :
    s.contains k = true ↔ k ∈ s := by
  unfold contains
  by_cases h0 : s.ctrl.size == 0
  · simp only [h0, ↓reduceDIte]
    have hsz0 : s.ctrl.size = 0 := beq_iff_eq.mp h0
    rw [Std.HashSet.contains_iff_mem]
    constructor
    · exact Or.inr
    · rintro (⟨i, hi, _, _⟩ | h)
      · omega
      · exact h
  · simp only [h0, Bool.false_eq_true, ↓reduceDIte]
    have hne : s.ctrl.size ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    have hpow := s.h_empty_or_pow2.resolve_left hne
    have hwf' := hwf
    set h := flatMix64 (hash k)
    set tag := flatTagOf h
    set start := h.toUSize &&& s.mask
    have hstart_lt : start.toNat < s.ctrl.size := usize_and_mask_lt hpow.1 _
    have hfuel_toNat : (s.mask + 1).toNat = s.ctrl.size := by
      have hszU := usize_numBits_ge; have hcap := hpow.2.2; unfold maxFlatKeyCap at hcap
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega), hpow.1]
    have hspec := flatProbeLoop_spec s.ctrl s.keys s.mask hpow.1 s.h_keys hpow.2.1 hpow.2.2
      k tag (flatTagOf_ne_zero h) (s.mask + 1) start hstart_lt start.toNat 0
      (by simp [Nat.mod_eq_of_lt hstart_lt]) (fun _ hd => absurd hd (Nat.not_lt_zero _))
    set pos := flatProbeLoop s.ctrl s.keys s.mask hpow.1 s.h_keys k tag (s.mask + 1) start hstart_lt
    change (if pos == s.mask + 1 then true else if s.overflow.isEmpty then false else s.overflow.contains k) = true ↔ k ∈ s
    by_cases hp1 : pos == s.mask + 1
    · simp only [hp1, ↓reduceIte, true_iff]
      obtain ⟨j, hj, hct, hkj⟩ := hspec.1 (beq_iff_eq.mp hp1)
      exact .inl ⟨j, hj, hct ▸ flatTagOf_ne_zero h, hkj⟩
    · simp only [hp1, Bool.false_eq_true, ↓reduceIte]
      have hnot_slots : ¬ ∃ (j : Nat) (hj : j < s.ctrl.size),
          s.ctrl.get j hj ≠ 0 ∧ s.keys[j]'(s.h_keys.symm ▸ hj) = k := by
        rintro ⟨j, hj, hcj, hkj⟩
        have ⟨htag_j, hchain_j⟩ := hwf' j hj hcj
        rw [hkj] at htag_j hchain_j
        by_cases hp2 : pos = s.mask + 2
        · have hdist_lt : (j + s.ctrl.size - start.toNat) % s.ctrl.size < 0 + (s.mask + 1).toNat := by
            rw [Nat.zero_add, hfuel_toNat]; exact Nat.mod_lt _ (by omega)
          have hstep := dist_step_eq (by omega) hstart_lt hj
          have hnot := (hspec.2.1 hp2 _ hdist_lt (by rw [hstep]; exact hj)).2
          exact absurd ⟨by simpa [hstep] using htag_j, by simpa [hstep] using hkj⟩ hnot
        · obtain ⟨hres, dFinal, _, hres_eq, hres0, hprev⟩ :=
            hspec.2.2 (fun heq => hp1 (beq_iff_eq.mpr heq)) hp2
          set dJ := (j + s.ctrl.size - start.toNat) % s.ctrl.size
          by_cases hlt : dJ < dFinal
          · have hstep : (start.toNat + dJ) % s.ctrl.size = j := dist_step_eq (by omega) hstart_lt hj
            have hnot := (hprev dJ hlt (by rw [hstep]; exact hj)).2
            have hc_eq : s.ctrl.get ((start.toNat + dJ) % s.ctrl.size) (by rw [hstep]; exact hj) = tag := by
              simp only [hstep]; exact htag_j
            have hk_eq : s.keys[(start.toNat + dJ) % s.ctrl.size]'(s.h_keys.symm ▸ (by rw [hstep]; exact hj)) = k := by
              simp only [hstep]; exact hkj
            exact absurd ⟨hc_eq, hk_eq⟩ hnot
          · by_cases heq : dJ = dFinal
            · have hstep : (start.toNat + dJ) % s.ctrl.size = j := dist_step_eq (by omega) hstart_lt hj
              have hj_eq : j = pos.toNat := by rw [hres_eq, ← heq, hstep]
              subst hj_eq
              exact absurd hres0 hcj
            · have hlt2 : dFinal < dJ := by omega
              have hne0 := hchain_j dFinal hlt2 (by rw [← hres_eq]; exact hres)
              have hne0' : s.ctrl.get pos.toNat hres ≠ 0 := by
                have heq' : s.ctrl.get (((h.toUSize &&& s.mask).toNat + dFinal) % s.ctrl.size) (by rw [← hres_eq]; exact hres) =
                    s.ctrl.get pos.toNat hres := by congr 1; exact hres_eq.symm
                exact heq' ▸ hne0
              exact absurd hres0 hne0'
      by_cases hov_emp : s.overflow.isEmpty
      · simp only [hov_emp, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro (hslot | hov)
        · exact hnot_slots hslot
        · exact absurd hov (Std.HashSet.isEmpty_iff_forall_not_mem.mp hov_emp k)
      · simp only [hov_emp, Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_iff_mem]
        exact ⟨Or.inr, fun hm => hm.elim (fun hs => absurd hs hnot_slots) id⟩

/-- Helper: allocate a fresh power-of-2 table of size `cap` containing a single key `k`. -/
def singletonCap (k : α) (initCap : Nat) : FlatKeySet α :=
  let ⟨cap, hge, hle, hpow⟩ := nextPow2Cap initCap
  have hcap_lt : cap - 1 < USize.size := by
    have := USize.le_size; unfold maxFlatKeyCap at hle; omega
  let mask : USize := USize.ofNat (cap - 1)
  have hmask : mask.toNat + 1 = cap := by
    rw [USize.toNat_ofNat_of_lt' hcap_lt]; omega
  let ctrl0 := ByteArray.ofFn (n := cap) fun _ => (0 : UInt8)
  let keys0 := Array.replicate cap k
  let h := flatMix64 (hash k)
  let tag := flatTagOf h
  let pos := h.toUSize &&& mask
  have hpos_c : pos.toNat < ctrl0.size := by rw [ByteArray.size_ofFn]; exact usize_and_mask_lt hmask _
  have hpos_k : pos.toNat < keys0.size := by rw [Array.size_replicate]; exact usize_and_mask_lt hmask _
  let ctrl1 := ctrl0.set pos.toNat tag hpos_c
  let keys1 := keys0.set pos.toNat k hpos_k
  ⟨ctrl1, keys1, mask, 1, {},
   .inr ⟨by rw [show ctrl1.size = cap from (ByteArray.size_set ctrl0 ⟨pos.toNat, hpos_c⟩ tag).trans (ByteArray.size_ofFn _)]; exact hmask, hmask ▸ hpow, hmask.symm ▸ hle⟩,
   by rw [show keys1.size = cap from (Array.size_set ..).trans (Array.size_replicate ..),
          show ctrl1.size = cap from (ByteArray.size_set ctrl0 ⟨pos.toNat, hpos_c⟩ tag).trans (ByteArray.size_ofFn _)]⟩

private theorem singletonCap_wf [LawfulBEq α] [LawfulHashable α] (k : α) (initCap : Nat) :
    (singletonCap k initCap).WF := by
  unfold WF singletonCap
  dsimp only
  intro i hi hne
  have hle := (nextPow2Cap initCap).property.2.1
  have hge := (nextPow2Cap initCap).property.1
  have hcap_lt : (nextPow2Cap initCap).val - 1 < USize.size := by
    have := USize.le_size; unfold maxFlatKeyCap at hle; omega
  have hmask : (USize.ofNat ((nextPow2Cap initCap).val - 1)).toNat + 1 = (nextPow2Cap initCap).val := by
    rw [USize.toNat_ofNat_of_lt' hcap_lt]; omega
  set pos := (flatMix64 (hash k)).toUSize &&& USize.ofNat ((nextPow2Cap initCap).val - 1)
  have hpos_lt : pos.toNat < (nextPow2Cap initCap).val := usize_and_mask_lt hmask _
  have hget : ∀ (hset : pos.toNat < (ByteArray.ofFn (n := (nextPow2Cap initCap).val) fun _ => (0 : UInt8)).size)
      (hi' : i < ((ByteArray.ofFn (n := (nextPow2Cap initCap).val) fun _ => (0 : UInt8)).set pos.toNat (flatTagOf (flatMix64 (hash k))) hset).size),
      ((ByteArray.ofFn (n := (nextPow2Cap initCap).val) fun _ => (0 : UInt8)).set pos.toNat (flatTagOf (flatMix64 (hash k))) hset).get i hi' =
      if i = pos.toNat then flatTagOf (flatMix64 (hash k)) else 0 := by
    intro hset hi'
    rw [ba_get_set]
    split
    · rename_i heq; simp [heq]
    · rename_i hne'
      simp only [Ne.symm hne', ↓reduceIte]
      have hi_lt : i < (ByteArray.ofFn (n := (nextPow2Cap initCap).val) fun _ => (0 : UInt8)).data.size := by
        rw [ByteArray.size_data, ByteArray.size_ofFn]
        rw [ba_size_set, ByteArray.size_ofFn] at hi'; exact hi'
      change (ByteArray.ofFn (n := (nextPow2Cap initCap).val) fun _ => (0 : UInt8)).data[i]'hi_lt = 0
      simp
  by_cases heq : i = pos.toNat
  · have hkey : ((Array.replicate (nextPow2Cap initCap).val k).set pos.toNat k (by rw [Array.size_replicate]; exact hpos_lt))[i]'(by
        rw [Array.size_set, Array.size_replicate]
        rw [ba_size_set, ByteArray.size_ofFn] at hi; exact hi) = k := by
      rw [Array.getElem_set]; split <;> simp
    refine ⟨?_, ?_⟩
    · rw [hkey, hget]; simp [heq]
    · intro d hd
      rw [hkey, heq, ba_size_set, ByteArray.size_ofFn] at hd
      have h0 : (pos.toNat + (nextPow2Cap initCap).val - pos.toNat) % (nextPow2Cap initCap).val = 0 := by
        rw [Nat.add_sub_cancel_left, Nat.mod_self]
      change d < (pos.toNat + (nextPow2Cap initCap).val - pos.toNat) % (nextPow2Cap initCap).val at hd
      rw [h0] at hd
      exact absurd hd (Nat.not_lt_zero _)
  · rw [hget] at hne; simp [heq] at hne

private theorem mem_singletonCap [LawfulBEq α] [LawfulHashable α] (k x : α) (initCap : Nat) :
    x ∈ singletonCap k initCap ↔ x = k := by
  constructor
  · rintro (⟨i, hi, hne, hkey⟩ | hov)
    · unfold singletonCap at hkey; dsimp only at hkey
      rw [Array.getElem_set] at hkey
      split at hkey
      · exact hkey.symm
      · simp at hkey; exact hkey.symm
    · unfold singletonCap at hov; simp at hov
  · rintro rfl
    change (∃ i hi, _) ∨ _
    left
    unfold singletonCap; dsimp only
    have hle := (nextPow2Cap initCap).property.2.1
    have hge := (nextPow2Cap initCap).property.1
    have hcap_lt : (nextPow2Cap initCap).val - 1 < USize.size := by
      have := USize.le_size; unfold maxFlatKeyCap at hle; omega
    have hmask : (USize.ofNat ((nextPow2Cap initCap).val - 1)).toNat + 1 = (nextPow2Cap initCap).val := by
      rw [USize.toNat_ofNat_of_lt' hcap_lt]; omega
    set pos := (flatMix64 (hash x)).toUSize &&& USize.ofNat ((nextPow2Cap initCap).val - 1)
    have hpos_lt : pos.toNat < ((ByteArray.ofFn (n := (nextPow2Cap initCap).val) fun _ => (0 : UInt8)).set pos.toNat (flatTagOf (flatMix64 (hash x))) (by rw [ByteArray.size_ofFn]; exact usize_and_mask_lt hmask _)).size := by
      rw [ba_size_set, ByteArray.size_ofFn]; exact usize_and_mask_lt hmask _
    refine ⟨pos.toNat, hpos_lt, ?_, ?_⟩
    · rw [ba_get_set]; split <;> [exact flatTagOf_ne_zero _; contradiction]
    · rw [Array.getElem_set_self]

/-- Insert `k` into a non-empty table without growing; falls back to `overflow` only if full. -/
def insertNoGrow (s : FlatKeySet α) (hne : s.ctrl.size ≠ 0) (k : α) : Bool × FlatKeySet α :=
  let ⟨ctrl, keys, mask, count, overflow, h_empty_or_pow2, h_keys⟩ := s
  have hpow := h_empty_or_pow2.resolve_left hne
  let h := flatMix64 (hash k)
  let tag := flatTagOf h
  let start := h.toUSize &&& mask
  let pos := flatProbeLoop ctrl keys mask hpow.1 h_keys k tag (mask + 1) start
    (usize_and_mask_lt hpow.1 _)
  if hp1 : pos == mask + 1 then
    (true, ⟨ctrl, keys, mask, count, overflow, h_empty_or_pow2, h_keys⟩)
  else if hp2 : pos == mask + 2 then
    let (present, ov') := overflow.containsThenInsert k
    (present, ⟨ctrl, keys, mask, count, ov', h_empty_or_pow2, h_keys⟩)
  else
    -- `pos < ctrl.size`
    if hlt : pos.toNat < ctrl.size then
      if !overflow.isEmpty && overflow.contains k then
        (true, ⟨ctrl, keys, mask, count, overflow, h_empty_or_pow2, h_keys⟩)
      else
        let ctrl' := ctrl.set pos.toNat tag hlt
        let keys' := keys.set pos.toNat k (h_keys.symm ▸ hlt)
        (false, ⟨ctrl', keys', mask, count + 1, overflow,
          .inr ⟨by rw [show ctrl'.size = ctrl.size from ByteArray.size_set ctrl ⟨pos.toNat, hlt⟩ tag]; exact hpow.1, hpow.2.1, hpow.2.2⟩,
          by rw [show keys'.size = keys.size from Array.size_set .., show ctrl'.size = ctrl.size from ByteArray.size_set ctrl ⟨pos.toNat, hlt⟩ tag]; exact h_keys⟩)
    else
      let (present, ov') := overflow.containsThenInsert k
      (present, ⟨ctrl, keys, mask, count, ov', h_empty_or_pow2, h_keys⟩)

private theorem insertNoGrow_spec [LawfulBEq α] [LawfulHashable α]
    (s : FlatKeySet α) (hne : s.ctrl.size ≠ 0) (hwf : s.WF) (k : α) :
    let res := insertNoGrow s hne k
    res.2.WF ∧ res.1 = s.contains k ∧ ∀ x, x ∈ res.2 ↔ x = k ∨ x ∈ s := by
  have hpow := s.h_empty_or_pow2.resolve_left hne
  have hwf' := hwf
  set h := flatMix64 (hash k)
  set tag := flatTagOf h
  set start := h.toUSize &&& s.mask
  have hstart_lt : start.toNat < s.ctrl.size := usize_and_mask_lt hpow.1 _
  have hspec := flatProbeLoop_spec s.ctrl s.keys s.mask hpow.1 s.h_keys hpow.2.1 hpow.2.2
    k tag (flatTagOf_ne_zero h) (s.mask + 1) start hstart_lt start.toNat 0
    (by simp [Nat.mod_eq_of_lt hstart_lt]) (fun _ hd => absurd hd (Nat.not_lt_zero _))
  set pos := flatProbeLoop s.ctrl s.keys s.mask hpow.1 s.h_keys k tag (s.mask + 1) start hstart_lt
  unfold insertNoGrow
  dsimp only
  by_cases hp1 : pos == s.mask + 1
  · rw [dite_eq_left hp1]
    have hmem : k ∈ s := by
      obtain ⟨j, hj, hct, hkj⟩ := hspec.1 (beq_iff_eq.mp hp1)
      exact .inl ⟨j, hj, hct ▸ flatTagOf_ne_zero h, hkj⟩
    refine ⟨hwf, ((contains_iff_mem hwf k).mpr hmem).symm, fun x => ⟨Or.inr, ?_⟩⟩
    rintro (rfl | hx); exact hmem; exact hx
  · rw [dite_eq_right hp1]
    by_cases hp2 : pos == s.mask + 2
    · rw [dite_eq_left hp2]
      have hwf_ov : ({ s with overflow := (s.overflow.containsThenInsert k).2 } : FlatKeySet α).WF := by
        unfold WF at hwf ⊢; exact hwf
      have hfst : (s.overflow.containsThenInsert k).1 = s.contains k := by
        rw [Std.HashSet.containsThenInsert_fst]
        unfold contains
        have h0 : (s.ctrl.size == 0) = false := beq_false_of_ne hne
        simp only [h0, Bool.false_eq_true, ↓reduceDIte]
        have hp1' : (pos == s.mask + 1) = false := by simp [hp1]
        symm
        change (if pos == s.mask + 1 then true else if s.overflow.isEmpty then false else s.overflow.contains k) = s.overflow.contains k
        simp only [hp1', Bool.false_eq_true, ↓reduceIte]
        by_cases hemp : s.overflow.isEmpty
        · simp only [hemp, ↓reduceIte]
          cases hc : s.overflow.contains k
          · rfl
          · exact absurd (Std.HashSet.contains_iff_mem.mp hc)
              (Std.HashSet.isEmpty_iff_forall_not_mem.mp hemp k)
        · simp [hemp]
      refine ⟨hwf_ov, hfst, fun x => ?_⟩
      change (∃ i hi, s.ctrl.get i hi ≠ 0 ∧ s.keys[i]'(s.h_keys.symm ▸ hi) = x) ∨ x ∈ (s.overflow.containsThenInsert k).2 ↔ _
      rw [Std.HashSet.containsThenInsert_snd, Std.HashSet.mem_insert, beq_iff_eq]
      constructor
      · rintro (hslot | (rfl | hov))
        · exact .inr (.inl hslot)
        · exact .inl rfl
        · exact .inr (.inr hov)
      · rintro (rfl | (hslot | hov))
        · exact .inr (.inl rfl)
        · exact .inl hslot
        · exact .inr (.inr hov)
    · rw [dite_eq_right hp2]
      obtain ⟨hres, dFinal, _, hres_eq, hres0, hprev⟩ :=
        hspec.2.2 (fun heq => hp1 (beq_iff_eq.mpr heq)) (fun heq => hp2 (beq_iff_eq.mpr heq))
      rw [dite_eq_left hres]
      by_cases hov_hit : (!s.overflow.isEmpty && s.overflow.contains k) = true
      · simp only [hov_hit, ↓reduceIte]
        have hmem_ov : k ∈ s.overflow :=
          Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp hov_hit).2
        refine ⟨hwf, ((contains_iff_mem hwf k).mpr (.inr hmem_ov)).symm, fun x => ⟨Or.inr, ?_⟩⟩
        rintro (rfl | hx); exact .inr hmem_ov; exact hx
      · simp only [hov_hit, Bool.false_eq_true, ↓reduceIte]
        have hcont_false : s.contains k = false := by
          unfold contains
          have h0 : (s.ctrl.size == 0) = false := beq_false_of_ne hne
          simp only [h0, Bool.false_eq_true, ↓reduceDIte]
          have hp1' : (pos == s.mask + 1) = false := by simp [hp1]
          change (if pos == s.mask + 1 then true else if s.overflow.isEmpty then false else s.overflow.contains k) = false
          simp only [hp1', Bool.false_eq_true, ↓reduceIte]
          by_cases hemp : s.overflow.isEmpty
          · simp [hemp]
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            cases hc : s.overflow.contains k
            · rfl
            · simp [hemp, hc] at hov_hit
        refine ⟨?_, hcont_false.symm, ?_⟩
        · -- Prove `WF` after setting `pos` to `(tag, k)`
          unfold WF; dsimp only
          intro i hi hne_i
          have hi' : i < s.ctrl.size := by rw [ba_size_set] at hi; exact hi
          by_cases hip : i = pos.toNat
          · subst hip
            have hctrl_i : (s.ctrl.set pos.toNat tag hres).get pos.toNat hi = tag := by
              rw [ba_get_set]; simp
            have hkey_i : (s.keys.set pos.toNat k (s.h_keys.symm ▸ hres))[pos.toNat]'(by rw [Array.size_set]; exact s.h_keys.symm ▸ hres) = k :=
              Array.getElem_set_self (s.h_keys.symm ▸ hres)
            refine ⟨by rw [hctrl_i, hkey_i], fun d hd h' => ?_⟩
            rw [hkey_i, ba_size_set] at hd
            have hdist : (pos.toNat + s.ctrl.size - start.toNat) % s.ctrl.size = dFinal := by
              rw [hres_eq]
              have hdFinal_lt : dFinal < s.ctrl.size := by
                have hfuel_toNat : (s.mask + 1).toNat = s.ctrl.size := by
                  have hszU := usize_numBits_ge; have hcap := hpow.2.2; unfold maxFlatKeyCap at hcap
                  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega), hpow.1]
                omega
              exact dist_add_mod hstart_lt hdFinal_lt
            change d < (pos.toNat + s.ctrl.size - start.toNat) % s.ctrl.size at hd
            rw [hdist] at hd
            have hprev_ne := (hprev d hd (by rw [hkey_i, ba_size_set] at h'; exact h')).1
            rw [ba_get_set]
            split
            · exact flatTagOf_ne_zero _
            · have heq_idx : (((flatMix64 (hash ((s.keys.set pos.toNat k (s.h_keys.symm ▸ hres))[pos.toNat]'(by rw [Array.size_set]; exact s.h_keys.symm ▸ hres)))).toUSize &&& s.mask).toNat + d) % (s.ctrl.set pos.toNat tag hres).size =
                  (start.toNat + d) % s.ctrl.size := by rw [hkey_i, ba_size_set]
              have h_ctrl_eq : ∀ {a b} (ha : a < s.ctrl.size) (hb : b < s.ctrl.size),
                  a = b → s.ctrl.get a ha = s.ctrl.get b hb := fun _ _ h => by subst h; rfl
              rw [h_ctrl_eq _ (by rw [hkey_i, ba_size_set] at h'; exact h') heq_idx]
              exact hprev_ne
          · have hctrl_i : (s.ctrl.set pos.toNat tag hres).get i hi = s.ctrl.get i hi' := by
              rw [ba_get_set]; simp [Ne.symm hip]
            have hkey_i : (s.keys.set pos.toNat k (s.h_keys.symm ▸ hres))[i]'(by rw [Array.size_set]; exact s.h_keys.symm ▸ hi') = s.keys[i]'(s.h_keys.symm ▸ hi') :=
              Array.getElem_set_ne (s.h_keys.symm ▸ hres) (s.h_keys.symm ▸ hi') (Ne.symm hip)
            have hne_old : s.ctrl.get i hi' ≠ 0 := hctrl_i ▸ hne_i
            have ⟨htag_old, hchain_old⟩ := hwf' i hi' hne_old
            refine ⟨by rw [hctrl_i, hkey_i]; exact htag_old, fun d hd h' => ?_⟩
            rw [hkey_i, ba_size_set] at hd
            have hne_slot := hchain_old d hd (by rw [hkey_i, ba_size_set] at h'; exact h')
            rw [ba_get_set]
            split
            · exact flatTagOf_ne_zero _
            · have heq_idx : (((flatMix64 (hash ((s.keys.set pos.toNat k (s.h_keys.symm ▸ hres))[i]'(by rw [Array.size_set]; exact s.h_keys.symm ▸ hi')))).toUSize &&& s.mask).toNat + d) % (s.ctrl.set pos.toNat tag hres).size =
                  (((flatMix64 (hash (s.keys[i]'(s.h_keys.symm ▸ hi')))).toUSize &&& s.mask).toNat + d) % s.ctrl.size := by rw [hkey_i, ba_size_set]
              have h_ctrl_eq : ∀ {a b} (ha : a < s.ctrl.size) (hb : b < s.ctrl.size),
                  a = b → s.ctrl.get a ha = s.ctrl.get b hb := fun _ _ h => by subst h; rfl
              rw [h_ctrl_eq _ (by rw [hkey_i, ba_size_set] at h'; exact h') heq_idx]
              exact hne_slot
        · -- Prove membership after setting `pos` to `(tag, k)`
          intro x
          constructor
          · rintro (⟨i, hi, hne_i, hkey_i⟩ | hov)
            · have hi' : i < s.ctrl.size := by rw [ba_size_set] at hi; exact hi
              by_cases hip : i = pos.toNat
              · subst hip
                rw [Array.getElem_set_self] at hkey_i
                exact .inl hkey_i.symm
              · rw [Array.getElem_set_ne (h := Ne.symm hip) (pj := s.h_keys.symm ▸ hi')] at hkey_i
                have hctrl_i : (s.ctrl.set pos.toNat tag hres).get i hi = s.ctrl.get i hi' := by
                  rw [ba_get_set]; split <;> [exact absurd ‹_› (Ne.symm hip); rfl]
                exact .inr (.inl ⟨i, hi', hctrl_i ▸ hne_i, hkey_i⟩)
            · exact .inr (.inr hov)
          · rintro (rfl | (⟨i, hi', hne_i, hkey_i⟩ | hov))
            · left
              refine ⟨pos.toNat, by rw [ba_size_set]; exact hres, ?_, ?_⟩
              · rw [ba_get_set]; split <;> [exact flatTagOf_ne_zero _; contradiction]
              · rw [Array.getElem_set_self]
            · left
              have hip : i ≠ pos.toNat := fun heq => by subst heq; exact absurd hres0 hne_i
              refine ⟨i, by rw [ba_size_set]; exact hi', ?_, ?_⟩
              · rw [ba_get_set]; split <;> [exact absurd ‹_› (Ne.symm hip); exact hne_i]
              · rw [Array.getElem_set_ne (h := Ne.symm hip)]
                exact hkey_i
            · exact .inr hov

/-- Double the capacity of a non-empty `FlatKeySet` and rehash all occupied slots. -/
def grow (s : FlatKeySet α) (hne : s.ctrl.size ≠ 0) (sampleKey : α) : FlatKeySet α :=
  have hpow := s.h_empty_or_pow2.resolve_left hne
  let newCap := s.ctrl.size * 2
  if hle : newCap ≤ maxFlatKeyCap then
    have hge : 1 ≤ newCap := by omega
    have hcap_lt : newCap - 1 < USize.size := by
      have := USize.le_size; unfold maxFlatKeyCap at hle; omega
    let newMask : USize := USize.ofNat (newCap - 1)
    have hmask : newMask.toNat + 1 = newCap := by
      rw [USize.toNat_ofNat_of_lt' hcap_lt]; omega
    have hpow2 : ∃ b, newMask.toNat + 1 = 2 ^ b := by
      obtain ⟨b, hb⟩ := hpow.2.1
      exact ⟨b + 1, by rw [hmask, Nat.pow_succ]; omega⟩
    let init : FlatKeySet α :=
      ⟨ByteArray.ofFn (n := newCap) fun _ => (0 : UInt8),
       Array.replicate newCap sampleKey,
       newMask, 0, s.overflow,
       .inr ⟨by rw [ByteArray.size_ofFn]; exact hmask, hpow2, hmask.symm ▸ hle⟩,
       by rw [Array.size_replicate, ByteArray.size_ofFn]⟩
    have hinit_ne : init.ctrl.size ≠ 0 := by
      simp [init, ByteArray.size_ofFn]; omega
    let rec rehash (i : Nat) (acc : FlatKeySet α) (hacc_ne : acc.ctrl.size ≠ 0) : FlatKeySet α :=
      if hi : i < s.ctrl.size then
        if s.ctrl.get i hi != 0 then
          let k := s.keys[i]'(s.h_keys.symm ▸ hi)
          let acc' := (insertNoGrow acc hacc_ne k).2
          have hacc'_ne : acc'.ctrl.size ≠ 0 := by
            unfold acc' insertNoGrow; dsimp only
            split
            · exact hacc_ne
            · split
              · exact hacc_ne
              · split
                · split
                  · exact hacc_ne
                  · dsimp only; rw [ba_size_set]; exact hacc_ne
                · exact hacc_ne
          rehash (i + 1) acc' hacc'_ne
        else
          rehash (i + 1) acc hacc_ne
      else acc
    termination_by s.ctrl.size - i
    rehash 0 init hinit_ne
  else s

private theorem grow_spec [LawfulBEq α] [LawfulHashable α]
    (s : FlatKeySet α) (hne : s.ctrl.size ≠ 0) (hwf : s.WF) (sampleKey : α) :
    (grow s hne sampleKey).WF ∧ ∀ x, x ∈ grow s hne sampleKey ↔ x ∈ s := by
  unfold grow
  dsimp only
  split
  · rename_i hle
    have hpow := s.h_empty_or_pow2.resolve_left hne
    set newCap := s.ctrl.size * 2
    have hcap_lt : newCap - 1 < USize.size := by
      have := USize.le_size; unfold maxFlatKeyCap at hle; omega
    set newMask : USize := USize.ofNat (newCap - 1)
    have hmask : newMask.toNat + 1 = newCap := by
      rw [USize.toNat_ofNat_of_lt' hcap_lt]; omega
    have hpow2 : ∃ b, newMask.toNat + 1 = 2 ^ b := by
      obtain ⟨b, hb⟩ := hpow.2.1
      exact ⟨b + 1, by rw [hmask, Nat.pow_succ]; omega⟩
    let init : FlatKeySet α :=
      ⟨ByteArray.ofFn (n := newCap) fun _ => (0 : UInt8),
       Array.replicate newCap sampleKey,
       newMask, 0, s.overflow,
       .inr ⟨by rw [ByteArray.size_ofFn]; exact hmask, hpow2, hmask.symm ▸ hle⟩,
       by rw [Array.size_replicate, ByteArray.size_ofFn]⟩
    have hinit_wf : init.WF := by
      unfold WF init; dsimp only
      intro i hi hne0
      have h0 : (ByteArray.ofFn (n := newCap) fun _ => (0 : UInt8)).get i hi = 0 := by
        change (ByteArray.ofFn (n := newCap) fun _ => (0 : UInt8)).data[i] = 0
        simp
      exact absurd h0 hne0
    have hinit_mem : ∀ x, x ∈ init ↔ x ∈ s.overflow := by
      intro x; constructor
      · rintro (⟨i, hi, hne0, _⟩ | hov)
        · have h0 : (ByteArray.ofFn (n := newCap) fun _ => (0 : UInt8)).get i hi = 0 := by
            change (ByteArray.ofFn (n := newCap) fun _ => (0 : UInt8)).data[i] = 0
            simp
          exact absurd h0 hne0
        · exact hov
      · exact Or.inr
    have hrehash : ∀ (i : Nat) (acc : FlatKeySet α) (hacc_ne : acc.ctrl.size ≠ 0),
        acc.WF →
        (∀ x, x ∈ acc ↔ (∃ (j : Nat) (hj : j < i), ∃ (hj' : j < s.ctrl.size),
          s.ctrl.get j hj' ≠ 0 ∧ s.keys[j]'(s.h_keys.symm ▸ hj') = x) ∨ x ∈ s.overflow) →
        let r := grow.rehash s i acc hacc_ne
        r.WF ∧ ∀ x, x ∈ r ↔ x ∈ s := by
      intro i
      induction hn : s.ctrl.size - i generalizing i with
      | zero =>
        intro acc hacc_ne hacc_wf hacc_mem
        have hge : ¬ i < s.ctrl.size := by omega
        unfold grow.rehash
        simp only [hge, ↓reduceDIte]
        refine ⟨hacc_wf, fun x => ?_⟩
        rw [hacc_mem x]
        constructor
        · rintro (⟨j, _, hj', hcj, hkj⟩ | hov)
          · exact .inl ⟨j, hj', hcj, hkj⟩
          · exact .inr hov
        · rintro (⟨j, hj', hcj, hkj⟩ | hov)
          · exact .inl ⟨j, by omega, hj', hcj, hkj⟩
          · exact .inr hov
      | succ rem ih =>
        intro acc hacc_ne hacc_wf hacc_mem
        have hi : i < s.ctrl.size := by omega
        unfold grow.rehash
        simp only [hi, ↓reduceDIte]
        by_cases hci : s.ctrl.get i hi != 0
        · simp only [hci, ↓reduceIte]
          have hci' : s.ctrl.get i hi ≠ 0 := by simpa using hci
          have hins := insertNoGrow_spec acc hacc_ne hacc_wf (s.keys[i]'(s.h_keys.symm ▸ hi))
          apply ih (i + 1) (by omega) _ _ hins.1
          intro x
          rw [hins.2.2 x, hacc_mem x]
          constructor
          · rintro (rfl | ⟨j, hj, hj', hcj, hkj⟩ | hov)
            · exact .inl ⟨i, Nat.lt_succ_self i, hi, hci', rfl⟩
            · exact .inl ⟨j, Nat.lt_succ_of_lt hj, hj', hcj, hkj⟩
            · exact .inr hov
          · rintro (⟨j, hj, hj', hcj, hkj⟩ | hov)
            · by_cases hlt : j < i
              · exact .inr (.inl ⟨j, hlt, hj', hcj, hkj⟩)
              · have heq : j = i := by omega
                subst heq
                exact .inl hkj.symm
            · exact .inr (.inr hov)
        · simp only [hci, Bool.false_eq_true, ↓reduceIte]
          have hci0 : s.ctrl.get i hi = 0 := by simpa using hci
          apply ih (i + 1) (by omega) acc hacc_ne hacc_wf
          intro x
          rw [hacc_mem x]
          constructor
          · rintro (⟨j, hj, hj', hcj, hkj⟩ | hov)
            · exact .inl ⟨j, Nat.lt_succ_of_lt hj, hj', hcj, hkj⟩
            · exact .inr hov
          · rintro (⟨j, hj, hj', hcj, hkj⟩ | hov)
            · by_cases hlt : j < i
              · exact .inl ⟨j, hlt, hj', hcj, hkj⟩
              · have heq : j = i := by omega
                subst heq
                exact absurd hci0 hcj
            · exact .inr hov
    exact hrehash 0 init (by simp [init, ByteArray.size_ofFn]; omega) hinit_wf
      (fun x => by rw [hinit_mem]; simp)
  · exact ⟨hwf, fun _ => Iff.rfl⟩

/-- Single-probe membership check + insertion. Allocates nothing on hits, and grows at 70% load. -/
@[inline]
def containsThenInsert (s : FlatKeySet α) (k : α) (initCap : Nat := 256) : Bool × FlatKeySet α :=
  if h0 : s.ctrl.size == 0 then
    if s.overflow.isEmpty then
      (false, singletonCap k initCap)
    else
      let (present, ov') := s.overflow.containsThenInsert k
      (present, { s with overflow := ov' })
  else
    have hne : s.ctrl.size ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    let (present, s') := insertNoGrow s hne k
    if present then (true, s')
    else if hne' : s'.ctrl.size == 0 then (false, s')
    else if s'.count * 10 >= s'.ctrl.size * 7 then
      (false, grow s' (fun h => hne' (beq_iff_eq.mpr h)) k)
    else (false, s')

theorem containsThenInsert_spec [LawfulBEq α] [LawfulHashable α]
    (s : FlatKeySet α) (hwf : s.WF) (k : α) (initCap : Nat := 256) :
    let res := s.containsThenInsert k initCap
    res.2.WF ∧ res.1 = s.contains k ∧ ∀ x, x ∈ res.2 ↔ x = k ∨ x ∈ s := by
  unfold containsThenInsert
  by_cases h0 : s.ctrl.size == 0
  · simp only [h0, ↓reduceDIte]
    have hsz0 : s.ctrl.size = 0 := beq_iff_eq.mp h0
    by_cases hov_emp : s.overflow.isEmpty
    · simp only [hov_emp, ↓reduceIte]
      have hnot_mem : ∀ x, x ∉ s := by
        rintro x (⟨i, hi, _, _⟩ | hov)
        · omega
        · exact Std.HashSet.isEmpty_iff_forall_not_mem.mp hov_emp x hov
      have hcont_f : s.contains k = false := by
        cases hc : s.contains k
        · rfl
        · exact absurd ((contains_iff_mem hwf k).mp hc) (hnot_mem k)
      refine ⟨singletonCap_wf k initCap, hcont_f.symm, fun x => ?_⟩
      rw [mem_singletonCap]
      exact ⟨Or.inl, fun h => h.elim id (fun hx => absurd hx (hnot_mem x))⟩
    · simp only [hov_emp, Bool.false_eq_true, ↓reduceIte]
      have hwf_ov : ({ s with overflow := (s.overflow.containsThenInsert k).2 } : FlatKeySet α).WF := by
        unfold WF at hwf ⊢; exact hwf
      have hfst : (s.overflow.containsThenInsert k).1 = s.contains k := by
        rw [Std.HashSet.containsThenInsert_fst]
        unfold contains; simp [h0]
      refine ⟨hwf_ov, hfst, fun x => ?_⟩
      change (∃ i hi, s.ctrl.get i hi ≠ 0 ∧ s.keys[i]'(s.h_keys.symm ▸ hi) = x) ∨ x ∈ (s.overflow.containsThenInsert k).2 ↔ _
      rw [Std.HashSet.containsThenInsert_snd, Std.HashSet.mem_insert, beq_iff_eq]
      constructor
      · rintro (⟨i, hi, _, _⟩ | (rfl | hov))
        · omega
        · exact .inl rfl
        · exact .inr (.inr hov)
      · rintro (rfl | (⟨i, hi, _, _⟩ | hov))
        · exact .inr (.inl rfl)
        · omega
        · exact .inr (.inr hov)
  · simp only [h0, Bool.false_eq_true, ↓reduceDIte]
    have hne : s.ctrl.size ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    have hins := insertNoGrow_spec s hne hwf k
    dsimp only at hins
    rcases hpair : insertNoGrow s hne k with ⟨present, s'⟩
    rw [hpair] at hins
    dsimp only at hins ⊢
    change (let r := if present = true then (true, s')
      else if hne' : (s'.ctrl.size == 0) = true then (false, s')
      else if s'.count * 10 ≥ s'.ctrl.size * 7 then (false, s'.grow (fun h => hne' (beq_iff_eq.mpr h)) k)
      else (false, s'); r.2.WF ∧ r.1 = s.contains k ∧ ∀ x, x ∈ r.2 ↔ x = k ∨ x ∈ s)
    cases present
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hne' : s'.ctrl.size == 0
      · simp only [hne', ↓reduceDIte]
        exact hins
      · simp only [hne', Bool.false_eq_true, ↓reduceDIte]
        by_cases hgrow : s'.count * 10 >= s'.ctrl.size * 7
        · simp only [hgrow, ↓reduceIte]
          have hg := grow_spec s' (fun h => hne' (beq_iff_eq.mpr h)) hins.1 k
          exact ⟨hg.1, hins.2.1, fun x => (hg.2 x).trans (hins.2.2 x)⟩
        · simp only [hgrow, ↓reduceIte]
          exact hins
    · simp only [↓reduceIte]
      exact hins

end FlatKeySet

end Veil.ModelChecker.Concrete

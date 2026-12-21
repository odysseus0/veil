module

public import Veil.Core.Tools.ModelChecker.Concrete.Core
public import Veil.Core.Tools.ModelChecker.Concrete.TraceRecovery

@[expose] public section

namespace Veil.ModelChecker.Concrete

/-! # Flat Unboxed Open-Addressing Visited Table (`FlatNatLog`) + `SequentialLog`

For 63-bit `Nat` fingerprints (`StateFingerprint.ofHashNat`), stores the hot visited set in a
flat `Array Nat` of unboxed tagged scalars (8 bytes per slot, inline sentinel `2^63 - 1`,
power-of-2 capacity, linear probing) completely separated from the cold append-only parent-trace
array `entries : Array (Nat × LogEntry Nat κ)`.

Duplicate hits (~90% of transitions) touch only 1 cache line in `slots` with zero heap
allocations, zero `LogEntry` construction, and zero reads of `entries`.

Pure Lean, zero `unsafe`, zero `@[implemented_by]`, zero `sorry`, strictly 3 standard axioms. -/

/-- Inline empty-slot sentinel (`0`, a compile-time immediate scalar `lean_unsigned_to_nat(0u)`).
    Key `0` (if ever encountered) is stored in `overflow`. -/
abbrev sentinelNat : Nat := 0

/-- Maximum slot capacity (`2^29` slots = 4 GiB, guarantees `mask + 2 < 2^32 ≤ USize.size`). -/
abbrev maxFlatCap : Nat := 2 ^ 29

/-- Initial slot capacity (256 slots = 2 KiB, L1d resident). -/
abbrev initFlatCap : Nat := 256

/-- Fast 64-bit avalanche mixer for `Nat` keys into `[0, mask]`. -/
@[inline] def mixSlot (k : Nat) (mask : USize) : USize :=
  let w : UInt64 := k.toUInt64
  let h := (w ^^^ (w >>> 30)) * 0xbf58476d1ce4e5b9
  (h ^^^ (h >>> 27)).toUSize &&& mask

theorem usize_and_mask_lt {mask : USize} {n : Nat}
    (hsz : mask.toNat + 1 = n) (x : USize) : (x &&& mask).toNat < n := by
  have hle : (x &&& mask).toNat ≤ mask.toNat := by
    rw [USize.toNat_and]
    exact Nat.and_le_right
  omega

theorem mixSlot_lt {mask : USize} {n : Nat}
    (hsz : mask.toNat + 1 = n) (k : Nat) : (mixSlot k mask).toNat < n :=
  usize_and_mask_lt hsz _

private theorem usize_eq_of_toNat_eq {a b : USize} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  congr 1
  exact BitVec.eq_of_toNat_eq h

private theorem usize_toNat_sub_one {a : USize} (h : 0 < a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  rw [USize.toNat_sub_of_le a 1 (USize.le_iff_toNat_le.mpr (by simp; omega))]
  simp

private theorem usize_toNat_two : (2 : USize).toNat = 2 := by
  have hlt : 2 < USize.size := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 32) USize.le_size
  exact USize.toNat_ofNat_of_lt' hlt

private theorem usize_numBits_ge : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size

private theorem usize_and_mask_pow2_eq_mod {mask : USize} {b : Nat}
    (hPow2 : mask.toNat + 1 = 2 ^ b) (x : USize) :
    (x &&& mask).toNat = x.toNat % (mask.toNat + 1) := by
  rw [USize.toNat_and, hPow2]
  have hm : mask.toNat = 2 ^ b - 1 := by omega
  rw [hm]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat b

private theorem usize_step_toNat {mask : USize} {b : Nat}
    (hPow2 : mask.toNat + 1 = 2 ^ b) (hcap : mask.toNat + 1 ≤ maxFlatCap)
    (i : USize) (hi : i.toNat < mask.toNat + 1) :
    ((i + 1) &&& mask).toNat = (i.toNat + 1) % (mask.toNat + 1) := by
  rw [usize_and_mask_pow2_eq_mod hPow2]
  have hlt : i.toNat + 1 < USize.size := by
    have := USize.le_size
    unfold maxFlatCap at hcap
    omega
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hlt]

private theorem dist_step_eq {cap start i : Nat}
    (hcap : 0 < cap) (hstart : start < cap) (hi : i < cap) :
    ((start + ((i + cap - start) % cap)) % cap) = i := by
  by_cases h : start ≤ i
  · have h1 : (i + cap - start) % cap = i - start := by
      rw [show i + cap - start = (i - start) + cap by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [h1, show start + (i - start) = i by omega, Nat.mod_eq_of_lt hi]
  · have h1 : (i + cap - start) % cap = i + cap - start := Nat.mod_eq_of_lt (by omega)
    rw [h1, show start + (i + cap - start) = i + cap by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]

private theorem dist_add_mod {cap start d : Nat}
    (hstart : start < cap) (hd : d < cap) :
    (((start + d) % cap) + cap - start) % cap = d := by
  by_cases h : start + d < cap
  · rw [Nat.mod_eq_of_lt h,
        show start + d + cap - start = d + cap by omega,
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

/-- Probe-chain well-formedness for a flat open-addressing `Array Nat` table:
    every non-sentinel (`≠ 0`) slot has every slot strictly before it along its cyclic
    linear-probe chain from `mixSlot key mask` also non-sentinel. -/
def ProbeWF (slots : Array Nat) (mask : USize) : Prop :=
  ∀ (i : Nat) (hi : i < slots.size),
    slots[i] ≠ sentinelNat →
      ∀ (d : Nat), d < (i + slots.size - (mixSlot slots[i] mask).toNat) % slots.size →
        ∀ (h : ((mixSlot slots[i] mask).toNat + d) % slots.size < slots.size),
          slots[((mixSlot slots[i] mask).toNat + d) % slots.size] ≠ sentinelNat

/-- Zero-allocation linear-probe loop on `slots : Array Nat`.
    Returns:
    - `pos` (`pos.toNat < slots.size`) if an empty slot (`sentinelNat`) was found,
    - `mask + 1` if `k` was found in `slots`,
    - `mask + 2` if `fuel` reached 0 (table full). -/
def probeLoop (slots : @& Array Nat) (mask : USize)
    (hsz : mask.toNat + 1 = slots.size)
    (k : @& Nat) (fuel i : USize) (hi : i.toNat < slots.size) : USize :=
  if hfuel : fuel == 0 then
    mask + 2
  else
    let cur := slots.uget i hi
    if cur == k then
      mask + 1
    else if cur == sentinelNat then
      i
    else
      let nextI := (i + 1) &&& mask
      probeLoop slots mask hsz k (fuel - 1) nextI (usize_and_mask_lt hsz _)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := by
    by_contra h0
    apply hfuel
    exact beq_iff_eq.mpr (usize_eq_of_toNat_eq (by simp; omega))
  rw [usize_toNat_sub_one hpos]; omega

/-- Inductive specification of `probeLoop` starting at `(start + d) % cap`. -/
private theorem probeLoop_spec (slots : Array Nat) (mask : USize)
    (hsz : mask.toNat + 1 = slots.size)
    (hPow2 : ∃ b, mask.toNat + 1 = 2 ^ b)
    (hcap : mask.toNat + 1 ≤ maxFlatCap)
    (k : Nat)
    (fuel i : USize) (hi : i.toNat < slots.size)
    (start d : Nat)
    (hi_eq : i.toNat = (start + d) % slots.size)
    (hprev : ∀ d', d' < d → ∀ (h' : (start + d') % slots.size < slots.size),
      slots[(start + d') % slots.size] ≠ k ∧ slots[(start + d') % slots.size] ≠ sentinelNat) :
    let res := probeLoop slots mask hsz k fuel i hi
    (res = mask + 1 → ∃ j, ∃ (hj : j < slots.size), slots[j] = k) ∧
    (res = mask + 2 → ∀ d', d' < d + fuel.toNat → ∀ (h' : (start + d') % slots.size < slots.size),
      slots[(start + d') % slots.size] ≠ k ∧ slots[(start + d') % slots.size] ≠ sentinelNat) ∧
    (res ≠ mask + 1 → res ≠ mask + 2 →
      ∃ (hres : res.toNat < slots.size) (dFinal : Nat),
        dFinal < d + fuel.toNat ∧
        res.toNat = (start + dFinal) % slots.size ∧
        slots[res.toNat] = sentinelNat ∧
        (∀ d', d' < dFinal → ∀ (h' : (start + d') % slots.size < slots.size),
          slots[(start + d') % slots.size] ≠ k ∧ slots[(start + d') % slots.size] ≠ sentinelNat)) := by
  induction fuel_val : fuel.toNat generalizing fuel i d with
  | zero =>
    have hf0 : fuel = 0 := usize_eq_of_toNat_eq (by simpa using fuel_val)
    subst hf0
    unfold probeLoop
    simp only [beq_self_eq_true, ↓reduceDIte]
    have hne12 : mask + 2 ≠ mask + 1 := by
      intro heq
      have h1 : (mask + 2).toNat = (mask + 1).toNat := congrArg USize.toNat heq
      have hszU := usize_numBits_ge
      unfold maxFlatCap at hcap
      rw [USize.toNat_add, USize.toNat_add, usize_toNat_two, USize.toNat_one,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    exact ⟨fun h => absurd h hne12, fun _ d' hd' h' => hprev d' (by simp at hd'; exact hd') h',
           fun _ h2 => absurd rfl h2⟩
  | succ m ih =>
    have hfuel_ne : (fuel == 0) = false := by
      cases h : (fuel == 0)
      · rfl
      · have h0 : fuel.toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
        omega
    unfold probeLoop
    simp only [hfuel_ne, Bool.false_eq_true, ↓reduceDIte]
    have huget : slots.uget i hi = slots[i.toNat] := rfl
    rw [huget]
    by_cases hck : slots[i.toNat] = k
    · simp only [hck, beq_self_eq_true, ↓reduceIte]
      have hne12 : mask + 1 ≠ mask + 2 := by
        intro heq
        have h1 : (mask + 1).toNat = (mask + 2).toNat := congrArg USize.toNat heq
        have hszU := usize_numBits_ge
        unfold maxFlatCap at hcap
        rw [USize.toNat_add, USize.toNat_add, usize_toNat_two, USize.toNat_one,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
      exact ⟨fun _ => ⟨i.toNat, hi, hck⟩, fun h => absurd h hne12, fun h1 _ => absurd rfl h1⟩
    · have hck_b : (slots[i.toNat] == k) = false := beq_false_of_ne hck
      simp only [hck_b, Bool.false_eq_true, ↓reduceIte]
      by_cases hcs : slots[i.toNat] = sentinelNat
      · simp only [hcs, beq_self_eq_true, ↓reduceIte]
        have hne1 : i ≠ mask + 1 := by
          intro heq
          have h1 : i.toNat = (mask + 1).toNat := congrArg USize.toNat heq
          have hszU := usize_numBits_ge
          unfold maxFlatCap at hcap
          rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)] at h1
          omega
        have hne2 : i ≠ mask + 2 := by
          intro heq
          have h1 : i.toNat = (mask + 2).toNat := congrArg USize.toNat heq
          have hszU := usize_numBits_ge
          unfold maxFlatCap at hcap
          rw [USize.toNat_add, usize_toNat_two, Nat.mod_eq_of_lt (by omega)] at h1
          omega
        exact ⟨fun h => absurd h hne1, fun h => absurd h hne2,
               fun _ _ => ⟨hi, d, by omega, hi_eq, trivial, hprev⟩⟩
      · have hcs_b : (slots[i.toNat] == sentinelNat) = false := beq_false_of_ne hcs
        simp only [hcs_b, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨b, hb⟩ := hPow2
        have hnext_eq : ((i + 1) &&& mask).toNat = (start + (d + 1)) % slots.size := by
          rw [usize_step_toNat hb hcap i (by omega), hsz, hi_eq, add_mod_step]
        have hprev' : ∀ d', d' < d + 1 → ∀ (h' : (start + d') % slots.size < slots.size),
            slots[(start + d') % slots.size] ≠ k ∧ slots[(start + d') % slots.size] ≠ sentinelNat := by
          intro d' hd' h'
          by_cases hlt : d' < d
          · exact hprev d' hlt h'
          · have heq : d' = d := by omega
            subst d'
            have hidx : (start + d) % slots.size = i.toNat := hi_eq.symm
            simpa only [hidx] using And.intro hck hcs
        have hm : (fuel - 1).toNat = m := by
          rw [usize_toNat_sub_one (by omega)]; omega
        have hrec := ih (fuel - 1) ((i + 1) &&& mask) (usize_and_mask_lt hsz _) (d + 1)
          hnext_eq hprev' hm
        have hadd : d + 1 + m = d + (m + 1) := by omega
        rw [hadd] at hrec
        exact hrec

private theorem not_in_slots_of_empty_probe {slots : Array Nat} {mask : USize}
    (hsz : mask.toNat + 1 = slots.size)
    (hwf : ProbeWF slots mask)
    (k : Nat) (hk : k ≠ sentinelNat)
    (dFinal : Nat)
    (hpos_lt : ((mixSlot k mask).toNat + dFinal) % slots.size < slots.size)
    (hsent : slots[((mixSlot k mask).toNat + dFinal) % slots.size] = sentinelNat)
    (hprev : ∀ d', d' < dFinal → ∀ (h' : ((mixSlot k mask).toNat + d') % slots.size < slots.size),
      slots[((mixSlot k mask).toNat + d') % slots.size] ≠ k ∧
      slots[((mixSlot k mask).toNat + d') % slots.size] ≠ sentinelNat) :
    ∀ (j : Nat) (hj : j < slots.size), slots[j] ≠ k := by
  intro j hj hjk
  have hcap_pos : 0 < slots.size := by omega
  have hstart : (mixSlot k mask).toNat < slots.size := mixSlot_lt hsz k
  let dist := (j + slots.size - (mixSlot k mask).toNat) % slots.size
  have hdist_step : ((mixSlot k mask).toNat + dist) % slots.size = j :=
    dist_step_eq hcap_pos hstart hj
  by_cases hlt : dist < dFinal
  · have hne := (hprev dist hlt (by rw [hdist_step]; exact hj)).1
    simp only [hdist_step] at hne
    exact hne hjk
  · by_cases heq : dist = dFinal
    · have hpos_eq : ((mixSlot k mask).toNat + dFinal) % slots.size = j := by
        rw [← heq]; exact hdist_step
      simp only [hpos_eq] at hsent
      exact hk (hjk.symm.trans hsent)
    · have hgt : dFinal < dist := by omega
      have hne_sent : slots[j] ≠ sentinelNat := by rw [hjk]; exact hk
      have hchain := hwf j hj hne_sent dFinal (by simpa [hjk] using hgt)
        (by simpa [hjk] using hpos_lt)
      simp only [hjk] at hchain
      exact hchain hsent

private theorem not_in_slots_of_full_probe {slots : Array Nat} {mask : USize}
    (hsz : mask.toNat + 1 = slots.size)
    (k : Nat)
    (hall : ∀ d', d' < slots.size → ∀ (h' : ((mixSlot k mask).toNat + d') % slots.size < slots.size),
      slots[((mixSlot k mask).toNat + d') % slots.size] ≠ k ∧
      slots[((mixSlot k mask).toNat + d') % slots.size] ≠ sentinelNat) :
    ∀ (j : Nat) (hj : j < slots.size), slots[j] ≠ k := by
  intro j hj hjk
  have hcap_pos : 0 < slots.size := by omega
  have hstart : (mixSlot k mask).toNat < slots.size := mixSlot_lt hsz k
  let dist := (j + slots.size - (mixSlot k mask).toNat) % slots.size
  have hdist_lt : dist < slots.size := Nat.mod_lt _ hcap_pos
  have hdist_step : ((mixSlot k mask).toNat + dist) % slots.size = j :=
    dist_step_eq hcap_pos hstart hj
  have hne := (hall dist hdist_lt (by rw [hdist_step]; exact hj)).1
  simp only [hdist_step] at hne
  exact hne hjk

private theorem probeWF_set_empty {slots : Array Nat} {mask : USize}
    (hsz : mask.toNat + 1 = slots.size)
    (hwf : ProbeWF slots mask)
    (k : Nat) (hk : k ≠ sentinelNat)
    (pos : USize) (hpos : pos.toNat < slots.size)
    (dFinal : Nat) (hd_lt : dFinal < slots.size)
    (hpos_eq : pos.toNat = ((mixSlot k mask).toNat + dFinal) % slots.size)
    (hprev : ∀ d', d' < dFinal → ∀ (h' : ((mixSlot k mask).toNat + d') % slots.size < slots.size),
      slots[((mixSlot k mask).toNat + d') % slots.size] ≠ k ∧
      slots[((mixSlot k mask).toNat + d') % slots.size] ≠ sentinelNat) :
    ProbeWF (slots.uset pos k hpos) mask := by
  intro i hi hne
  have hsz' : (slots.uset pos k hpos).size = slots.size := Array.size_uset ..
  have hi' : i < slots.size := by omega
  have hget : ∀ (idx : Nat) (hidx : idx < (slots.uset pos k hpos).size),
      (slots.uset pos k hpos)[idx] = if pos.toNat = idx then k else slots[idx]'(by omega) := by
    intro idx hidx
    show (slots.set pos.toNat k hpos)[idx] = _
    exact Array.getElem_set ..
  rw [hget i hi] at hne ⊢
  by_cases hpi : pos.toNat = i
  · simp only [hpi, ↓reduceIte] at hne ⊢
    intro d hd hlt
    rw [hget _ hlt]
    have hstart : (mixSlot k mask).toNat < slots.size := mixSlot_lt hsz k
    have hdist : (i + (slots.uset pos k hpos).size - (mixSlot k mask).toNat) % (slots.uset pos k hpos).size = dFinal := by
      rw [hsz', ← hpi, hpos_eq]
      exact dist_add_mod hstart hd_lt
    rw [hdist] at hd
    split
    · exact hk
    · simp only [hsz'] at hlt ⊢
      exact (hprev d hd hlt).2
  · simp only [hpi, ↓reduceIte] at hne ⊢
    have hchain := hwf i hi' hne
    intro d hd hlt
    rw [hget _ hlt]
    split
    · exact hk
    · simp only [hsz'] at hd hlt ⊢
      exact hchain d hd hlt

/-- Insert a single key `k < sentinelNat` into `slots` (used during rehash). -/
def rehashInsertOne (slots : Array Nat) (mask : USize)
    (hsz : mask.toNat + 1 = slots.size) (k : Nat) : Array Nat :=
  let start := mixSlot k mask
  let res := probeLoop slots mask hsz k (mask + 1) start (mixSlot_lt hsz k)
  if hres : res.toNat < slots.size then
    slots.uset res k hres
  else
    slots

theorem size_rehashInsertOne (slots : Array Nat) (mask : USize)
    (hsz : mask.toNat + 1 = slots.size) (k : Nat) :
    (rehashInsertOne slots mask hsz k).size = slots.size := by
  unfold rehashInsertOne
  dsimp only
  split
  · exact Array.size_uset ..
  · rfl

private theorem rehashInsertOne_spec (slots : Array Nat) (mask : USize)
    (hsz : mask.toNat + 1 = slots.size)
    (hPow2 : ∃ b, mask.toNat + 1 = 2 ^ b)
    (hcap : mask.toNat + 1 ≤ maxFlatCap)
    (hwf : ProbeWF slots mask)
    (k : Nat) (hk : k ≠ sentinelNat)
    (hfree : ∃ j, ∃ (hj : j < slots.size), slots[j] = sentinelNat) :
    let slots' := rehashInsertOne slots mask hsz k
    ProbeWF slots' mask ∧
    (∀ x, x ≠ sentinelNat → ((∃ i, ∃ (hi : i < slots'.size), slots'[i] = x) ↔
      (∃ i, ∃ (hi : i < slots.size), slots[i] = x) ∨ x = k)) := by
  have hfuel_toNat : (mask + 1).toNat = slots.size := by
    have hszU := usize_numBits_ge
    unfold maxFlatCap at hcap
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega), hsz]
  have hstart_mod : (mixSlot k mask).toNat = ((mixSlot k mask).toNat + 0) % slots.size := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt (mixSlot_lt hsz k)]
  have hspec := probeLoop_spec slots mask hsz hPow2 hcap k (mask + 1) (mixSlot k mask)
    (mixSlot_lt hsz k) (mixSlot k mask).toNat 0 hstart_mod (fun _ h => absurd h (Nat.not_lt_zero _))
  unfold rehashInsertOne
  dsimp only
  generalize probeLoop slots mask hsz k (mask + 1) (mixSlot k mask) (mixSlot_lt hsz k) = res at hspec ⊢
  obtain ⟨hfound, hfull, hempty⟩ := hspec
  by_cases h1 : res = mask + 1
  · have hlt_false : ¬ res.toNat < slots.size := by rw [h1, hfuel_toNat]; omega
    simp only [hlt_false, ↓reduceDIte]
    refine ⟨hwf, fun x _ => ⟨fun h => Or.inl h, fun h => ?_⟩⟩
    rcases h with h | rfl
    · exact h
    · exact hfound h1
  · by_cases h2 : res = mask + 2
    · exfalso
      obtain ⟨j, hj, hjs⟩ := hfree
      have hcap_pos : 0 < slots.size := by omega
      have hstart : (mixSlot k mask).toNat < slots.size := mixSlot_lt hsz k
      let dist := (j + slots.size - (mixSlot k mask).toNat) % slots.size
      have hdist_lt : dist < 0 + (mask + 1).toNat := by rw [Nat.zero_add, hfuel_toNat]; exact Nat.mod_lt _ hcap_pos
      have hdist_step : ((mixSlot k mask).toNat + dist) % slots.size = j :=
        dist_step_eq hcap_pos hstart hj
      have hne := (hfull h2 dist hdist_lt (by rw [hdist_step]; exact hj)).2
      simp only [hdist_step] at hne
      exact hne hjs
    · obtain ⟨hres_lt, dFinal, hd_lt, hpos_eq, hsent, hprev⟩ := hempty h1 h2
      simp only [hres_lt, ↓reduceDIte]
      have hd_lt' : dFinal < slots.size := by omega
      refine ⟨probeWF_set_empty hsz hwf k hk res hres_lt dFinal hd_lt' hpos_eq hprev, ?_⟩
      intro x hx
      have hsz' : (slots.uset res k hres_lt).size = slots.size := Array.size_uset ..
      constructor
      · rintro ⟨i, hi, hix⟩
        have hget : (slots.uset res k hres_lt)[i] = if res.toNat = i then k else slots[i]'(by omega) := by
          show (slots.set res.toNat k hres_lt)[i] = _
          exact Array.getElem_set ..
        rw [hget] at hix
        split at hix
        · exact Or.inr hix.symm
        · exact Or.inl ⟨i, by omega, hix⟩
      · intro hx_or
        rcases hx_or with ⟨i, hi, hix⟩ | hxk
        · refine ⟨i, by omega, ?_⟩
          have hsz_s : (slots.set res.toNat k hres_lt).size = slots.size := Array.size_set ..
          show (slots.set res.toNat k hres_lt)[i]'(by omega) = x
          rw [Array.getElem_set]
          split
          · rename_i heq; simp only [← heq] at hix; rw [hsent] at hix; omega
          · exact hix
        · subst x
          refine ⟨res.toNat, by omega, ?_⟩
          have hsz_s : (slots.set res.toNat k hres_lt).size = slots.size := Array.size_set ..
          show (slots.set res.toNat k hres_lt)[res.toNat]'(by omega) = k
          simp

/-- Count of non-sentinel slots in `slots`. -/
private def countUsed (slots : Array Nat) : Nat :=
  slots.foldl (fun acc w => if w == sentinelNat then acc else acc + 1) 0

private theorem countUsed_lt_implies_exists_sentinel (slots : Array Nat)
    (h : countUsed slots < slots.size) :
    ∃ j, ∃ (hj : j < slots.size), slots[j] = sentinelNat := by
  by_contra hall
  have hall' : ∀ (j : Nat) (hj : j < slots.size), slots[j] ≠ sentinelNat :=
    fun j hj hEq => hall ⟨j, hj, hEq⟩
  have hge : ∀ (l : List Nat), (∀ w ∈ l, w ≠ sentinelNat) →
      l.foldl (fun acc w => if w == sentinelNat then acc else acc + 1) 0 = l.length := by
    intro l
    suffices ∀ init, (∀ w ∈ l, w ≠ sentinelNat) →
        l.foldl (fun acc w => if w == sentinelNat then acc else acc + 1) init = init + l.length by
      simpa using this 0
    induction l with
    | nil => intro init _; simp
    | cons hd tl ih =>
      intro init hne
      have hhd : (hd == sentinelNat) = false := beq_false_of_ne (hne hd (List.mem_cons_self ..))
      simp only [List.foldl_cons, hhd, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih (init + 1) (fun w hw => hne w (List.mem_cons_of_mem hd hw))]
      omega
  have heq : countUsed slots = slots.size := by
    unfold countUsed
    rw [← Array.foldl_toList, hge slots.toList]
    · exact Array.length_toList
    · intro w hw
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hw)
      exact hall' j hj
  omega

private theorem countUsed_rehashInsertOne_le (slots : Array Nat) (mask : USize)
    (hsz : mask.toNat + 1 = slots.size) (k : Nat) :
    countUsed (rehashInsertOne slots mask hsz k) ≤ countUsed slots + 1 := by
  unfold rehashInsertOne
  dsimp only
  split
  · rename_i hres
    unfold countUsed
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have hset : (slots.uset _ k hres).toList = slots.toList.set _ k := Array.toList_set ..
    rw [hset]
    suffices ∀ (l : List Nat) (idx : Nat) (init : Nat),
        (l.set idx k).foldl (fun acc w => if w == sentinelNat then acc else acc + 1) init ≤
        l.foldl (fun acc w => if w == sentinelNat then acc else acc + 1) init + 1 by
      exact this slots.toList _ 0
    intro l
    induction l with
    | nil => intro _ init; simp
    | cons hd tl ih =>
      intro idx init
      cases idx with
      | zero =>
        simp only [List.set_cons_zero, List.foldl_cons]
        have hmono : ∀ (l' : List Nat) (a b : Nat), a ≤ b →
            l'.foldl (fun acc w => if w == sentinelNat then acc else acc + 1) a ≤
            l'.foldl (fun acc w => if w == sentinelNat then acc else acc + 1) b := by
          intro l'
          induction l' with
          | nil => intro a b h; exact h
          | cons x xs ih' =>
            intro a b h; simp only [List.foldl_cons]
            split <;> exact ih' _ _ (by omega)
        have hadd1 : ∀ (l' : List Nat) (a : Nat),
            l'.foldl (fun acc w => if w == sentinelNat then acc else acc + 1) (a + 1) =
            l'.foldl (fun acc w => if w == sentinelNat then acc else acc + 1) a + 1 := by
          intro l'
          induction l' with
          | nil => intro a; rfl
          | cons x xs ih' =>
            intro a; simp only [List.foldl_cons]
            split
            · exact ih' a
            · exact ih' (a + 1)
        rw [← hadd1]
        apply hmono
        split <;> split <;> omega
      | succ n =>
        simp only [List.set_cons_succ, List.foldl_cons]
        exact ih n _
  · omega

private theorem countUsed_replicate_sentinel (n : Nat) :
    countUsed (Array.replicate n sentinelNat) = 0 := by
  unfold countUsed
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.foldl_cons, beq_self_eq_true, ↓reduceIte]
    exact ih

/-- Rehash all non-sentinel keys from `oldSlots` into `newSlots` starting at index `idx`. -/
def rehashLoop (oldSlots : @& Array Nat) (newSlots : Array Nat) (newMask : USize)
    (hnew : newMask.toNat + 1 = newSlots.size) (idx : Nat) : Array Nat :=
  if hidx : idx < oldSlots.size then
    let w := oldSlots[idx]
    let newSlots' := if w == sentinelNat then newSlots else rehashInsertOne newSlots newMask hnew w
    have hnew' : newMask.toNat + 1 = newSlots'.size := by
      dsimp only [newSlots']
      split
      · exact hnew
      · rw [size_rehashInsertOne]; exact hnew
    rehashLoop oldSlots newSlots' newMask hnew' (idx + 1)
  else
    newSlots
termination_by oldSlots.size - idx

theorem size_rehashLoop (oldSlots newSlots : Array Nat) (newMask : USize)
    (hnew : newMask.toNat + 1 = newSlots.size) (idx : Nat) :
    (rehashLoop oldSlots newSlots newMask hnew idx).size = newSlots.size := by
  unfold rehashLoop
  split
  · rename_i hidx
    rw [size_rehashLoop]
    split
    · rfl
    · exact size_rehashInsertOne ..
  · rfl
termination_by oldSlots.size - idx

private theorem rehashLoop_spec (oldSlots newSlots : Array Nat) (newMask : USize)
    (hnew : newMask.toNat + 1 = newSlots.size)
    (hPow2 : ∃ b, newMask.toNat + 1 = 2 ^ b)
    (hcap : newMask.toNat + 1 ≤ maxFlatCap)
    (idx : Nat)
    (hwf : ProbeWF newSlots newMask)
    (hroom : countUsed newSlots + (oldSlots.size - idx) < newSlots.size) :
    let res := rehashLoop oldSlots newSlots newMask hnew idx
    ProbeWF res newMask ∧
    (∀ x, x ≠ sentinelNat →
      ((∃ i, ∃ (hi : i < res.size), res[i] = x) ↔
       (∃ i, ∃ (hi : i < newSlots.size), newSlots[i] = x) ∨
       (∃ j, ∃ (hj : j < oldSlots.size), idx ≤ j ∧ oldSlots[j] = x))) := by
  unfold rehashLoop
  split
  · rename_i hidx
    dsimp only
    by_cases hws : oldSlots[idx] = sentinelNat
    · simp only [hws, beq_self_eq_true, ↓reduceIte]
      have hrec := rehashLoop_spec oldSlots newSlots newMask hnew hPow2 hcap (idx + 1) hwf (by omega)
      refine ⟨hrec.1, fun x hx => ?_⟩
      rw [hrec.2 x hx]
      constructor
      · rintro (h | ⟨j, hj, hjge, hjx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, by omega, hjx⟩
      · rintro (h | ⟨j, hj, hjge, hjx⟩)
        · exact Or.inl h
        · by_cases hj_eq : j = idx
          · subst hj_eq; exact absurd (hjx.symm.trans hws) hx
          · exact Or.inr ⟨j, hj, by omega, hjx⟩
    · have hws_b : (oldSlots[idx] == sentinelNat) = false := beq_false_of_ne hws
      simp only [hws_b, Bool.false_eq_true, ↓reduceIte]
      have hfree := countUsed_lt_implies_exists_sentinel newSlots (by omega)
      have ⟨hwf1, hmem1⟩ := rehashInsertOne_spec newSlots newMask hnew hPow2 hcap hwf oldSlots[idx] hws hfree
      have hsz1 : (rehashInsertOne newSlots newMask hnew oldSlots[idx]).size = newSlots.size :=
        size_rehashInsertOne ..
      have hcnt1 := countUsed_rehashInsertOne_le newSlots newMask hnew oldSlots[idx]
      have hrec := rehashLoop_spec oldSlots (rehashInsertOne newSlots newMask hnew oldSlots[idx])
        newMask (by omega) hPow2 hcap (idx + 1) hwf1 (by omega)
      refine ⟨hrec.1, fun x hx => ?_⟩
      rw [hrec.2 x hx, hmem1 x hx]
      constructor
      · rintro ((h | rfl) | ⟨j, hj, hjge, hjx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨idx, hidx, Nat.le_refl _, rfl⟩
        · exact Or.inr ⟨j, hj, by omega, hjx⟩
      · rintro (h | ⟨j, hj, hjge, hjx⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hj_eq : j = idx
          · subst hj_eq; exact Or.inl (Or.inr hjx.symm)
          · exact Or.inr ⟨j, hj, by omega, hjx⟩
  · rename_i hnot
    refine ⟨hwf, fun x _ => ⟨fun h => Or.inl h, ?_⟩⟩
    rintro (h | ⟨j, hj, hjge, _⟩)
    · exact h
    · omega
termination_by oldSlots.size - idx

/-- Cold reverse scan of parallel `entryKeys[0..i)` / `entryVals[0..i)` for key `k`
    (only called during counterexample trace recovery). -/
def entriesFindRev {κ : Type} (entryKeys : Array Nat) (entryVals : Array (LogEntry Nat κ))
    (hlen : entryVals.size = entryKeys.size) (k : Nat) :
    (i : Nat) → (i ≤ entryKeys.size) → Option (LogEntry Nat κ)
  | 0, _ => none
  | i + 1, hi =>
    if entryKeys[i]'(by omega) == k then
      some (entryVals[i]'(by omega))
    else
      entriesFindRev entryKeys entryVals hlen k i (by omega)

private theorem entriesFindRev_push_go {κ : Type} (entryKeys : Array Nat)
    (entryVals : Array (LogEntry Nat κ)) (hlen : entryVals.size = entryKeys.size)
    (k0 : Nat) (e : LogEntry Nat κ) (k : Nat) (i : Nat) (hi : i ≤ entryKeys.size) :
    entriesFindRev (entryKeys.push k0) (entryVals.push e) (by simp [hlen]) k i (by rw [Array.size_push]; omega) =
      entriesFindRev entryKeys entryVals hlen k i hi := by
  induction i with
  | zero => rfl
  | succ m ih =>
    unfold entriesFindRev
    have hgetK : (entryKeys.push k0)[m]'(by rw [Array.size_push]; omega) = entryKeys[m]'(by omega) :=
      Array.getElem_push_lt (by omega)
    have hgetV : (entryVals.push e)[m]'(by rw [Array.size_push]; omega) = entryVals[m]'(by omega) :=
      Array.getElem_push_lt (by omega)
    rw [hgetK, hgetV]
    split
    · rfl
    · exact ih (by omega)

private theorem entriesFindRev_push {κ : Type} (entryKeys : Array Nat)
    (entryVals : Array (LogEntry Nat κ)) (hlen : entryVals.size = entryKeys.size)
    (k0 : Nat) (e : LogEntry Nat κ) (k : Nat) :
    entriesFindRev (entryKeys.push k0) (entryVals.push e) (by simp [hlen]) k
        (entryKeys.push k0).size (Nat.le_refl _) =
      if k0 == k then some e else entriesFindRev entryKeys entryVals hlen k entryKeys.size (Nat.le_refl _) := by
  have hstep : ∀ (n : Nat) (hn : n = entryKeys.size + 1) (hle : n ≤ (entryKeys.push k0).size),
      entriesFindRev (entryKeys.push k0) (entryVals.push e) (by simp [hlen]) k n hle =
        if k0 == k then some e else entriesFindRev entryKeys entryVals hlen k entryKeys.size (Nat.le_refl _) := by
    intro n hn hle
    subst hn
    conv => lhs; unfold entriesFindRev
    have hgetK : (entryKeys.push k0)[entryKeys.size]'(by rw [Array.size_push]; omega) = k0 := by simp
    have hgetV : (entryVals.push e)[entryKeys.size]'(by rw [Array.size_push, hlen]; omega) = e := by
      have hnot : ¬ entryKeys.size < entryVals.size := by omega
      simp [Array.getElem_push, hnot]
    rw [hgetK, hgetV]
    split
    · rfl
    · exact entriesFindRev_push_go entryKeys entryVals hlen k0 e k entryKeys.size (Nat.le_refl _)
  exact hstep _ (Array.size_push ..) (Nat.le_refl _)

/-- Flat open-addressing visited set + cold SoA append-only parent-trace log for `Nat` fingerprints.
    `entryKeys` and `entryVals` are stored as parallel arrays to avoid allocating a `Prod` box
    per distinct state (~42 MB saved on 1.75M states). -/
structure FlatNatLog (κ : Type) where
  slots : Array Nat
  mask : USize
  count : USize
  hsz : mask.toNat + 1 = slots.size
  hPow2 : ∃ b, mask.toNat + 1 = 2 ^ b
  hcap : mask.toNat + 1 ≤ maxFlatCap
  entryKeys : Array Nat
  entryVals : Array (LogEntry Nat κ)
  hEntries : entryVals.size = entryKeys.size
  overflow : Std.HashMap Nat (LogEntry Nat κ)

namespace FlatNatLog

/-- Membership in `FlatNatLog κ`: either `k ≠ sentinelNat` is in `slots`, or `k` is in `overflow`. -/
def Mem {κ : Type} (t : FlatNatLog κ) (k : Nat) : Prop :=
  (k ≠ sentinelNat ∧ ∃ i, ∃ (hi : i < t.slots.size), t.slots[i] = k) ∨ k ∈ t.overflow

instance {κ : Type} : Membership Nat (FlatNatLog κ) where
  mem t k := Mem t k

/-- Cold parent-trace lookup (only called during `recoverTrace` on counterexamples). -/
def lookup {κ : Type} (t : FlatNatLog κ) : LogLookup Nat κ := fun k =>
  if k != sentinelNat then
    match entriesFindRev t.entryKeys t.entryVals t.hEntries k t.entryKeys.size (Nat.le_refl _) with
    | some e => some e
    | none => t.overflow[k]?
  else
    t.overflow[k]?

/-- Number of distinct fingerprints recorded in `t`. -/
@[inline] def size {κ : Type} (t : FlatNatLog κ) : Nat :=
  t.entryKeys.size + t.overflow.size

/-- Materialize all `(fingerprint, LogEntry)` pairs (for tests / diagnostics). -/
def toList {κ : Type} (t : FlatNatLog κ) : List (Nat × LogEntry Nat κ) :=
  (t.entryKeys.toList.zip t.entryVals.toList) ++ t.overflow.toList

/-- Well-formedness invariant of `FlatNatLog κ`. -/
structure WF {κ : Type} (t : FlatNatLog κ) : Prop where
  probe_wf : ProbeWF t.slots t.mask
  entries_sync : ∀ k, k ≠ sentinelNat →
    ((∃ i, ∃ (hi : i < t.slots.size), t.slots[i] = k) ↔
     (entriesFindRev t.entryKeys t.entryVals t.hEntries k t.entryKeys.size (Nat.le_refl _)).isSome)
  overflow_disjoint : ∀ k, k ≠ sentinelNat →
    (∃ i, ∃ (hi : i < t.slots.size), t.slots[i] = k) → k ∉ t.overflow

/-- Allocate an empty `FlatNatLog` with `initFlatCap = 256` slots. -/
def empty {κ : Type} : FlatNatLog κ :=
  let mask : USize := USize.ofNat (initFlatCap - 1)
  have hlt : 255 < USize.size := Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 32) USize.le_size
  have hm : mask.toNat + 1 = initFlatCap := by
    have h1 : (USize.ofNat 255).toNat = 255 := USize.toNat_ofNat_of_lt' hlt
    show (USize.ofNat 255).toNat + 1 = 256
    omega
  { slots := Array.replicate initFlatCap sentinelNat
    mask
    count := 0
    hsz := by rw [Array.size_replicate]; exact hm
    hPow2 := ⟨8, by rw [hm]⟩
    hcap := by rw [hm]; unfold initFlatCap maxFlatCap; omega
    entryKeys := #[]
    entryVals := #[]
    hEntries := rfl
    overflow := {} }

theorem wf_empty {κ : Type} : WF (empty (κ := κ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hne
    exfalso; apply hne
    show (Array.replicate initFlatCap sentinelNat)[i] = sentinelNat
    exact Array.getElem_replicate ..
  · intro k hk
    constructor
    · rintro ⟨i, hi, hix⟩
      simp only [empty, Array.getElem_replicate] at hix; omega
    · intro h; simp [empty, entriesFindRev] at h
  · intro k _ _
    simp [empty]

theorem not_mem_empty {κ : Type} (k : Nat) : k ∉ (empty (κ := κ)) := by
  show ¬ Mem (empty (κ := κ)) k
  unfold Mem
  rintro (⟨hk, i, hi, hix⟩ | hov)
  · simp only [empty, Array.getElem_replicate] at hix; omega
  · simp [empty] at hov

theorem lookup_empty {κ : Type} (k : Nat) : lookup (empty (κ := κ)) k = none := by
  unfold lookup empty
  split
  · simp [entriesFindRev]
  · simp

theorem mem_iff_isSome_lookup {κ : Type} {t : FlatNatLog κ} (hwf : WF t) (k : Nat) :
    k ∈ t ↔ (t.lookup k).isSome := by
  show Mem t k ↔ (t.lookup k).isSome
  unfold Mem lookup
  by_cases hk : k = sentinelNat
  · subst hk
    simp only [ne_eq, not_true_eq_false, false_and, false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact Std.HashMap.mem_iff_isSome_getElem?
  · have hkb : (k != sentinelNat) = true := bne_iff_ne.mpr hk
    simp only [hkb, ↓reduceIte]
    rw [hwf.entries_sync k hk]
    cases h : entriesFindRev t.entryKeys t.entryVals t.hEntries k t.entryKeys.size (Nat.le_refl _) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, and_false, false_or]
      exact Std.HashMap.mem_iff_isSome_getElem?
    | some e =>
      simp [hk]

/-- Double the `slots` array capacity (rehashes `slots` only; `entries` and `overflow` are untouched). -/
@[noinline]
def grow {κ : Type} (t : FlatNatLog κ) : FlatNatLog κ :=
  let oldCap := t.slots.size
  let newCap := oldCap * 2
  if hnewCap : newCap ≤ maxFlatCap then
    let newMask : USize := USize.ofNat (newCap - 1)
    have hlt : newCap - 1 < USize.size := by
      have := USize.le_size; unfold maxFlatCap at hnewCap; omega
    have hm : newMask.toNat + 1 = newCap := by
      have hpos : 0 < oldCap := by have := t.hsz; omega
      dsimp [newMask]; rw [USize.toNat_ofNat_of_lt' hlt]; omega
    let initNew := Array.replicate newCap sentinelNat
    have hinit : newMask.toNat + 1 = initNew.size := by rw [Array.size_replicate]; exact hm
    let newSlots := rehashLoop t.slots initNew newMask hinit 0
    have hnsz : newMask.toNat + 1 = newSlots.size := by
      rw [size_rehashLoop, Array.size_replicate]; exact hm
    { slots := newSlots
      mask := newMask
      count := t.count
      hsz := hnsz
      hPow2 := by
        obtain ⟨b, hb⟩ := t.hPow2
        exact ⟨b + 1, by rw [hm]; show oldCap * 2 = 2 ^ (b + 1); rw [Nat.pow_succ, ← hb, t.hsz]⟩
      hcap := by rw [hm]; exact hnewCap
      entryKeys := t.entryKeys
      entryVals := t.entryVals
      hEntries := t.hEntries
      overflow := t.overflow }
  else
    t

private theorem grow_spec {κ : Type} (t : FlatNatLog κ) (hwf : WF t) :
    let t' := t.grow
    WF t' ∧ (∀ x, x ∈ t' ↔ x ∈ t) ∧ t'.lookup = t.lookup := by
  unfold grow
  dsimp only
  split
  · rename_i hnewCap
    have hpos : 0 < t.slots.size := by have := t.hsz; omega
    have hlt : t.slots.size * 2 - 1 < USize.size := by
      have := USize.le_size; unfold maxFlatCap at hnewCap; omega
    have hm : (USize.ofNat (t.slots.size * 2 - 1)).toNat + 1 = t.slots.size * 2 := by
      rw [USize.toNat_ofNat_of_lt' hlt]; omega
    have hPow2' : ∃ b, (USize.ofNat (t.slots.size * 2 - 1)).toNat + 1 = 2 ^ b := by
      obtain ⟨b, hb⟩ := t.hPow2
      exact ⟨b + 1, by rw [hm, ← t.hsz, hb, Nat.pow_succ]⟩
    have hinit_wf : ProbeWF (Array.replicate (t.slots.size * 2) sentinelNat) (USize.ofNat (t.slots.size * 2 - 1)) := by
      intro i hi hne; exfalso; apply hne; exact Array.getElem_replicate ..
    have hroom : countUsed (Array.replicate (t.slots.size * 2) sentinelNat) + (t.slots.size - 0) <
        (Array.replicate (t.slots.size * 2) sentinelNat).size := by
      rw [countUsed_replicate_sentinel, Array.size_replicate]; omega
    have hinit_new : (USize.ofNat (t.slots.size * 2 - 1)).toNat + 1 =
        (Array.replicate (t.slots.size * 2) sentinelNat).size := by
      rw [Array.size_replicate]; exact hm
    have hrehash := rehashLoop_spec t.slots (Array.replicate (t.slots.size * 2) sentinelNat)
      (USize.ofNat (t.slots.size * 2 - 1)) hinit_new hPow2'
      (by rw [hm]; exact hnewCap) 0 hinit_wf hroom
    have hmem_slots : ∀ x, x ≠ sentinelNat →
        ((∃ i, ∃ (hi : i < (rehashLoop t.slots (Array.replicate (t.slots.size * 2) sentinelNat)
            (USize.ofNat (t.slots.size * 2 - 1)) hinit_new 0).size),
          (rehashLoop t.slots (Array.replicate (t.slots.size * 2) sentinelNat)
            (USize.ofNat (t.slots.size * 2 - 1)) hinit_new 0)[i] = x) ↔
         (∃ i, ∃ (hi : i < t.slots.size), t.slots[i] = x)) := by
      intro x hx
      rw [hrehash.2 x hx]
      constructor
      · rintro (⟨i, hi, hix⟩ | ⟨j, hj, _, hjx⟩)
        · have : (Array.replicate (t.slots.size * 2) sentinelNat)[i] = sentinelNat := Array.getElem_replicate ..
          rw [this] at hix; exact absurd hix.symm hx
        · exact ⟨j, hj, hjx⟩
      · rintro ⟨j, hj, hjx⟩
        exact Or.inr ⟨j, hj, Nat.zero_le _, hjx⟩
    refine ⟨⟨hrehash.1,
             fun k hk => by rw [hmem_slots k hk]; exact hwf.entries_sync k hk,
             fun k hk h => hwf.overflow_disjoint k hk ((hmem_slots k hk).mp h)⟩,
            fun x => ?_, rfl⟩
    show Mem _ x ↔ Mem t x
    unfold Mem
    by_cases hx : x = sentinelNat
    · subst hx; simp
    · simp only [ne_eq, hx, not_false_eq_true, true_and]; rw [hmem_slots x hx]
  · exact ⟨hwf, fun _ => Iff.rfl, rfl⟩

theorem usize_lt_cap_to_slot_lt {mask res : USize} {n : Nat}
    (hsz : mask.toNat + 1 = n) (hcap : mask.toNat + 1 ≤ maxFlatCap)
    (h : res < mask + 1) : res.toNat < n := by
  have hlt : res.toNat < (mask + 1).toNat := USize.lt_iff_toNat_lt.mp h
  have hszU := usize_numBits_ge
  unfold maxFlatCap at hcap
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)] at hlt
  omega

/-- Cold fallback: check/insert into `overflow` (only reached for key `0` or when `slots` hits `maxFlatCap`). -/
@[noinline]
def insertOverflow {κ : Type} (t : FlatNatLog κ) (k : Nat) (mkEntry : Unit → LogEntry Nat κ) :
    Bool × FlatNatLog κ :=
  if t.overflow.contains k then
    (false, t)
  else
    (true, { t with overflow := t.overflow.insert k (mkEntry ()) })

/-- Helper: finish `insertIfNew` given the probe result `res`. -/
@[inline]
def insertAtRes {κ : Type} (t : FlatNatLog κ) (k : Nat)
    (mkEntry : Unit → LogEntry Nat κ) (res : USize) : Bool × FlatNatLog κ :=
  let capU := t.mask + 1
  if res == capU then
    (false, t)
  else if hres : res < capU then
    if !t.overflow.isEmpty && t.overflow.contains k then
      (false, t)
    else
      have hres' : res.toNat < t.slots.size := usize_lt_cap_to_slot_lt t.hsz t.hcap hres
      let ⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ := t
      let count' := count + 1
      let t' : FlatNatLog κ := {
        slots := slots.uset res k hres'
        mask
        count := count'
        hsz := by rw [Array.size_uset]; exact hsz
        hPow2
        hcap
        entryKeys := entryKeys.push k
        entryVals := entryVals.push (mkEntry ())
        hEntries := by simp [hEntries]
        overflow
      }
      if count' * 2 >= capU then
        (true, t'.grow)
      else
        (true, t')
  else
    t.insertOverflow k mkEntry

/-- Cold path of `insertIfNew` when the initial slot `start = mixSlot k t.mask` did not match `k`.
    Handles empty-slot fast insert (`cur == sentinelNat`), linear probing on collision, and table growth. -/
@[noinline]
def insertIfNewMiss {κ : Type} (t : FlatNatLog κ) (k : Nat) (mkEntry : Unit → LogEntry Nat κ)
    (start : USize) (cur : @& Nat) : Bool × FlatNatLog κ :=
  let res :=
    if cur == sentinelNat then
      start
    else
      probeLoop t.slots t.mask t.hsz k t.mask ((start + 1) &&& t.mask) (usize_and_mask_lt t.hsz _)
  t.insertAtRes k mkEntry res

/-- Single-pass check-and-insert into `FlatNatLog κ`.
    - On first-slot duplicate hit (~70-80% of all transitions): returns `(false, t)` inline
      with ZERO function calls, ZERO heap allocation, and ZERO calls to `mkEntry`.
    - On collision or new key: delegates to `@[noinline] insertIfNewMiss` so the caller
      (`tryExploreNeighbor`) stays compact and L1i-resident. -/
@[inline]
def insertIfNew {κ : Type} (t : FlatNatLog κ) (k : Nat) (mkEntry : Unit → LogEntry Nat κ) :
    Bool × FlatNatLog κ :=
  if k != sentinelNat then
    let start := mixSlot k t.mask
    let cur := t.slots.uget start (mixSlot_lt t.hsz k)
    if cur == k then
      (false, t)
    else
      t.insertIfNewMiss k mkEntry start cur
  else
    t.insertOverflow k mkEntry

private theorem probeLoop_step_ne (slots : Array Nat) (mask : USize)
    (hsz : mask.toNat + 1 = slots.size)
    (hcap : mask.toNat + 1 ≤ maxFlatCap)
    (k : Nat) (start : USize) (hstart : start.toNat < slots.size)
    (hne : slots[start.toNat] ≠ k) :
    (if slots[start.toNat] == sentinelNat then start
     else probeLoop slots mask hsz k mask ((start + 1) &&& mask) (usize_and_mask_lt hsz _)) =
    probeLoop slots mask hsz k (mask + 1) start hstart := by
  have hcap_ne0 : ((mask + 1) == 0) = false := by
    cases h : ((mask + 1) == 0)
    · rfl
    · have h0 : (mask + 1).toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
      have hszU := usize_numBits_ge
      unfold maxFlatCap at hcap
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)] at h0
      omega
  have hsub : (mask + 1) - 1 = mask := by
    apply usize_eq_of_toNat_eq
    have hszU := usize_numBits_ge
    unfold maxFlatCap at hcap
    have h1 : (mask + 1).toNat = mask.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [usize_toNat_sub_one (by omega), h1]; omega
  conv => rhs; unfold probeLoop
  have huget : slots.uget start hstart = slots[start.toNat] := rfl
  have hne_b : (slots[start.toNat] == k) = false := beq_false_of_ne hne
  simp only [hcap_ne0, Bool.false_eq_true, ↓reduceDIte, huget, hne_b, ↓reduceIte, hsub]

/-- Helper: inserting `k ≠ sentinelNat` (not in `overflow`) at empty slot `res` preserves `WF`,
    extends `Mem` by `k`, and updates `lookup` via `lookUpdate`. -/
private theorem placeEmpty_spec {κ : Type}
    (slots : Array Nat) (mask count : USize)
    (hsz : mask.toNat + 1 = slots.size)
    (hPow2 : ∃ b, mask.toNat + 1 = 2 ^ b)
    (hcap : mask.toNat + 1 ≤ maxFlatCap)
    (entryKeys : Array Nat) (entryVals : Array (LogEntry Nat κ))
    (hEntries : entryVals.size = entryKeys.size)
    (overflow : Std.HashMap Nat (LogEntry Nat κ))
    (hwf : WF ⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩)
    (k : Nat) (hk : k ≠ sentinelNat) (hnotov : k ∉ overflow) (e : LogEntry Nat κ)
    (res : USize) (hres : res.toNat < slots.size)
    (dFinal : Nat) (hd_lt : dFinal < slots.size)
    (hpos_eq : res.toNat = ((mixSlot k mask).toNat + dFinal) % slots.size)
    (hsent : slots[res.toNat] = sentinelNat)
    (hprev : ∀ d', d' < dFinal → ∀ (h' : ((mixSlot k mask).toNat + d') % slots.size < slots.size),
      slots[((mixSlot k mask).toNat + d') % slots.size] ≠ k ∧
      slots[((mixSlot k mask).toNat + d') % slots.size] ≠ sentinelNat) :
    let t : FlatNatLog κ := ⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩
    let t' : FlatNatLog κ := ⟨slots.uset res k hres, mask, count + 1, by rw [Array.size_uset]; exact hsz,
      hPow2, hcap, entryKeys.push k, entryVals.push e, by simp [hEntries], overflow⟩
    k ∉ t ∧ WF t' ∧ (∀ y, y ∈ t' ↔ y ∈ t ∨ y = k) ∧ t'.lookup = lookUpdate t.lookup k e := by
  have hnot_slots := not_in_slots_of_empty_probe hsz hwf.probe_wf k hk dFinal
    (by omega) (by simp only [← hpos_eq]; exact hsent) hprev
  have hnot_mem : k ∉ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) := by
    show ¬ Mem _ k; unfold Mem
    rintro (⟨_, j, hj, hjk⟩ | hov)
    · exact hnot_slots j hj hjk
    · exact hnotov hov
  have hmem_slots' : ∀ y, y ≠ sentinelNat →
      ((∃ i, ∃ (hi : i < (slots.uset res k hres).size), (slots.uset res k hres)[i] = y) ↔
       (∃ i, ∃ (hi : i < slots.size), slots[i] = y) ∨ y = k) := by
    intro y hy
    have hsz' : (slots.uset res k hres).size = slots.size := Array.size_uset ..
    constructor
    · rintro ⟨i, hi, hiy⟩
      have hget : (slots.uset res k hres)[i] = if res.toNat = i then k else slots[i]'(by omega) := by
        show (slots.set res.toNat k hres)[i] = _; exact Array.getElem_set ..
      rw [hget] at hiy
      split at hiy
      · exact Or.inr hiy.symm
      · exact Or.inl ⟨i, by omega, hiy⟩
    · rintro (⟨i, hi, hiy⟩ | hyk)
      · refine ⟨i, by omega, ?_⟩
        have hsz_s : (slots.set res.toNat k hres).size = slots.size := Array.size_set ..
        show (slots.set res.toNat k hres)[i]'(by omega) = y
        rw [Array.getElem_set]
        split
        · rename_i heq; simp only [← heq] at hiy; rw [hsent] at hiy; exact absurd hiy.symm hy
        · exact hiy
      · subst y
        refine ⟨res.toNat, by omega, ?_⟩
        have hsz_s : (slots.set res.toNat k hres).size = slots.size := Array.size_set ..
        show (slots.set res.toNat k hres)[res.toNat]'(by omega) = k
        simp
  have hlookup' : (⟨slots.uset res k hres, mask, count + 1, by rw [Array.size_uset]; exact hsz,
      hPow2, hcap, entryKeys.push k, entryVals.push e, by simp [hEntries], overflow⟩ : FlatNatLog κ).lookup =
      lookUpdate (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ).lookup k e := by
    funext y
    unfold lookup lookUpdate
    dsimp only
    by_cases hy : y ≠ sentinelNat
    · have hyb : (y != sentinelNat) = true := bne_iff_ne.mpr hy
      simp only [hyb, ↓reduceIte]
      rw [entriesFindRev_push entryKeys entryVals hEntries]
      by_cases hky : k = y
      · subst hky; simp
      · have hkb1 : (k == y) = false := beq_false_of_ne hky
        simp only [hkb1, Bool.false_eq_true, ↓reduceIte]
    · have hyb : (y != sentinelNat) = false := by cases h : (y != sentinelNat); rfl; exact absurd (bne_iff_ne.mp h) hy
      simp only [hyb, Bool.false_eq_true, ↓reduceIte]
      have hkb : (k == y) = false := beq_false_of_ne (fun heq => hk (heq ▸ Classical.not_not.mp hy))
      simp only [hkb, Bool.false_eq_true, ↓reduceIte]
  have hwf' : WF (⟨slots.uset res k hres, mask, count + 1, by rw [Array.size_uset]; exact hsz,
      hPow2, hcap, entryKeys.push k, entryVals.push e, by simp [hEntries], overflow⟩ : FlatNatLog κ) := by
    refine ⟨probeWF_set_empty hsz hwf.probe_wf k hk res hres dFinal hd_lt hpos_eq hprev, ?_, ?_⟩
    · intro y hy
      rw [hmem_slots' y hy, entriesFindRev_push entryKeys entryVals hEntries]
      by_cases hky : k = y
      · subst hky; simp
      · have hkb : (k == y) = false := beq_false_of_ne hky
        simp only [hkb, Bool.false_eq_true, ↓reduceIte, or_iff_left (Ne.symm hky)]
        exact hwf.entries_sync y hy
    · intro y hy hys
      rcases (hmem_slots' y hy).mp hys with hys' | rfl
      · exact hwf.overflow_disjoint y hy hys'
      · exact hnotov
  have hmem' : ∀ y, y ∈ (⟨slots.uset res k hres, mask, count + 1, by rw [Array.size_uset]; exact hsz,
      hPow2, hcap, entryKeys.push k, entryVals.push e, by simp [hEntries], overflow⟩ : FlatNatLog κ) ↔
      y ∈ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) ∨ y = k := by
    intro y
    show Mem _ y ↔ Mem _ y ∨ y = k
    unfold Mem; dsimp only
    by_cases hy : y = sentinelNat
    · subst hy; simp only [ne_eq, not_true_eq_false, false_and, false_or]
      exact ⟨Or.inl, fun h => h.elim id (fun heq => absurd heq.symm hk)⟩
    · simp only [ne_eq, hy, not_false_eq_true, true_and]; rw [hmem_slots' y hy]; grind
  exact ⟨hnot_mem, hwf', hmem', hlookup'⟩

/-- Unconditional specification of `insertIfNew` for `FlatNatLog κ`. -/
theorem insertIfNew_spec {κ : Type} {t : FlatNatLog κ} (hwf : WF t) (k : Nat)
    (mkEntry : Unit → LogEntry Nat κ) :
    let (isNew, t') := t.insertIfNew k mkEntry
    WF t' ∧
    (isNew = false → k ∈ t ∧ (∀ y, y ∈ t' ↔ y ∈ t) ∧ t'.lookup = t.lookup) ∧
    (isNew = true → k ∉ t ∧ (∀ y, y ∈ t' ↔ y ∈ t ∨ y = k) ∧ t'.lookup = lookUpdate t.lookup k (mkEntry ())) := by
  rcases t with ⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩
  unfold insertIfNew insertOverflow insertIfNewMiss
  dsimp only
  by_cases hk : k = sentinelNat
  · have hnk : (k != sentinelNat) = false := by subst hk; rfl
    simp only [hnk, Bool.false_eq_true, ↓reduceIte]
    by_cases hov : overflow.contains k = true
    · simp only [hov, ↓reduceIte]
      have hmemk : k ∈ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) :=
        Or.inr (Std.HashMap.contains_iff_mem.mp hov)
      exact ⟨hwf, fun _ => ⟨hmemk, fun _ => trivial, trivial⟩, fun h => by cases h⟩
    · simp only [hov, Bool.false_eq_true, ↓reduceIte]
      have hnotov : k ∉ overflow := fun h => hov (Std.HashMap.contains_iff_mem.mpr h)
      have hnot_mem : k ∉ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) := by
        rintro (⟨hlt, _⟩ | h); exact hlt hk; exact hnotov h
      have hwf' : WF (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow.insert k (mkEntry ())⟩ : FlatNatLog κ) := by
        refine ⟨hwf.probe_wf, hwf.entries_sync, ?_⟩
        intro y hy hys hmem_ov
        rw [Std.HashMap.mem_insert] at hmem_ov
        rcases hmem_ov with hky | hov_y
        · have heq : k = y := beq_iff_eq.mp hky; exact absurd (heq ▸ hk) hy
        · exact hwf.overflow_disjoint y hy hys hov_y
      refine ⟨hwf', ?_, ?_⟩
      · intro h; cases h
      · intro _
        refine ⟨hnot_mem, ?_, ?_⟩
        · intro y
          show Mem _ y ↔ Mem _ y ∨ y = k
          unfold Mem; dsimp only
          rw [Std.HashMap.mem_insert, beq_iff_eq]
          grind
        · funext y
          unfold lookup lookUpdate; dsimp only
          by_cases hy : y = sentinelNat
          · subst hy; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
          · have hyb : (y != sentinelNat) = true := bne_iff_ne.mpr hy
            simp only [hyb, ↓reduceIte]
            have hne : (k == y) = false := beq_false_of_ne (fun heq => hy (heq ▸ hk))
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            cases hf : entriesFindRev entryKeys entryVals hEntries y entryKeys.size (Nat.le_refl _) with
            | some e => rfl
            | none => rw [Std.HashMap.getElem?_insert]; simp [hne]
  · have hkb : (k != sentinelNat) = true := bne_iff_ne.mpr hk
    simp only [hkb, ↓reduceIte]
    have huget : slots.uget (mixSlot k mask) (mixSlot_lt hsz k) = slots[(mixSlot k mask).toNat]'(mixSlot_lt hsz k) := rfl
    rw [huget]
    by_cases hhit : slots[(mixSlot k mask).toNat]'(mixSlot_lt hsz k) = k
    · simp only [hhit, beq_self_eq_true, ↓reduceIte]
      have hmemk : k ∈ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) :=
        Or.inl ⟨hk, (mixSlot k mask).toNat, mixSlot_lt hsz k, hhit⟩
      exact ⟨hwf, fun _ => ⟨hmemk, fun _ => trivial, trivial⟩, fun h => by cases h⟩
    have hhit_b : (slots[(mixSlot k mask).toNat]'(mixSlot_lt hsz k) == k) = false := beq_false_of_ne hhit
    simp only [hhit_b, Bool.false_eq_true, ↓reduceIte]
    rw [probeLoop_step_ne slots mask hsz hcap k (mixSlot k mask) (mixSlot_lt hsz k) hhit]
    unfold insertAtRes insertOverflow; dsimp only
    have hfuel_toNat : (mask + 1).toNat = slots.size := by
      have hszU := usize_numBits_ge
      unfold maxFlatCap at hcap
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega), hsz]
    have hstart_mod : (mixSlot k mask).toNat = ((mixSlot k mask).toNat + 0) % slots.size := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt (mixSlot_lt hsz k)]
    have hspec := probeLoop_spec slots mask hsz hPow2 hcap k (mask + 1) (mixSlot k mask)
      (mixSlot_lt hsz k) (mixSlot k mask).toNat 0 hstart_mod (fun _ h => absurd h (Nat.not_lt_zero _))
    let res := probeLoop slots mask hsz k (mask + 1) (mixSlot k mask) (mixSlot_lt hsz k)
    change (res = mask + 1 → _) ∧ (res = mask + 2 → _) ∧ (res ≠ mask + 1 → res ≠ mask + 2 → _) at hspec
    obtain ⟨hfound, hfull, hempty⟩ := hspec
    by_cases h1 : res = mask + 1
    · simp only [res, h1, beq_self_eq_true, ↓reduceIte]
      have hmemk : k ∈ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) :=
        Or.inl ⟨hk, hfound h1⟩
      exact ⟨hwf, fun _ => ⟨hmemk, fun _ => trivial, trivial⟩, fun h => by cases h⟩
    · have h1b : (res == mask + 1) = false := beq_false_of_ne h1
      simp only [res, h1b, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : res = mask + 2
      · have hlt_false : ¬ res < mask + 1 := by
          intro hlt
          have hlt' := USize.lt_iff_toNat_lt.mp hlt
          have hszU := usize_numBits_ge
          unfold maxFlatCap at hcap
          rw [h2, USize.toNat_add, USize.toNat_add, usize_toNat_two, USize.toNat_one,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'
          omega
        simp only [res, hlt_false, ↓reduceDIte]
        have hall := hfull h2
        rw [Nat.zero_add, hfuel_toNat] at hall
        have hnot_slots := not_in_slots_of_full_probe hsz k hall
        by_cases hov : overflow.contains k = true
        · simp only [hov, ↓reduceIte]
          have hmemk : k ∈ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) :=
            Or.inr (Std.HashMap.contains_iff_mem.mp hov)
          exact ⟨hwf, fun _ => ⟨hmemk, fun _ => trivial, trivial⟩, fun h => by cases h⟩
        · simp only [hov, Bool.false_eq_true, ↓reduceIte]
          have hnotov : k ∉ overflow := fun h => hov (Std.HashMap.contains_iff_mem.mpr h)
          have hnot_mem : k ∉ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) := by
            rintro (⟨_, j, hj, hjk⟩ | h); exact hnot_slots j hj hjk; exact hnotov h
          have hwf' : WF (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow.insert k (mkEntry ())⟩ : FlatNatLog κ) := by
            refine ⟨hwf.probe_wf, hwf.entries_sync, ?_⟩
            intro y hy hys hmem_ov
            rw [Std.HashMap.mem_insert] at hmem_ov
            rcases hmem_ov with hky | hov_y
            · have heq : k = y := beq_iff_eq.mp hky
              subst heq
              obtain ⟨j, hj, hjk⟩ := hys
              exact hnot_slots j hj hjk
            · exact hwf.overflow_disjoint y hy hys hov_y
          refine ⟨hwf', ?_, ?_⟩
          · intro h; cases h
          · intro _
            refine ⟨hnot_mem, ?_, ?_⟩
            · intro y
              show Mem _ y ↔ Mem _ y ∨ y = k
              unfold Mem; dsimp only
              rw [Std.HashMap.mem_insert, beq_iff_eq]
              grind
            · funext y
              unfold lookup lookUpdate; dsimp only
              by_cases hy : y ≠ sentinelNat
              · have hyb : (y != sentinelNat) = true := bne_iff_ne.mpr hy
                simp only [hyb, ↓reduceIte]
                cases hf : entriesFindRev entryKeys entryVals hEntries y entryKeys.size (Nat.le_refl _) with
                | some e =>
                  have hys : ∃ i, ∃ (hi : i < slots.size), slots[i] = y :=
                    (hwf.entries_sync y hy).mpr (by rw [hf]; rfl)
                  have hne : k ≠ y := by
                    rintro rfl; obtain ⟨j, hj, hjk⟩ := hys; exact hnot_slots j hj hjk
                  have hkb : (k == y) = false := beq_false_of_ne hne
                  simp [hkb]
                | none =>
                  rw [Std.HashMap.getElem?_insert]
              · have hyb : (y != sentinelNat) = false := by cases h : (y != sentinelNat); rfl; exact absurd (bne_iff_ne.mp h) hy
                simp only [hyb, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
      · obtain ⟨hres_lt, dFinal, hd_lt, hpos_eq, hsent, hprev⟩ := hempty h1 h2
        have hres_u : res < mask + 1 := USize.lt_iff_toNat_lt.mpr (by rw [hfuel_toNat]; exact hres_lt)
        simp only [res, hres_u, ↓reduceDIte]
        by_cases hov_chk : (!overflow.isEmpty && overflow.contains k) = true
        · simp only [hov_chk, ↓reduceIte]
          have hov : k ∈ overflow := Std.HashMap.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hov_chk).2
          have hmemk : k ∈ (⟨slots, mask, count, hsz, hPow2, hcap, entryKeys, entryVals, hEntries, overflow⟩ : FlatNatLog κ) := Or.inr hov
          exact ⟨hwf, fun _ => ⟨hmemk, fun _ => trivial, trivial⟩, fun h => by cases h⟩
        · simp only [hov_chk, Bool.false_eq_true, ↓reduceIte]
          have hnotov : k ∉ overflow := by
            intro hmem
            apply hov_chk
            have hc : overflow.contains k = true := Std.HashMap.contains_iff_mem.mpr hmem
            have hne : overflow.isEmpty = false := by
              cases he : overflow.isEmpty with
              | false => rfl
              | true =>
                have := (Std.HashMap.isEmpty_iff_forall_not_mem.mp he) k
                exact absurd hmem this
            simp [hne, hc]
          have hd_lt' : dFinal < slots.size := by omega
          obtain ⟨hnot_mem, hwf', hmem', hlookup'⟩ :=
            placeEmpty_spec slots mask count hsz hPow2 hcap entryKeys entryVals hEntries overflow hwf k hk hnotov (mkEntry ())
              res hres_lt dFinal hd_lt' hpos_eq hsent hprev
          split
          · obtain ⟨hwfg, hmemg, hlookg⟩ := grow_spec _ hwf'
            exact ⟨hwfg, (fun h => by cases h), fun _ => ⟨hnot_mem, fun y => (hmemg y).trans (hmem' y), hlookg.trans hlookup'⟩⟩
          · exact ⟨hwf', (fun h => by cases h), fun _ => ⟨hnot_mem, hmem', hlookup'⟩⟩

end FlatNatLog

/-! ## `SequentialLog` Typeclass

Selects `FlatNatLog κ` for `σₕ = Nat` (unboxed 8-byte open-addressing slots + cold parent-trace array)
and falls back to `Std.HashMap σₕ (LogEntry σₕ κ)` for arbitrary fingerprint types `σₕ`. -/

class SequentialLog (σₕ : Type) [BEq σₕ] [Hashable σₕ] where
  Table : Type → Type
  [memInst : ∀ κ, Membership σₕ (Table κ)]
  empty : {κ : Type} → Table κ
  size : {κ : Type} → Table κ → Nat
  insertIfNew : {κ : Type} → Table κ → σₕ → (Unit → LogEntry σₕ κ) → Bool × Table κ
  lookup : {κ : Type} → Table κ → LogLookup σₕ κ
  toList : {κ : Type} → Table κ → List (σₕ × LogEntry σₕ κ)
  WF : {κ : Type} → Table κ → Prop
  wf_empty : {κ : Type} → WF (empty (κ := κ))
  not_mem_empty : {κ : Type} → ∀ k, k ∉ (empty (κ := κ))
  lookup_empty : {κ : Type} → ∀ k, lookup (empty (κ := κ)) k = none
  mem_iff_isSome_lookup : {κ : Type} → ∀ {t : Table κ}, WF t → ∀ k, k ∈ t ↔ (lookup t k).isSome
  insertIfNew_wf : {κ : Type} → ∀ {t : Table κ}, WF t → ∀ k mk, WF (insertIfNew t k mk).2
  insertIfNew_existing : {κ : Type} → ∀ {t : Table κ}, WF t → ∀ k mk,
    (insertIfNew t k mk).1 = false →
    k ∈ t ∧ (∀ y, y ∈ (insertIfNew t k mk).2 ↔ y ∈ t) ∧ lookup (insertIfNew t k mk).2 = lookup t
  insertIfNew_new : {κ : Type} → ∀ {t : Table κ}, WF t → ∀ k mk,
    (insertIfNew t k mk).1 = true →
    k ∉ t ∧ (∀ y, y ∈ (insertIfNew t k mk).2 ↔ y ∈ t ∨ y = k) ∧
      lookup (insertIfNew t k mk).2 = lookUpdate (lookup t) k (mk ())
  size_empty : {κ : Type} → size (empty (κ := κ)) = 0
  size_insertIfNew_existing : {κ : Type} → ∀ {t : Table κ}, WF t → ∀ k mk,
    (insertIfNew t k mk).1 = false → size (insertIfNew t k mk).2 = size t
  size_insertIfNew_new : {κ : Type} → ∀ {t : Table κ}, WF t → ∀ k mk,
    (insertIfNew t k mk).1 = true → size (insertIfNew t k mk).2 = size t + 1

instance (priority := low) {σₕ κ : Type} [BEq σₕ] [Hashable σₕ] [sl : SequentialLog σₕ] :
    Membership σₕ (sl.Table κ) := sl.memInst κ

private theorem lookUpdate_beq_eq {κ : Type} (b1 b2 : BEq Nat)
    [hb1 : @LawfulBEq Nat b1] [hb2 : @LawfulBEq Nat b2]
    (look : LogLookup Nat κ) (k : Nat) (e : LogEntry Nat κ) :
    @lookUpdate κ Nat b1 look k e = @lookUpdate κ Nat b2 look k e := by
  funext y
  unfold lookUpdate
  have hbeq : @BEq.beq Nat b1 k y = @BEq.beq Nat b2 k y := by
    by_cases h : k = y
    · subst h
      rw [@BEq.rfl Nat b1 hb1.toReflBEq k, @BEq.rfl Nat b2 hb2.toReflBEq k]
    · rw [@beq_false_of_ne Nat b1 hb1 _ _ h, @beq_false_of_ne Nat b2 hb2 _ _ h]
  rw [hbeq]

private theorem size_insertOverflow_existing {κ : Type} (t : FlatNatLog κ) (k : Nat) (mk : Unit → LogEntry Nat κ)
    (h : (t.insertOverflow k mk).1 = false) : (t.insertOverflow k mk).2.size = t.size := by
  unfold FlatNatLog.insertOverflow at h ⊢
  cases hc : t.overflow.contains k
  · rw [hc] at h; simp at h
  · simp

private theorem size_insertOverflow_new {κ : Type} (t : FlatNatLog κ) (k : Nat) (mk : Unit → LogEntry Nat κ)
    (h : (t.insertOverflow k mk).1 = true) : (t.insertOverflow k mk).2.size = t.size + 1 := by
  unfold FlatNatLog.insertOverflow at h ⊢
  cases hc : t.overflow.contains k
  · have hnotm : k ∉ t.overflow := fun hm => by rw [Std.HashMap.contains_iff_mem.mpr hm] at hc; cases hc
    simp only [Bool.false_eq_true, ↓reduceIte, FlatNatLog.size]
    rw [Std.HashMap.size_insert]; simp [hnotm]; omega
  · rw [hc] at h; simp at h

private theorem size_insertAtRes_existing {κ : Type} (t : FlatNatLog κ) (k : Nat) (mk : Unit → LogEntry Nat κ)
    (r : USize) (h : (t.insertAtRes k mk r).1 = false) : (t.insertAtRes k mk r).2.size = t.size := by
  unfold FlatNatLog.insertAtRes at h ⊢
  dsimp only at h ⊢
  cases h1 : (r == t.mask + 1)
  · rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h2 : r < t.mask + 1
    · simp only [h2, ↓reduceDIte] at h ⊢
      cases hov : (!t.overflow.isEmpty && t.overflow.contains k)
      · rw [hov] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h <;> cases h
      · simp
    · simp only [h2, ↓reduceDIte] at h ⊢
      exact size_insertOverflow_existing t k mk h
  · simp

private theorem size_insertAtRes_new {κ : Type} (t : FlatNatLog κ) (k : Nat) (mk : Unit → LogEntry Nat κ)
    (r : USize) (h : (t.insertAtRes k mk r).1 = true) : (t.insertAtRes k mk r).2.size = t.size + 1 := by
  unfold FlatNatLog.insertAtRes at h ⊢
  dsimp only at h ⊢
  cases h1 : (r == t.mask + 1)
  · rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h2 : r < t.mask + 1
    · simp only [h2, ↓reduceDIte] at h ⊢
      cases hov : (!t.overflow.isEmpty && t.overflow.contains k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · unfold FlatNatLog.grow; dsimp only
          split <;> simp [FlatNatLog.size] <;> omega
        · simp [FlatNatLog.size]; omega
      · rw [hov] at h; simp at h
    · simp only [h2, ↓reduceDIte] at h ⊢
      exact size_insertOverflow_new t k mk h
  · rw [h1] at h; simp at h

theorem FlatNatLog.size_insertIfNew_existing {κ : Type} (t : FlatNatLog κ) (k : Nat) (mk : Unit → LogEntry Nat κ)
    (h : (t.insertIfNew k mk).1 = false) : (t.insertIfNew k mk).2.size = t.size := by
  unfold FlatNatLog.insertIfNew at h ⊢
  dsimp only at h ⊢
  cases hk : (k != sentinelNat)
  · rw [hk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact size_insertOverflow_existing t k mk h
  · rw [hk] at h; simp only [↓reduceIte] at h ⊢
    cases hhit : (t.slots.uget (mixSlot k t.mask) (mixSlot_lt t.hsz k) == k)
    · rw [hhit] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact size_insertAtRes_existing t k mk _ h
    · simp

theorem FlatNatLog.size_insertIfNew_new {κ : Type} (t : FlatNatLog κ) (k : Nat) (mk : Unit → LogEntry Nat κ)
    (h : (t.insertIfNew k mk).1 = true) : (t.insertIfNew k mk).2.size = t.size + 1 := by
  unfold FlatNatLog.insertIfNew at h ⊢
  dsimp only at h ⊢
  cases hk : (k != sentinelNat)
  · rw [hk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact size_insertOverflow_new t k mk h
  · rw [hk] at h; simp only [↓reduceIte] at h ⊢
    cases hhit : (t.slots.uget (mixSlot k t.mask) (mixSlot_lt t.hsz k) == k)
    · rw [hhit] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact size_insertAtRes_new t k mk _ h
    · rw [hhit] at h; simp at h

/-- High-priority flat unboxed table instance for `σₕ = Nat`, matching any lawful `BEq Nat`
    and `Hashable Nat` (e.g. abstracted via `StateFingerprint.toBEq` / `toHashable`). -/
instance [b : BEq Nat] [hb : @LawfulBEq Nat b] [h : Hashable Nat] : @SequentialLog Nat b h where
  Table := FlatNatLog
  memInst _ := inferInstance
  empty := FlatNatLog.empty
  size := FlatNatLog.size
  insertIfNew := FlatNatLog.insertIfNew
  lookup := FlatNatLog.lookup
  toList := FlatNatLog.toList
  WF := FlatNatLog.WF
  wf_empty := FlatNatLog.wf_empty
  not_mem_empty := FlatNatLog.not_mem_empty
  lookup_empty := FlatNatLog.lookup_empty
  mem_iff_isSome_lookup := FlatNatLog.mem_iff_isSome_lookup
  insertIfNew_wf hwf k mk := (FlatNatLog.insertIfNew_spec hwf k mk).1
  insertIfNew_existing hwf k mk h := (FlatNatLog.insertIfNew_spec hwf k mk).2.1 h
  insertIfNew_new hwf k mk h := by
    obtain ⟨hn, hm, hl⟩ := (FlatNatLog.insertIfNew_spec hwf k mk).2.2 h
    exact ⟨hn, hm, hl.trans (lookUpdate_beq_eq instBEqOfDecidableEq b _ _ _)⟩
  size_empty := by simp [FlatNatLog.size, FlatNatLog.empty]
  size_insertIfNew_existing _ k mk h := FlatNatLog.size_insertIfNew_existing _ k mk h
  size_insertIfNew_new _ k mk h := FlatNatLog.size_insertIfNew_new _ k mk h

/-- Low-priority fallback instance using `Std.HashMap` for arbitrary fingerprint types `σₕ`. -/
instance (priority := low) {σₕ : Type} [BEq σₕ] [LawfulBEq σₕ] [Hashable σₕ] [LawfulHashable σₕ] :
    SequentialLog σₕ where
  Table κ := Std.HashMap σₕ (LogEntry σₕ κ)
  memInst _ := inferInstance
  empty := {}
  size m := m.size
  insertIfNew m k mk :=
    if m.contains k then (false, m) else (true, m.insert k (mk ()))
  lookup := logLookup
  toList m := m.toList
  WF _ := True
  wf_empty := trivial
  not_mem_empty _ := by simp
  lookup_empty _ := Std.HashMap.getElem?_emptyWithCapacity
  mem_iff_isSome_lookup _ _ := Std.HashMap.mem_iff_isSome_getElem?
  insertIfNew_wf _ _ _ := trivial
  insertIfNew_existing := by
    intro κ m _ k mk h
    by_cases hc : m.contains k = true
    · simp only [hc, ↓reduceIte]
      exact ⟨Std.HashMap.contains_iff_mem.mp hc, fun _ => trivial, trivial⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  insertIfNew_new := by
    intro κ m _ k mk h
    by_cases hc : m.contains k = true
    · simp only [hc, ↓reduceIte] at h; cases h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hnm : k ∉ m := fun hm => hc (Std.HashMap.contains_iff_mem.mpr hm)
      refine ⟨hnm, fun y => ?_, logLookup_insert⟩
      rw [Std.HashMap.mem_insert, beq_iff_eq]; grind
  size_empty := Std.HashMap.size_emptyWithCapacity
  size_insertIfNew_existing := by
    intro κ m _ k mk h
    by_cases hc : m.contains k = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  size_insertIfNew_new := by
    intro κ m _ k mk h
    by_cases hc : m.contains k = true
    · simp only [hc, ↓reduceIte] at h; cases h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hnm : k ∉ m := fun hm => hc (Std.HashMap.contains_iff_mem.mpr hm)
      rw [Std.HashMap.size_insert]; simp [hnm]

end Veil.ModelChecker.Concrete

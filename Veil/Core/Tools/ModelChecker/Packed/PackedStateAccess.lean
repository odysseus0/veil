module

public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec

/-!
# Arity-Generic & Multi-Chunk `PackedK` Field Combinators for `StateAccess`

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms.
Provides `@[macro_inline]` arity-generic (`0, 1, 2, 3, 4, ...`) bit-slice getters and setters
matching Veil's `CanonicalField doms cod` / `FieldUpdatePat doms` directly on universal `PackedK`
(all `K ≥ 1`), including multi-chunk (`> 62b` wide field) accessors with zero heap allocation on reads.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Structural unboxed loop over `0 .. n - 1` with `@[specialize]` body (strictly 3 axioms). -/
@[inline] def foldFinIdx {S : Type} (n : Nat) (s : S) (f : (i : Nat) → i < n → S → S) : S :=
  let rec @[specialize] go (rem i : Nat) (s : S) : S :=
    match rem with
    | 0 => s
    | rem' + 1 =>
      if hi : i < n then go rem' (i + 1) (f i hi s) else s
  go n 0 s

/-- Recursive finite-domain flattening for arbitrary arity `doms : List Type` over Veil's
    `CanonicalField doms V` and `FieldUpdatePat doms`. Expands via `@[macro_inline]` into
    straight-line Horner index arithmetic with zero allocations on point reads/writes. -/
class FinDomain (doms : List Type) where
  card    : Nat
  get     : {V : Type} → (Nat → V) → Veil.CanonicalField doms V
  getFrom : {V : Type} → (Nat → V) → Nat → Veil.CanonicalField doms V
  set     : {V S : Type} → (Nat → V → S → S) → Veil.FieldUpdatePat doms → Veil.CanonicalField doms V → S → S
  setFrom : {V S : Type} → (Nat → V → S → S) → Nat → Veil.FieldUpdatePat doms → Veil.CanonicalField doms V → S → S

@[macro_inline] instance instFinDomainNil : FinDomain [] where
  card := 1
  get read := read 0
  getFrom read base := read base
  set write _ v s := write 0 v s
  setFrom write base _ v s := write base v s

@[macro_inline] instance instFinDomainCons {D : Type} {ds : List Type} [fe : Veil.FinEncodable D] [rest : FinDomain ds] :
    FinDomain (D :: ds) where
  card := fe.card * rest.card
  get read := fun d => rest.getFrom read (fe.equiv d).val
  getFrom read base := fun d => rest.getFrom read (base * fe.card + (fe.equiv d).val)
  set write fa v s :=
    match fa with
    | (some d, fa') => rest.setFrom write (fe.equiv d).val fa' (v d) s
    | (none, fa') =>
      foldFinIdx fe.card s fun i hi s' =>
        rest.setFrom write i fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s'
  setFrom write base fa v s :=
    match fa with
    | (some d, fa') => rest.setFrom write (base * fe.card + (fe.equiv d).val) fa' (v d) s
    | (none, fa') =>
      let b := base * fe.card
      foldFinIdx fe.card s fun i hi s' =>
        rest.setFrom write (b + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s'

/-! ## Single-Lane (`≤ 62b`) Arity-Generic Field Accessors on `PackedK` -/

@[macro_inline] def packedGet {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (lane : USize) (off : UInt64) (p : @& PackedK) : Veil.CanonicalField doms V :=
  let w := p.getWord lane
  fd.get fun idx => BitCodec.getAt (α := V) w (off + idx.toUInt64 * c.width.toUInt64)

@[macro_inline] def packedSet {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (lane : USize) (off : UInt64) (fa : Veil.FieldUpdatePat doms)
    (v : Veil.CanonicalField doms V) (p : PackedK) : PackedK :=
  p.modifyWord lane fun w =>
    fd.set (fun idx val w' => BitCodec.setAt (α := V) w' (off + idx.toUInt64 * c.width.toUInt64) val) fa v w

/-! ## Multi-Chunk Wide-Field (`> 62b`) Arity-Generic Accessors on `PackedK` -/

/-- Register fast path for 2-chunk wide fields (no division or table load). -/
@[macro_inline] def packedGetChunked2 {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (p : @& PackedK) : Veil.CanonicalField doms V :=
  fd.get fun idx =>
    let i := idx.toUInt64
    if i < epc then BitCodec.getAt (α := V) (p.getWord lane0) (off0 + i * c.width.toUInt64)
    else BitCodec.getAt (α := V) (p.getWord lane1) (off1 + (i - epc) * c.width.toUInt64)

@[macro_inline] def packedSetChunked2 {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK) : PackedK :=
  fd.set (fun idx val p' =>
    let i := idx.toUInt64
    if i < epc then
      p'.modifyWord lane0 fun w => BitCodec.setAt (α := V) w (off0 + i * c.width.toUInt64) val
    else
      p'.modifyWord lane1 fun w => BitCodec.setAt (α := V) w (off1 + (i - epc) * c.width.toUInt64) val)
    fa v p

/-- General N-chunk (`N ≥ 3`) wide-field accessors using a hoisted static table of `(wordIdx <<< 6) ||| bitOff`. -/
@[macro_inline] def packedGetChunked {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (chunks : @& Array Nat) (epc : UInt64) (p : @& PackedK) : Veil.CanonicalField doms V :=
  fd.get fun idx =>
    let i := idx.toUInt64
    let ci := (i / epc).toUSize
    if h : ci.toNat < chunks.size then
      let loc := (chunks.uget ci h).toUInt64
      BitCodec.getAt (α := V) (p.getWord (loc >>> 6).toUSize) ((loc &&& 63) + (i % epc) * c.width.toUInt64)
    else c.decode 0

@[macro_inline] def packedSetChunked {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (chunks : @& Array Nat) (epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK) : PackedK :=
  fd.set (fun idx val p' =>
    let i := idx.toUInt64
    let ci := (i / epc).toUSize
    if h : ci.toNat < chunks.size then
      let loc := (chunks.uget ci h).toUInt64
      let off := (loc &&& 63) + (i % epc) * c.width.toUInt64
      p'.modifyWord (loc >>> 6).toUSize fun w => BitCodec.setAt (α := V) w off val
    else p') fa v p

/-! ## Generic Lawfulness & Disjoint-Slice Proofs (`LawfulStateAccess`, strictly 3 axioms) -/

private theorem nat_lt_usize_size_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) : n < USize.size := by
  have hbits : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hbits
  simpa [USize.size] using Nat.lt_of_lt_of_le h hpow

private theorem toUSize_toNat_of_lt {n : Nat} (h : n < 2 ^ 32) : n.toUSize.toNat = n := by
  have hlt := nat_lt_usize_size_of_lt_2_32 h
  rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (by simpa [USize.size] using hlt)]

private theorem toUInt64_toNat_of_lt64 {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem uint64_toUSize_toNat {u : UInt64} (h : u.toNat < 2 ^ 32) :
    u.toUSize.toNat = u.toNat := by
  have hlt := nat_lt_usize_size_of_lt_2_32 h
  rw [UInt64.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (by simpa [USize.size] using hlt)]

private theorem foldFinIdx_go_inv {S : Type} (P : S → Prop) (n : Nat)
    (f : (i : Nat) → i < n → S → S) (hf : ∀ i hi s, P s → P (f i hi s)) :
    ∀ rem i s, P s → P (foldFinIdx.go n f rem i s)
  | 0, _, _, hs => hs
  | rem' + 1, i, s, hs => by
    unfold foldFinIdx.go
    split
    · rename_i hi
      exact foldFinIdx_go_inv P n f hf rem' (i + 1) (f i hi s) (hf i hi s hs)
    · exact hs

theorem foldFinIdx_inv {S : Type} (P : S → Prop) (n : Nat) (s : S)
    (f : (i : Nat) → i < n → S → S)
    (hs : P s) (hf : ∀ i hi s, P s → P (f i hi s)) :
    P (foldFinIdx n s f) :=
  foldFinIdx_go_inv P n f hf n 0 s hs

private theorem foldFinIdx_go_point {S : Type} (n : Nat)
    (f : (i : Nat) → i < n → S → S)
    (P_before P_after : S → Prop) (target : Nat) (htarget : target < n)
    (h_lt : ∀ i hi s, i < target → P_before s → P_before (f i hi s))
    (h_eq : ∀ s, P_before s → P_after (f target htarget s))
    (h_gt : ∀ i hi s, target < i → P_after s → P_after (f i hi s)) :
    ∀ rem i s, i + rem = n →
      (i ≤ target → P_before s → P_after (foldFinIdx.go n f rem i s)) ∧
      (target < i → P_after s → P_after (foldFinIdx.go n f rem i s))
  | 0, i, s, hsum => by
    constructor
    · intro hle _; omega
    · intro _ ha; exact ha
  | rem' + 1, i, s, hsum => by
    have hi : i < n := by omega
    have ih := foldFinIdx_go_point n f P_before P_after target htarget h_lt h_eq h_gt rem' (i + 1) (f i hi s) (by omega)
    constructor
    · intro hle hb
      unfold foldFinIdx.go
      simp only [hi, ↓reduceDIte]
      by_cases heq : i = target
      · subst heq
        exact ih.2 (by omega) (h_eq s hb)
      · exact ih.1 (by omega) (h_lt i hi s (by omega) hb)
    · intro hgt ha
      unfold foldFinIdx.go
      simp only [hi, ↓reduceDIte]
      exact ih.2 (by omega) (h_gt i hi s hgt ha)

theorem foldFinIdx_point {S : Type} (n : Nat) (s : S)
    (f : (i : Nat) → i < n → S → S)
    (P_before P_after : S → Prop) (target : Nat) (htarget : target < n)
    (h0 : P_before s)
    (h_lt : ∀ i hi s, i < target → P_before s → P_before (f i hi s))
    (h_eq : ∀ s, P_before s → P_after (f target htarget s))
    (h_gt : ∀ i hi s, target < i → P_after s → P_after (f i hi s)) :
    P_after (foldFinIdx n s f) :=
  (foldFinIdx_go_point n f P_before P_after target htarget h_lt h_eq h_gt n 0 s (Nat.zero_add n)).1
    (Nat.zero_le _) h0

/-- Lawfulness witness for `FinDomain doms`, automatically synthesized for every finite domain list. -/
class LawfulFinDomain (doms : List Type) [fd : FinDomain doms] where
  indexFrom : Nat → Veil.IteratedProd doms → Nat
  indexFrom_bounds : ∀ base args,
    base * fd.card ≤ indexFrom base args ∧ indexFrom base args < (base + 1) * fd.card
  getFrom_uncurry : ∀ {V : Type} (read : Nat → V) base args,
    (fd.getFrom read base).uncurry args = read (indexFrom base args)
  get_uncurry : ∀ {V : Type} (read : Nat → V) args,
    (fd.get read).uncurry args = read (indexFrom 0 args)
  set_eq_setFrom_zero : ∀ {V S : Type} (write : Nat → V → S → S) fa v s,
    fd.set write fa v s = fd.setFrom write 0 fa v s
  setFrom_preserves : ∀ {V S : Type} (P : S → Prop) (write : Nat → V → S → S) base fa v s,
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ val s', P s' → P (write idx val s')) →
    P s → P (fd.setFrom write base fa v s)
  setFrom_read_eq : ∀ {V S : Type} (read : S → Nat → V) (write : Nat → V → S → S)
    (dec : Veil.IteratedProd (doms.map DecidableEq)) base fa v s args,
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ val s',
      read (write idx val s') idx = val) →
    (∀ idx1 idx2, base * fd.card ≤ idx1 → idx1 < (base + 1) * fd.card →
      base * fd.card ≤ idx2 → idx2 < (base + 1) * fd.card → idx1 ≠ idx2 → ∀ val s',
      read (write idx1 val s') idx2 = read s' idx2) →
    read (fd.setFrom write base fa v s) (indexFrom base args) =
      if fa.match dec args then v.uncurry args else read s (indexFrom base args)

instance : LawfulFinDomain [] where
  indexFrom base _ := base
  indexFrom_bounds base _ := by simp [FinDomain.card]
  getFrom_uncurry _ _ _ := rfl
  get_uncurry _ _ := rfl
  set_eq_setFrom_zero _ _ _ _ := rfl
  setFrom_preserves _ write base _ v s hwrite hs := hwrite base (by simp [FinDomain.card]) (by simp [FinDomain.card]) v s hs
  setFrom_read_eq read write _ base fa v s args hsame _ := by
    cases fa; cases args
    simp [FinDomain.setFrom, Veil.FieldUpdatePat.match, Veil.IteratedProd.patCmp, Veil.IteratedArrow.uncurry]
    exact hsame base (by simp [FinDomain.card]) (by simp [FinDomain.card]) v s

private theorem mul_add_block_le {base c r i : Nat} (hi : i < c) :
    (base * c + i + 1) * r ≤ (base + 1) * (c * r) := by
  have h1 : base * c + i + 1 ≤ (base + 1) * c := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc (base * c + i + 1) * r ≤ ((base + 1) * c) * r := Nat.mul_le_mul_right r h1
    _ = (base + 1) * (c * r) := Nat.mul_assoc _ _ _

private theorem mul_add_block_ge {base c r i : Nat} :
    base * (c * r) ≤ (base * c + i) * r := by
  have h1 : base * c ≤ base * c + i := Nat.le_add_right _ _
  calc base * (c * r) = (base * c) * r := (Nat.mul_assoc _ _ _).symm
    _ ≤ (base * c + i) * r := Nat.mul_le_mul_right r h1

instance {D : Type} {ds : List Type} [fe : Veil.FinEncodable D]
    [rest : FinDomain ds] [lrest : LawfulFinDomain ds] :
    LawfulFinDomain (D :: ds) where
  indexFrom base args := lrest.indexFrom (base * fe.card + (fe.equiv args.1).val) args.2
  indexFrom_bounds base args := by
    rcases args with ⟨a, restArgs⟩
    have hb := lrest.indexFrom_bounds (base * fe.card + (fe.equiv a).val) restArgs
    have hge : base * (fe.card * rest.card) ≤ (base * fe.card + (fe.equiv a).val) * rest.card :=
      mul_add_block_ge
    have hle : (base * fe.card + (fe.equiv a).val + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) :=
      mul_add_block_le (fe.equiv a).isLt
    dsimp only [FinDomain.card]
    omega
  getFrom_uncurry read base args := by
    rcases args with ⟨a, restArgs⟩
    exact lrest.getFrom_uncurry read (base * fe.card + (fe.equiv a).val) restArgs
  get_uncurry read args := by
    rcases args with ⟨a, restArgs⟩
    have h := lrest.getFrom_uncurry read (fe.equiv a).val restArgs
    simpa [FinDomain.get, Veil.IteratedArrow.uncurry] using h
  set_eq_setFrom_zero write fa v s := by
    rcases fa with ⟨d | d, fa'⟩ <;> simp [FinDomain.set, FinDomain.setFrom]
  setFrom_preserves P write base fa v s hwrite hs := by
    dsimp only [FinDomain.card] at hwrite
    rcases fa with ⟨d | d, fa'⟩
    · simp only [FinDomain.setFrom]
      apply foldFinIdx_inv P fe.card s _ hs
      intro i hi s' hs'
      apply lrest.setFrom_preserves P write (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s' _ hs'
      intro idx hlo hhi val st hst
      have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
      have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
      exact hwrite idx (by omega) (by omega) val st hst
    · simp only [FinDomain.setFrom]
      apply lrest.setFrom_preserves P write (base * fe.card + (fe.equiv d).val) fa' (v d) s _ hs
      intro idx hlo hhi val st hst
      have hge : base * (fe.card * rest.card) ≤ (base * fe.card + (fe.equiv d).val) * rest.card := mul_add_block_ge
      have hle : (base * fe.card + (fe.equiv d).val + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) :=
        mul_add_block_le (fe.equiv d).isLt
      exact hwrite idx (by omega) (by omega) val st hst
  setFrom_read_eq read write dec base fa v s args hsame hother := by
    dsimp only [FinDomain.card] at hsame hother
    rcases dec with ⟨decD, decRest⟩
    rcases fa with ⟨d | d, fa'⟩
    · rcases args with ⟨a, restArgs⟩
      let target := (fe.equiv a).val
      have htarget : target < fe.card := (fe.equiv a).isLt
      let myIdx := lrest.indexFrom (base * fe.card + target) restArgs
      have hmyBounds := lrest.indexFrom_bounds (base * fe.card + target) restArgs
      have hmyGe : base * (fe.card * rest.card) ≤ myIdx := by
        have := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := target); omega
      have hmyLt : myIdx < (base + 1) * (fe.card * rest.card) := by
        have := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) htarget; omega
      let expected := if Veil.FieldUpdatePat.match decRest fa' restArgs then (v a).uncurry restArgs else read s myIdx
      have hMatch : Veil.FieldUpdatePat.match (FieldDomain := D :: ds) (decD, decRest) (none, fa') (a, restArgs) =
          Veil.FieldUpdatePat.match decRest fa' restArgs := by
        simp [Veil.FieldUpdatePat.match, Veil.IteratedProd.patCmp]
      simp only [FinDomain.setFrom, hMatch, Veil.IteratedArrow.uncurry]
      change read (foldFinIdx fe.card s fun i hi s' =>
        rest.setFrom write (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s') myIdx = expected
      have hdisj : ∀ (i : Nat) (hi : i < fe.card) s', i ≠ target →
          read (rest.setFrom write (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s') myIdx = read s' myIdx := by
        intro i hi s' hne
        apply lrest.setFrom_preserves (fun st => read st myIdx = read s' myIdx) write
          (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s' _ rfl
        intro idx hlo hhi val st hst
        have hidxGe : base * (fe.card * rest.card) ≤ idx := by
          have := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := i); omega
        have hidxLt : idx < (base + 1) * (fe.card * rest.card) := by
          have := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) hi; omega
        have hidxNe : idx ≠ myIdx := by
          intro heq; subst heq
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hstep : (base * fe.card + i + 1) * rest.card ≤ (base * fe.card + target) * rest.card :=
              Nat.mul_le_mul_right rest.card (by omega)
            omega
          · have hstep : (base * fe.card + target + 1) * rest.card ≤ (base * fe.card + i) * rest.card :=
              Nat.mul_le_mul_right rest.card (by omega)
            omega
        rw [hother idx myIdx hidxGe hidxLt hmyGe hmyLt hidxNe val st, hst]
      exact foldFinIdx_point fe.card s
        (fun i hi s' => rest.setFrom write (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s')
        (fun st => read st myIdx = read s myIdx)
        (fun st => read st myIdx = expected)
        target htarget rfl
        (fun i hi st hlt hst => by rw [hdisj i hi st (by omega), hst])
        (fun st hst => by
          have hinv : fe.equiv.invFun ⟨target, htarget⟩ = a := fe.equiv.left_inv a
          rw [hinv]
          have hrest := lrest.setFrom_read_eq read write decRest (base * fe.card + target) fa' (v a) st restArgs
            (fun idx hlo hhi val st' => by
              have hge := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := target)
              have hle := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) htarget
              exact hsame idx (by omega) (by omega) val st')
            (fun idx1 idx2 hlo1 hhi1 hlo2 hhi2 hne val st' => by
              have hge := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := target)
              have hle := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) htarget
              exact hother idx1 idx2 (by omega) (by omega) (by omega) (by omega) hne val st')
          rw [hrest, hst])
        (fun i hi st hgt hst => by rw [hdisj i hi st (by omega), hst])
    · rcases args with ⟨a, restArgs⟩
      let target := (fe.equiv a).val
      let dIdx := (fe.equiv d).val
      have htarget : target < fe.card := (fe.equiv a).isLt
      have hdIdx : dIdx < fe.card := (fe.equiv d).isLt
      let myIdx := lrest.indexFrom (base * fe.card + target) restArgs
      have hmyBounds := lrest.indexFrom_bounds (base * fe.card + target) restArgs
      have hmyGe : base * (fe.card * rest.card) ≤ myIdx := by
        have := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := target); omega
      have hmyLt : myIdx < (base + 1) * (fe.card * rest.card) := by
        have := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) htarget; omega
      simp only [FinDomain.setFrom, Veil.FieldUpdatePat.match, Veil.IteratedProd.patCmp,
        Option.elim_some, Veil.IteratedArrow.uncurry]
      by_cases hda : d = a
      · have hdecTrue : @decide (d = a) (decD d a) = true := decide_eq_true hda
        simp only [hdecTrue, Bool.true_and]
        subst hda
        exact lrest.setFrom_read_eq read write decRest (base * fe.card + (fe.equiv d).val) fa' (v d) s restArgs
          (fun idx hlo hhi val st' => by
            have hge := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := (fe.equiv d).val)
            have hle := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) (fe.equiv d).isLt
            exact hsame idx (by omega) (by omega) val st')
          (fun idx1 idx2 hlo1 hhi1 hlo2 hhi2 hne val st' => by
            have hge := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := (fe.equiv d).val)
            have hle := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) (fe.equiv d).isLt
            exact hother idx1 idx2 (by omega) (by omega) (by omega) (by omega) hne val st')
      · have hdecFalse : @decide (d = a) (decD d a) = false := decide_eq_false hda
        simp only [hdecFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hne : dIdx ≠ target := fun h => hda (fe.equiv.injective (Fin.ext h))
        apply lrest.setFrom_preserves (fun st => read st myIdx = read s myIdx) write
          (base * fe.card + dIdx) fa' (v d) s _ rfl
        intro idx hlo hhi val st hst
        have hidxGe : base * (fe.card * rest.card) ≤ idx := by
          have := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := dIdx); omega
        have hidxLt : idx < (base + 1) * (fe.card * rest.card) := by
          have := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) hdIdx; omega
        have hidxNe : idx ≠ myIdx := by
          intro heq; subst heq
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hstep : (base * fe.card + dIdx + 1) * rest.card ≤ (base * fe.card + target) * rest.card :=
              Nat.mul_le_mul_right rest.card (by omega)
            omega
          · have hstep : (base * fe.card + target + 1) * rest.card ≤ (base * fe.card + dIdx) * rest.card :=
              Nat.mul_le_mul_right rest.card (by omega)
            omega
        rw [hother idx myIdx hidxGe hidxLt hmyGe hmyLt hidxNe val st, hst]

theorem FinDomain.get_set_same {doms : List Type} {V S : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms]
    (read : S → Nat → V) (write : Nat → V → S → S)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (s : S)
    (hsame : ∀ idx, idx < fd.card → ∀ val st, read (write idx val st) idx = val)
    (hother : ∀ idx1 idx2, idx1 < fd.card → idx2 < fd.card → idx1 ≠ idx2 → ∀ val st,
      read (write idx1 val st) idx2 = read st idx2) :
    fd.get (read (fd.set write fa v s)) = (fd.get (read s)).set dec fa v := by
  rw [← Veil.IteratedArrow.curry_uncurry (fd.get (read (fd.set write fa v s)))]
  unfold Veil.CanonicalField.set
  congr 1
  funext args
  rw [lfd.get_uncurry, lfd.get_uncurry, lfd.set_eq_setFrom_zero]
  exact lfd.setFrom_read_eq read write dec 0 fa v s args
    (fun idx _ hlt val st => hsame idx (by simpa using hlt) val st)
    (fun idx1 idx2 _ hlt1 _ hlt2 hne val st => hother idx1 idx2 (by simpa using hlt1) (by simpa using hlt2) hne val st)

/-! ## Disjoint Bit-Slice Framing (`AgreesOutside`) & Packed Accessor Laws -/

/-- Decidable check that two `(wordIdx, bitOff, width)` bit-slice chunks do not overlap. -/
def chunkDisjoint (a b : Nat × Nat × Nat) : Bool :=
  a.1 != b.1 || a.2.1 + a.2.2 <= b.2.1 || b.2.1 + b.2.2 <= a.2.1

/-- Decidable check that every chunk in `cs1` is disjoint from every chunk in `cs2`. -/
def chunksDisjoint (cs1 cs2 : List (Nat × Nat × Nat)) : Bool :=
  cs1.all fun a => cs2.all fun b => chunkDisjoint a b

/-- `p'` agrees with `p` on every bit-slice disjoint from all chunks in `cs`. -/
def AgreesOutside (cs : List (Nat × Nat × Nat)) (p p' : PackedK) : Prop :=
  ∀ (lane : USize) (off w : Nat), w ≤ 62 → off + w ≤ 62 →
    (∀ c ∈ cs, c.1 ≠ lane.toNat ∨ c.2.1 + c.2.2 ≤ off ∨ off + w ≤ c.2.1) →
    getSlice (p'.getWord lane) off.toUInt64 (((1 : UInt64) <<< w.toUInt64) - 1) =
    getSlice (p.getWord lane) off.toUInt64 (((1 : UInt64) <<< w.toUInt64) - 1)

theorem AgreesOutside.refl (cs : List (Nat × Nat × Nat)) (p : PackedK) : AgreesOutside cs p p :=
  fun _ _ _ _ _ _ => rfl

theorem AgreesOutside.trans {cs : List (Nat × Nat × Nat)} {p p1 p2 : PackedK}
    (h1 : AgreesOutside cs p p1) (h2 : AgreesOutside cs p1 p2) : AgreesOutside cs p p2 :=
  fun lane off w hw hfit hdisj => (h2 lane off w hw hfit hdisj).trans (h1 lane off w hw hfit hdisj)

theorem AgreesOutside.modifyWord_setAt {V : Type} [c : BitCodec V]
    {cs : List (Nat × Nat × Nat)} (p : PackedK) (lane : USize) (off : UInt64) (val : V)
    (hfit : off.toNat + c.width ≤ 62)
    (hcov : ∃ ch ∈ cs, ch.1 = lane.toNat ∧ ch.2.1 ≤ off.toNat ∧ off.toNat + c.width ≤ ch.2.1 + ch.2.2) :
    AgreesOutside cs p (p.modifyWord lane fun w => BitCodec.setAt (α := V) w off val) := by
  intro l2 off2 w2 hw2 hfit2 hdisj
  by_cases hl : lane = l2
  · subst hl
    rw [PackedK.getWord_modifyWord_same]
    obtain ⟨ch, hmem, hchLane, hlo, hhi⟩ := hcov
    have hd := hdisj ch hmem
    have hdisjBits : off.toNat + c.width ≤ off2.toUInt64.toNat ∨ off2.toUInt64.toNat + w2 ≤ off.toNat := by
      have hoff2 : off2.toUInt64.toNat = off2 := toUInt64_toNat_of_lt64 (by omega)
      omega
    unfold BitCodec.setAt BitCodec.mask
    exact getSlice_setSlice_other (p.getWord lane) off off2.toUInt64 (c.encode val) c.width w2
      c.hwidth hw2 hfit (by rw [toUInt64_toNat_of_lt64 (by omega)]; exact hfit2) hdisjBits
  · rw [PackedK.getWord_modifyWord_other p lane l2 _ hl]

theorem AgreesOutside.getAt_eq {V : Type} [c : BitCodec V]
    {cs : List (Nat × Nat × Nat)} {p p' : PackedK} (hagg : AgreesOutside cs p p')
    (lane : USize) (off : UInt64) (hfit : off.toNat + c.width ≤ 62)
    (hdisj : ∀ ch ∈ cs, ch.1 ≠ lane.toNat ∨ ch.2.1 + ch.2.2 ≤ off.toNat ∨ off.toNat + c.width ≤ ch.2.1) :
    BitCodec.getAt (α := V) (p'.getWord lane) off = BitCodec.getAt (α := V) (p.getWord lane) off := by
  unfold BitCodec.getAt BitCodec.mask
  have hoff : off.toNat.toUInt64 = off := by
    apply UInt64.toNat_inj.mp
    exact toUInt64_toNat_of_lt64 (by omega)
  have h := hagg lane off.toNat c.width c.hwidth hfit hdisj
  rw [hoff] at h
  exact congrArg c.decode h

private theorem chunkDisjoint_prop {a b : Nat × Nat × Nat} (h : chunkDisjoint a b = true) :
    a.1 ≠ b.1 ∨ a.2.1 + a.2.2 ≤ b.2.1 ∨ b.2.1 + b.2.2 ≤ a.2.1 := by
  unfold chunkDisjoint at h
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

private theorem chunksDisjoint_prop {cs1 cs2 : List (Nat × Nat × Nat)} (h : chunksDisjoint cs1 cs2 = true) :
    ∀ a ∈ cs1, ∀ b ∈ cs2, a.1 ≠ b.1 ∨ a.2.1 + a.2.2 ≤ b.2.1 ∨ b.2.1 + b.2.2 ≤ a.2.1 := by
  intro a ha b hb
  unfold chunksDisjoint at h
  have h1 := List.all_eq_true.mp h a ha
  exact chunkDisjoint_prop (List.all_eq_true.mp h1 b hb)

private theorem elem_off_toNat_pos (off : UInt64) (idx w : Nat) (hw : 0 < w)
    (h : off.toNat + (idx + 1) * w ≤ 62) :
    (off + idx.toUInt64 * w.toUInt64).toNat = off.toNat + idx * w := by
  have hmul_le : idx * w ≤ 62 := by
    have : idx * w ≤ (idx + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ idx)
    omega
  have hi64 : idx < 2 ^ 64 := by
    have : idx ≤ idx * w := Nat.le_mul_of_pos_right idx hw
    omega
  have hw64 : w < 2 ^ 64 := by
    have : w ≤ (idx + 1) * w := Nat.le_mul_of_pos_left w (Nat.succ_pos idx)
    omega
  have hmul : (idx.toUInt64 * w.toUInt64).toNat = idx * w := by
    rw [UInt64.toNat_mul, toUInt64_toNat_of_lt64 hi64, toUInt64_toNat_of_lt64 hw64, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hmul, Nat.mod_eq_of_lt (by omega)]

/-! ### 1. Single-Lane (`packedGet` / `packedSet`) Laws -/

theorem packedGet_packedSet_same {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (lane : USize) (off : UInt64)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : (0 < c.width && off.toNat + fd.card * c.width <= 62) = true) :
    packedGet (doms := doms) (V := V) lane off (packedSet lane off fa v p) =
      (packedGet (doms := doms) (V := V) lane off p).set dec fa v := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hwPos, hfit⟩ := hvalid
  unfold packedGet packedSet
  rw [PackedK.getWord_modifyWord_same]
  exact FinDomain.get_set_same (S := UInt64)
    (fun w idx => BitCodec.getAt (α := V) w (off + idx.toUInt64 * c.width.toUInt64))
    (fun idx val w' => BitCodec.setAt (α := V) w' (off + idx.toUInt64 * c.width.toUInt64) val)
    dec fa v (p.getWord lane)
    (fun idx hidx val w' => by
      have hmul : (idx + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width hidx
      have hoff := elem_off_toNat_pos off idx c.width hwPos (by omega)
      exact BitCodec.getAt_setAt_same w' _ val (by rw [hoff]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega))
    (fun idx1 idx2 h1 h2 hne val w' => by
      have hm1 : (idx1 + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width h1
      have hm2 : (idx2 + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width h2
      have ho1 := elem_off_toNat_pos off idx1 c.width hwPos (by omega)
      have ho2 := elem_off_toNat_pos off idx2 c.width hwPos (by omega)
      have hdisj : (off + idx1.toUInt64 * c.width.toUInt64).toNat + c.width ≤ (off + idx2.toUInt64 * c.width.toUInt64).toNat ∨
                   (off + idx2.toUInt64 * c.width.toUInt64).toNat + c.width ≤ (off + idx1.toUInt64 * c.width.toUInt64).toNat := by
        rw [ho1, ho2]
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · left; have : (idx1 + 1) * c.width ≤ idx2 * c.width := Nat.mul_le_mul_right c.width hlt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · right; have : (idx2 + 1) * c.width ≤ idx1 * c.width := Nat.mul_le_mul_right c.width hgt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact BitCodec.getAt_setAt_other w' _ _ val
        (by rw [ho1]; rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
        (by rw [ho2]; rw [Nat.add_mul, Nat.one_mul] at hm2; omega) hdisj)

theorem packedSet_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (lane : USize) (off : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : (0 < c.width && off.toNat + fd.card * c.width <= 62) = true) :
    AgreesOutside [(lane.toNat, off.toNat, fd.card * c.width)] p
      (packedSet (doms := doms) (V := V) lane off fa v p) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hwPos, hfit⟩ := hvalid
  unfold packedSet
  intro l2 off2 w2 hw2 hfit2 hdisj
  by_cases hl : lane = l2
  · subst hl
    rw [PackedK.getWord_modifyWord_same]
    have hd := hdisj (lane.toNat, off.toNat, fd.card * c.width) (List.mem_cons_self)
    have hdisjWord : off.toNat + fd.card * c.width ≤ off2 ∨ off2 + w2 ≤ off.toNat := by
      rcases hd with hne | h
      · exact absurd rfl hne
      · exact h
    rw [lfd.set_eq_setFrom_zero]
    let m2 := ((1 : UInt64) <<< w2.toUInt64) - 1
    apply lfd.setFrom_preserves
      (fun w => getSlice w off2.toUInt64 m2 = getSlice (p.getWord lane) off2.toUInt64 m2)
      _ 0 fa v (p.getWord lane) _ rfl
    intro idx _ hhi val w' hw'
    have hidx : idx < fd.card := by simpa using hhi
    have hmul : (idx + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width hidx
    have ho := elem_off_toNat_pos off idx c.width hwPos (by omega)
    have hdisjBits : (off + idx.toUInt64 * c.width.toUInt64).toNat + c.width ≤ off2.toUInt64.toNat ∨
                     off2.toUInt64.toNat + w2 ≤ (off + idx.toUInt64 * c.width.toUInt64).toNat := by
      rw [ho, toUInt64_toNat_of_lt64 (by omega)]
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    rw [← hw']
    unfold BitCodec.setAt BitCodec.mask
    exact getSlice_setSlice_other w' _ off2.toUInt64 (c.encode val) c.width w2 c.hwidth hw2
      (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
      (by rw [toUInt64_toNat_of_lt64 (by omega)]; exact hfit2) hdisjBits
  · rw [PackedK.getWord_modifyWord_other p lane l2 _ hl]

theorem packedGet_eq_of_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    {cs : List (Nat × Nat × Nat)} {p p' : PackedK}
    (lane : USize) (off : UInt64)
    (hagg : AgreesOutside cs p p')
    (hvalid : (0 < c.width && off.toNat + fd.card * c.width <= 62) = true)
    (hdisj : chunksDisjoint cs [(lane.toNat, off.toNat, fd.card * c.width)] = true) :
    packedGet (doms := doms) (V := V) lane off p' = packedGet (doms := doms) (V := V) lane off p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hwPos, hfit⟩ := hvalid
  unfold packedGet
  conv => lhs; rw [← Veil.IteratedArrow.curry_uncurry (fd.get _)]
  conv => rhs; rw [← Veil.IteratedArrow.curry_uncurry (fd.get _)]
  refine congrArg Veil.IteratedArrow.curry (funext fun args => ?_)
  rw [lfd.get_uncurry, lfd.get_uncurry]
  have hidx := (lfd.indexFrom_bounds 0 args).2
  simp only [Nat.zero_add, Nat.one_mul] at hidx
  have hmul : (lfd.indexFrom 0 args + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width hidx
  have ho := elem_off_toNat_pos off (lfd.indexFrom 0 args) c.width hwPos (by omega)
  apply AgreesOutside.getAt_eq hagg lane _ (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
  intro ch hch
  have hd := chunksDisjoint_prop hdisj ch hch (lane.toNat, off.toNat, fd.card * c.width) List.mem_cons_self
  dsimp only at hd
  rw [ho]
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rcases hd with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-! ### 2. Two-Chunk Wide-Field (`packedGetChunked2` / `packedSetChunked2`) Laws -/

def validChunked2 (lane0 lane1 : USize) (off0 off1 epc : UInt64) (card w : Nat) : Bool :=
  0 < w && 0 < epc.toNat && epc.toNat <= card && card <= 2 * epc.toNat && card < 2 ^ 32 &&
  off0.toNat + epc.toNat * w <= 62 && off1.toNat + (card - epc.toNat) * w <= 62 &&
  chunkDisjoint (lane0.toNat, off0.toNat, epc.toNat * w)
                (lane1.toNat, off1.toNat, (card - epc.toNat) * w)

private theorem elem_sub_epc_toNat (idx : Nat) (epc : UInt64) (hge : epc.toNat ≤ idx) (hi64 : idx < 2 ^ 64) :
    (idx.toUInt64 - epc).toNat = idx - epc.toNat := by
  have hle : epc ≤ idx.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, toUInt64_toNat_of_lt64 hi64]; exact hge
  rw [UInt64.toNat_sub_of_le _ _ hle, toUInt64_toNat_of_lt64 hi64]

theorem packedGetChunked2_packedSetChunked2_same {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true) :
    packedGetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc
      (packedSetChunked2 lane0 lane1 off0 off1 epc fa v p) =
      (packedGetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc p).set dec fa v := by
  unfold validChunked2 at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨⟨⟨hwPos, hepcPos⟩, hepcLe⟩, hcardLe⟩, hcard32⟩, hfit0⟩, hfit1⟩, hdisjC⟩ := hvalid
  have hdisjP := chunkDisjoint_prop hdisjC
  unfold packedGetChunked2 packedSetChunked2
  exact FinDomain.get_set_same (S := PackedK)
    (fun p' idx =>
      let i := idx.toUInt64
      if i < epc then BitCodec.getAt (α := V) (p'.getWord lane0) (off0 + i * c.width.toUInt64)
      else BitCodec.getAt (α := V) (p'.getWord lane1) (off1 + (i - epc) * c.width.toUInt64))
    (fun idx val p' =>
      let i := idx.toUInt64
      if i < epc then
        p'.modifyWord lane0 fun w => BitCodec.setAt (α := V) w (off0 + i * c.width.toUInt64) val
      else
        p'.modifyWord lane1 fun w => BitCodec.setAt (α := V) w (off1 + (i - epc) * c.width.toUInt64) val)
    dec fa v p
    (fun idx hidx val p' => by
      have hi64 : idx < 2 ^ 64 := by omega
      have hiNat : idx.toUInt64.toNat = idx := toUInt64_toNat_of_lt64 hi64
      by_cases hlt : idx.toUInt64 < epc
      · have hltNat : idx < epc.toNat := by simpa [UInt64.lt_iff_toNat_lt, hiNat] using hlt
        have hmul : (idx + 1) * c.width ≤ epc.toNat * c.width := Nat.mul_le_mul_right c.width hltNat
        have ho := elem_off_toNat_pos off0 idx c.width hwPos (by omega)
        simp only [hlt, ↓reduceIte, PackedK.getWord_modifyWord_same]
        exact BitCodec.getAt_setAt_same _ _ val (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
      · have hgeNat : epc.toNat ≤ idx := by
          have : ¬ idx < epc.toNat := fun h => hlt (by simpa [UInt64.lt_iff_toNat_lt, hiNat] using h)
          omega
        have hsub : (idx.toUInt64 - epc) = (idx - epc.toNat).toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [elem_sub_epc_toNat idx epc hgeNat hi64, toUInt64_toNat_of_lt64 (by omega)]
        have hmul : (idx - epc.toNat + 1) * c.width ≤ (fd.card - epc.toNat) * c.width :=
          Nat.mul_le_mul_right c.width (by omega)
        have ho := elem_off_toNat_pos off1 (idx - epc.toNat) c.width hwPos (by omega)
        simp only [hlt, ↓reduceIte, hsub, PackedK.getWord_modifyWord_same]
        exact BitCodec.getAt_setAt_same _ _ val (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega))
    (fun idx1 idx2 h1 h2 hne val p' => by
      have hi164 : idx1 < 2 ^ 64 := by omega
      have hi264 : idx2 < 2 ^ 64 := by omega
      have hi1Nat : idx1.toUInt64.toNat = idx1 := toUInt64_toNat_of_lt64 hi164
      have hi2Nat : idx2.toUInt64.toNat = idx2 := toUInt64_toNat_of_lt64 hi264
      by_cases hlt1 : idx1.toUInt64 < epc <;> by_cases hlt2 : idx2.toUInt64 < epc
      · have h1lt : idx1 < epc.toNat := by simpa [UInt64.lt_iff_toNat_lt, hi1Nat] using hlt1
        have h2lt : idx2 < epc.toNat := by simpa [UInt64.lt_iff_toNat_lt, hi2Nat] using hlt2
        have hm1 : (idx1 + 1) * c.width ≤ epc.toNat * c.width := Nat.mul_le_mul_right c.width h1lt
        have hm2 : (idx2 + 1) * c.width ≤ epc.toNat * c.width := Nat.mul_le_mul_right c.width h2lt
        have ho1 := elem_off_toNat_pos off0 idx1 c.width hwPos (by omega)
        have ho2 := elem_off_toNat_pos off0 idx2 c.width hwPos (by omega)
        simp only [hlt1, hlt2, ↓reduceIte, PackedK.getWord_modifyWord_same]
        apply BitCodec.getAt_setAt_other _ _ _ val
          (by rw [ho1]; rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
          (by rw [ho2]; rw [Nat.add_mul, Nat.one_mul] at hm2; omega)
        rw [ho1, ho2]
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · left; have := Nat.mul_le_mul_right c.width (show idx1 + 1 ≤ idx2 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        · right; have := Nat.mul_le_mul_right c.width (show idx2 + 1 ≤ idx1 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have h1lt : idx1 < epc.toNat := by simpa [UInt64.lt_iff_toNat_lt, hi1Nat] using hlt1
        have h2ge : epc.toNat ≤ idx2 := by
          have : ¬ idx2 < epc.toNat := fun h => hlt2 (by simpa [UInt64.lt_iff_toNat_lt, hi2Nat] using h); omega
        have hsub2 : (idx2.toUInt64 - epc) = (idx2 - epc.toNat).toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [elem_sub_epc_toNat idx2 epc h2ge hi264, toUInt64_toNat_of_lt64 (by omega)]
        simp only [hlt1, hlt2, ↓reduceIte, hsub2]
        by_cases hl : lane0 = lane1
        · subst hl
          rw [PackedK.getWord_modifyWord_same]
          have hm1 : (idx1 + 1) * c.width ≤ epc.toNat * c.width := Nat.mul_le_mul_right c.width h1lt
          have hm2 : (idx2 - epc.toNat + 1) * c.width ≤ (fd.card - epc.toNat) * c.width :=
            Nat.mul_le_mul_right c.width (by omega)
          have ho1 := elem_off_toNat_pos off0 idx1 c.width hwPos (by omega)
          have ho2 := elem_off_toNat_pos off1 (idx2 - epc.toNat) c.width hwPos (by omega)
          apply BitCodec.getAt_setAt_other _ _ _ val
            (by rw [ho1]; rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
            (by rw [ho2]; rw [Nat.add_mul, Nat.one_mul] at hm2; omega)
          rw [ho1, ho2]; rw [Nat.add_mul, Nat.one_mul] at hm1 hm2
          dsimp only at hdisjP
          have hne0 : lane0.toNat ≠ lane0.toNat → False := fun h => h rfl
          rcases hdisjP with hneL | hlo | hhi
          · exact absurd hneL hne0
          · left; omega
          · right; omega
        · rw [PackedK.getWord_modifyWord_other p' lane0 lane1 _ hl]
      · have h1ge : epc.toNat ≤ idx1 := by
          have : ¬ idx1 < epc.toNat := fun h => hlt1 (by simpa [UInt64.lt_iff_toNat_lt, hi1Nat] using h); omega
        have h2lt : idx2 < epc.toNat := by simpa [UInt64.lt_iff_toNat_lt, hi2Nat] using hlt2
        have hsub1 : (idx1.toUInt64 - epc) = (idx1 - epc.toNat).toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [elem_sub_epc_toNat idx1 epc h1ge hi164, toUInt64_toNat_of_lt64 (by omega)]
        simp only [hlt1, hlt2, ↓reduceIte, hsub1]
        by_cases hl : lane1 = lane0
        · subst hl
          rw [PackedK.getWord_modifyWord_same]
          have hm1 : (idx1 - epc.toNat + 1) * c.width ≤ (fd.card - epc.toNat) * c.width :=
            Nat.mul_le_mul_right c.width (by omega)
          have hm2 : (idx2 + 1) * c.width ≤ epc.toNat * c.width := Nat.mul_le_mul_right c.width h2lt
          have ho1 := elem_off_toNat_pos off1 (idx1 - epc.toNat) c.width hwPos (by omega)
          have ho2 := elem_off_toNat_pos off0 idx2 c.width hwPos (by omega)
          apply BitCodec.getAt_setAt_other _ _ _ val
            (by rw [ho1]; rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
            (by rw [ho2]; rw [Nat.add_mul, Nat.one_mul] at hm2; omega)
          rw [ho1, ho2]; rw [Nat.add_mul, Nat.one_mul] at hm1 hm2
          dsimp only at hdisjP
          have hne0 : lane1.toNat ≠ lane1.toNat → False := fun h => h rfl
          rcases hdisjP with hneL | hlo | hhi
          · exact absurd hneL hne0
          · right; omega
          · left; omega
        · rw [PackedK.getWord_modifyWord_other p' lane1 lane0 _ hl]
      · have h1ge : epc.toNat ≤ idx1 := by
          have : ¬ idx1 < epc.toNat := fun h => hlt1 (by simpa [UInt64.lt_iff_toNat_lt, hi1Nat] using h); omega
        have h2ge : epc.toNat ≤ idx2 := by
          have : ¬ idx2 < epc.toNat := fun h => hlt2 (by simpa [UInt64.lt_iff_toNat_lt, hi2Nat] using h); omega
        have hsub1 : (idx1.toUInt64 - epc) = (idx1 - epc.toNat).toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [elem_sub_epc_toNat idx1 epc h1ge hi164, toUInt64_toNat_of_lt64 (by omega)]
        have hsub2 : (idx2.toUInt64 - epc) = (idx2 - epc.toNat).toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [elem_sub_epc_toNat idx2 epc h2ge hi264, toUInt64_toNat_of_lt64 (by omega)]
        have hm1 : (idx1 - epc.toNat + 1) * c.width ≤ (fd.card - epc.toNat) * c.width :=
          Nat.mul_le_mul_right c.width (by omega)
        have hm2 : (idx2 - epc.toNat + 1) * c.width ≤ (fd.card - epc.toNat) * c.width :=
          Nat.mul_le_mul_right c.width (by omega)
        have ho1 := elem_off_toNat_pos off1 (idx1 - epc.toNat) c.width hwPos (by omega)
        have ho2 := elem_off_toNat_pos off1 (idx2 - epc.toNat) c.width hwPos (by omega)
        simp only [hlt1, hlt2, ↓reduceIte, hsub1, hsub2, PackedK.getWord_modifyWord_same]
        apply BitCodec.getAt_setAt_other _ _ _ val
          (by rw [ho1]; rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
          (by rw [ho2]; rw [Nat.add_mul, Nat.one_mul] at hm2; omega)
        rw [ho1, ho2]
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · left; have := Nat.mul_le_mul_right c.width (show idx1 - epc.toNat + 1 ≤ idx2 - epc.toNat by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · right; have := Nat.mul_le_mul_right c.width (show idx2 - epc.toNat + 1 ≤ idx1 - epc.toNat by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega)

theorem packedSetChunked2_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true) :
    AgreesOutside
      [(lane0.toNat, off0.toNat, epc.toNat * c.width),
       (lane1.toNat, off1.toNat, (fd.card - epc.toNat) * c.width)]
      p (packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc fa v p) := by
  unfold validChunked2 at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨⟨⟨hwPos, hepcPos⟩, hepcLe⟩, hcardLe⟩, hcard32⟩, hfit0⟩, hfit1⟩, _⟩ := hvalid
  unfold packedSetChunked2
  rw [lfd.set_eq_setFrom_zero]
  let cs := [(lane0.toNat, off0.toNat, epc.toNat * c.width),
             (lane1.toNat, off1.toNat, (fd.card - epc.toNat) * c.width)]
  apply lfd.setFrom_preserves (fun p' => AgreesOutside cs p p') _ 0 fa v p _ (AgreesOutside.refl cs p)
  intro idx _ hhi val p' hp'
  have hidx : idx < fd.card := by simpa using hhi
  have hi64 : idx < 2 ^ 64 := by omega
  have hiNat : idx.toUInt64.toNat = idx := toUInt64_toNat_of_lt64 hi64
  apply AgreesOutside.trans hp'
  by_cases hlt : idx.toUInt64 < epc
  · have hltNat : idx < epc.toNat := by simpa [UInt64.lt_iff_toNat_lt, hiNat] using hlt
    have hmul : (idx + 1) * c.width ≤ epc.toNat * c.width := Nat.mul_le_mul_right c.width hltNat
    have ho := elem_off_toNat_pos off0 idx c.width hwPos (by omega)
    simp only [hlt, ↓reduceIte]
    apply AgreesOutside.modifyWord_setAt p' lane0 _ val (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
    refine ⟨(lane0.toNat, off0.toNat, epc.toNat * c.width), List.mem_cons_self, rfl, ?_, ?_⟩
    · simp only; rw [ho]; omega
    · simp only; rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · have hgeNat : epc.toNat ≤ idx := by
      have : ¬ idx < epc.toNat := fun h => hlt (by simpa [UInt64.lt_iff_toNat_lt, hiNat] using h); omega
    have hsub : (idx.toUInt64 - epc) = (idx - epc.toNat).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [elem_sub_epc_toNat idx epc hgeNat hi64, toUInt64_toNat_of_lt64 (by omega)]
    have hmul : (idx - epc.toNat + 1) * c.width ≤ (fd.card - epc.toNat) * c.width :=
      Nat.mul_le_mul_right c.width (by omega)
    have ho := elem_off_toNat_pos off1 (idx - epc.toNat) c.width hwPos (by omega)
    simp only [hlt, ↓reduceIte, hsub]
    apply AgreesOutside.modifyWord_setAt p' lane1 _ val (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
    refine ⟨(lane1.toNat, off1.toNat, (fd.card - epc.toNat) * c.width),
      List.mem_cons_of_mem _ List.mem_cons_self, rfl, ?_, ?_⟩
    · simp only; rw [ho]; omega
    · simp only; rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem packedGetChunked2_eq_of_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    {cs : List (Nat × Nat × Nat)} {p p' : PackedK}
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (hagg : AgreesOutside cs p p')
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true)
    (hdisj : chunksDisjoint cs
      [(lane0.toNat, off0.toNat, epc.toNat * c.width),
       (lane1.toNat, off1.toNat, (fd.card - epc.toNat) * c.width)] = true) :
    packedGetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc p' =
      packedGetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc p := by
  unfold validChunked2 at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨⟨⟨hwPos, hepcPos⟩, hepcLe⟩, hcardLe⟩, hcard32⟩, hfit0⟩, hfit1⟩, _⟩ := hvalid
  unfold packedGetChunked2
  conv => lhs; rw [← Veil.IteratedArrow.curry_uncurry (fd.get _)]
  conv => rhs; rw [← Veil.IteratedArrow.curry_uncurry (fd.get _)]
  refine congrArg Veil.IteratedArrow.curry (funext fun args => ?_)
  rw [lfd.get_uncurry, lfd.get_uncurry]
  have hidx := (lfd.indexFrom_bounds 0 args).2
  simp only [Nat.zero_add, Nat.one_mul] at hidx
  generalize hidxEq : lfd.indexFrom 0 args = idx at hidx ⊢
  clear hidxEq
  have hi64 : idx < 2 ^ 64 := by omega
  have hiNat : idx.toUInt64.toNat = idx := toUInt64_toNat_of_lt64 hi64
  by_cases hlt : idx.toUInt64 < epc
  · have hltNat : idx < epc.toNat := by simpa [UInt64.lt_iff_toNat_lt, hiNat] using hlt
    have hmul : (idx + 1) * c.width ≤ epc.toNat * c.width := Nat.mul_le_mul_right c.width hltNat
    have ho := elem_off_toNat_pos off0 idx c.width hwPos (by omega)
    simp only [hlt, ↓reduceIte]
    apply AgreesOutside.getAt_eq hagg lane0 _ (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
    intro ch hch
    have hd := chunksDisjoint_prop hdisj ch hch _ List.mem_cons_self
    dsimp only at hd
    rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul
    rcases hd with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · have hgeNat : epc.toNat ≤ idx := by
      have : ¬ idx < epc.toNat := fun h => hlt (by simpa [UInt64.lt_iff_toNat_lt, hiNat] using h); omega
    have hsub : (idx.toUInt64 - epc) = (idx - epc.toNat).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [elem_sub_epc_toNat idx epc hgeNat hi64, toUInt64_toNat_of_lt64 (by omega)]
    have hmul : (idx - epc.toNat + 1) * c.width ≤ (fd.card - epc.toNat) * c.width :=
      Nat.mul_le_mul_right c.width (by omega)
    have ho := elem_off_toNat_pos off1 (idx - epc.toNat) c.width hwPos (by omega)
    simp only [hlt, ↓reduceIte, hsub]
    apply AgreesOutside.getAt_eq hagg lane1 _ (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
    intro ch hch
    have hd := chunksDisjoint_prop hdisj ch hch _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only at hd
    rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul
    rcases hd with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

/-! ### 3. General N-Chunk (`packedGetChunked` / `packedSetChunked`) Laws -/

def chunkEntries (chunks : Array Nat) (epc card w : Nat) : List (Nat × Nat × Nat) :=
  (List.range chunks.size).map fun ci =>
    let loc := chunks[ci]!
    (loc >>> 6, loc &&& 63, Nat.min epc (card - ci * epc) * w)

def validChunked (chunks : Array Nat) (epc : UInt64) (card w : Nat) : Bool :=
  0 < w && 0 < epc.toNat && card <= chunks.size * epc.toNat &&
  card < 2 ^ 32 && chunks.size < 2 ^ 32 &&
  (List.range chunks.size).all fun ci =>
    let loc := chunks[ci]!
    let lane := loc >>> 6
    let off := loc &&& 63
    let eCount := Nat.min epc.toNat (card - ci * epc.toNat)
    loc < 2 ^ 32 && lane < 2 ^ 32 && off + eCount * w <= 62 &&
    (List.range chunks.size).all fun cj =>
      ci == cj ||
      let loc2 := chunks[cj]!
      let eCount2 := Nat.min epc.toNat (card - cj * epc.toNat)
      chunkDisjoint (lane, off, eCount * w) (loc2 >>> 6, loc2 &&& 63, eCount2 * w)

private theorem loc_unpack_lane {loc : Nat} (h : loc < 2 ^ 32) :
    ((loc.toUInt64 >>> 6).toUSize).toNat = loc >>> 6 := by
  have h1 : (loc.toUInt64 >>> 6).toNat = loc >>> 6 := by
    rw [UInt64.toNat_shiftRight, toUInt64_toNat_of_lt64 (by omega)]
    have h6 : (6 : UInt64).toNat % 64 = 6 := by decide
    rw [h6]
  have hlt : (loc.toUInt64 >>> 6).toNat < 2 ^ 32 := by
    rw [h1, Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  rw [uint64_toUSize_toNat hlt, h1]

private theorem loc_unpack_off {loc : Nat} (h : loc < 2 ^ 32) :
    (loc.toUInt64 &&& 63).toNat = loc &&& 63 := by
  rw [UInt64.toNat_and, toUInt64_toNat_of_lt64 (by omega)]
  rfl

private theorem chunk_div_mod {idx : Nat} {epc : UInt64} (hi32 : idx < 2 ^ 32) :
    ((idx.toUInt64 / epc).toUSize).toNat = idx / epc.toNat ∧
    (idx.toUInt64 % epc).toNat = idx % epc.toNat := by
  have hi64 : idx < 2 ^ 64 := by omega
  have hdiv : (idx.toUInt64 / epc).toNat = idx / epc.toNat := by
    rw [UInt64.toNat_div, toUInt64_toNat_of_lt64 hi64]
  have hmod : (idx.toUInt64 % epc).toNat = idx % epc.toNat := by
    rw [UInt64.toNat_mod, toUInt64_toNat_of_lt64 hi64]
  have hdiv32 : (idx.toUInt64 / epc).toNat < 2 ^ 32 := by
    rw [hdiv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi32
  exact ⟨by rw [uint64_toUSize_toNat hdiv32, hdiv], hmod⟩

private theorem rem_lt_min_epc {idx epc card : Nat} (hepcPos : 0 < epc) (hidx : idx < card) :
    idx % epc < Nat.min epc (card - (idx / epc) * epc) := by
  have hdm := Nat.div_add_mod idx epc
  have hlt1 : idx % epc < epc := Nat.mod_lt _ hepcPos
  rw [Nat.mul_comm] at hdm
  simp only [Nat.lt_min]
  exact ⟨hlt1, by omega⟩

theorem packedGetChunked_packedSetChunked_same {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (chunks : Array Nat) (epc : UInt64)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked chunks epc fd.card c.width = true) :
    packedGetChunked (doms := doms) (V := V) chunks epc (packedSetChunked chunks epc fa v p) =
      (packedGetChunked (doms := doms) (V := V) chunks epc p).set dec fa v := by
  unfold validChunked at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨hwPos, hepcPos⟩, hcardLe⟩, hcard32⟩, hch32⟩, hall⟩ := hvalid
  have hciProp : ∀ ci, ci < chunks.size →
      let loc := chunks[ci]!
      loc < 2 ^ 32 ∧ (loc >>> 6) < 2 ^ 32 ∧
      (loc &&& 63) + Nat.min epc.toNat (fd.card - ci * epc.toNat) * c.width ≤ 62 ∧
      ∀ cj, cj < chunks.size → ci ≠ cj →
        chunkDisjoint (loc >>> 6, loc &&& 63, Nat.min epc.toNat (fd.card - ci * epc.toNat) * c.width)
          (chunks[cj]! >>> 6, chunks[cj]! &&& 63, Nat.min epc.toNat (fd.card - cj * epc.toNat) * c.width) = true := by
    intro ci hci
    have h1 := List.all_eq_true.mp hall ci (List.mem_range.mpr hci)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun cj hcj hne => ?_⟩
    have h2 := List.all_eq_true.mp h1.2 cj (List.mem_range.mpr hcj)
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    exact h2.resolve_left hne
  unfold packedGetChunked packedSetChunked
  exact FinDomain.get_set_same (S := PackedK)
    (fun p' idx =>
      let i := idx.toUInt64
      let ci := (i / epc).toUSize
      if h : ci.toNat < chunks.size then
        let loc := (chunks.uget ci h).toUInt64
        BitCodec.getAt (α := V) (p'.getWord (loc >>> 6).toUSize) ((loc &&& 63) + (i % epc) * c.width.toUInt64)
      else c.decode 0)
    (fun idx val p' =>
      let i := idx.toUInt64
      let ci := (i / epc).toUSize
      if h : ci.toNat < chunks.size then
        let loc := (chunks.uget ci h).toUInt64
        let off := (loc &&& 63) + (i % epc) * c.width.toUInt64
        p'.modifyWord (loc >>> 6).toUSize fun w => BitCodec.setAt (α := V) w off val
      else p')
    dec fa v p
    (fun idx hidx val p' => by
      have ⟨hdiv, hmod⟩ := chunk_div_mod (epc := epc) (by omega : idx < 2 ^ 32)
      have hciNat : idx / epc.toNat < chunks.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hciLt : ((idx.toUInt64 / epc).toUSize).toNat < chunks.size := by rwa [hdiv]
      have hci := hciProp (idx / epc.toNat) hciNat
      have hlocEq : chunks.uget (idx.toUInt64 / epc).toUSize hciLt = chunks[idx / epc.toNat]! := by
        simp only [Array.uget, hdiv, getElem!_pos chunks (idx / epc.toNat) hciNat]
      have hremLt := rem_lt_min_epc hepcPos hidx
      have hmul : (idx % epc.toNat + 1) * c.width ≤ Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width :=
        Nat.mul_le_mul_right c.width hremLt
      have hmodU : (idx.toUInt64 % epc) = (idx % epc.toNat).toUInt64 := by
        have hlt64 : idx % epc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
        apply UInt64.toNat_inj.mp; rw [hmod, toUInt64_toNat_of_lt64 hlt64]
      simp only [hciLt, ↓reduceDIte, hlocEq, hmodU, PackedK.getWord_modifyWord_same]
      have ho := elem_off_toNat_pos (chunks[idx / epc.toNat]!.toUInt64 &&& 63) (idx % epc.toNat) c.width hwPos
        (by rw [loc_unpack_off hci.1]; omega)
      exact BitCodec.getAt_setAt_same _ _ val
        (by rw [ho, loc_unpack_off hci.1]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega))
    (fun idx1 idx2 h1 h2 hne val p' => by
      have ⟨hdiv1, hmod1⟩ := chunk_div_mod (epc := epc) (by omega : idx1 < 2 ^ 32)
      have ⟨hdiv2, hmod2⟩ := chunk_div_mod (epc := epc) (by omega : idx2 < 2 ^ 32)
      have hci1Nat : idx1 / epc.toNat < chunks.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hci2Nat : idx2 / epc.toNat < chunks.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hci1Lt : ((idx1.toUInt64 / epc).toUSize).toNat < chunks.size := by rwa [hdiv1]
      have hci2Lt : ((idx2.toUInt64 / epc).toUSize).toNat < chunks.size := by rwa [hdiv2]
      have hci1 := hciProp (idx1 / epc.toNat) hci1Nat
      have hci2 := hciProp (idx2 / epc.toNat) hci2Nat
      have hloc1 : chunks.uget (idx1.toUInt64 / epc).toUSize hci1Lt = chunks[idx1 / epc.toNat]! := by
        simp only [Array.uget, hdiv1, getElem!_pos chunks (idx1 / epc.toNat) hci1Nat]
      have hloc2 : chunks.uget (idx2.toUInt64 / epc).toUSize hci2Lt = chunks[idx2 / epc.toNat]! := by
        simp only [Array.uget, hdiv2, getElem!_pos chunks (idx2 / epc.toNat) hci2Nat]
      have hrem1 := rem_lt_min_epc hepcPos h1
      have hrem2 := rem_lt_min_epc hepcPos h2
      have hm1 : (idx1 % epc.toNat + 1) * c.width ≤ Nat.min epc.toNat (fd.card - (idx1 / epc.toNat) * epc.toNat) * c.width :=
        Nat.mul_le_mul_right c.width hrem1
      have hm2 : (idx2 % epc.toNat + 1) * c.width ≤ Nat.min epc.toNat (fd.card - (idx2 / epc.toNat) * epc.toNat) * c.width :=
        Nat.mul_le_mul_right c.width hrem2
      have hmodU1 : (idx1.toUInt64 % epc) = (idx1 % epc.toNat).toUInt64 := by
        have hlt64 : idx1 % epc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
        apply UInt64.toNat_inj.mp; rw [hmod1, toUInt64_toNat_of_lt64 hlt64]
      have hmodU2 : (idx2.toUInt64 % epc) = (idx2 % epc.toNat).toUInt64 := by
        have hlt64 : idx2 % epc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
        apply UInt64.toNat_inj.mp; rw [hmod2, toUInt64_toNat_of_lt64 hlt64]
      simp only [hci1Lt, hci2Lt, ↓reduceDIte, hloc1, hloc2, hmodU1, hmodU2]
      have ho1 := elem_off_toNat_pos (chunks[idx1 / epc.toNat]!.toUInt64 &&& 63) (idx1 % epc.toNat) c.width hwPos
        (by rw [loc_unpack_off hci1.1]; omega)
      have ho2 := elem_off_toNat_pos (chunks[idx2 / epc.toNat]!.toUInt64 &&& 63) (idx2 % epc.toNat) c.width hwPos
        (by rw [loc_unpack_off hci2.1]; omega)
      by_cases hsameC : idx1 / epc.toNat = idx2 / epc.toNat
      · have hneRem : idx1 % epc.toNat ≠ idx2 % epc.toNat := by
          intro hr
          have hd1 := Nat.div_add_mod idx1 epc.toNat
          have hd2 := Nat.div_add_mod idx2 epc.toNat
          rw [hsameC, hr] at hd1; omega
        simp only [hsameC, PackedK.getWord_modifyWord_same]
        apply BitCodec.getAt_setAt_other _ _ _ val
          (by rw [← hsameC, ho1, loc_unpack_off hci1.1]; rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
          (by rw [ho2, loc_unpack_off hci2.1]; rw [Nat.add_mul, Nat.one_mul] at hm2; omega)
        rw [← hsameC, ho1, hsameC, ho2, loc_unpack_off hci2.1]
        rcases Nat.lt_or_gt_of_ne hneRem with hlt | hgt
        · left; have := Nat.mul_le_mul_right c.width (show idx1 % epc.toNat + 1 ≤ idx2 % epc.toNat by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        · right; have := Nat.mul_le_mul_right c.width (show idx2 % epc.toNat + 1 ≤ idx1 % epc.toNat by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · by_cases hl : (chunks[idx1 / epc.toNat]!.toUInt64 >>> 6).toUSize = (chunks[idx2 / epc.toNat]!.toUInt64 >>> 6).toUSize
        · rw [hl, PackedK.getWord_modifyWord_same]
          have hlaneEq : chunks[idx1 / epc.toNat]! >>> 6 = chunks[idx2 / epc.toNat]! >>> 6 := by
            have := congrArg USize.toNat hl
            rwa [loc_unpack_lane hci1.1, loc_unpack_lane hci2.1] at this
          have hdisj := chunkDisjoint_prop (hci1.2.2.2 (idx2 / epc.toNat) hci2Nat hsameC)
          dsimp only at hdisj
          apply BitCodec.getAt_setAt_other _ _ _ val
            (by rw [ho1, loc_unpack_off hci1.1]; rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
            (by rw [ho2, loc_unpack_off hci2.1]; rw [Nat.add_mul, Nat.one_mul] at hm2; omega)
          rw [ho1, ho2, loc_unpack_off hci1.1, loc_unpack_off hci2.1]
          rw [Nat.add_mul, Nat.one_mul] at hm1 hm2
          rcases hdisj with hneL | hlo | hhi
          · exact absurd hlaneEq hneL
          · left; omega
          · right; omega
        · rw [PackedK.getWord_modifyWord_other p' _ _ _ hl])

theorem packedSetChunked_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (chunks : Array Nat) (epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked chunks epc fd.card c.width = true) :
    AgreesOutside (chunkEntries chunks epc.toNat fd.card c.width)
      p (packedSetChunked (doms := doms) (V := V) chunks epc fa v p) := by
  unfold validChunked at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨hwPos, hepcPos⟩, hcardLe⟩, hcard32⟩, hch32⟩, hall⟩ := hvalid
  unfold packedSetChunked
  rw [lfd.set_eq_setFrom_zero]
  let cs := chunkEntries chunks epc.toNat fd.card c.width
  apply lfd.setFrom_preserves (fun p' => AgreesOutside cs p p') _ 0 fa v p _ (AgreesOutside.refl cs p)
  intro idx _ hhi val p' hp'
  have hidx : idx < fd.card := by simpa using hhi
  have ⟨hdiv, hmod⟩ := chunk_div_mod (epc := epc) (by omega : idx < 2 ^ 32)
  have hciNat : idx / epc.toNat < chunks.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hciLt : ((idx.toUInt64 / epc).toUSize).toNat < chunks.size := by rwa [hdiv]
  have h1 := List.all_eq_true.mp hall (idx / epc.toNat) (List.mem_range.mpr hciNat)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have hlocEq : chunks.uget (idx.toUInt64 / epc).toUSize hciLt = chunks[idx / epc.toNat]! := by
    simp only [Array.uget, hdiv, getElem!_pos chunks (idx / epc.toNat) hciNat]
  have hremLt := rem_lt_min_epc hepcPos hidx
  have hmul : (idx % epc.toNat + 1) * c.width ≤ Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width :=
    Nat.mul_le_mul_right c.width hremLt
  have hmodU : (idx.toUInt64 % epc) = (idx % epc.toNat).toUInt64 := by
    have hlt64 : idx % epc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    apply UInt64.toNat_inj.mp; rw [hmod, toUInt64_toNat_of_lt64 hlt64]
  have ho := elem_off_toNat_pos (chunks[idx / epc.toNat]!.toUInt64 &&& 63) (idx % epc.toNat) c.width hwPos
    (by rw [loc_unpack_off h1.1.1.1]; omega)
  apply AgreesOutside.trans hp'
  simp only [hciLt, ↓reduceDIte, hlocEq, hmodU]
  apply AgreesOutside.modifyWord_setAt p' _ _ val
    (by rw [ho, loc_unpack_off h1.1.1.1]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
  refine ⟨(chunks[idx / epc.toNat]! >>> 6, chunks[idx / epc.toNat]! &&& 63,
      Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width),
    List.mem_map.mpr ⟨idx / epc.toNat, List.mem_range.mpr hciNat, rfl⟩, ?_, ?_, ?_⟩
  · exact (loc_unpack_lane h1.1.1.1).symm
  · simp only; rw [ho, loc_unpack_off h1.1.1.1]; omega
  · simp only; rw [ho, loc_unpack_off h1.1.1.1]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem packedGetChunked_eq_of_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    {cs : List (Nat × Nat × Nat)} {p p' : PackedK}
    (chunks : Array Nat) (epc : UInt64)
    (hagg : AgreesOutside cs p p')
    (hvalid : validChunked chunks epc fd.card c.width = true)
    (hdisj : chunksDisjoint cs (chunkEntries chunks epc.toNat fd.card c.width) = true) :
    packedGetChunked (doms := doms) (V := V) chunks epc p' =
      packedGetChunked (doms := doms) (V := V) chunks epc p := by
  unfold validChunked at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨hwPos, hepcPos⟩, hcardLe⟩, hcard32⟩, hch32⟩, hall⟩ := hvalid
  unfold packedGetChunked
  conv => lhs; rw [← Veil.IteratedArrow.curry_uncurry (fd.get _)]
  conv => rhs; rw [← Veil.IteratedArrow.curry_uncurry (fd.get _)]
  refine congrArg Veil.IteratedArrow.curry (funext fun args => ?_)
  rw [lfd.get_uncurry, lfd.get_uncurry]
  have hidx := (lfd.indexFrom_bounds 0 args).2
  simp only [Nat.zero_add, Nat.one_mul] at hidx
  generalize hidxEq : lfd.indexFrom 0 args = idx at hidx ⊢
  clear hidxEq
  have ⟨hdiv, hmod⟩ := chunk_div_mod (epc := epc) (by omega : idx < 2 ^ 32)
  have hciNat : idx / epc.toNat < chunks.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hciLt : ((idx.toUInt64 / epc).toUSize).toNat < chunks.size := by rwa [hdiv]
  have h1 := List.all_eq_true.mp hall (idx / epc.toNat) (List.mem_range.mpr hciNat)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have hlocEq : chunks.uget (idx.toUInt64 / epc).toUSize hciLt = chunks[idx / epc.toNat]! := by
    simp only [Array.uget, hdiv, getElem!_pos chunks (idx / epc.toNat) hciNat]
  have hremLt := rem_lt_min_epc hepcPos hidx
  have hmul : (idx % epc.toNat + 1) * c.width ≤ Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width :=
    Nat.mul_le_mul_right c.width hremLt
  have hmodU : (idx.toUInt64 % epc) = (idx % epc.toNat).toUInt64 := by
    have hlt64 : idx % epc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    apply UInt64.toNat_inj.mp; rw [hmod, toUInt64_toNat_of_lt64 hlt64]
  have ho := elem_off_toNat_pos (chunks[idx / epc.toNat]!.toUInt64 &&& 63) (idx % epc.toNat) c.width hwPos
    (by rw [loc_unpack_off h1.1.1.1]; omega)
  simp only [hciLt, ↓reduceDIte, hlocEq, hmodU]
  apply AgreesOutside.getAt_eq hagg _ _
    (by rw [ho, loc_unpack_off h1.1.1.1]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
  intro ch hch
  have hmem : (chunks[idx / epc.toNat]! >>> 6, chunks[idx / epc.toNat]! &&& 63,
      Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width) ∈
      chunkEntries chunks epc.toNat fd.card c.width :=
    List.mem_map.mpr ⟨idx / epc.toNat, List.mem_range.mpr hciNat, rfl⟩
  have hd := chunksDisjoint_prop hdisj ch hch _ hmem
  dsimp only at hd
  rw [loc_unpack_lane h1.1.1.1, ho, loc_unpack_off h1.1.1.1]
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rcases hd with hneL | hlo | hhi
  · exact Or.inl hneL
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

end Veil.ModelChecker.Packed

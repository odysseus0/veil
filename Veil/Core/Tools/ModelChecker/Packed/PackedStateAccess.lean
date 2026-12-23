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

private theorem foldFinIdx_go_writer {S : Type} (W : (S → S) → Prop)
    (hid : W id) (hcomp : ∀ f g, W f → W g → W (fun s => g (f s)))
    (n : Nat) (f : (i : Nat) → i < n → S → S) (hf : ∀ i hi, W (f i hi)) :
    ∀ rem i, W (fun s => foldFinIdx.go n f rem i s)
  | 0, _ => hid
  | rem' + 1, i => by
    by_cases hi : i < n
    · have hstep : (fun s => foldFinIdx.go n f (rem' + 1) i s) =
          (fun s => foldFinIdx.go n f rem' (i + 1) (f i hi s)) := by
        funext s; conv => lhs; unfold foldFinIdx.go; simp [hi]
      rw [hstep]
      exact hcomp _ _ (hf i hi) (foldFinIdx_go_writer W hid hcomp n f hf rem' (i + 1))
    · have hstep : (fun s => foldFinIdx.go n f (rem' + 1) i s) = id := by
        funext s; unfold foldFinIdx.go; simp [hi]
      rw [hstep]; exact hid

theorem foldFinIdx_writer {S : Type} (W : (S → S) → Prop)
    (hid : W id) (hcomp : ∀ f g, W f → W g → W (fun s => g (f s)))
    (n : Nat) (f : (i : Nat) → i < n → S → S) (hf : ∀ i hi, W (f i hi)) :
    W (fun s => foldFinIdx n s f) :=
  foldFinIdx_go_writer W hid hcomp n f hf n 0

private theorem foldFinIdx_go_congr {S : Type} (n : Nat)
    (f g : (i : Nat) → i < n → S → S) :
    ∀ rem i s, (∀ j hj s', i ≤ j → f j hj s' = g j hj s') →
      foldFinIdx.go n f rem i s = foldFinIdx.go n g rem i s
  | 0, _, _, _ => rfl
  | rem' + 1, i, s, h => by
    unfold foldFinIdx.go
    split
    · rename_i hi
      rw [h i hi s (Nat.le_refl _)]
      exact foldFinIdx_go_congr n f g rem' (i + 1) _ (fun j hj s' hge => h j hj s' (by omega))
    · rfl

private theorem foldFinIdx_go_comm_all {S : Type} (P : S → Prop) (n : Nat)
    (f : (i : Nat) → i < n → S → S) (g : S → S)
    (hfP : ∀ i hi s, P s → P (f i hi s))
    (hgP : ∀ s, P s → P (g s)) :
    ∀ rem i s, P s →
      (∀ j hj s', i ≤ j → P s' → g (f j hj s') = f j hj (g s')) →
      g (foldFinIdx.go n f rem i s) = foldFinIdx.go n f rem i (g s)
  | 0, _, _, _, _ => rfl
  | rem' + 1, i, s, hs, hcomm => by
    unfold foldFinIdx.go
    split
    · rename_i hi
      rw [foldFinIdx_go_comm_all P n f g hfP hgP rem' (i + 1) (f i hi s) (hfP i hi s hs)
            (fun j hj s' hge hs' => hcomm j hj s' (by omega) hs'),
          hcomm i hi s (Nat.le_refl _) hs]
    · rfl

theorem foldFinIdx_comm_all {S : Type} (P : S → Prop) (n : Nat)
    (f : (i : Nat) → i < n → S → S) (g : S → S)
    (hfP : ∀ i hi s, P s → P (f i hi s))
    (hgP : ∀ s, P s → P (g s))
    (hcomm : ∀ j hj s, P s → g (f j hj s) = f j hj (g s))
    (s : S) (hs : P s) :
    g (foldFinIdx n s f) = foldFinIdx n (g s) f :=
  foldFinIdx_go_comm_all P n f g hfP hgP n 0 s hs (fun j hj s' _ hs' => hcomm j hj s' hs')

private theorem foldFinIdx_go_absorb_at {S : Type} (P : S → Prop) (n : Nat)
    (f f' : (i : Nat) → i < n → S → S) (g : S → S)
    (target : Nat) (htarget : target < n)
    (hfP : ∀ i hi s, P s → P (f i hi s))
    (hgP : ∀ s, P s → P (g s))
    (hcomm : ∀ j hj s, target < j → P s → g (f j hj s) = f j hj (g s))
    (habs : ∀ s, P s → g (f target htarget s) = f' target htarget s) :
    ∀ rem i s, i + rem = n → i ≤ target → P s →
      g (foldFinIdx.go n f rem i s) =
        foldFinIdx.go n (fun j hj s' => if j = target then f' j hj s' else f j hj s') rem i s
  | 0, i, _, hsum, hle, _ => by omega
  | rem' + 1, i, s, hsum, hle, hs => by
    have hi : i < n := by omega
    unfold foldFinIdx.go
    simp only [hi, ↓reduceDIte]
    by_cases heq : i = target
    · subst heq
      rw [foldFinIdx_go_comm_all P n f g hfP hgP rem' (i + 1) (f i hi s) (hfP i hi s hs)
            (fun j hj s' hge hs' => hcomm j hj s' (by omega) hs'),
          habs s hs]
      simp only [↓reduceIte]
      exact foldFinIdx_go_congr n f _ rem' (i + 1) _ (fun j hj s' hge => by
        have hne : j ≠ i := by omega
        simp [hne])
    · simp only [heq, ↓reduceIte]
      exact foldFinIdx_go_absorb_at P n f f' g target htarget hfP hgP hcomm habs
        rem' (i + 1) (f i hi s) (by omega) (by omega) (hfP i hi s hs)

theorem foldFinIdx_absorb_at {S : Type} (P : S → Prop) (n : Nat)
    (f f' : (i : Nat) → i < n → S → S) (g : S → S)
    (target : Nat) (htarget : target < n)
    (hfP : ∀ i hi s, P s → P (f i hi s))
    (hgP : ∀ s, P s → P (g s))
    (hcomm : ∀ j hj s, target < j → P s → g (f j hj s) = f j hj (g s))
    (habs : ∀ s, P s → g (f target htarget s) = f' target htarget s)
    (s : S) (hs : P s) :
    g (foldFinIdx n s f) =
      foldFinIdx n s (fun j hj s' => if j = target then f' j hj s' else f j hj s') :=
  foldFinIdx_go_absorb_at P n f f' g target htarget hfP hgP hcomm habs n 0 s (Nat.zero_add n) (Nat.zero_le _) hs

private theorem foldFinIdx_go_absorb_all {S : Type} (P : S → Prop) (n : Nat)
    (f g f' : (i : Nat) → i < n → S → S)
    (hfP : ∀ i hi s, P s → P (f i hi s))
    (hgP : ∀ i hi s, P s → P (g i hi s))
    (hf'P : ∀ i hi s, P s → P (f' i hi s))
    (hcomm : ∀ i hi j hj s, i < j → P s → g i hi (f j hj s) = f j hj (g i hi s))
    (habs : ∀ i hi s, P s → g i hi (f i hi s) = f' i hi s) :
    ∀ rem i s, i + rem = n → P s →
      foldFinIdx.go n g rem i
        (foldFinIdx n s (fun j hj s' => if j < i then f' j hj s' else f j hj s')) =
      foldFinIdx n s f'
  | 0, i, s, hsum, _ => by
    unfold foldFinIdx.go foldFinIdx
    exact foldFinIdx_go_congr n _ f' n 0 s (fun j hj _ _ => by
      have hlt : j < i := by omega
      simp [hlt])
  | rem' + 1, i, s, hsum, hs => by
    have hi : i < n := by omega
    unfold foldFinIdx.go
    simp only [hi, ↓reduceDIte]
    have hstep := foldFinIdx_absorb_at P n
      (fun j hj s' => if j < i then f' j hj s' else f j hj s') f' (g i hi) i hi
      (fun j hj s' hs' => by split <;> [exact hf'P j hj s' hs'; exact hfP j hj s' hs'])
      (hgP i hi)
      (fun j hj s' hgt hs' => by
        have hnot : ¬ j < i := by omega
        simp only [hnot, ↓reduceIte]
        exact hcomm i hi j hj s' hgt hs')
      (fun s' hs' => by
        have hnot : ¬ i < i := Nat.lt_irrefl i
        simp only [hnot, ↓reduceIte]
        exact habs i hi s' hs')
      s hs
    rw [hstep]
    have hcongr : foldFinIdx n s (fun j hj s' =>
        if j = i then f' j hj s' else if j < i then f' j hj s' else f j hj s') =
        foldFinIdx n s (fun j hj s' => if j < i + 1 then f' j hj s' else f j hj s') := by
      unfold foldFinIdx
      exact foldFinIdx_go_congr n _ _ n 0 s (fun j hj s' _ => by
        by_cases heq : j = i
        · subst heq; simp
        · by_cases hlt : j < i
          · have hlt1 : j < i + 1 := by omega
            simp [heq, hlt, hlt1]
          · have hnot1 : ¬ j < i + 1 := by omega
            simp [heq, hlt, hnot1])
    rw [hcongr]
    exact foldFinIdx_go_absorb_all P n f g f' hfP hgP hf'P hcomm habs rem' (i + 1) s (by omega) hs

theorem foldFinIdx_absorb_all {S : Type} (P : S → Prop) (n : Nat)
    (f g f' : (i : Nat) → i < n → S → S)
    (hfP : ∀ i hi s, P s → P (f i hi s))
    (hgP : ∀ i hi s, P s → P (g i hi s))
    (hf'P : ∀ i hi s, P s → P (f' i hi s))
    (hcomm : ∀ i hi j hj s, i < j → P s → g i hi (f j hj s) = f j hj (g i hi s))
    (habs : ∀ i hi s, P s → g i hi (f i hi s) = f' i hi s)
    (s : S) (hs : P s) :
    foldFinIdx n (foldFinIdx n s f) g = foldFinIdx n s f' := by
  have h0 : foldFinIdx n s f = foldFinIdx n s (fun j hj s' => if j < 0 then f' j hj s' else f j hj s') := by
    unfold foldFinIdx
    exact foldFinIdx_go_congr n _ _ n 0 s (fun _ _ _ _ => by simp)
  rw [h0]
  exact foldFinIdx_go_absorb_all P n f g f' hfP hgP hf'P hcomm habs n 0 s (Nat.zero_add n) hs

/-- Wildcard field update pattern `(Option.none, ..., Option.none)` matching every domain tuple. -/
def allNonePat : (doms : List Type) → Veil.FieldUpdatePat doms
  | [] => PUnit.unit
  | _ :: ds => (Option.none, allNonePat ds)

theorem allNonePat_match : ∀ {doms : List Type} (dec : Veil.IteratedProd (doms.map DecidableEq))
    (args : Veil.IteratedProd doms),
    (allNonePat doms).match dec args = true
  | [], _, PUnit.unit => rfl
  | _ :: ds, (_, decRest), (_, restArgs) => by
    simp only [allNonePat, Veil.FieldUpdatePat.match, Veil.IteratedProd.patCmp, Option.elim_none,
      Bool.true_and]
    exact allNonePat_match decRest restArgs

theorem CanonicalField.set_allNonePat {doms : List Type} {V : Type}
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fc v : Veil.CanonicalField doms V) :
    fc.set dec (allNonePat doms) v = v := by
  unfold Veil.CanonicalField.set
  have hfun : (fun args => if (allNonePat doms).match dec args then v.uncurry args else fc.uncurry args) =
      v.uncurry := by
    funext args
    simp [allNonePat_match]
  rw [hfun, Veil.IteratedArrow.curry_uncurry]

private theorem CanonicalField.set_cons_some_eq {D : Type} {ds : List Type} {V : Type}
    (dec : Veil.IteratedProd ((D :: ds).map DecidableEq))
    (v0 v : Veil.CanonicalField (D :: ds) V) (d : D) (fa' : Veil.FieldUpdatePat ds) :
    (v0.set (FieldDomain := D :: ds) dec (some d, fa') v) d =
      Veil.CanonicalField.set dec.2 (v0 d) fa' (v d) := by
  unfold Veil.CanonicalField.set
  dsimp only [Veil.IteratedArrow.curry]
  congr 1; funext restArgs
  have hdec : @decide (d = d) (dec.1 d d) = true := @decide_eq_true (d = d) (dec.1 d d) rfl
  change (if ((@decide (d = d) (dec.1 d d)) && Veil.FieldUpdatePat.match dec.2 fa' restArgs) = true
    then (v d).uncurry restArgs else (v0 d).uncurry restArgs) = _
  rw [hdec, Bool.true_and]

private theorem CanonicalField.set_cons_some_ne {D : Type} {ds : List Type} {V : Type}
    (dec : Veil.IteratedProd ((D :: ds).map DecidableEq))
    (v0 v : Veil.CanonicalField (D :: ds) V) (d a : D) (hne : d ≠ a) (fa' : Veil.FieldUpdatePat ds) :
    (v0.set (FieldDomain := D :: ds) dec (some d, fa') v) a = v0 a := by
  conv => rhs; rw [← Veil.IteratedArrow.curry_uncurry (v0 a)]
  unfold Veil.CanonicalField.set
  dsimp only [Veil.IteratedArrow.curry]
  congr 1; funext restArgs
  have hdec : @decide (d = a) (dec.1 d a) = false := @decide_eq_false (d = a) (dec.1 d a) hne
  change (if ((@decide (d = a) (dec.1 d a)) && Veil.FieldUpdatePat.match dec.2 fa' restArgs) = true
    then (v a).uncurry restArgs else (v0 a).uncurry restArgs) = _
  rw [hdec, Bool.false_and]
  rfl

private theorem CanonicalField.set_cons_none {D : Type} {ds : List Type} {V : Type}
    (dec : Veil.IteratedProd ((D :: ds).map DecidableEq))
    (v0 v : Veil.CanonicalField (D :: ds) V) (fa' : Veil.FieldUpdatePat ds) (a : D) :
    (v0.set (FieldDomain := D :: ds) dec (none, fa') v) a =
      Veil.CanonicalField.set dec.2 (v0 a) fa' (v a) := by
  unfold Veil.CanonicalField.set
  dsimp only [Veil.IteratedArrow.curry]
  congr 1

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
  setFrom_congr : ∀ {V S : Type} (w1 w2 : Nat → V → S → S) base fa v s,
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ val s', w1 idx val s' = w2 idx val s') →
    fd.setFrom w1 base fa v s = fd.setFrom w2 base fa v s
  setFrom_preserves : ∀ {V S : Type} (P : S → Prop) (write : Nat → V → S → S) base fa v s,
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ val s', P s' → P (write idx val s')) →
    P s → P (fd.setFrom write base fa v s)
  setFrom_writer : ∀ {V S : Type} (W : (S → S) → Prop),
    W id → (∀ f g, W f → W g → W (fun s => g (f s))) →
    ∀ (write : Nat → V → S → S) base fa v,
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ val, W (write idx val)) →
    W (fd.setFrom write base fa v)
  setFrom_comm_fn : ∀ {V S : Type} (P : S → Prop) (write : Nat → V → S → S) (g : S → S) base fa v s,
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ val s', P s' → P (write idx val s')) →
    (∀ s', P s' → P (g s')) →
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ val s', P s' →
      g (write idx val s') = write idx val (g s')) →
    P s → g (fd.setFrom write base fa v s) = fd.setFrom write base fa v (g s)
  setFrom_allNone_absorb : ∀ {V S : Type} (P : S → Prop) (write : Nat → V → S → S)
    (dec : Veil.IteratedProd (doms.map DecidableEq)) base fa v v0 s,
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ val s', P s' → P (write idx val s')) →
    (∀ idx1 idx2, base * fd.card ≤ idx1 → idx1 < (base + 1) * fd.card →
      base * fd.card ≤ idx2 → idx2 < (base + 1) * fd.card → idx1 ≠ idx2 → ∀ v1 v2 s', P s' →
      write idx1 v1 (write idx2 v2 s') = write idx2 v2 (write idx1 v1 s')) →
    (∀ idx, base * fd.card ≤ idx → idx < (base + 1) * fd.card → ∀ v1 v2 s', P s' →
      write idx v2 (write idx v1 s') = write idx v2 s') →
    P s →
    fd.setFrom write base fa v (fd.setFrom write base (allNonePat doms) v0 s) =
      fd.setFrom write base (allNonePat doms) (v0.set dec fa v) s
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
  setFrom_congr w1 w2 base _ v s h := h base (by simp [FinDomain.card]) (by simp [FinDomain.card]) v s
  setFrom_preserves _ write base _ v s hwrite hs := hwrite base (by simp [FinDomain.card]) (by simp [FinDomain.card]) v s hs
  setFrom_writer _ _ _ write base _ v hwrite := hwrite base (by simp [FinDomain.card]) (by simp [FinDomain.card]) v
  setFrom_comm_fn _ write g base _ v s _ _ hcomm hs := hcomm base (by simp [FinDomain.card]) (by simp [FinDomain.card]) v s hs
  setFrom_allNone_absorb _ write dec base fa v v0 s _ _ hsame hs := by
    cases fa
    have hset : v0.set (FieldDomain := []) dec () v = v := by
      unfold Veil.CanonicalField.set
      simp [Veil.FieldUpdatePat.match, Veil.IteratedProd.patCmp, Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry]
    rw [hset]
    exact hsame base (by simp [FinDomain.card]) (by simp [FinDomain.card]) v0 v s hs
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
  setFrom_congr w1 w2 base fa v s h := by
    dsimp only [FinDomain.card] at h
    rcases fa with ⟨d | d, fa'⟩
    · simp only [FinDomain.setFrom, foldFinIdx]
      apply foldFinIdx_go_congr fe.card _ _ fe.card 0 s
      intro i hi s' _
      exact lrest.setFrom_congr w1 w2 (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s' fun idx hlo hhi val st => by
        have hge := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := i)
        have hle := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) hi
        exact h idx (by omega) (by omega) val st
    · simp only [FinDomain.setFrom]
      exact lrest.setFrom_congr w1 w2 (base * fe.card + (fe.equiv d).val) fa' (v d) s fun idx hlo hhi val st => by
        have hge := mul_add_block_ge (base := base) (c := fe.card) (r := rest.card) (i := (fe.equiv d).val)
        have hle := mul_add_block_le (base := base) (c := fe.card) (r := rest.card) (fe.equiv d).isLt
        exact h idx (by omega) (by omega) val st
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
  setFrom_writer W hid hcomp write base fa v hwrite := by
    dsimp only [FinDomain.card] at hwrite
    rcases fa with ⟨d | d, fa'⟩
    · have hfun : (FinDomain.setFrom (doms := D :: ds) write base (none, fa') v) =
          fun s => foldFinIdx fe.card s fun i hi s' =>
            rest.setFrom write (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s' := rfl
      rw [hfun]
      apply foldFinIdx_writer W hid hcomp fe.card
      intro i hi
      apply lrest.setFrom_writer W hid hcomp write (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩))
      intro idx hlo hhi val
      have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
      have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
      exact hwrite idx (by omega) (by omega) val
    · have hfun : (FinDomain.setFrom (doms := D :: ds) write base (some d, fa') v) =
          rest.setFrom write (base * fe.card + (fe.equiv d).val) fa' (v d) := rfl
      rw [hfun]
      apply lrest.setFrom_writer W hid hcomp write (base * fe.card + (fe.equiv d).val) fa' (v d)
      intro idx hlo hhi val
      have hge : base * (fe.card * rest.card) ≤ (base * fe.card + (fe.equiv d).val) * rest.card := mul_add_block_ge
      have hle : (base * fe.card + (fe.equiv d).val + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) :=
        mul_add_block_le (fe.equiv d).isLt
      exact hwrite idx (by omega) (by omega) val
  setFrom_comm_fn P write g base fa v s hpres hgP hcomm hs := by
    dsimp only [FinDomain.card] at hpres hcomm
    rcases fa with ⟨d | d, fa'⟩
    · simp only [FinDomain.setFrom]
      apply foldFinIdx_comm_all P fe.card _ g
      · intro i hi s' hs'
        apply lrest.setFrom_preserves P write (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s' _ hs'
        intro idx hlo hhi val st hst
        have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
        have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
        exact hpres idx (by omega) (by omega) val st hst
      · exact hgP
      · intro i hi s' hs'
        apply lrest.setFrom_comm_fn P write g (base * fe.card + i) fa' (v (fe.equiv.invFun ⟨i, hi⟩)) s' _ hgP _ hs'
        · intro idx hlo hhi val st hst
          have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
          have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
          exact hpres idx (by omega) (by omega) val st hst
        · intro idx hlo hhi val st hst
          have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
          have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
          exact hcomm idx (by omega) (by omega) val st hst
      · exact hs
    · simp only [FinDomain.setFrom]
      apply lrest.setFrom_comm_fn P write g (base * fe.card + (fe.equiv d).val) fa' (v d) s _ hgP _ hs
      · intro idx hlo hhi val st hst
        have hge : base * (fe.card * rest.card) ≤ (base * fe.card + (fe.equiv d).val) * rest.card := mul_add_block_ge
        have hle : (base * fe.card + (fe.equiv d).val + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) :=
          mul_add_block_le (fe.equiv d).isLt
        exact hpres idx (by omega) (by omega) val st hst
      · intro idx hlo hhi val st hst
        have hge : base * (fe.card * rest.card) ≤ (base * fe.card + (fe.equiv d).val) * rest.card := mul_add_block_ge
        have hle : (base * fe.card + (fe.equiv d).val + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) :=
          mul_add_block_le (fe.equiv d).isLt
        exact hcomm idx (by omega) (by omega) val st hst
  setFrom_allNone_absorb {V S} P write dec base fa v v0 s hpres hcomm hsame hs := by
    dsimp only [FinDomain.card] at hpres hcomm hsame
    have hblkP : ∀ (i : Nat) (hi : i < fe.card) (fa' : Veil.FieldUpdatePat ds) (val : Veil.CanonicalField ds V) st,
        P st → P (rest.setFrom write (base * fe.card + i) fa' val st) := by
      intro i hi fa' val st hst
      apply lrest.setFrom_preserves P write (base * fe.card + i) fa' val st _ hst
      intro idx hlo hhi w st' hst'
      have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
      have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
      exact hpres idx (by omega) (by omega) w st' hst'
    have hblkComm : ∀ (i : Nat) (hi : i < fe.card) (j : Nat) (hj : j < fe.card), i ≠ j →
        ∀ (fa1 fa2 : Veil.FieldUpdatePat ds) (v1 v2 : Veil.CanonicalField ds V) st, P st →
        rest.setFrom write (base * fe.card + i) fa1 v1 (rest.setFrom write (base * fe.card + j) fa2 v2 st) =
        rest.setFrom write (base * fe.card + j) fa2 v2 (rest.setFrom write (base * fe.card + i) fa1 v1 st) := by
      intro i hi j hj hne fa1 fa2 v1 v2 st hst
      apply lrest.setFrom_comm_fn P write (rest.setFrom write (base * fe.card + i) fa1 v1)
        (base * fe.card + j) fa2 v2 st
      · intro idx hlo hhi w st' hst'
        have hge : base * (fe.card * rest.card) ≤ (base * fe.card + j) * rest.card := mul_add_block_ge
        have hle : (base * fe.card + j + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hj
        exact hpres idx (by omega) (by omega) w st' hst'
      · exact fun st' hst' => hblkP i hi fa1 v1 st' hst'
      · intro idx2 hlo2 hhi2 w2 st' hst'
        symm
        apply lrest.setFrom_comm_fn P write (write idx2 w2) (base * fe.card + i) fa1 v1 st'
        · intro idx1 hlo1 hhi1 w1 st'' hst''
          have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
          have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
          exact hpres idx1 (by omega) (by omega) w1 st'' hst''
        · intro st'' hst''
          have hge : base * (fe.card * rest.card) ≤ (base * fe.card + j) * rest.card := mul_add_block_ge
          have hle : (base * fe.card + j + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hj
          exact hpres idx2 (by omega) (by omega) w2 st'' hst''
        · intro idx1 hlo1 hhi1 w1 st'' hst''
          have hge1 : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
          have hle1 : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
          have hge2 : base * (fe.card * rest.card) ≤ (base * fe.card + j) * rest.card := mul_add_block_ge
          have hle2 : (base * fe.card + j + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hj
          have hidxNe : idx2 ≠ idx1 := by
            intro heq; subst heq
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := Nat.mul_le_mul_right rest.card (show base * fe.card + i + 1 ≤ base * fe.card + j by omega)
              omega
            · have := Nat.mul_le_mul_right rest.card (show base * fe.card + j + 1 ≤ base * fe.card + i by omega)
              omega
          exact hcomm idx2 idx1 (by omega) (by omega) (by omega) (by omega) hidxNe w2 w1 st'' hst''
        · exact hst'
      · exact hst
    rcases fa with ⟨d | d, fa'⟩
    · change foldFinIdx fe.card (foldFinIdx fe.card s fun i hi s' =>
          rest.setFrom write (base * fe.card + i) (allNonePat ds) (v0 (fe.equiv.invFun ⟨i, hi⟩)) s')
        (fun i hi s' => rest.setFrom write (base * fe.card + i) (fa' : Veil.FieldUpdatePat ds) (v (fe.equiv.invFun ⟨i, hi⟩)) s') =
        foldFinIdx fe.card s fun i hi s' =>
          rest.setFrom write (base * fe.card + i) (allNonePat ds)
            ((v0.set (FieldDomain := D :: ds) dec (Option.none, (fa' : Veil.FieldUpdatePat ds)) v) (fe.equiv.invFun ⟨i, hi⟩)) s'
      apply foldFinIdx_absorb_all P fe.card _ _ _
      · intro i hi st hst; exact hblkP i hi (allNonePat ds) _ st hst
      · intro i hi st hst; exact hblkP i hi (fa' : Veil.FieldUpdatePat ds) _ st hst
      · intro i hi st hst; exact hblkP i hi (allNonePat ds) _ st hst
      · intro i hi j hj st hlt hst
        exact hblkComm i hi j hj (by omega) (fa' : Veil.FieldUpdatePat ds) (allNonePat ds) _ _ st hst
      · intro i hi st hst
        rw [CanonicalField.set_cons_none]
        apply lrest.setFrom_allNone_absorb P write dec.2 (base * fe.card + i) (fa' : Veil.FieldUpdatePat ds) _ _ st
        · intro idx hlo hhi w st' hst'
          have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
          have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
          exact hpres idx (by omega) (by omega) w st' hst'
        · intro idx1 idx2 hlo1 hhi1 hlo2 hhi2 hne w1 w2 st' hst'
          have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
          have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
          exact hcomm idx1 idx2 (by omega) (by omega) (by omega) (by omega) hne w1 w2 st' hst'
        · intro idx hlo hhi w1 w2 st' hst'
          have hge : base * (fe.card * rest.card) ≤ (base * fe.card + i) * rest.card := mul_add_block_ge
          have hle : (base * fe.card + i + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le hi
          exact hsame idx (by omega) (by omega) w1 w2 st' hst'
        · exact hst
      · exact hs
    · let target := (fe.equiv d).val
      have htarget : target < fe.card := (fe.equiv d).isLt
      change rest.setFrom write (base * fe.card + target) (fa' : Veil.FieldUpdatePat ds) (v d)
        (foldFinIdx fe.card s fun i hi s' =>
          rest.setFrom write (base * fe.card + i) (allNonePat ds) (v0 (fe.equiv.invFun ⟨i, hi⟩)) s') =
        foldFinIdx fe.card s fun i hi s' =>
          rest.setFrom write (base * fe.card + i) (allNonePat ds)
            ((v0.set (FieldDomain := D :: ds) dec (Option.some d, (fa' : Veil.FieldUpdatePat ds)) v) (fe.equiv.invFun ⟨i, hi⟩)) s'
      have hStep := foldFinIdx_absorb_at P fe.card
            (fun i hi s' => rest.setFrom write (base * fe.card + i) (allNonePat ds) (v0 (fe.equiv.invFun ⟨i, hi⟩)) s')
            (fun i hi s' => rest.setFrom write (base * fe.card + i) (allNonePat ds)
              ((v0.set (FieldDomain := D :: ds) dec (Option.some d, (fa' : Veil.FieldUpdatePat ds)) v) (fe.equiv.invFun ⟨i, hi⟩)) s')
            (rest.setFrom write (base * fe.card + target) (fa' : Veil.FieldUpdatePat ds) (v d)) target htarget
            (fun i hi st hst => hblkP i hi (allNonePat ds) _ st hst)
            (fun st hst => hblkP target htarget (fa' : Veil.FieldUpdatePat ds) (v d) st hst)
            (fun j hj st hgt hst => hblkComm target htarget j hj (by omega) (fa' : Veil.FieldUpdatePat ds) (allNonePat ds) _ _ st hst)
            (fun st hst => by
              have hinv : fe.equiv.invFun ⟨target, htarget⟩ = d := fe.equiv.left_inv d
              rw [hinv, CanonicalField.set_cons_some_eq]
              apply lrest.setFrom_allNone_absorb P write dec.2 (base * fe.card + target) (fa' : Veil.FieldUpdatePat ds) _ _ st
              · intro idx hlo hhi w st' hst'
                have hge : base * (fe.card * rest.card) ≤ (base * fe.card + target) * rest.card := mul_add_block_ge
                have hle : (base * fe.card + target + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le htarget
                exact hpres idx (by omega) (by omega) w st' hst'
              · intro idx1 idx2 hlo1 hhi1 hlo2 hhi2 hne w1 w2 st' hst'
                have hge : base * (fe.card * rest.card) ≤ (base * fe.card + target) * rest.card := mul_add_block_ge
                have hle : (base * fe.card + target + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le htarget
                exact hcomm idx1 idx2 (by omega) (by omega) (by omega) (by omega) hne w1 w2 st' hst'
              · intro idx hlo hhi w1 w2 st' hst'
                have hge : base * (fe.card * rest.card) ≤ (base * fe.card + target) * rest.card := mul_add_block_ge
                have hle : (base * fe.card + target + 1) * rest.card ≤ (base + 1) * (fe.card * rest.card) := mul_add_block_le htarget
                exact hsame idx (by omega) (by omega) w1 w2 st' hst'
              · exact hst)
            s hs
      refine hStep.trans ?_
      unfold foldFinIdx
      exact foldFinIdx_go_congr fe.card _ _ fe.card 0 s (fun j hj st _ => by
        by_cases heq : j = target
        · simp only [heq, ↓reduceIte]
        · simp only [heq, ↓reduceIte]
          have hneD : d ≠ fe.equiv.invFun ⟨j, hj⟩ := by
            intro heqD
            have h1 := congrArg (fun x => (fe.equiv x).val) heqD
            have h2 : fe.equiv (fe.equiv.invFun ⟨j, hj⟩) = ⟨j, hj⟩ := fe.equiv.right_inv ⟨j, hj⟩
            rw [h2] at h1
            exact heq h1.symm
          have hval := CanonicalField.set_cons_some_ne dec v0 v d (fe.equiv.invFun ⟨j, hj⟩) hneD (fa' : Veil.FieldUpdatePat ds)
          exact congrArg (fun val => rest.setFrom write (base * fe.card + j) (allNonePat ds) val st) hval.symm)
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

theorem FinDomain.get_congr {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms]
    {r1 r2 : Nat → V} (h : ∀ idx, idx < fd.card → r1 idx = r2 idx) :
    fd.get r1 = fd.get r2 := by
  rw [← Veil.IteratedArrow.curry_uncurry (fd.get r1), ← Veil.IteratedArrow.curry_uncurry (fd.get r2)]
  refine congrArg Veil.IteratedArrow.curry (funext fun args => ?_)
  rw [lfd.get_uncurry, lfd.get_uncurry]
  have hidx := (lfd.indexFrom_bounds 0 args).2
  exact h _ (by simpa using hidx)

theorem FinDomain.set_congr {doms : List Type} {V S : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms]
    {w1 w2 : Nat → V → S → S} (fa : Veil.FieldUpdatePat doms)
    (v : Veil.CanonicalField doms V) (s : S)
    (h : ∀ idx, idx < fd.card → ∀ val st, w1 idx val st = w2 idx val st) :
    fd.set w1 fa v s = fd.set w2 fa v s := by
  rw [lfd.set_eq_setFrom_zero, lfd.set_eq_setFrom_zero]
  exact lfd.setFrom_congr w1 w2 0 fa v s (fun idx _ hhi val st => h idx (by simpa using hhi) val st)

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

/-! ### 2. General N-Chunk (`packedGetChunked` / `packedSetChunked`) Laws -/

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

private structure ChunkIdx (chunks : Array Nat) (epc : UInt64) (card w idx : Nat) : Prop where
  hciNat : idx / epc.toNat < chunks.size
  hciLt  : ((idx.toUInt64 / epc).toUSize).toNat < chunks.size
  hlocEq : chunks.uget (idx.toUInt64 / epc).toUSize hciLt = chunks[idx / epc.toNat]!
  hloc32 : chunks[idx / epc.toNat]! < 2 ^ 32
  hlane  : ((chunks[idx / epc.toNat]!.toUInt64 >>> 6).toUSize).toNat = chunks[idx / epc.toNat]! >>> 6
  hoff   : (chunks[idx / epc.toNat]!.toUInt64 &&& 63).toNat = chunks[idx / epc.toNat]! &&& 63
  hmodU  : (idx.toUInt64 % epc) = (idx % epc.toNat).toUInt64
  hfitC  : (chunks[idx / epc.toNat]! &&& 63) + Nat.min epc.toNat (card - (idx / epc.toNat) * epc.toNat) * w ≤ 62
  hmul   : (idx % epc.toNat + 1) * w ≤ Nat.min epc.toNat (card - (idx / epc.toNat) * epc.toNat) * w
  ho     : ((chunks[idx / epc.toNat]!.toUInt64 &&& 63) + (idx % epc.toNat).toUInt64 * w.toUInt64).toNat =
           (chunks[idx / epc.toNat]! &&& 63) + (idx % epc.toNat) * w
  hfitEl : ((chunks[idx / epc.toNat]!.toUInt64 &&& 63) + (idx % epc.toNat).toUInt64 * w.toUInt64).toNat + w ≤ 62
  hdisj  : ∀ cj, cj < chunks.size → idx / epc.toNat ≠ cj →
             chunkDisjoint
               (chunks[idx / epc.toNat]! >>> 6, chunks[idx / epc.toNat]! &&& 63,
                 Nat.min epc.toNat (card - (idx / epc.toNat) * epc.toNat) * w)
               (chunks[cj]! >>> 6, chunks[cj]! &&& 63,
                 Nat.min epc.toNat (card - cj * epc.toNat) * w) = true

private theorem unpackChunkIdx {chunks : Array Nat} {epc : UInt64} {card w idx : Nat}
    (hvalid : validChunked chunks epc card w = true) (hidx : idx < card) :
    ChunkIdx chunks epc card w idx := by
  unfold validChunked at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨hwPos, hepcPos⟩, hcardLe⟩, hcard32⟩, _⟩, hall⟩ := hvalid
  have ⟨hdiv, hmod⟩ := chunk_div_mod (epc := epc) (by omega : idx < 2 ^ 32)
  have hciNat : idx / epc.toNat < chunks.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hciLt : ((idx.toUInt64 / epc).toUSize).toNat < chunks.size := by rwa [hdiv]
  have h1 := List.all_eq_true.mp hall (idx / epc.toNat) (List.mem_range.mpr hciNat)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have hlocEq : chunks.uget (idx.toUInt64 / epc).toUSize hciLt = chunks[idx / epc.toNat]! := by
    simp only [Array.uget, hdiv, getElem!_pos chunks (idx / epc.toNat) hciNat]
  have hremLt := rem_lt_min_epc hepcPos hidx
  have hmul : (idx % epc.toNat + 1) * w ≤ Nat.min epc.toNat (card - (idx / epc.toNat) * epc.toNat) * w :=
    Nat.mul_le_mul_right w hremLt
  have hmodU : (idx.toUInt64 % epc) = (idx % epc.toNat).toUInt64 := by
    have hlt64 : idx % epc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    apply UInt64.toNat_inj.mp; rw [hmod, toUInt64_toNat_of_lt64 hlt64]
  have hoff := loc_unpack_off h1.1.1.1
  have ho := elem_off_toNat_pos (chunks[idx / epc.toNat]!.toUInt64 &&& 63) (idx % epc.toNat) w hwPos
    (by rw [hoff]; omega)
  have ho' : ((chunks[idx / epc.toNat]!.toUInt64 &&& 63) + (idx % epc.toNat).toUInt64 * w.toUInt64).toNat =
      (chunks[idx / epc.toNat]! &&& 63) + (idx % epc.toNat) * w := by rwa [hoff] at ho
  exact {
    hciNat, hciLt, hlocEq, hloc32 := h1.1.1.1,
    hlane := loc_unpack_lane h1.1.1.1, hoff, hmodU, hfitC := h1.1.2, hmul, ho := ho',
    hfitEl := by rw [ho']; rw [Nat.add_mul, Nat.one_mul] at hmul; omega,
    hdisj := fun cj hcj hne => by
      have h2 := List.all_eq_true.mp h1.2 cj (List.mem_range.mpr hcj)
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      exact h2.resolve_left hne
  }

private theorem chunkIdx_disjoint_bits {chunks : Array Nat} {epc : UInt64} {card w idx1 idx2 : Nat}
    (u1 : ChunkIdx chunks epc card w idx1) (u2 : ChunkIdx chunks epc card w idx2)
    (hne : idx1 ≠ idx2)
    (hl : (chunks[idx1 / epc.toNat]!.toUInt64 >>> 6).toUSize =
          (chunks[idx2 / epc.toNat]!.toUInt64 >>> 6).toUSize) :
    ((chunks[idx1 / epc.toNat]!.toUInt64 &&& 63) + (idx1 % epc.toNat).toUInt64 * w.toUInt64).toNat + w ≤
    ((chunks[idx2 / epc.toNat]!.toUInt64 &&& 63) + (idx2 % epc.toNat).toUInt64 * w.toUInt64).toNat ∨
    ((chunks[idx2 / epc.toNat]!.toUInt64 &&& 63) + (idx2 % epc.toNat).toUInt64 * w.toUInt64).toNat + w ≤
    ((chunks[idx1 / epc.toNat]!.toUInt64 &&& 63) + (idx1 % epc.toNat).toUInt64 * w.toUInt64).toNat := by
  rw [u1.ho, u2.ho]
  by_cases hsameC : idx1 / epc.toNat = idx2 / epc.toNat
  · have hneRem : idx1 % epc.toNat ≠ idx2 % epc.toNat := by
      intro hr
      have hd1 := Nat.div_add_mod idx1 epc.toNat
      have hd2 := Nat.div_add_mod idx2 epc.toNat
      rw [hsameC, hr] at hd1; omega
    rw [hsameC]
    rcases Nat.lt_or_gt_of_ne hneRem with hlt | hgt
    · left; have := Nat.mul_le_mul_right w (show idx1 % epc.toNat + 1 ≤ idx2 % epc.toNat by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · right; have := Nat.mul_le_mul_right w (show idx2 % epc.toNat + 1 ≤ idx1 % epc.toNat by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  · have hlaneEq : chunks[idx1 / epc.toNat]! >>> 6 = chunks[idx2 / epc.toNat]! >>> 6 := by
      have := congrArg USize.toNat hl; rwa [u1.hlane, u2.hlane] at this
    have hdisj := chunkDisjoint_prop (u1.hdisj (idx2 / epc.toNat) u2.hciNat hsameC)
    dsimp only at hdisj
    have hm1 := u1.hmul; have hm2 := u2.hmul
    rw [Nat.add_mul, Nat.one_mul] at hm1 hm2
    rcases hdisj with hneL | hlo | hhi
    · exact absurd hlaneEq hneL
    · left; omega
    · right; omega

theorem packedGetChunked_packedSetChunked_same {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (chunks : Array Nat) (epc : UInt64)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked chunks epc fd.card c.width = true) :
    packedGetChunked (doms := doms) (V := V) chunks epc (packedSetChunked chunks epc fa v p) =
      (packedGetChunked (doms := doms) (V := V) chunks epc p).set dec fa v := by
  unfold packedGetChunked packedSetChunked
  exact FinDomain.get_set_same (S := PackedK)
    (fun p' idx =>
      let i := idx.toUInt64; let ci := (i / epc).toUSize
      if h : ci.toNat < chunks.size then
        let loc := (chunks.uget ci h).toUInt64
        BitCodec.getAt (α := V) (p'.getWord (loc >>> 6).toUSize) ((loc &&& 63) + (i % epc) * c.width.toUInt64)
      else c.decode 0)
    (fun idx val p' =>
      let i := idx.toUInt64; let ci := (i / epc).toUSize
      if h : ci.toNat < chunks.size then
        let loc := (chunks.uget ci h).toUInt64
        let off := (loc &&& 63) + (i % epc) * c.width.toUInt64
        p'.modifyWord (loc >>> 6).toUSize fun w => BitCodec.setAt (α := V) w off val
      else p')
    dec fa v p
    (fun idx hidx val p' => by
      have u := unpackChunkIdx hvalid hidx
      simp only [u.hciLt, ↓reduceDIte, u.hlocEq, u.hmodU, PackedK.getWord_modifyWord_same]
      exact BitCodec.getAt_setAt_same _ _ val u.hfitEl)
    (fun idx1 idx2 h1 h2 hne val p' => by
      have u1 := unpackChunkIdx hvalid h1
      have u2 := unpackChunkIdx hvalid h2
      simp only [u1.hciLt, u2.hciLt, ↓reduceDIte, u1.hlocEq, u2.hlocEq, u1.hmodU, u2.hmodU]
      by_cases hl : (chunks[idx1 / epc.toNat]!.toUInt64 >>> 6).toUSize =
                    (chunks[idx2 / epc.toNat]!.toUInt64 >>> 6).toUSize
      · rw [hl, PackedK.getWord_modifyWord_same]
        exact BitCodec.getAt_setAt_other _ _ _ val u1.hfitEl u2.hfitEl (chunkIdx_disjoint_bits u1 u2 hne hl)
      · rw [PackedK.getWord_modifyWord_other p' _ _ _ hl])

theorem packedSetChunked_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (chunks : Array Nat) (epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked chunks epc fd.card c.width = true) :
    AgreesOutside (chunkEntries chunks epc.toNat fd.card c.width)
      p (packedSetChunked (doms := doms) (V := V) chunks epc fa v p) := by
  unfold packedSetChunked
  rw [lfd.set_eq_setFrom_zero]
  let cs := chunkEntries chunks epc.toNat fd.card c.width
  apply lfd.setFrom_preserves (fun p' => AgreesOutside cs p p') _ 0 fa v p _ (AgreesOutside.refl cs p)
  intro idx _ hhi val p' hp'
  have u := unpackChunkIdx hvalid (by simpa using hhi)
  apply AgreesOutside.trans hp'
  simp only [u.hciLt, ↓reduceDIte, u.hlocEq, u.hmodU]
  apply AgreesOutside.modifyWord_setAt p' _ _ val u.hfitEl
  have hmul := u.hmul; rw [Nat.add_mul, Nat.one_mul] at hmul
  refine ⟨(chunks[idx / epc.toNat]! >>> 6, chunks[idx / epc.toNat]! &&& 63,
      Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width),
    List.mem_map.mpr ⟨idx / epc.toNat, List.mem_range.mpr u.hciNat, rfl⟩,
    u.hlane.symm, by simp only; rw [u.ho]; omega, by simp only; rw [u.ho]; omega⟩

theorem packedGetChunked_eq_of_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    {cs : List (Nat × Nat × Nat)} {p p' : PackedK}
    (chunks : Array Nat) (epc : UInt64)
    (hagg : AgreesOutside cs p p')
    (hvalid : validChunked chunks epc fd.card c.width = true)
    (hdisj : chunksDisjoint cs (chunkEntries chunks epc.toNat fd.card c.width) = true) :
    packedGetChunked (doms := doms) (V := V) chunks epc p' =
      packedGetChunked (doms := doms) (V := V) chunks epc p := by
  unfold packedGetChunked
  apply FinDomain.get_congr
  intro idx hidx
  have u := unpackChunkIdx hvalid hidx
  simp only [u.hciLt, ↓reduceDIte, u.hlocEq, u.hmodU]
  apply AgreesOutside.getAt_eq hagg _ _ u.hfitEl
  intro ch hch
  have hmem : (chunks[idx / epc.toNat]! >>> 6, chunks[idx / epc.toNat]! &&& 63,
      Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width) ∈
      chunkEntries chunks epc.toNat fd.card c.width :=
    List.mem_map.mpr ⟨idx / epc.toNat, List.mem_range.mpr u.hciNat, rfl⟩
  have hd := chunksDisjoint_prop hdisj ch hch _ hmem
  dsimp only at hd
  have hmul := u.hmul; rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [u.hlane, u.ho]
  rcases hd with hneL | hlo | hhi
  · exact Or.inl hneL
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-! ### 3. Two-Chunk Wide-Field (`packedGetChunked2` / `packedSetChunked2`) Equivalence & Laws -/

def chunks2 (lane0 lane1 : USize) (off0 off1 : UInt64) : Array Nat :=
  #[(lane0.toNat <<< 6) ||| off0.toNat, (lane1.toNat <<< 6) ||| off1.toNat]

def validChunked2 (lane0 lane1 : USize) (off0 off1 epc : UInt64) (card w : Nat) : Bool :=
  lane0.toNat < 2 ^ 26 && lane1.toNat < 2 ^ 26 &&
  0 < w && 0 < epc.toNat && epc.toNat <= card && card <= 2 * epc.toNat && card < 2 ^ 32 &&
  off0.toNat + epc.toNat * w <= 62 && off1.toNat + (card - epc.toNat) * w <= 62 &&
  chunkDisjoint (lane0.toNat, off0.toNat, epc.toNat * w)
                (lane1.toNat, off1.toNat, (card - epc.toNat) * w)

private theorem chunkDisjoint_symm {a b : Nat × Nat × Nat} (h : chunkDisjoint a b = true) :
    chunkDisjoint b a = true := by
  unfold chunkDisjoint at h ⊢
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h ⊢
  rcases h with (h1 | h2) | h3
  · exact Or.inl (Or.inl (Ne.symm h1))
  · exact Or.inr h2
  · exact Or.inl (Or.inr h3)

private theorem packLoc_unpack {l o : Nat} (hl : l < 2 ^ 26) (ho : o < 64) :
    ((l <<< 6) ||| o) < 2 ^ 32 ∧ (((l <<< 6) ||| o) >>> 6) = l ∧ (((l <<< 6) ||| o) &&& 63) = o := by
  refine ⟨Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega), ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    have hoi : o.testBit (6 + i) = false := Nat.testBit_lt_two_pow (by
      calc o < 2 ^ 6 := ho
        _ ≤ 2 ^ (6 + i) := Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, hoi]
  · apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 6
    · have h63 : (63 : Nat).testBit i = true := by
        have h : ∀ j < 6, (63 : Nat).testBit j = true := by decide
        exact h i hi
      simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (6 ≤ i) by omega, h63]
    · have h63 : (63 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
        calc (63 : Nat) < 2 ^ 6 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega))
      have hoi : o.testBit i = false := Nat.testBit_lt_two_pow (by
        calc o < 2 ^ 6 := ho
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_and, h63, hoi]

private theorem validChunked2_imp_validChunked {lane0 lane1 : USize} {off0 off1 epc : UInt64}
    {card w : Nat} (hvalid : validChunked2 lane0 lane1 off0 off1 epc card w = true) :
    validChunked (chunks2 lane0 lane1 off0 off1) epc card w = true := by
  unfold validChunked2 at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hwPos⟩, hepcPos⟩, hepcLe⟩, hcardLe⟩, hcard32⟩, hfit0⟩, hfit1⟩, hdisj⟩ := hvalid
  have ⟨hp0Lt, hp0L, hp0O⟩ := packLoc_unpack hl0 (by omega : off0.toNat < 64)
  have ⟨hp1Lt, hp1L, hp1O⟩ := packLoc_unpack hl1 (by omega : off1.toNat < 64)
  have hmin0 : Nat.min epc.toNat card = epc.toNat := Nat.min_eq_left hepcLe
  have hmin1 : Nat.min epc.toNat (card - epc.toNat) = card - epc.toNat := Nat.min_eq_right (by omega)
  unfold validChunked chunks2
  simp [List.range_succ, hp0Lt, hp0L, hp0O, hp1Lt, hp1L, hp1O, hmin0, hmin1,
        hwPos, hepcPos, hcardLe, hcard32, hfit0, hfit1, hdisj, chunkDisjoint_symm hdisj]
  omega

private theorem chunkEntries_chunks2 {lane0 lane1 : USize} {off0 off1 epc : UInt64}
    {card w : Nat} (hvalid : validChunked2 lane0 lane1 off0 off1 epc card w = true) :
    chunkEntries (chunks2 lane0 lane1 off0 off1) epc.toNat card w =
      [(lane0.toNat, off0.toNat, epc.toNat * w),
       (lane1.toNat, off1.toNat, (card - epc.toNat) * w)] := by
  unfold validChunked2 at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, _⟩, _⟩, hepcLe⟩, hcardLe⟩, _⟩, hfit0⟩, hfit1⟩, _⟩ := hvalid
  have ⟨_, hp0L, hp0O⟩ := packLoc_unpack hl0 (by omega : off0.toNat < 64)
  have ⟨_, hp1L, hp1O⟩ := packLoc_unpack hl1 (by omega : off1.toNat < 64)
  unfold chunkEntries chunks2
  simp [List.range_succ, hp0L, hp0O, hp1L, hp1O, Nat.min_eq_left hepcLe,
        Nat.min_eq_right (show card - epc.toNat ≤ epc.toNat by omega)]

private theorem chunk2_step_eq {lane0 lane1 : USize} {off0 off1 epc : UInt64} {card w idx : Nat}
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc card w = true) (hidx : idx < card) :
    let chunks := chunks2 lane0 lane1 off0 off1
    let i := idx.toUInt64
    let ci := (i / epc).toUSize
    ∃ h : ci.toNat < chunks.size,
      let loc := (chunks.uget ci h).toUInt64
      if i < epc then (loc >>> 6).toUSize = lane0 ∧ (loc &&& 63) = off0 ∧ (i % epc) = i
      else (loc >>> 6).toUSize = lane1 ∧ (loc &&& 63) = off1 ∧ (i % epc) = i - epc := by
  have hvalidN := validChunked2_imp_validChunked hvalid
  unfold validChunked2 at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, _⟩, hepcPos⟩, _⟩, hcardLe⟩, hcard32⟩, hfit0⟩, hfit1⟩, _⟩ := hvalid
  have ⟨hp0Lt, hp0L, hp0O⟩ := packLoc_unpack hl0 (by omega : off0.toNat < 64)
  have ⟨hp1Lt, hp1L, hp1O⟩ := packLoc_unpack hl1 (by omega : off1.toNat < 64)
  have ⟨hdiv, hmod⟩ := chunk_div_mod (epc := epc) (by omega : idx < 2 ^ 32)
  have hiNat : idx.toUInt64.toNat = idx := toUInt64_toNat_of_lt64 (by omega)
  have hciNat : idx / epc.toNat < 2 := Nat.div_lt_of_lt_mul (by omega)
  refine ⟨by simpa [chunks2, hdiv] using hciNat, ?_⟩
  by_cases hlt : idx.toUInt64 < epc
  · have hltNat : idx < epc.toNat := by simpa [UInt64.lt_iff_toNat_lt, hiNat] using hlt
    have hd0 : idx / epc.toNat = 0 := Nat.div_eq_of_lt hltNat
    have hloc : (chunks2 lane0 lane1 off0 off1).uget (idx.toUInt64 / epc).toUSize
        (by simpa [chunks2, hdiv] using hciNat) = (lane0.toNat <<< 6) ||| off0.toNat := by
      simp [Array.uget, hdiv, hd0, chunks2]
    simp only [hlt, ↓reduceIte, hloc]
    refine ⟨USize.toNat_inj.mp (by rw [loc_unpack_lane hp0Lt, hp0L]),
            UInt64.toNat_inj.mp (by rw [loc_unpack_off hp0Lt, hp0O]),
            UInt64.toNat_inj.mp (by rw [hmod, hiNat, Nat.mod_eq_of_lt hltNat])⟩
  · have hgeNat : epc.toNat ≤ idx := by
      have : ¬ idx < epc.toNat := fun h => hlt (by simpa [UInt64.lt_iff_toNat_lt, hiNat] using h); omega
    have hd1 : idx / epc.toNat = 1 := by
      have hq : idx / epc.toNat ≥ 1 := Nat.div_pos hgeNat hepcPos
      omega
    have hloc : (chunks2 lane0 lane1 off0 off1).uget (idx.toUInt64 / epc).toUSize
        (by simpa [chunks2, hdiv] using hciNat) = (lane1.toNat <<< 6) ||| off1.toNat := by
      simp [Array.uget, hdiv, hd1, chunks2]
    have hle : epc ≤ idx.toUInt64 := by rw [UInt64.le_iff_toNat_le, hiNat]; exact hgeNat
    have hmodEq : idx % epc.toNat = idx - epc.toNat := by
      have := Nat.div_add_mod idx epc.toNat; rw [hd1] at this; omega
    simp only [hlt, ↓reduceIte, hloc]
    refine ⟨USize.toNat_inj.mp (by rw [loc_unpack_lane hp1Lt, hp1L]),
            UInt64.toNat_inj.mp (by rw [loc_unpack_off hp1Lt, hp1O]),
            UInt64.toNat_inj.mp (by rw [hmod, UInt64.toNat_sub_of_le _ _ hle, hiNat, hmodEq])⟩

theorem packedGetChunked2_eq_packedGetChunked {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64) (p : PackedK)
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true) :
    packedGetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc p =
      packedGetChunked (doms := doms) (V := V) (chunks2 lane0 lane1 off0 off1) epc p := by
  unfold packedGetChunked2 packedGetChunked
  apply FinDomain.get_congr
  intro idx hidx
  obtain ⟨hci, hstep⟩ := chunk2_step_eq hvalid hidx
  dsimp only
  simp only [hci, ↓reduceDIte]
  by_cases hlt : idx.toUInt64 < epc
  · simp only [hlt, ↓reduceIte] at hstep ⊢
    obtain ⟨hl, ho, hm⟩ := hstep
    rw [hl, ho, hm]
  · simp only [hlt, ↓reduceIte] at hstep ⊢
    obtain ⟨hl, ho, hm⟩ := hstep
    rw [hl, ho, hm]

theorem packedSetChunked2_eq_packedSetChunked {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true) :
    packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc fa v p =
      packedSetChunked (doms := doms) (V := V) (chunks2 lane0 lane1 off0 off1) epc fa v p := by
  unfold packedSetChunked2 packedSetChunked
  apply FinDomain.set_congr
  intro idx hidx val p'
  obtain ⟨hci, hstep⟩ := chunk2_step_eq hvalid hidx
  dsimp only
  simp only [hci, ↓reduceDIte]
  by_cases hlt : idx.toUInt64 < epc
  · simp only [hlt, ↓reduceIte] at hstep ⊢
    obtain ⟨hl, ho, hm⟩ := hstep
    rw [hl, ho, hm]
  · simp only [hlt, ↓reduceIte] at hstep ⊢
    obtain ⟨hl, ho, hm⟩ := hstep
    rw [hl, ho, hm]

theorem packedGetChunked2_packedSetChunked2_same {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true) :
    packedGetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc
      (packedSetChunked2 lane0 lane1 off0 off1 epc fa v p) =
      (packedGetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc p).set dec fa v := by
  rw [packedGetChunked2_eq_packedGetChunked _ _ _ _ _ _ hvalid,
      packedSetChunked2_eq_packedSetChunked _ _ _ _ _ _ _ _ hvalid,
      packedGetChunked2_eq_packedGetChunked _ _ _ _ _ _ hvalid]
  exact packedGetChunked_packedSetChunked_same _ epc dec fa v p (validChunked2_imp_validChunked hvalid)

theorem packedSetChunked2_agreesOutside {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true) :
    AgreesOutside
      [(lane0.toNat, off0.toNat, epc.toNat * c.width),
       (lane1.toNat, off1.toNat, (fd.card - epc.toNat) * c.width)]
      p (packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc fa v p) := by
  rw [packedSetChunked2_eq_packedSetChunked _ _ _ _ _ _ _ _ hvalid, ← chunkEntries_chunks2 hvalid]
  exact packedSetChunked_agreesOutside _ epc fa v p (validChunked2_imp_validChunked hvalid)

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
  rw [packedGetChunked2_eq_packedGetChunked _ _ _ _ _ _ hvalid,
      packedGetChunked2_eq_packedGetChunked _ _ _ _ _ _ hvalid]
  rw [← chunkEntries_chunks2 hvalid] at hdisj
  exact packedGetChunked_eq_of_agreesOutside _ epc hagg (validChunked2_imp_validChunked hvalid) hdisj

/-! ## Words-Size Preservation, `IsChunkWriter` Commutativity & `allNonePat` Absorption -/

theorem FinDomain.set_allNone_absorb {doms : List Type} {V S : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms]
    (P : S → Prop) (write : Nat → V → S → S)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v v0 : Veil.CanonicalField doms V) (s : S)
    (hpres : ∀ idx, idx < fd.card → ∀ val st, P st → P (write idx val st))
    (hcomm : ∀ idx1 idx2, idx1 < fd.card → idx2 < fd.card → idx1 ≠ idx2 →
      ∀ v1 v2 st, P st → write idx1 v1 (write idx2 v2 st) = write idx2 v2 (write idx1 v1 st))
    (hsame : ∀ idx, idx < fd.card → ∀ v1 v2 st, P st → write idx v2 (write idx v1 st) = write idx v2 st)
    (hs : P s) :
    fd.set write fa v (fd.set write (allNonePat doms) v0 s) =
      fd.set write (allNonePat doms) (v0.set dec fa v) s := by
  rw [lfd.set_eq_setFrom_zero, lfd.set_eq_setFrom_zero, lfd.set_eq_setFrom_zero]
  exact lfd.setFrom_allNone_absorb P write dec 0 fa v v0 s
    (fun idx _ hhi val st hst => hpres idx (by simpa using hhi) val st hst)
    (fun idx1 idx2 _ h1 _ h2 hne v1 v2 st hst => hcomm idx1 idx2 (by simpa using h1) (by simpa using h2) hne v1 v2 st hst)
    (fun idx _ hhi v1 v2 st hst => hsame idx (by simpa using hhi) v1 v2 st hst)
    hs

/-- A `UInt64 → UInt64` slice overwrite touching only bits in `[lo, hi)`, where every touched bit
    becomes a constant independent of the input word. -/
def IsWordWriter (lo hi : Nat) (f : UInt64 → UInt64) : Prop :=
  ∃ (mask : Nat → Prop) (val : Nat → Bool),
    (∀ b, mask b → lo ≤ b ∧ b < hi) ∧
    (∀ w, ∀ b < 64,
      (mask b → (f w).toBitVec.getLsbD b = val b) ∧
      (¬ mask b → (f w).toBitVec.getLsbD b = w.toBitVec.getLsbD b))

theorem IsWordWriter.id (lo hi : Nat) : IsWordWriter lo hi (fun w => w) :=
  ⟨fun _ => False, fun _ => false, fun _ h => False.elim h,
   fun _ _ _ => ⟨fun h => False.elim h, fun _ => rfl⟩⟩

theorem IsWordWriter.comp {lo hi : Nat} {f g : UInt64 → UInt64}
    (hf : IsWordWriter lo hi f) (hg : IsWordWriter lo hi g) :
    IsWordWriter lo hi (fun w => g (f w)) := by
  rcases hf with ⟨m1, v1, hsupp1, hspec1⟩
  rcases hg with ⟨m2, v2, hsupp2, hspec2⟩
  refine ⟨fun b => m1 b ∨ m2 b,
    fun b => if @decide (m2 b) (Classical.propDecidable _) then v2 b else v1 b,
    fun b hm => hm.elim (hsupp1 b) (hsupp2 b), fun w b hb => ⟨?_, ?_⟩⟩
  · intro hm
    by_cases h2 : m2 b
    · simp only [h2, decide_true, ↓reduceIte]
      exact (hspec2 (f w) b hb).1 h2
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : m1 b := hm.resolve_right h2
      rw [(hspec2 (f w) b hb).2 h2, (hspec1 w b hb).1 h1]
  · intro hnot
    have h1 : ¬ m1 b := fun h => hnot (Or.inl h)
    have h2 : ¬ m2 b := fun h => hnot (Or.inr h)
    rw [(hspec2 (f w) b hb).2 h2, (hspec1 w b hb).2 h1]

theorem IsWordWriter.setAt {V : Type} [c : BitCodec V] {lo hi : Nat} (off : UInt64) (a : V)
    (hfit : off.toNat + c.width ≤ 62) (hlo : lo ≤ off.toNat) (hhi : off.toNat + c.width ≤ hi) :
    IsWordWriter lo hi (fun w => BitCodec.setAt (α := V) w off a) := by
  refine ⟨fun b => off.toNat ≤ b ∧ b < off.toNat + c.width,
    fun b => (c.encode a).toBitVec.getLsbD (b - off.toNat),
    fun b hb => ⟨by omega, by omega⟩, fun w b hb => ⟨?_, ?_⟩⟩
  · intro hm; rw [BitCodec.setAt_getLsbD w off a hfit b hb]; simp [hm]
  · intro hnot; rw [BitCodec.setAt_getLsbD w off a hfit b hb]; simp [hnot]

/-- A `PackedK → PackedK` slice-mask overwrite supported on chunks `cs` for width `K`:
    preserves `ValidWords K`, preserves all bits outside `cs`, and overwrites touched bits inside
    `cs` to values independent of the input state. -/
structure IsChunkWriter (cs : List (Nat × Nat × Nat)) (K : Nat) (op : PackedK → PackedK) : Prop where
  preserves_valid : ∀ p, p.ValidWords K → (op p).ValidWords K
  bit_spec : ∃ (mask : Nat → Nat → Prop) (val : Nat → Nat → Bool),
    (∀ lane bit, mask lane bit → ∃ ch ∈ cs, ch.1 = lane ∧ ch.2.1 ≤ bit ∧ bit < ch.2.1 + ch.2.2) ∧
    (∀ p, p.ValidWords K → ∀ lane < K, ∀ bit < 64,
      (mask lane bit → ((op p).getWord lane.toUSize).toBitVec.getLsbD bit = val lane bit) ∧
      (¬ mask lane bit → ((op p).getWord lane.toUSize).toBitVec.getLsbD bit =
        (p.getWord lane.toUSize).toBitVec.getLsbD bit))

theorem IsChunkWriter.id (cs : List (Nat × Nat × Nat)) (K : Nat) : IsChunkWriter cs K (fun p => p) where
  preserves_valid _ hp := hp
  bit_spec := ⟨fun _ _ => False, fun _ _ => false, fun _ _ h => False.elim h,
    fun _ _ _ _ _ _ => ⟨fun h => False.elim h, fun _ => rfl⟩⟩

theorem IsChunkWriter.comp {cs : List (Nat × Nat × Nat)} {K : Nat} {op1 op2 : PackedK → PackedK}
    (h1 : IsChunkWriter cs K op1) (h2 : IsChunkWriter cs K op2) :
    IsChunkWriter cs K (fun p => op2 (op1 p)) where
  preserves_valid p hp := h2.preserves_valid (op1 p) (h1.preserves_valid p hp)
  bit_spec := by
    rcases h1.bit_spec with ⟨m1, v1, hsupp1, hspec1⟩
    rcases h2.bit_spec with ⟨m2, v2, hsupp2, hspec2⟩
    refine ⟨fun l b => m1 l b ∨ m2 l b,
      fun l b => if @decide (m2 l b) (Classical.propDecidable _) then v2 l b else v1 l b,
      fun l b hm => hm.elim (hsupp1 l b) (hsupp2 l b), fun p hp l hl b hb => ⟨?_, ?_⟩⟩
    · intro hm
      have hp1 := h1.preserves_valid p hp
      by_cases hm2 : m2 l b
      · simp only [hm2, decide_true, ↓reduceIte]
        exact (hspec2 (op1 p) hp1 l hl b hb).1 hm2
      · simp only [hm2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hm1 : m1 l b := hm.resolve_right hm2
        rw [(hspec2 (op1 p) hp1 l hl b hb).2 hm2, (hspec1 p hp l hl b hb).1 hm1]
    · intro hnot
      have hp1 := h1.preserves_valid p hp
      have hm1 : ¬ m1 l b := fun h => hnot (Or.inl h)
      have hm2 : ¬ m2 l b := fun h => hnot (Or.inr h)
      rw [(hspec2 (op1 p) hp1 l hl b hb).2 hm2, (hspec1 p hp l hl b hb).2 hm1]

theorem IsChunkWriter.ofWordWriter {cs : List (Nat × Nat × Nat)} {K : Nat}
    (hK : K < 2 ^ 32) (lane : USize) (lo hi : Nat) (f : UInt64 → UInt64)
    (hlane : lane.toNat < K)
    (hcov : ∃ ch ∈ cs, ch.1 = lane.toNat ∧ ch.2.1 ≤ lo ∧ hi ≤ ch.2.1 + ch.2.2)
    (hf : IsWordWriter lo hi f) :
    IsChunkWriter cs K (fun p => p.modifyWord lane f) where
  preserves_valid p hp := PackedK.modifyWord_validWords hp lane f hlane
  bit_spec := by
    rcases hf with ⟨mw, vw, hsupp, hspec⟩
    rcases hcov with ⟨ch, hchMem, hchLane, hchLo, hchHi⟩
    refine ⟨fun l b => l = lane.toNat ∧ mw b, fun _ b => vw b, ?_, fun p _ l hl b hb => ⟨?_, ?_⟩⟩
    · rintro l b ⟨rfl, hmb⟩
      have ⟨hb1, hb2⟩ := hsupp b hmb
      exact ⟨ch, hchMem, hchLane, by omega, by omega⟩
    · rintro ⟨rfl, hmb⟩
      have hlEq : lane.toNat.toUSize = lane := by
        apply USize.toNat_inj.mp; exact toUSize_toNat_of_lt (by omega)
      rw [hlEq, PackedK.getWord_modifyWord_same]
      exact (hspec (p.getWord lane) b hb).1 hmb
    · intro hnot
      by_cases hle : l = lane.toNat
      · subst hle
        have hlEq : lane.toNat.toUSize = lane := by
          apply USize.toNat_inj.mp; exact toUSize_toNat_of_lt (by omega)
        have hnotm : ¬ mw b := fun hm => hnot ⟨rfl, hm⟩
        rw [hlEq, PackedK.getWord_modifyWord_same]
        exact (hspec (p.getWord lane) b hb).2 hnotm
      · have hneUS : lane ≠ l.toUSize := by
          intro heq
          have := congrArg USize.toNat heq
          rw [toUSize_toNat_of_lt (by omega)] at this
          exact hle this.symm
        rw [PackedK.getWord_modifyWord_other p lane l.toUSize f hneUS]

theorem IsChunkWriter.comm {cs1 cs2 : List (Nat × Nat × Nat)} {K : Nat} {op1 op2 : PackedK → PackedK}
    (hK : K < 2 ^ 32)
    (h1 : IsChunkWriter cs1 K op1) (h2 : IsChunkWriter cs2 K op2)
    (hdisj : chunksDisjoint cs1 cs2 = true) {p : PackedK} (hp : p.ValidWords K) :
    op1 (op2 p) = op2 (op1 p) := by
  have hp1 := h1.preserves_valid p hp
  have hp2 := h2.preserves_valid p hp
  apply PackedK.ext_of_valid hK (h1.preserves_valid _ hp2) (h2.preserves_valid _ hp1)
  rcases h1.bit_spec with ⟨m1, v1, hsupp1, hspec1⟩
  rcases h2.bit_spec with ⟨m2, v2, hsupp2, hspec2⟩
  intro l hl b hb
  by_cases hm1 : m1 l b <;> by_cases hm2 : m2 l b
  · obtain ⟨c1, hc1, hl1, hlo1, hhi1⟩ := hsupp1 l b hm1
    obtain ⟨c2, hc2, hl2, hlo2, hhi2⟩ := hsupp2 l b hm2
    have hd := chunksDisjoint_prop hdisj c1 hc1 c2 hc2
    rcases hd with hne | hle1 | hle2 <;> omega
  · rw [(hspec1 (op2 p) hp2 l hl b hb).1 hm1,
        (hspec2 (op1 p) hp1 l hl b hb).2 hm2,
        (hspec1 p hp l hl b hb).1 hm1]
  · rw [(hspec1 (op2 p) hp2 l hl b hb).2 hm1,
        (hspec2 p hp l hl b hb).1 hm2,
        (hspec2 (op1 p) hp1 l hl b hb).1 hm2]
  · rw [(hspec1 (op2 p) hp2 l hl b hb).2 hm1,
        (hspec2 p hp l hl b hb).2 hm2,
        (hspec2 (op1 p) hp1 l hl b hb).2 hm2,
        (hspec1 p hp l hl b hb).2 hm1]

/-! ### Words-Size, `IsChunkWriter`, and Absorption for All 3 Accessors -/

theorem usize_toNat_lt_of_lt {n K : Nat} (hsmall : n < 2^32) (hlt : n < K) :
    (OfNat.ofNat n : USize).toNat < K := by
  have hbits : 2^32 ≤ USize.size := by
    rw [USize.size]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_ofNat_of_lt (by omega)]
  exact hlt

theorem packedSet_words_size {doms : List Type} {V : Type} [fd : FinDomain doms] [c : BitCodec V]
    (K : Nat) (lane : USize) (off : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hlane : lane.toNat < K) (hsz : p.words.size = K) :
    (packedSet (doms := doms) (V := V) lane off fa v p).words.size = K := by
  unfold packedSet
  rw [PackedK.modifyWord_size_of_lt _ lane _ (hsz.symm ▸ hlane), hsz]

theorem packedSet_isChunkWriter {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (K : Nat) (lane : USize) (off : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V)
    (hK : K < 2 ^ 32) (hlane : lane.toNat < K)
    (hvalid : (0 < c.width && off.toNat + fd.card * c.width <= 62) = true) :
    IsChunkWriter [(lane.toNat, off.toNat, fd.card * c.width)] K
      (packedSet (doms := doms) (V := V) lane off fa v) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hwPos, hfit⟩ := hvalid
  have hfn : packedSet (doms := doms) (V := V) lane off fa v =
      fun p => p.modifyWord lane
        (fd.setFrom (fun idx val w' => BitCodec.setAt (α := V) w' (off + idx.toUInt64 * c.width.toUInt64) val) 0 fa v) := by
    funext p; unfold packedSet; congr 1; funext w; exact lfd.set_eq_setFrom_zero _ fa v w
  rw [hfn]
  apply IsChunkWriter.ofWordWriter hK lane off.toNat (off.toNat + fd.card * c.width) _ hlane
    ⟨(lane.toNat, off.toNat, fd.card * c.width), List.mem_cons_self, rfl, Nat.le_refl _, Nat.le_refl _⟩
  apply lfd.setFrom_writer (IsWordWriter off.toNat (off.toNat + fd.card * c.width))
    (IsWordWriter.id _ _) (fun _ _ => IsWordWriter.comp)
  intro idx _ hhi val
  have hidx : idx < fd.card := by simpa using hhi
  have hmul : (idx + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width hidx
  have ho := elem_off_toNat_pos off idx c.width hwPos (by omega)
  exact IsWordWriter.setAt (off + idx.toUInt64 * c.width.toUInt64) val
    (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
    (by rw [ho]; omega)
    (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega)

theorem packedSet_allNone_absorb {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (K : Nat) (lane : USize) (off : UInt64)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v v0 : Veil.CanonicalField doms V) (p : PackedK)
    (hlane : lane.toNat < K) (hsz : p.words.size = K)
    (hvalid : (0 < c.width && off.toNat + fd.card * c.width <= 62) = true) :
    packedSet (doms := doms) (V := V) lane off fa v
      (packedSet (doms := doms) (V := V) lane off (allNonePat doms) v0 p) =
    packedSet (doms := doms) (V := V) lane off (allNonePat doms) (v0.set dec fa v) p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hwPos, hfit⟩ := hvalid
  unfold packedSet
  rw [PackedK.modifyWord_modifyWord_same p lane _ _ (hsz.symm ▸ hlane)]
  congr 1; funext w
  exact FinDomain.set_allNone_absorb (fun _ => True)
    (fun idx val w' => BitCodec.setAt (α := V) w' (off + idx.toUInt64 * c.width.toUInt64) val)
    dec fa v v0 w (fun _ _ _ _ _ => trivial)
    (fun idx1 idx2 h1 h2 hne v1 v2 w' _ => by
      have hm1 : (idx1 + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width h1
      have hm2 : (idx2 + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width h2
      have ho1 := elem_off_toNat_pos off idx1 c.width hwPos (by omega)
      have ho2 := elem_off_toNat_pos off idx2 c.width hwPos (by omega)
      have hdisj : (off + idx1.toUInt64 * c.width.toUInt64).toNat + c.width ≤ (off + idx2.toUInt64 * c.width.toUInt64).toNat ∨
                   (off + idx2.toUInt64 * c.width.toUInt64).toNat + c.width ≤ (off + idx1.toUInt64 * c.width.toUInt64).toNat := by
        rw [ho1, ho2]
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · left; have := Nat.mul_le_mul_right c.width (show idx1 + 1 ≤ idx2 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        · right; have := Nat.mul_le_mul_right c.width (show idx2 + 1 ≤ idx1 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact (BitCodec.setAt_setAt_comm w' _ _ v2 v1
        (by rw [ho2]; rw [Nat.add_mul, Nat.one_mul] at hm2; omega)
        (by rw [ho1]; rw [Nat.add_mul, Nat.one_mul] at hm1; omega) (Or.symm hdisj)))
    (fun idx hidx v1 v2 w' _ => by
      have hm : (idx + 1) * c.width ≤ fd.card * c.width := Nat.mul_le_mul_right c.width hidx
      have ho := elem_off_toNat_pos off idx c.width hwPos (by omega)
      exact BitCodec.setAt_setAt_same w' _ v1 v2 (by rw [ho]; rw [Nat.add_mul, Nat.one_mul] at hm; omega))
    trivial

def chunksInBounds (chunks : Array Nat) (K : Nat) : Bool :=
  (List.range chunks.size).all fun ci => (chunks[ci]! >>> 6) < K

theorem packedSetChunked_words_size {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (K : Nat) (chunks : Array Nat) (epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked chunks epc fd.card c.width = true)
    (hinb : chunksInBounds chunks K = true) (hsz : p.words.size = K) :
    (packedSetChunked (doms := doms) (V := V) chunks epc fa v p).words.size = K := by
  unfold packedSetChunked
  rw [lfd.set_eq_setFrom_zero]
  apply lfd.setFrom_preserves (fun p' => p'.words.size = K) _ 0 fa v p _ hsz
  intro idx _ hhi val p' hp'
  have u := unpackChunkIdx hvalid (by simpa using hhi)
  have h2 := List.all_eq_true.mp hinb (idx / epc.toNat) (List.mem_range.mpr u.hciNat)
  simp only [decide_eq_true_eq] at h2
  dsimp only
  simp only [u.hciLt, ↓reduceDIte, u.hlocEq]
  rw [PackedK.modifyWord_size_of_lt _ _ _ (by rw [hp', u.hlane]; exact h2), hp']

theorem packedSetChunked_isChunkWriter {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (K : Nat) (chunks : Array Nat) (epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V)
    (hK : K < 2 ^ 32)
    (hvalid : validChunked chunks epc fd.card c.width = true)
    (hinb : chunksInBounds chunks K = true) :
    IsChunkWriter (chunkEntries chunks epc.toNat fd.card c.width) K
      (packedSetChunked (doms := doms) (V := V) chunks epc fa v) := by
  let cs := chunkEntries chunks epc.toNat fd.card c.width
  have hfn : packedSetChunked (doms := doms) (V := V) chunks epc fa v =
      fd.setFrom (fun idx val p' =>
        let i := idx.toUInt64; let ci := (i / epc).toUSize
        if h : ci.toNat < chunks.size then
          let loc := (chunks.uget ci h).toUInt64
          let off := (loc &&& 63) + (i % epc) * c.width.toUInt64
          p'.modifyWord (loc >>> 6).toUSize fun w => BitCodec.setAt (α := V) w off val
        else p') 0 fa v := by
    funext p; unfold packedSetChunked; rw [lfd.set_eq_setFrom_zero]
  rw [hfn]
  apply lfd.setFrom_writer (IsChunkWriter cs K) (IsChunkWriter.id cs K) (fun _ _ => IsChunkWriter.comp)
  intro idx _ hhi val
  have u := unpackChunkIdx hvalid (by simpa using hhi)
  have h2 := List.all_eq_true.mp hinb (idx / epc.toNat) (List.mem_range.mpr u.hciNat)
  simp only [decide_eq_true_eq] at h2
  have heq : (fun p' : PackedK =>
      let i := idx.toUInt64; let ci := (i / epc).toUSize
      if h : ci.toNat < chunks.size then
        let loc := (chunks.uget ci h).toUInt64
        let off := (loc &&& 63) + (i % epc) * c.width.toUInt64
        p'.modifyWord (loc >>> 6).toUSize fun w => BitCodec.setAt (α := V) w off val
      else p') =
      fun p' => p'.modifyWord (chunks[idx / epc.toNat]!.toUInt64 >>> 6).toUSize fun w =>
        BitCodec.setAt (α := V) w ((chunks[idx / epc.toNat]!.toUInt64 &&& 63) + (idx % epc.toNat).toUInt64 * c.width.toUInt64) val := by
    funext p'; simp only [u.hciLt, ↓reduceDIte, u.hlocEq, u.hmodU]
  rw [heq]
  have hmul := u.hmul; rw [Nat.add_mul, Nat.one_mul] at hmul
  refine IsChunkWriter.ofWordWriter hK (chunks[idx / epc.toNat]!.toUInt64 >>> 6).toUSize
    (chunks[idx / epc.toNat]! &&& 63)
    ((chunks[idx / epc.toNat]! &&& 63) + Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width) _
    (by rw [u.hlane]; exact h2)
    ⟨(chunks[idx / epc.toNat]! >>> 6, chunks[idx / epc.toNat]! &&& 63,
      Nat.min epc.toNat (fd.card - (idx / epc.toNat) * epc.toNat) * c.width),
      List.mem_map.mpr ⟨idx / epc.toNat, List.mem_range.mpr u.hciNat, rfl⟩,
      u.hlane.symm, Nat.le_refl _, Nat.le_refl _⟩
    (IsWordWriter.setAt _ val u.hfitEl (by rw [u.ho]; omega) (by rw [u.ho]; omega))

theorem packedSetChunked_allNone_absorb {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (K : Nat) (chunks : Array Nat) (epc : UInt64)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v v0 : Veil.CanonicalField doms V) (p : PackedK)
    (hvalid : validChunked chunks epc fd.card c.width = true)
    (hinb : chunksInBounds chunks K = true) (hsz : p.words.size = K) :
    packedSetChunked (doms := doms) (V := V) chunks epc fa v
      (packedSetChunked (doms := doms) (V := V) chunks epc (allNonePat doms) v0 p) =
    packedSetChunked (doms := doms) (V := V) chunks epc (allNonePat doms) (v0.set dec fa v) p := by
  unfold packedSetChunked
  apply FinDomain.set_allNone_absorb (fun st : PackedK => st.words.size = K) _ dec fa v v0 p
  · intro idx hidx val st hst
    have u := unpackChunkIdx hvalid hidx
    have h2 := List.all_eq_true.mp hinb (idx / epc.toNat) (List.mem_range.mpr u.hciNat)
    simp only [decide_eq_true_eq] at h2
    dsimp only; simp only [u.hciLt, ↓reduceDIte, u.hlocEq]
    rw [PackedK.modifyWord_size_of_lt _ _ _ (by rw [hst, u.hlane]; exact h2), hst]
  · intro idx1 idx2 h1 h2 hne v1 v2 st hst
    have u1 := unpackChunkIdx hvalid h1
    have u2 := unpackChunkIdx hvalid h2
    have hb1 := List.all_eq_true.mp hinb (idx1 / epc.toNat) (List.mem_range.mpr u1.hciNat)
    have hb2 := List.all_eq_true.mp hinb (idx2 / epc.toNat) (List.mem_range.mpr u2.hciNat)
    simp only [decide_eq_true_eq] at hb1 hb2
    have hl1 : ((chunks[idx1 / epc.toNat]!.toUInt64 >>> 6).toUSize).toNat < st.words.size := by rw [hst, u1.hlane]; exact hb1
    have hl2 : ((chunks[idx2 / epc.toNat]!.toUInt64 >>> 6).toUSize).toNat < st.words.size := by rw [hst, u2.hlane]; exact hb2
    dsimp only; simp only [u1.hciLt, u2.hciLt, ↓reduceDIte, u1.hlocEq, u2.hlocEq, u1.hmodU, u2.hmodU]
    by_cases hl : (chunks[idx1 / epc.toNat]!.toUInt64 >>> 6).toUSize =
                  (chunks[idx2 / epc.toNat]!.toUInt64 >>> 6).toUSize
    · rw [hl, PackedK.modifyWord_modifyWord_same st _ _ _ hl2, PackedK.modifyWord_modifyWord_same st _ _ _ hl2]
      congr 1; funext w
      exact BitCodec.setAt_setAt_comm w _ _ v2 v1 u2.hfitEl u1.hfitEl
        (Or.symm (chunkIdx_disjoint_bits u1 u2 hne hl))
    · exact PackedK.modifyWord_modifyWord_comm st _ _ _ _ hl2 hl1 (Ne.symm hl)
  · intro idx hidx v1 v2 st hst
    have u := unpackChunkIdx hvalid hidx
    have hb := List.all_eq_true.mp hinb (idx / epc.toNat) (List.mem_range.mpr u.hciNat)
    simp only [decide_eq_true_eq] at hb
    have hl : ((chunks[idx / epc.toNat]!.toUInt64 >>> 6).toUSize).toNat < st.words.size := by rw [hst, u.hlane]; exact hb
    dsimp only; simp only [u.hciLt, ↓reduceDIte, u.hlocEq, u.hmodU]
    rw [PackedK.modifyWord_modifyWord_same st _ _ _ hl]
    congr 1; funext w
    exact BitCodec.setAt_setAt_same w _ v1 v2 u.hfitEl
  · exact hsz

private theorem chunksInBounds_chunks2 {lane0 lane1 : USize} {off0 off1 epc : UInt64}
    {card w K : Nat} (hvalid : validChunked2 lane0 lane1 off0 off1 epc card w = true)
    (hl0 : lane0.toNat < K) (hl1 : lane1.toNat < K) :
    chunksInBounds (chunks2 lane0 lane1 off0 off1) K = true := by
  unfold validChunked2 at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hfit0⟩, hfit1⟩, _⟩ := hvalid
  have ⟨_, hp0L, _⟩ := packLoc_unpack hb0 (by omega : off0.toNat < 64)
  have ⟨_, hp1L, _⟩ := packLoc_unpack hb1 (by omega : off1.toNat < 64)
  unfold chunksInBounds chunks2
  simp [List.range_succ, hp0L, hp1L, hl0, hl1]

theorem packedSetChunked2_words_size {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (K : Nat) (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V) (p : PackedK)
    (hl0 : lane0.toNat < K) (hl1 : lane1.toNat < K) (hsz : p.words.size = K) :
    (packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc fa v p).words.size = K := by
  unfold packedSetChunked2
  rw [lfd.set_eq_setFrom_zero]
  apply lfd.setFrom_preserves (fun p' => p'.words.size = K) _ 0 fa v p _ hsz
  intro idx _ _ val p' hp'
  dsimp only
  split
  · rw [PackedK.modifyWord_size_of_lt _ lane0 _ (hp'.symm ▸ hl0), hp']
  · rw [PackedK.modifyWord_size_of_lt _ lane1 _ (hp'.symm ▸ hl1), hp']

theorem packedSetChunked2_isChunkWriter {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (K : Nat) (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (fa : Veil.FieldUpdatePat doms) (v : Veil.CanonicalField doms V)
    (hK : K < 2 ^ 32) (hl0 : lane0.toNat < K) (hl1 : lane1.toNat < K)
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true) :
    IsChunkWriter
      [(lane0.toNat, off0.toNat, epc.toNat * c.width),
       (lane1.toNat, off1.toNat, (fd.card - epc.toNat) * c.width)] K
      (packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc fa v) := by
  have hfn : packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc fa v =
      packedSetChunked (doms := doms) (V := V) (chunks2 lane0 lane1 off0 off1) epc fa v :=
    funext fun p => packedSetChunked2_eq_packedSetChunked _ _ _ _ _ _ _ p hvalid
  rw [hfn, ← chunkEntries_chunks2 hvalid]
  exact packedSetChunked_isChunkWriter K _ epc fa v hK
    (validChunked2_imp_validChunked hvalid) (chunksInBounds_chunks2 hvalid hl0 hl1)

theorem packedSetChunked2_allNone_absorb {doms : List Type} {V : Type}
    [fd : FinDomain doms] [lfd : LawfulFinDomain doms] [c : BitCodec V]
    (K : Nat) (lane0 lane1 : USize) (off0 off1 epc : UInt64)
    (dec : Veil.IteratedProd (doms.map DecidableEq))
    (fa : Veil.FieldUpdatePat doms) (v v0 : Veil.CanonicalField doms V) (p : PackedK)
    (hl0 : lane0.toNat < K) (hl1 : lane1.toNat < K) (hsz : p.words.size = K)
    (hvalid : validChunked2 lane0 lane1 off0 off1 epc fd.card c.width = true) :
    packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc fa v
      (packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc (allNonePat doms) v0 p) =
    packedSetChunked2 (doms := doms) (V := V) lane0 lane1 off0 off1 epc (allNonePat doms) (v0.set dec fa v) p := by
  rw [packedSetChunked2_eq_packedSetChunked _ _ _ _ _ _ _ _ hvalid,
      packedSetChunked2_eq_packedSetChunked _ _ _ _ _ _ _ _ hvalid,
      packedSetChunked2_eq_packedSetChunked _ _ _ _ _ _ _ _ hvalid]
  exact packedSetChunked_allNone_absorb K _ epc dec fa v v0 p
    (validChunked2_imp_validChunked hvalid) (chunksInBounds_chunks2 hvalid hl0 hl1) hsz

end Veil.ModelChecker.Packed

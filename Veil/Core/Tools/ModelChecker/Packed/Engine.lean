module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.FlatSet
public import Veil.Core.Tools.ModelChecker.Interface
public import Std.Data.HashMap

/-!
# Universal 1-Thread and 8-Thread Sharded Packed BFS Engine (`PackedK`, all `K ≥ 1`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Uses flat stride-`K` `Array Nat` frontiers, `Buckets8`, and `FlatPackedKSet` visited shards plus
one reusable RC=1 scratch buffer per worker so failing guards, `checkTerm`, `checkInv`, and
hash-table probes/inserts perform zero heap allocations. Counterexample shortest-path
reconstruction (`reconstructPackedKPath`) runs ONLY when a violation is detected.

Includes the kernel-checked BFS soundness theorem `runPackedKSeq_sound`: whenever `runPackedKSeq`
returns `safe = true ∧ capped = false`, every state reachable from `initStates` under `expand`
satisfies `checkInv`.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Kind of violation detected by packed BFS. -/
inductive PackedViolationKind where
  | safety
  | deadlock
  deriving Repr, Inhabited, DecidableEq

/-- Result of packed BFS exploration. -/
structure PackedResult where
  states    : Nat
  safe      : Bool
  capped    : Bool
  levels    : Nat
  cancelled : Bool := false
  violKind  : Option PackedViolationKind := none
  violWords : Array Nat := #[]
  deriving Repr, Inhabited

/-- 8 distinct empty shard buckets (each RC=1, backed by flat stride-`K` `Array Nat`s). -/
@[inline] def mkBuckets8 (cap : Nat := 256) : Array (Array Nat) :=
  #[Array.mkEmpty cap, Array.mkEmpty cap, Array.mkEmpty cap, Array.mkEmpty cap,
    Array.mkEmpty cap, Array.mkEmpty cap, Array.mkEmpty cap, Array.mkEmpty cap]

/-- Universal packed transition-system interface for all `K ≥ 1`. -/
class PackedKModel (Ctx : Type) where
  numWords   : Nat
  initStates : Ctx → Array PackedK
  checkInv   : @& Ctx → @& PackedK → Bool
  checkTerm  : @& Ctx → @& PackedK → Bool := fun _ _ => true
  expand     : {α : Type} → (α → @& PackedK → α) → @& Ctx → @& PackedK → α → α

/-- Reachability of the packed `K`-word transition system. -/
inductive PackedK.reachable {Ctx : Type} [PackedKModel Ctx] (ctx : Ctx) : PackedK → Prop where
  | init {p : PackedK} :
      p ∈ (PackedKModel.initStates ctx).toList →
      PackedK.reachable ctx p
  | step {p p' : PackedK} :
      PackedK.reachable ctx p →
      p' ∈ (PackedKModel.expand (fun acc x => acc.push x) ctx p #[]).toList →
      PackedK.reachable ctx p'

/-- Lawfulness obligations for a `PackedKModel`: every initial and successor state has width
    `max numWords 1`, and polymorphic `expand` behaves as a left fold over the collected successors. -/
class LawfulPackedKModel (Ctx : Type) [PackedKModel Ctx] : Prop where
  init_words_size : ∀ (ctx : Ctx) (p : PackedK), p ∈ (PackedKModel.initStates ctx).toList →
    p.words.size = max (PackedKModel.numWords (Ctx := Ctx)) 1
  step_words_size : ∀ (ctx : Ctx) (p p' : PackedK),
    p.words.size = max (PackedKModel.numWords (Ctx := Ctx)) 1 →
    p' ∈ (PackedKModel.expand (fun acc x => acc.push x) ctx p #[]).toList →
    p'.words.size = max (PackedKModel.numWords (Ctx := Ctx)) 1
  expand_eq_foldl : ∀ {α : Type} (emit : α → PackedK → α) (ctx : Ctx) (p : PackedK) (acc : α),
    PackedKModel.expand emit ctx p acc =
      (PackedKModel.expand (fun a x => a.push x) ctx p #[]).foldl emit acc

/-! ## Sequential Packed BFS (`runPackedKSeq`) -/

structure SeqKState (Ctx : Type) where
  seen         : FlatPackedKSet
  next         : Array Nat
  ctx          : Ctx
  kUS          : USize
  maxStates    : Nat
  viol         : Bool
  violDeadlock : Bool
  violWords    : Array Nat
  hadSucc      : Bool
  capped       : Bool

@[inline] def emitSeqK {Ctx : Type} [PackedKModel Ctx]
    (st : SeqKState Ctx) (p : @& PackedK) : SeqKState Ctx :=
  if st.viol || st.capped then st
  else
    let h := hashSlice p.words 0 st.kUS
    if st.seen.containsSliceH p.words 0 h then
      if st.hadSucc then st else { st with hadSucc := true }
    else
      let ⟨seen, next, ctx, kUS, maxStates, _, _, _, _, _⟩ := st
      let (seen', added) := seen.insertSliceH p.words 0 h
      if added then
        if !PackedKModel.checkInv ctx p then
          { seen := seen', next, ctx, kUS, maxStates, viol := true, violDeadlock := false,
            violWords := copySlice (Array.replicate kUS.toNat 0) p.words 0 kUS,
            hadSucc := true, capped := false }
        else
          { seen := seen', next := pushSlice next p.words 0 kUS, ctx, kUS, maxStates,
            viol := false, violDeadlock := false, violWords := #[], hadSucc := true,
            capped := maxStates > 0 && seen'.count >= maxStates }
      else
        -- Table could not insert a state not yet contained (e.g. capacity overflow):
        -- MUST report `capped := true` so exploration never claims exhaustive safety.
        { seen := seen', next, ctx, kUS, maxStates,
          viol := false, violDeadlock := false, violWords := #[], hadSucc := true, capped := true }

@[specialize] def expandLevelSeqK {Ctx : Type} [PackedKModel Ctx]
    (cur : @& Array Nat) (k : Nat) (kUS : USize) (rem : Nat) (base : USize)
    (curBuf : Array Nat) (st : SeqKState Ctx) : SeqKState Ctx × Array Nat :=
  match rem with
  | 0 => (st, curBuf)
  | rem' + 1 =>
    if st.viol || st.capped then (st, curBuf)
    else
      let buf := copySlice curBuf cur base kUS
      let isTerm := PackedKModel.checkTerm st.ctx ⟨buf⟩
      let st0 := if isTerm then st else { st with hadSucc := false }
      let st' := PackedKModel.expand emitSeqK st0.ctx ⟨buf⟩ st0
      if !isTerm && !st'.viol && !st'.hadSucc then
        ({ st' with viol := true, violDeadlock := true,
                    violWords := copySlice (Array.replicate k 0) cur base kUS }, buf)
      else
        expandLevelSeqK cur k kUS rem' (base + kUS) buf st'

@[specialize] def bfsSeqK {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (k : Nat) (kUS : USize) (maxStates : Nat)
    (fuel lvl : Nat) (seen : FlatPackedKSet) (cur next curBuf : Array Nat) : PackedResult :=
  match fuel with
  | 0 => { states := seen.count, safe := true, capped := true, levels := lvl }
  | fuel' + 1 =>
    if cur.size >= USize.size || cur.size % k != 0 then
      { states := seen.count, safe := true, capped := true, levels := lvl }
    else
      let nStates := cur.size / k
      if nStates == 0 then
        { states := seen.count, safe := true, capped := false, levels := lvl }
      else
        let (res, curBuf') := expandLevelSeqK cur k kUS nStates 0 curBuf {
          seen, next := next.shrink 0, ctx, kUS, maxStates,
          viol := false, violDeadlock := false, violWords := #[], hadSucc := true, capped := false
        }
        if res.viol then
          { states := res.seen.count, safe := false, capped := false,
            levels := if res.violDeadlock then lvl else lvl + 1,
            violKind := some (if res.violDeadlock then .deadlock else .safety),
            violWords := res.violWords }
        else if res.capped then
          { states := res.seen.count, safe := true, capped := true, levels := lvl + 1 }
        else
          bfsSeqK ctx k kUS maxStates fuel' (lvl + 1) res.seen res.next cur curBuf'

@[specialize] def runPackedKSeq {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initPow2 : Nat := 16) (maxLevels : Nat := 1000000) :
    PackedResult :=
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  if k >= USize.size then
    { states := 0, safe := true, capped := true, levels := 0 }
  else
    let kUS := k.toUSize
    let seenInit := FlatPackedKSet.empty k initPow2
    if seenInit.k != k then
      { states := 0, safe := true, capped := true, levels := 0 }
    else
      let init := PackedKModel.initStates ctx
      let st0 := init.foldl emitSeqK {
        seen := seenInit
        next := Array.mkEmpty (1024 * k)
        ctx, kUS, maxStates, viol := false, violDeadlock := false, violWords := #[],
        hadSucc := true, capped := false
      }
      if st0.viol then
        { states := st0.seen.count, safe := false, capped := false, levels := 0,
          violKind := some .safety, violWords := st0.violWords }
      else if st0.capped then
        { states := st0.seen.count, safe := true, capped := true, levels := 0 }
      else
        bfsSeqK ctx k kUS maxStates maxLevels 0 st0.seen st0.next
          (Array.mkEmpty (1024 * k)) (Array.replicate k 0)

/-! ## End-to-End BFS Soundness Theorem (`runPackedKSeq_sound`, Strictly 3 Axioms) -/

section Soundness

/-- State `p` of width `k` occurs at some `k`-aligned slot `i < arr.size / k` in flat frontier `arr`. -/
def InFrontier (arr : Array Nat) (k : Nat) (p : PackedK) : Prop :=
  p.words.size = k ∧ ∃ i, i < arr.size / k ∧ ∀ j, j < k → arr[i * k + j]! = p.words[j]!

/-- Extract the `i`-th `k`-word state stored in flat frontier `arr`. -/
private def sliceState (arr : Array Nat) (i k : Nat) : PackedK :=
  ⟨Array.ofFn (fun (j : Fin k) => arr[i * k + j.val]!)⟩

private theorem sliceState_size (arr : Array Nat) (i k : Nat) :
    (sliceState arr i k).words.size = k := by
  simp [sliceState]

private theorem sliceState_eq_of_words {arr : Array Nat} {i k : Nat} {p : PackedK}
    (hsz : p.words.size = k) (heq : ∀ j, j < k → arr[i * k + j]! = p.words[j]!) :
    sliceState arr i k = p := by
  rcases p with ⟨pw⟩
  dsimp only at hsz heq
  unfold sliceState
  congr 1
  apply Array.ext
  · simp [hsz]
  · intro j hj1 hj2
    have hjk : j < k := by simp at hj1; exact hj1
    simp only [Array.getElem_ofFn]
    rw [heq j hjk, getElem!_pos pw j hj2]

/-- Loop invariant maintained by `bfsSeqK`:
    - `seen` is a well-formed stride-`k` `FlatPackedKSet` containing all initial states;
    - every state in `seen` satisfies `checkInv`;
    - every state in `seen` that is NOT in the current frontier `cur` has all its successors in `seen`. -/
private structure BfsInv {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (k : Nat) (seen : FlatPackedKSet) (cur : Array Nat) : Prop where
  seen_wf  : seen.WF
  seen_k   : seen.k = k
  cur_mod  : cur.size % k = 0
  init_cov : ∀ p, p ∈ (PackedKModel.initStates ctx).toList → seen.contains p = true
  seen_inv : ∀ p, p.words.size = k → seen.contains p = true → PackedKModel.checkInv ctx p = true
  closed   : ∀ p, p.words.size = k → seen.contains p = true → ¬ InFrontier cur k p →
    ∀ p', p' ∈ (PackedKModel.expand (fun a x => a.push x) ctx p #[]).toList →
      seen.contains p' = true

private theorem emitSeqK_viol_or_capped_mono {Ctx : Type} [PackedKModel Ctx]
    (st : SeqKState Ctx) (p : PackedK) (h : st.viol = true ∨ st.capped = true) :
    emitSeqK st p = st := by
  unfold emitSeqK
  have hb : (st.viol || st.capped) = true := by rcases h with h | h <;> simp [h]
  simp [hb]

private theorem foldl_emitSeqK_viol_or_capped {Ctx : Type} [PackedKModel Ctx]
    (xs : List PackedK) (st : SeqKState Ctx) (h : st.viol = true ∨ st.capped = true) :
    xs.foldl emitSeqK st = st := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, emitSeqK_viol_or_capped_mono st x h]
    exact ih

private theorem emitSeqK_step {Ctx : Type} [PackedKModel Ctx]
    (st : SeqKState Ctx) (p : PackedK) (k : Nat)
    (hkPos : k > 0) (hkU : k < USize.size)
    (hwf : st.seen.WF) (hsk : st.seen.k = k) (hkUS : st.kUS = k.toUSize)
    (hnextMod : st.next.size % k = 0)
    (hp : p.words.size = k)
    (hnoViol : (emitSeqK st p).viol = false)
    (hnoCap : (emitSeqK st p).capped = false) :
    let st' := emitSeqK st p
    st.viol = false ∧ st.capped = false ∧
    st'.seen.WF ∧ st'.seen.k = k ∧ st'.kUS = k.toUSize ∧ st'.ctx = st.ctx ∧
    st'.next.size % k = 0 ∧
    st'.seen.contains p = true ∧
    (∀ q, q.words.size = k → st.seen.contains q = true → st'.seen.contains q = true) ∧
    (∀ q, InFrontier st.next k q → InFrontier st'.next k q) ∧
    (∀ q, q.words.size = k → st'.seen.contains q = true →
      st.seen.contains q = true ∨
      (q = p ∧ PackedKModel.checkInv st.ctx q = true ∧ InFrontier st'.next k q)) := by
  have hstNoViol : st.viol = false := by
    cases h : st.viol
    · rfl
    · rw [emitSeqK_viol_or_capped_mono st p (Or.inl h), h] at hnoViol; contradiction
  have hstNoCap : st.capped = false := by
    cases h : st.capped
    · rfl
    · rw [emitSeqK_viol_or_capped_mono st p (Or.inr h), h] at hnoCap; contradiction
  have hseenKUS : st.seen.kUS = k.toUSize := by rw [hwf.kUS_eq, hsk]
  have hkUSNat : st.kUS.toNat = k := by rw [hkUS]; exact USize.toNat_ofNat_of_lt hkU
  unfold emitSeqK at hnoViol hnoCap ⊢
  simp only [hstNoViol, hstNoCap, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hnoViol hnoCap ⊢
  let h := hashSlice p.words 0 st.kUS
  have hhEq : h = hashSlice p.words 0 st.seen.kUS := by dsimp only [h]; rw [hkUS, hseenKUS]
  by_cases hct : st.seen.containsSliceH p.words 0 (hashSlice p.words 0 st.kUS) = true
  · simp only [hct, ↓reduceIte] at hnoViol hnoCap ⊢
    have hpCt : st.seen.contains p = true := by
      unfold FlatPackedKSet.contains; rw [← hhEq]; exact hct
    split
    · exact ⟨by simp, by simp, hwf, hsk, hkUS, rfl, hnextMod, hpCt, fun _ _ hc => hc, fun _ hf => hf,
             fun _ _ hc => Or.inl hc⟩
    · exact ⟨by simp, by simp, hwf, hsk, hkUS, rfl, hnextMod, hpCt, fun _ _ hc => hc, fun _ hf => hf,
             fun _ _ hc => Or.inl hc⟩
  · have hctF : st.seen.containsSliceH p.words 0 (hashSlice p.words 0 st.kUS) = false := by
      cases h1 : st.seen.containsSliceH p.words 0 (hashSlice p.words 0 st.kUS) <;> simp_all
    simp only [hctF, Bool.false_eq_true, ↓reduceIte] at hnoViol hnoCap ⊢
    rcases st with ⟨seen, next, ctx, kUS, maxStates, viol, violDeadlock, violWords, hadSucc, capped⟩
    dsimp only at hstNoViol hstNoCap hwf hsk hkUS hseenKUS hkUSNat hnextMod hctF hhEq hnoViol hnoCap ⊢
    cases hins : seen.insertSliceH p.words 0 (hashSlice p.words 0 kUS) with
    | mk seen' added =>
      simp only [hins] at hnoViol hnoCap ⊢
      cases added with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hnoCap
        contradiction
      | true =>
        simp only [↓reduceIte] at hnoViol hnoCap ⊢
        have hinsWf : seen'.WF := by
          have := FlatPackedKSet.insertSliceH_wf seen p.words 0 (hashSlice p.words 0 kUS) hwf
            (by simp [hsk, hp]) (by simp [hsk, hkU]) hhEq
          rwa [hins] at this
        have hinsk : seen'.k = k := by
          have := FlatPackedKSet.insertSliceH_k seen p.words 0 (hashSlice p.words 0 kUS)
          rw [hins] at this; rw [this, hsk]
        have hinskUS : seen'.kUS = seen.kUS := by
          have := FlatPackedKSet.insertSliceH_kUS seen p.words 0 (hashSlice p.words 0 kUS)
          rwa [hins] at this
        by_cases hinv : PackedKModel.checkInv ctx p = true
        · simp only [hinv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnoViol hnoCap ⊢
          have hnextSz : (pushSlice next p.words 0 kUS).size = next.size + k := by
            have := pushSlice_size next p.words 0 kUS (by omega) (by simp [hkUSNat, hp]) (by simp [hkUSNat, hkU])
            rwa [hkUSNat] at this
          have hnextMod' : (pushSlice next p.words 0 kUS).size % k = 0 := by
            rw [hnextSz, Nat.add_mod_right]; exact hnextMod
          have hpInSeen : seen'.contains p = true := by
            unfold FlatPackedKSet.contains
            rw [hinskUS, ← hhEq]
            have := FlatPackedKSet.containsSliceH_insertSliceH_self_of_added seen p.words 0
              (hashSlice p.words 0 kUS) hwf (by simp [hsk, hp]) (by simp [hsk, hkU])
              (by rw [hins])
            rwa [hins] at this
          have hpInNext : InFrontier (pushSlice next p.words 0 kUS) k p := by
            refine ⟨hp, next.size / k, ?_, ?_⟩
            · rw [hnextSz, Nat.add_div_right _ hkPos]; exact Nat.lt_succ_self _
            · intro j hj
              have hmul : next.size / k * k = next.size := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hnextMod)
              have hlt : next.size + j < (pushSlice next p.words 0 kUS).size := by rw [hnextSz]; omega
              rw [hmul, getElem!_pos (pushSlice next p.words 0 kUS) (next.size + j) hlt,
                  pushSlice_getElem_new next p.words 0 kUS (by omega) (by simp [hkUSNat, hp])
                    (by simp [hkUSNat, hkU]) j (by omega)]
              simp [getElem!_pos p.words j (by omega)]
          refine ⟨by simp, by simp, hinsWf, hinsk, hkUS, by simp, hnextMod', hpInSeen, ?_, ?_, ?_⟩
          · intro q hq hqCt
            unfold FlatPackedKSet.contains at hqCt ⊢
            have := FlatPackedKSet.containsSliceH_insertSliceH_of_contains seen p.words 0
              (hashSlice p.words 0 kUS) q.words 0 hwf (by simp [hsk, hp]) (by simp [hsk, hkU])
              (by simp [hsk, hq]) (by simp [hsk, hkU]) hqCt
            rwa [hins] at this
          · intro q ⟨hqsz, i, hi, hqAt⟩
            refine ⟨hqsz, i, ?_, ?_⟩
            · rw [hnextSz, Nat.add_div_right _ hkPos]; exact Nat.lt_succ_of_lt hi
            · intro j hj
              have hltOld : i * k + j < next.size := by
                have h1 : (i + 1) * k ≤ next.size / k * k := Nat.mul_le_mul_right k hi
                have h2 : next.size / k * k = next.size := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hnextMod)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have hltNew : i * k + j < (pushSlice next p.words 0 kUS).size := by rw [hnextSz]; omega
              rw [getElem!_pos (pushSlice next p.words 0 kUS) _ hltNew,
                  pushSlice_getElem_lt next p.words 0 kUS (by omega) (by simp [hkUSNat, hp])
                    (by simp [hkUSNat, hkU]) (i * k + j) hltOld,
                  ← getElem!_pos next _ hltOld]
              exact hqAt j hj
          · intro q hq hqCt
            unfold FlatPackedKSet.contains at hqCt
            have hof := FlatPackedKSet.of_containsSliceH_insertSliceH seen p.words 0
              (hashSlice p.words 0 kUS) q.words 0 hwf (by simp [hsk, hp]) (by simp [hsk, hkU])
              (by simp [hsk, hq]) (by simp [hsk, hkU]) (by rwa [hins])
            rcases hof with hold | hslice
            · exact Or.inl hold
            · right
              have hqp : q = p := by
                rcases q with ⟨qw⟩; rcases p with ⟨pw⟩
                dsimp only at hq hp hslice
                congr 1
                apply Array.ext
                · omega
                · intro j hj1 hj2
                  have := hslice j (by omega)
                  simpa [getElem!_pos qw j hj1, getElem!_pos pw j hj2] using this
              subst hqp
              exact ⟨rfl, hinv, hpInNext⟩
        · have hinvF : PackedKModel.checkInv ctx p = false := by
            cases h1 : PackedKModel.checkInv ctx p <;> simp_all
          simp only [hinvF, Bool.not_false, ↓reduceIte] at hnoViol
          contradiction

private theorem foldl_emitSeqK_spec {Ctx : Type} [PackedKModel Ctx]
    (xs : List PackedK) (st : SeqKState Ctx) (k : Nat)
    (hkPos : k > 0) (hkU : k < USize.size)
    (hwf : st.seen.WF) (hsk : st.seen.k = k) (hkUS : st.kUS = k.toUSize)
    (hnextMod : st.next.size % k = 0)
    (hxs : ∀ p, p ∈ xs → p.words.size = k)
    (hnoViol : (xs.foldl emitSeqK st).viol = false)
    (hnoCap : (xs.foldl emitSeqK st).capped = false) :
    let st' := xs.foldl emitSeqK st
    st'.seen.WF ∧ st'.seen.k = k ∧ st'.kUS = k.toUSize ∧ st'.ctx = st.ctx ∧
    st'.next.size % k = 0 ∧
    (∀ p, p ∈ xs → st'.seen.contains p = true) ∧
    (∀ q, q.words.size = k → st.seen.contains q = true → st'.seen.contains q = true) ∧
    (∀ q, InFrontier st.next k q → InFrontier st'.next k q) ∧
    (∀ q, q.words.size = k → st'.seen.contains q = true →
      st.seen.contains q = true ∨ (PackedKModel.checkInv st.ctx q = true ∧ InFrontier st'.next k q)) := by
  induction xs generalizing st with
  | nil =>
    refine ⟨hwf, hsk, hkUS, rfl, hnextMod, fun _ hp => by contradiction,
            fun _ _ hc => hc, fun _ hf => hf, fun _ _ hc => Or.inl hc⟩
  | cons p rest ih =>
    simp only [List.foldl_cons] at hnoViol hnoCap ⊢
    have hp : p.words.size = k := hxs p List.mem_cons_self
    have hrest : ∀ x, x ∈ rest → x.words.size = k := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    have hst1NoViol : (emitSeqK st p).viol = false := by
      cases h : (emitSeqK st p).viol
      · rfl
      · rw [foldl_emitSeqK_viol_or_capped rest _ (Or.inl h), h] at hnoViol; contradiction
    have hst1NoCap : (emitSeqK st p).capped = false := by
      cases h : (emitSeqK st p).capped
      · rfl
      · rw [foldl_emitSeqK_viol_or_capped rest _ (Or.inr h), h] at hnoCap; contradiction
    have ⟨_, _, hwf1, hsk1, hkUS1, hctx1, hnm1, hpIn1, hmono1, hfMono1, hnew1⟩ :=
      emitSeqK_step st p k hkPos hkU hwf hsk hkUS hnextMod hp hst1NoViol hst1NoCap
    have ⟨hwf2, hsk2, hkUS2, hctx2, hnm2, hrestIn2, hmono2, hfMono2, hnew2⟩ :=
      ih (emitSeqK st p) hwf1 hsk1 hkUS1 hnm1 hrest hnoViol hnoCap
    refine ⟨hwf2, hsk2, hkUS2, hctx2.trans hctx1, hnm2, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hmono2 x hp hpIn1
      · exact hrestIn2 x hmem
    · intro q hq hc
      exact hmono2 q hq (hmono1 q hq hc)
    · intro q hf
      exact hfMono2 q (hfMono1 q hf)
    · intro q hq hc
      rcases hnew2 q hq hc with hin1 | ⟨hinv, hfr⟩
      · rcases hnew1 q hq hin1 with hin0 | ⟨_, hinv, hfr1⟩
        · exact Or.inl hin0
        · exact Or.inr ⟨hinv, hfMono2 q hfr1⟩
      · rw [hctx1] at hinv
        exact Or.inr ⟨hinv, hfr⟩

private theorem expandLevelSeqK_viol_or_capped {Ctx : Type} [PackedKModel Ctx]
    (cur : Array Nat) (k : Nat) (kUS : USize) (rem : Nat) (base : USize)
    (curBuf : Array Nat) (st : SeqKState Ctx) (h : st.viol = true ∨ st.capped = true) :
    (expandLevelSeqK cur k kUS rem base curBuf st).1 = st := by
  cases rem with
  | zero => rfl
  | succ rem' =>
    unfold expandLevelSeqK; dsimp only
    have hb : (st.viol || st.capped) = true := by rcases h with h | h <;> simp [h]
    simp [hb]

private theorem expandLevelSeqK_spec {Ctx : Type} [PackedKModel Ctx] [LawfulPackedKModel Ctx]
    (cur : Array Nat) (k : Nat) (kUS : USize) (rem idx : Nat)
    (curBuf : Array Nat) (st : SeqKState Ctx) (seen0 : FlatPackedKSet)
    (hkDef : k = max (PackedKModel.numWords (Ctx := Ctx)) 1)
    (hkPos : k > 0) (hkU : k < USize.size) (hkUS : kUS = k.toUSize)
    (hcurSz : cur.size < USize.size) (hcurMod : cur.size % k = 0)
    (hrem : idx + rem = cur.size / k)
    (hbufSz : curBuf.size = k)
    (hstWf : st.seen.WF) (hsk : st.seen.k = k) (hstkUS : st.kUS = k.toUSize)
    (hnm : st.next.size % k = 0)
    (hseen0 : ∀ q, q.words.size = k → seen0.contains q = true → st.seen.contains q = true)
    (hinv0 : ∀ q, q.words.size = k → st.seen.contains q = true → PackedKModel.checkInv st.ctx q = true)
    (hnew0 : ∀ q, q.words.size = k → st.seen.contains q = true →
      seen0.contains q = true ∨ InFrontier st.next k q)
    (hexp0 : ∀ i, i < idx → ∀ p',
      p' ∈ (PackedKModel.expand (fun a x => a.push x) st.ctx (sliceState cur i k) #[]).toList →
      st.seen.contains p' = true)
    (hnoViol : (expandLevelSeqK cur k kUS rem (idx * k).toUSize curBuf st).1.viol = false)
    (hnoCap : (expandLevelSeqK cur k kUS rem (idx * k).toUSize curBuf st).1.capped = false) :
    let res := (expandLevelSeqK cur k kUS rem (idx * k).toUSize curBuf st).1
    res.seen.WF ∧ res.seen.k = k ∧ res.next.size % k = 0 ∧
    (∀ q, q.words.size = k → seen0.contains q = true → res.seen.contains q = true) ∧
    (∀ q, q.words.size = k → res.seen.contains q = true → PackedKModel.checkInv st.ctx q = true) ∧
    (∀ q, q.words.size = k → res.seen.contains q = true →
      seen0.contains q = true ∨ InFrontier res.next k q) ∧
    (∀ i, i < cur.size / k → ∀ p',
      p' ∈ (PackedKModel.expand (fun a x => a.push x) st.ctx (sliceState cur i k) #[]).toList →
      res.seen.contains p' = true) := by
  have hkUSNat : kUS.toNat = k := by rw [hkUS]; exact USize.toNat_ofNat_of_lt hkU
  induction rem generalizing idx curBuf st with
  | zero =>
    have hidxEq : idx = cur.size / k := by omega
    subst hidxEq
    unfold expandLevelSeqK
    exact ⟨hstWf, hsk, hnm, hseen0, hinv0, hnew0, hexp0⟩
  | succ rem' ih =>
    have hstNoViol : st.viol = false := by
      cases h : st.viol
      · rfl
      · rw [expandLevelSeqK_viol_or_capped _ _ _ _ _ _ _ (Or.inl h), h] at hnoViol; contradiction
    have hstNoCap : st.capped = false := by
      cases h : st.capped
      · rfl
      · rw [expandLevelSeqK_viol_or_capped _ _ _ _ _ _ _ (Or.inr h), h] at hnoCap; contradiction
    have hnoStop : (st.viol || st.capped) = false := by simp [hstNoViol, hstNoCap]
    unfold expandLevelSeqK at hnoViol hnoCap ⊢; dsimp only at hnoViol hnoCap ⊢
    simp only [hnoStop, Bool.false_eq_true, ↓reduceIte] at hnoViol hnoCap ⊢
    have hidxLt : idx < cur.size / k := by omega
    have hcurMul : cur.size / k * k = cur.size := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hcurMod)
    have hidxEnd : idx * k + k ≤ cur.size := by
      have : (idx + 1) * k ≤ cur.size / k * k := Nat.mul_le_mul_right k hidxLt
      rw [Nat.add_mul, Nat.one_mul, hcurMul] at this; exact this
    have hbaseUS : (idx * k).toUSize.toNat = idx * k := USize.toNat_ofNat_of_lt (by omega)
    have hnextBase : (idx * k).toUSize + kUS = ((idx + 1) * k).toUSize := by
      apply USize.toNat_inj.mp
      have h1 : ((idx + 1) * k).toUSize.toNat = (idx + 1) * k :=
        USize.toNat_ofNat_of_lt (by rw [Nat.add_mul, Nat.one_mul]; omega)
      rw [usize_add_toNat (by rw [hbaseUS, hkUSNat]; omega), hbaseUS, hkUSNat, h1, Nat.add_mul, Nat.one_mul]
    generalize hbufDef : copySlice curBuf cur (idx * k).toUSize kUS = buf at hnoViol hnoCap ⊢
    have hbufSz' : buf.size = k := by
      rw [← hbufDef, copySlice_size, hbufSz]
    have hbufEq : (⟨buf⟩ : PackedK) = sliceState cur idx k := by
      apply (sliceState_eq_of_words hbufSz' _).symm
      intro j hj
      change cur[idx * k + j]! = buf[j]!
      rw [← hbufDef, getElem!_pos (copySlice curBuf cur (idx * k).toUSize kUS) j (by rw [copySlice_size]; omega)]
      rw [copySlice_getElem curBuf cur (idx * k).toUSize kUS (by omega) (by omega) (by omega) (by omega)
            j (by omega)]
      simp only [hbaseUS, getElem!_pos cur (idx * k + j) (by omega)]
    generalize hisTermDef : PackedKModel.checkTerm st.ctx ⟨buf⟩ = isTerm at hnoViol hnoCap ⊢
    generalize hst0Def : (if isTerm = true then st else { st with hadSucc := false }) = st0 at hnoViol hnoCap ⊢
    have hst0Seen : st0.seen = st.seen := by rw [← hst0Def]; split <;> rfl
    have hst0Next : st0.next = st.next := by rw [← hst0Def]; split <;> rfl
    have hst0Ctx : st0.ctx = st.ctx := by rw [← hst0Def]; split <;> rfl
    have hst0kUS : st0.kUS = st.kUS := by rw [← hst0Def]; split <;> rfl
    generalize hst'Def : PackedKModel.expand emitSeqK st0.ctx ⟨buf⟩ st0 = st' at hnoViol hnoCap ⊢
    have hst'Eq : st' = (PackedKModel.expand (fun a x => a.push x) st.ctx (sliceState cur idx k) #[]).toList.foldl emitSeqK st0 := by
      rw [← hst'Def, hst0Ctx, hbufEq, LawfulPackedKModel.expand_eq_foldl, ← Array.foldl_toList]
    rw [hnextBase] at hnoViol hnoCap ⊢
    cases hdl : (!isTerm && !st'.viol && !st'.hadSucc)
    · simp only [hdl, Bool.false_eq_true, ↓reduceIte] at hnoViol hnoCap ⊢
      have hst'NoViol : st'.viol = false := by
        cases h : st'.viol
        · rfl
        · rw [expandLevelSeqK_viol_or_capped _ _ _ _ _ _ _ (Or.inl h), h] at hnoViol; contradiction
      have hst'NoCap : st'.capped = false := by
        cases h : st'.capped
        · rfl
        · rw [expandLevelSeqK_viol_or_capped _ _ _ _ _ _ _ (Or.inr h), h] at hnoCap; contradiction
      have hsuccSz : ∀ p', p' ∈ (PackedKModel.expand (fun a x => a.push x) st.ctx (sliceState cur idx k) #[]).toList →
          p'.words.size = k := by
        intro p' hp'
        rw [hkDef]
        exact LawfulPackedKModel.step_words_size st.ctx (sliceState cur idx k) p'
          (by rw [← hkDef]; exact sliceState_size cur idx k) hp'
      have ⟨hwf1, hsk1, hkUS1, hctx1, hnm1, hsuccIn1, hmono1, hfMono1, hnew1⟩ :=
        foldl_emitSeqK_spec
          (PackedKModel.expand (fun a x => a.push x) st.ctx (sliceState cur idx k) #[]).toList
          st0 k hkPos hkU (by rw [hst0Seen]; exact hstWf) (by rw [hst0Seen]; exact hsk)
          (by rw [hst0kUS]; exact hstkUS) (by rw [hst0Next]; exact hnm) hsuccSz
          (by rw [← hst'Eq]; exact hst'NoViol) (by rw [← hst'Eq]; exact hst'NoCap)
      rw [← hst'Eq] at hwf1 hsk1 hkUS1 hctx1 hnm1 hsuccIn1 hmono1 hfMono1 hnew1
      rw [hst0Ctx] at hctx1 hnew1
      rw [hst0Seen] at hmono1 hnew1
      rw [hst0Next] at hfMono1
      have hih := ih (idx + 1) buf st' (by omega) hbufSz' hwf1 hsk1 hkUS1 hnm1
        (fun q hq hc => hmono1 q hq (hseen0 q hq hc))
        (fun q hq hc => by
          rw [hctx1]
          rcases hnew1 q hq hc with hold | ⟨hinvQ, _⟩
          · exact hinv0 q hq hold
          · exact hinvQ)
        (fun q hq hc => by
          rcases hnew1 q hq hc with hold | ⟨_, hfrQ⟩
          · rcases hnew0 q hq hold with h0 | hfr0
            · exact Or.inl h0
            · exact Or.inr (hfMono1 q hfr0)
          · exact Or.inr hfrQ)
        (fun i hi p' hp' => by
          rw [hctx1] at hp'
          by_cases heqi : i = idx
          · subst heqi; exact hsuccIn1 p' hp'
          · exact hmono1 p' (by
              rw [hkDef]
              exact LawfulPackedKModel.step_words_size st.ctx (sliceState cur i k) p'
                (by rw [← hkDef]; exact sliceState_size cur i k) hp')
              (hexp0 i (by omega) p' hp'))
        hnoViol hnoCap
      rw [hctx1] at hih
      exact hih
    · simp only [hdl, ↓reduceIte] at hnoViol; contradiction

private theorem bfsSeqK_sound {Ctx : Type} [PackedKModel Ctx] [LawfulPackedKModel Ctx]
    (ctx : Ctx) (k : Nat) (kUS : USize) (maxStates : Nat)
    (fuel lvl : Nat) (seen : FlatPackedKSet) (cur next curBuf : Array Nat)
    (hkDef : k = max (PackedKModel.numWords (Ctx := Ctx)) 1)
    (hkPos : k > 0) (hkU : k < USize.size) (hkUS : kUS = k.toUSize)
    (hbufSz : curBuf.size = k)
    (hinv : BfsInv ctx k seen cur)
    (hsafe : (bfsSeqK ctx k kUS maxStates fuel lvl seen cur next curBuf).safe = true)
    (huncapped : (bfsSeqK ctx k kUS maxStates fuel lvl seen cur next curBuf).capped = false) :
    ∀ p, PackedK.reachable ctx p → PackedKModel.checkInv ctx p = true := by
  induction fuel generalizing lvl seen cur next curBuf with
  | zero =>
    simp [bfsSeqK] at huncapped
  | succ fuel' ih =>
    unfold bfsSeqK at hsafe huncapped; dsimp only at hsafe huncapped
    by_cases hbad : (cur.size >= USize.size || cur.size % k != 0) = true
    · simp only [hbad, ↓reduceIte] at huncapped; contradiction
    · simp only [hbad] at hsafe huncapped
      have hcurSz : cur.size < USize.size := by
        have : ¬ (cur.size >= USize.size) := fun h => hbad (by simp [h])
        omega
      by_cases hempty : (cur.size / k == 0) = true
      · have hdiv0 : cur.size / k = 0 := beq_iff_eq.mp hempty
        have hreachIn : ∀ p, PackedK.reachable ctx p → p.words.size = k ∧ seen.contains p = true := by
          intro p hreach
          induction hreach with
          | init hpInit =>
            exact ⟨by rw [hkDef]; exact LawfulPackedKModel.init_words_size ctx _ hpInit,
                   hinv.init_cov _ hpInit⟩
          | @step p_prev p_next _ hstep ihR =>
            obtain ⟨hpsz, hpCt⟩ := ihR
            have hnotFr : ¬ InFrontier cur k p_prev := fun ⟨_, i, hi, _⟩ => by omega
            exact ⟨by rw [hkDef]; exact LawfulPackedKModel.step_words_size ctx p_prev p_next (by rw [← hkDef]; exact hpsz) hstep,
                   hinv.closed p_prev hpsz hpCt hnotFr p_next hstep⟩
        intro p hreach
        obtain ⟨hpsz, hpCt⟩ := hreachIn p hreach
        exact hinv.seen_inv p hpsz hpCt
      · simp only [hempty] at hsafe huncapped
        let stIn : SeqKState Ctx := {
          seen, next := next.shrink 0, ctx, kUS, maxStates,
          viol := false, violDeadlock := false, violWords := #[], hadSucc := true, capped := false
        }
        cases hpair : expandLevelSeqK cur k kUS (cur.size / k) 0 curBuf stIn with
        | mk res curBuf' =>
          dsimp only [stIn] at hpair
          rw [hpair] at hsafe huncapped
          dsimp only at hsafe huncapped
          have hpair0 : expandLevelSeqK cur k kUS (cur.size / k) (0 * k).toUSize curBuf stIn = (res, curBuf') := by
            have h0 : (0 * k).toUSize = 0 := by rw [Nat.zero_mul]; rfl
            rw [h0]; exact hpair
          have hresNoViol : res.viol = false := by
            cases h : res.viol
            · rfl
            · simp [h] at hsafe
          have hresNoCap : res.capped = false := by
            cases h : res.capped
            · rfl
            · simp [hresNoViol, h] at huncapped
          have hbufSz' : curBuf'.size = k := by
            have hgo : ∀ (r : Nat) (b : USize) (buf : Array Nat) (s : SeqKState Ctx),
                buf.size = k → (expandLevelSeqK cur k kUS r b buf s).2.size = k := by
              intro r
              induction r with
              | zero => intro _ buf _ h; exact h
              | succ r' ihr =>
                intro b buf s h
                unfold expandLevelSeqK; dsimp only
                by_cases hstop : (s.viol || s.capped) = true
                · simp only [hstop, ↓reduceIte]; exact h
                · simp only [hstop]
                  have hcs : (copySlice buf cur b kUS).size = k := by rw [copySlice_size, h]
                  generalize copySlice buf cur b kUS = b1 at hcs ⊢
                  generalize PackedKModel.checkTerm s.ctx ⟨b1⟩ = t1
                  generalize (if t1 = true then s else { s with hadSucc := false }) = s0
                  generalize PackedKModel.expand emitSeqK s0.ctx ⟨b1⟩ s0 = s1
                  by_cases hdl : (!t1 && !s1.viol && !s1.hadSucc) = true
                  · simp only [hdl, ↓reduceIte]; exact hcs
                  · simp only [hdl]; exact ihr _ _ _ hcs
            have h := hgo (cur.size / k) 0 curBuf stIn hbufSz
            dsimp only [stIn] at h
            rw [hpair] at h
            exact h
          have hnextShrinkMod : (next.shrink 0).size % k = 0 := by simp
          have ⟨hwf1, hsk1, hnm1, hseen1, hinv1, hnew1, hexp1⟩ :=
            expandLevelSeqK_spec cur k kUS (cur.size / k) 0 curBuf stIn seen
              hkDef hkPos hkU hkUS hcurSz hinv.cur_mod (by omega) hbufSz
              hinv.seen_wf hinv.seen_k hkUS hnextShrinkMod
              (fun _ _ hc => hc) hinv.seen_inv (fun _ _ hc => Or.inl hc)
              (fun i hi => by omega)
              (by rw [hpair0]; exact hresNoViol)
              (by rw [hpair0]; exact hresNoCap)
          rw [hpair0] at hwf1 hsk1 hnm1 hseen1 hinv1 hnew1 hexp1
          dsimp only at hwf1 hsk1 hnm1 hseen1 hinv1 hnew1 hexp1
          have hinvNext : BfsInv ctx k res.seen res.next := {
            seen_wf := hwf1
            seen_k := hsk1
            cur_mod := hnm1
            init_cov := fun p hp =>
              hseen1 p (by rw [hkDef]; exact LawfulPackedKModel.init_words_size ctx p hp) (hinv.init_cov p hp)
            seen_inv := hinv1
            closed := fun p hpsz hpCt hpNotFr p' hp' => by
              have hpOld : seen.contains p = true := by
                rcases hnew1 p hpsz hpCt with h0 | hfr
                · exact h0
                · exact absurd hfr hpNotFr
              by_cases hInCur : InFrontier cur k p
              · obtain ⟨_, i, hi, hpAt⟩ := hInCur
                have hEq : sliceState cur i k = p := sliceState_eq_of_words hpsz hpAt
                rw [← hEq] at hp'
                exact hexp1 i hi p' hp'
              · have hp'Sz : p'.words.size = k := by
                  rw [hkDef]
                  exact LawfulPackedKModel.step_words_size ctx p p' (by rw [← hkDef]; exact hpsz) hp'
                exact hseen1 p' hp'Sz (hinv.closed p hpsz hpOld hInCur p' hp')
          }
          simp only [hresNoViol, hresNoCap, Bool.false_eq_true, ↓reduceIte] at hsafe huncapped
          exact ih (lvl + 1) res.seen res.next cur curBuf' hbufSz' hinvNext hsafe huncapped

/-- **End-to-end BFS soundness theorem (strictly 3 axioms):**
    Whenever `runPackedKSeq` terminates with `safe = true` and `capped = false` (empty frontier),
    every packed state reachable from `initStates` under `expand` satisfies `checkInv`. -/
theorem runPackedKSeq_sound {Ctx : Type} [PackedKModel Ctx] [LawfulPackedKModel Ctx]
    (ctx : Ctx) (maxStates initPow2 maxLevels : Nat)
    (hsafe : (runPackedKSeq ctx maxStates initPow2 maxLevels).safe = true)
    (huncapped : (runPackedKSeq ctx maxStates initPow2 maxLevels).capped = false) :
    ∀ p, PackedK.reachable ctx p → PackedKModel.checkInv ctx p = true := by
  unfold runPackedKSeq at hsafe huncapped; dsimp only at hsafe huncapped
  generalize hkDef : max (PackedKModel.numWords (Ctx := Ctx)) 1 = k at hsafe huncapped
  have hkPos : k > 0 := by rw [← hkDef]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  by_cases hkBig : k >= USize.size
  · simp only [hkBig, ↓reduceIte] at huncapped; contradiction
  · simp only [hkBig, ↓reduceIte] at hsafe huncapped
    have hkU : k < USize.size := by omega
    generalize hseenDef : FlatPackedKSet.empty k initPow2 = seenInit at hsafe huncapped
    by_cases hkne : (seenInit.k != k) = true
    · simp only [hkne, ↓reduceIte] at huncapped; contradiction
    · simp only [hkne] at hsafe huncapped
      have hskInit : seenInit.k = k := by
        have : ¬ (seenInit.k != k) = true := hkne
        simpa [bne_iff_ne] using this
      let stInit : SeqKState Ctx := {
        seen := seenInit, next := Array.mkEmpty (1024 * k),
        ctx, kUS := k.toUSize, maxStates,
        viol := false, violDeadlock := false, violWords := #[],
        hadSucc := true, capped := false
      }
      generalize hst0Def : (PackedKModel.initStates ctx).foldl emitSeqK stInit = st0 at hsafe huncapped
      by_cases hv0 : st0.viol = true
      · simp only [hv0, ↓reduceIte] at hsafe; contradiction
      · by_cases hc0 : st0.capped = true
        · simp only [hv0, hc0, ↓reduceIte] at huncapped; contradiction
        · simp only [hv0, hc0] at hsafe huncapped
          have hst0NoViol : st0.viol = false := by cases h : st0.viol <;> simp_all
          have hst0NoCap : st0.capped = false := by cases h : st0.capped <;> simp_all
          have hst0Eq : st0 = (PackedKModel.initStates ctx).toList.foldl emitSeqK stInit := by
            rw [← hst0Def, Array.foldl_toList]
          have hseenWfInit : seenInit.WF := by
            rw [← hseenDef]; exact FlatPackedKSet.empty_wf k initPow2
          have ⟨hwf0, hsk0, _, hctx0, hnm0, hinitCov0, _, _, hnew0⟩ :=
            foldl_emitSeqK_spec (PackedKModel.initStates ctx).toList stInit k hkPos hkU
              hseenWfInit hskInit rfl (by simp [stInit])
              (fun p hp => by rw [← hkDef]; exact LawfulPackedKModel.init_words_size ctx p hp)
              (by rw [← hst0Eq]; exact hst0NoViol) (by rw [← hst0Eq]; exact hst0NoCap)
          rw [← hst0Eq] at hwf0 hsk0 hctx0 hnm0 hinitCov0 hnew0
          have hinv0 : BfsInv ctx k st0.seen st0.next := {
            seen_wf := hwf0
            seen_k := hsk0
            cur_mod := hnm0
            init_cov := hinitCov0
            seen_inv := fun p hpsz hpCt => by
              rcases hnew0 p hpsz hpCt with hempty | ⟨hinvP, _⟩
              · dsimp only [stInit] at hempty
                rw [← hseenDef, FlatPackedKSet.contains_empty] at hempty; contradiction
              · exact hinvP
            closed := fun p hpsz hpCt hpNotFr => by
              rcases hnew0 p hpsz hpCt with hempty | ⟨_, hfrP⟩
              · dsimp only [stInit] at hempty
                rw [← hseenDef, FlatPackedKSet.contains_empty] at hempty; contradiction
              · exact absurd hfrP hpNotFr
          }
          exact bfsSeqK_sound ctx k k.toUSize maxStates maxLevels 0 st0.seen st0.next
            (Array.mkEmpty (1024 * k)) (Array.replicate k 0) hkDef.symm hkPos hkU rfl
            (Array.size_replicate) hinv0 hsafe huncapped

end Soundness

/-! ## 8-Shard Parallel Packed BFS (`runPackedKPar`) & Adaptive IO Runner (`runPackedKIO`) -/

@[inline] def emitParK {Ctx : Type} [PackedKModel Ctx] (acc : Array (Array Nat)) (p : @& PackedK) :
    Array (Array Nat) :=
  let kUS := (max (PackedKModel.numWords (Ctx := Ctx)) 1).toUSize
  let dst := ((hashSlice p.words 0 kUS) &&& 7).toUSize
  if h : dst.toNat < acc.size then
    let b := acc.uget dst h
    let acc1 := acc.uset dst #[] h
    let b' := pushSlice b p.words 0 kUS
    acc1.uset dst b' (by simpa [acc1] using h)
  else acc

@[inline] def expandShardFrontierK {Ctx : Type} [PackedKModel Ctx]
    (ctx : @& Ctx) (myFrontier : @& Array Nat) (curBuf : Array Nat) :
    Array (Array Nat) × Array Nat × Bool × Array Nat :=
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  let kUS := k.toUSize
  let totalLen (bs : @& Array (Array Nat)) : Nat := bs.foldl (fun s b => s + b.size) 0
  let rec go (rem : Nat) (base : USize) (buf : Array Nat) (st : Array (Array Nat)) :
      Array (Array Nat) × Array Nat × Bool × Array Nat :=
    match rem with
    | 0 => (st, buf, false, #[])
    | rem' + 1 =>
      let buf := copySlice buf myFrontier base kUS
      if PackedKModel.checkTerm ctx ⟨buf⟩ then
        let st' := PackedKModel.expand (emitParK (Ctx := Ctx)) ctx ⟨buf⟩ st
        go rem' (base + kUS) buf st'
      else
        let prevLen := totalLen st
        let st' := PackedKModel.expand (emitParK (Ctx := Ctx)) ctx ⟨buf⟩ st
        if totalLen st' == prevLen then
          (st', buf, true, copySlice (Array.replicate k 0) myFrontier base kUS)
        else
          go rem' (base + kUS) buf st'
  go (myFrontier.size / k) 0 curBuf (mkBuckets8 (256 * k))

@[inline] def dedupShardIncomingK {Ctx : Type} [PackedKModel Ctx]
    (ctx : @& Ctx) (incoming : @& Array (Array Nat)) (myShard : FlatPackedKSet)
    (scratch : Array Nat) :
    FlatPackedKSet × Array Nat × Array Nat × Bool × Array Nat × Bool :=
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  let kUS := k.toUSize
  let rec goArr (arr : @& Array Nat) (rem : Nat) (base : USize)
      (sh : FlatPackedKSet) (nxt scr : Array Nat) :
      FlatPackedKSet × Array Nat × Array Nat × Bool × Array Nat × Bool :=
    match rem with
    | 0 => (sh, nxt, scr, false, #[], false)
    | rem' + 1 =>
      let h := hashSlice arr base kUS
      if sh.containsSliceH arr base h then
        goArr arr rem' (base + kUS) sh nxt scr
      else
        let (sh', added) := sh.insertSliceH arr base h
        if added then
          let scr' := copySlice scr arr base kUS
          if !PackedKModel.checkInv ctx ⟨scr'⟩ then
            (sh', nxt, scr', true, copySlice (Array.replicate k 0) arr base kUS, false)
          else
            goArr arr rem' (base + kUS) sh' (pushSlice nxt arr base kUS) scr'
        else
          (sh', nxt, scr, false, #[], true)
  let rec goTid (rem tid : Nat) (sh : FlatPackedKSet) (nxt scr : Array Nat) :
      FlatPackedKSet × Array Nat × Array Nat × Bool × Array Nat × Bool :=
    match rem with
    | 0 => (sh, nxt, scr, false, #[], false)
    | rem' + 1 =>
      if htid : tid < incoming.size then
        let arr := incoming[tid]
        let (sh', nxt', scr', v', vw', cap') := goArr arr (arr.size / k) 0 sh nxt scr
        if v' || cap' then (sh', nxt', scr', v', vw', cap')
        else goTid rem' (tid + 1) sh' nxt' scr'
      else (sh, nxt, scr, false, #[], false)
  goTid incoming.size 0 myShard (Array.mkEmpty (1024 * k)) scratch

structure WorkerKRefs where
  shard     : IO.Ref FlatPackedKSet
  frontier  : IO.Ref (Array Nat)
  buckets   : IO.Ref (Array (Array Nat))
  scratch   : IO.Ref (Array Nat)
  viol      : IO.Ref Bool
  violWords : IO.Ref (Array Nat)
  capped    : IO.Ref Bool

def sumWorkersSeen (workers : Array WorkerKRefs) : IO Nat := do
  let mut tot := 0
  for wk in workers do tot := tot + (← wk.shard.get).count
  return tot

/-- Unbounded `partial_fixpoint` 8-shard parallel BFS loop: NEVER returns `safe = true ∧ capped = false`
    unless the combined frontier across all 8 shards is provably empty (`totalFrontier == 0`). -/
def runPackedKParLoop {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (k : Nat) (maxStates : Nat)
    (workers : Array WorkerKRefs) (allBucketRefs : Array (IO.Ref (Array (Array Nat))))
    (shouldStop : IO Bool) (onProgress : Nat → Nat → Nat → IO Unit)
    (level : Nat) : IO PackedResult := do
  if ← shouldStop then
    return { states := ← sumWorkersSeen workers, safe := true, capped := true,
             levels := level, cancelled := true }
  let mut totalFrontier := 0
  let mut totalSeen := 0
  for wk in workers do
    totalFrontier := totalFrontier + (← wk.frontier.get).size
    totalSeen := totalSeen + (← wk.shard.get).count
  onProgress level totalSeen (totalFrontier / k)
  if totalFrontier == 0 then
    return { states := totalSeen, safe := true, capped := false, levels := level }
  if maxStates > 0 && totalSeen >= maxStates then
    return { states := totalSeen, safe := true, capped := true, levels := level }
  let expTasks ← workers.mapM fun wk =>
    IO.asTask (prio := .dedicated) do
      let myFrontier ← wk.frontier.swap #[]
      let curBuf ← wk.scratch.swap #[]
      let (bs, curBuf', dl, dlW) := expandShardFrontierK ctx myFrontier curBuf
      wk.scratch.set curBuf'; wk.buckets.set bs; wk.viol.set dl; wk.violWords.set dlW
  for t in expTasks do let _ ← IO.ofExcept (← IO.wait t)
  for wk in workers do
    if ← wk.viol.get then
      let vw ← wk.violWords.get
      return { states := ← sumWorkersSeen workers, safe := false, capped := false,
               levels := level, violKind := some .deadlock, violWords := vw }
  let dedupTasks ← workers.zipIdx.mapM fun (wk, s) =>
    IO.asTask (prio := .dedicated) do
      let incoming ← allBucketRefs.mapM fun bRef => return (← bRef.get).getD s #[]
      let myShard ← wk.shard.swap (FlatPackedKSet.empty k 1)
      let scr ← wk.scratch.swap #[]
      let (sh', nf, scr', v, vw, cap) := dedupShardIncomingK ctx incoming myShard scr
      wk.shard.set sh'; wk.frontier.set nf; wk.scratch.set scr'
      wk.viol.set v; wk.violWords.set vw; wk.capped.set cap
  for t in dedupTasks do let _ ← IO.ofExcept (← IO.wait t)
  for wk in workers do
    if ← wk.viol.get then
      let vw ← wk.violWords.get
      return { states := ← sumWorkersSeen workers, safe := false, capped := false,
               levels := level + 1, violKind := some .safety, violWords := vw }
  for wk in workers do
    if ← wk.capped.get then
      return { states := ← sumWorkersSeen workers, safe := true, capped := true,
               levels := level + 1 }
  runPackedKParLoop ctx k maxStates workers allBucketRefs shouldStop onProgress (level + 1)
partial_fixpoint

def mkWorkerKRefs (k initShardPow2 : Nat) : IO (Array WorkerKRefs) :=
  (Array.range 8).mapM fun _ => do
    pure {
      shard     := ← IO.mkRef (FlatPackedKSet.empty k initShardPow2)
      frontier  := ← IO.mkRef #[]
      buckets   := ← IO.mkRef #[]
      scratch   := ← IO.mkRef (Array.replicate k 0)
      viol      := ← IO.mkRef false
      violWords := ← IO.mkRef #[]
      capped    := ← IO.mkRef false : WorkerKRefs
    }

@[inline] def runPackedKPar {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initShardPow2 : Nat := 14)
    (cancelToken? : Option IO.CancelToken := none)
    (shouldStop : IO Bool := pure false)
    (onProgress : Nat → Nat → Nat → IO Unit := fun _ _ _ => pure ()) : IO PackedResult := do
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  if k >= USize.size then
    return { states := 0, safe := true, capped := true, levels := 0 }
  let kUS := k.toUSize
  let workers ← mkWorkerKRefs k initShardPow2
  for wk in workers do
    if (← wk.shard.get).k != k then
      return { states := 0, safe := true, capped := true, levels := 0 }
  let mut violation := false
  let mut violKind? : Option PackedViolationKind := none
  let mut violWords : Array Nat := #[]
  let mut initCapped := false
  for p in PackedKModel.initStates ctx do
    if !violation && !PackedKModel.checkInv ctx p then
      violation := true; violKind? := some .safety; violWords := p.words
    let h := hashSlice p.words 0 kUS
    let s := (h &&& 7).toNat
    if let some wk := workers[s]? then
      let sh ← wk.shard.swap (FlatPackedKSet.empty k 1)
      if sh.containsSliceH p.words 0 h then
        wk.shard.set sh
      else
        let (sh', added) := sh.insertSliceH p.words 0 h
        wk.shard.set sh'
        if added then
          let fr ← wk.frontier.swap #[]
          wk.frontier.set (pushSlice fr p.words 0 kUS)
        else
          initCapped := true
  if violation then
    return { states := ← sumWorkersSeen workers, safe := false, capped := false, levels := 0,
             violKind := violKind?, violWords }
  if initCapped then
    return { states := ← sumWorkersSeen workers, safe := true, capped := true, levels := 0 }
  let stopCheck : IO Bool := do
    if let some tk := cancelToken? then
      if ← tk.isSet then return true
    shouldStop
  let allBucketRefs := workers.map (·.buckets)
  runPackedKParLoop ctx k maxStates workers allBucketRefs stopCheck onProgress 0

/-- Promote an in-progress sequential BFS `(seen, cur)` to 8 parallel shards once the frontier
    reaches `pcfg.thresholdToParallel`. -/
def promoteSeqToPar {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (k : Nat) (kUS : USize) (maxStates level : Nat)
    (seen : FlatPackedKSet) (cur : Array Nat)
    (shouldStop : IO Bool) (onProgress : Nat → Nat → Nat → IO Unit) : IO PackedResult := do
  if k >= USize.size then
    return { states := seen.count, safe := true, capped := true, levels := level }
  let workers ← mkWorkerKRefs k 12
  for wk in workers do
    if (← wk.shard.get).k != k then
      return { states := seen.count, safe := true, capped := true, levels := level }
  let mut initCapped := false
  let numSlots := seen.mask.toNat + 1
  let mut scratch := Array.replicate k 0
  for slotIdx in [:numSlots] do
    let base : USize := (slotIdx * k).toUSize
    if h0 : base.toNat < seen.slots.size then
      let v0 := seen.slots.uget base h0
      if v0 != 0 then
        if h0s : 0 < scratch.size then
          scratch := scratch.uset 0 (v0 - 1) h0s
        for j in [1 : k] do
          let si := base + j.toUSize
          if hs : si.toNat < seen.slots.size then
            if hd : j.toUSize.toNat < scratch.size then
              scratch := scratch.uset j.toUSize (seen.slots.uget si hs) hd
        let h := hashSlice scratch 0 kUS
        let s := (h &&& 7).toNat
        if let some wk := workers[s]? then
          let sh ← wk.shard.swap (FlatPackedKSet.empty k 1)
          let (sh', added) := sh.insertSliceH scratch 0 h
          wk.shard.set sh'
          if !added && !sh.containsSliceH scratch 0 h then initCapped := true
  if initCapped then
    return { states := ← sumWorkersSeen workers, safe := true, capped := true, levels := level }
  let nCur := cur.size / k
  for i in [:nCur] do
    let base : USize := (i * k).toUSize
    let h := hashSlice cur base kUS
    let s := (h &&& 7).toNat
    if let some wk := workers[s]? then
      let fr ← wk.frontier.swap #[]
      wk.frontier.set (pushSlice fr cur base kUS)
  let allBucketRefs := workers.map (·.buckets)
  runPackedKParLoop ctx k maxStates workers allBucketRefs shouldStop onProgress level

/-- Adaptive unbounded `partial_fixpoint` IO BFS for `#model_check`:
    - Runs sequentially with zero thread spawning while the frontier is below `pcfg.thresholdToParallel`
      (or when `parallelCfg` is `none` / `numSubTasks ≤ 1`);
    - Promotes seamlessly to 8-shard parallel once `frontier ≥ thresholdToParallel`;
    - Honors `shouldStop` (`cancelToken`), `maxStates`, and `onProgress` at every BFS level;
    - NEVER returns `safe = true ∧ capped = false` unless the frontier is empty. -/
def runPackedKSeqIOLoop {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (k : Nat) (kUS : USize) (maxStates : Nat)
    (parThreshold? : Option Nat)
    (shouldStop : IO Bool) (onProgress : Nat → Nat → Nat → IO Unit)
    (lvl : Nat) (seen : FlatPackedKSet) (cur next curBuf : Array Nat) : IO PackedResult := do
  if ← shouldStop then
    return { states := seen.count, safe := true, capped := true, levels := lvl, cancelled := true }
  if cur.size >= USize.size || cur.size % k != 0 then
    return { states := seen.count, safe := true, capped := true, levels := lvl }
  let nStates := cur.size / k
  onProgress lvl seen.count nStates
  if nStates == 0 then
    return { states := seen.count, safe := true, capped := false, levels := lvl }
  if maxStates > 0 && seen.count >= maxStates then
    return { states := seen.count, safe := true, capped := true, levels := lvl }
  if let some thresh := parThreshold? then
    if nStates >= thresh then
      return ← promoteSeqToPar ctx k kUS maxStates lvl seen cur shouldStop onProgress
  let (res, curBuf') := expandLevelSeqK cur k kUS nStates 0 curBuf {
    seen, next := next.shrink 0, ctx, kUS, maxStates,
    viol := false, violDeadlock := false, violWords := #[], hadSucc := true, capped := false
  }
  if res.viol then
    return { states := res.seen.count, safe := false, capped := false,
             levels := if res.violDeadlock then lvl else lvl + 1,
             violKind := some (if res.violDeadlock then .deadlock else .safety),
             violWords := res.violWords }
  if res.capped then
    return { states := res.seen.count, safe := true, capped := true, levels := lvl + 1 }
  runPackedKSeqIOLoop ctx k kUS maxStates parThreshold? shouldStop onProgress
    (lvl + 1) res.seen res.next cur curBuf'
partial_fixpoint

@[inline] def runPackedKIO {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (maxStates : Nat := 0)
    (parallelCfg : Option Veil.ModelChecker.ParallelConfig := none)
    (shouldStop : IO Bool := pure false)
    (onProgress : Nat → Nat → Nat → IO Unit := fun _ _ _ => pure ()) : IO PackedResult := do
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  if k >= USize.size then
    return { states := 0, safe := true, capped := true, levels := 0 }
  let kUS := k.toUSize
  let seenInit := FlatPackedKSet.empty k 10
  if seenInit.k != k then
    return { states := 0, safe := true, capped := true, levels := 0 }
  let init := PackedKModel.initStates ctx
  let st0 := init.foldl emitSeqK {
    seen := seenInit
    next := Array.mkEmpty (256 * k)
    ctx, kUS, maxStates, viol := false, violDeadlock := false, violWords := #[],
    hadSucc := true, capped := false
  }
  if st0.viol then
    onProgress 0 st0.seen.count 0
    return { states := st0.seen.count, safe := false, capped := false, levels := 0,
             violKind := some .safety, violWords := st0.violWords }
  if st0.capped then
    onProgress 0 st0.seen.count (st0.next.size / k)
    return { states := st0.seen.count, safe := true, capped := true, levels := 0 }
  let parThreshold? : Option Nat := match parallelCfg with
    | some pcfg => if pcfg.numSubTasks > 1 then some pcfg.thresholdToParallel else none
    | none => none
  runPackedKSeqIOLoop ctx k kUS maxStates parThreshold? shouldStop onProgress 0
    st0.seen st0.next (Array.mkEmpty (256 * k)) (Array.replicate k 0)

/-! ## Violation-Only Shortest-Path Reconstruction (Zero Cost on SAFE Path) -/

structure TraceAcc where
  parent : Std.HashMap PackedK (Option PackedK)
  next   : Array PackedK
  src    : PackedK
  target : PackedK
  found  : Bool

@[inline] def emitTrace (acc : TraceAcc) (p : @& PackedK) : TraceAcc :=
  if acc.found || acc.parent.contains p then acc
  else
    let ⟨parent, next, src, target, _⟩ := acc
    let parent' := parent.insert p (some src)
    if p == target then
      { parent := parent', next, src, target, found := true }
    else
      { parent := parent', next := next.push p, src, target, found := false }

/-- Bounded BFS shortest-path reconstruction `#[p_0, ..., target]`. Called ONLY after a violation. -/
@[specialize] def reconstructPackedKPath {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (target : PackedK) (maxDepth : Nat) : Option (Array PackedK) :=
  let zeroP := PackedK.zero (PackedKModel.numWords (Ctx := Ctx))
  let init := PackedKModel.initStates ctx
  let (parent0, cur0, found0) := init.foldl
    (fun (parent, cur, found) w =>
      if found || parent.contains w then (parent, cur, found)
      else if w == target then (parent.insert w none, cur, true)
      else (parent.insert w none, cur.push w, false))
    (({} : Std.HashMap PackedK (Option PackedK)), Array.mkEmpty init.size, false)
  let backtrack (parent : Std.HashMap PackedK (Option PackedK)) : Array PackedK :=
    let rec go (fuel : Nat) (cur : PackedK) (rev : Array PackedK) : Array PackedK :=
      match fuel with
      | 0 => rev.reverse
      | fuel' + 1 =>
        match parent.get? cur with
        | some (some p) => go fuel' p (rev.push p)
        | _ => rev.reverse
    go (maxDepth + 1) target #[target]
  if found0 then some #[target]
  else
    let rec bfs (fuel : Nat) (parent : Std.HashMap PackedK (Option PackedK)) (cur : Array PackedK) :
        Option (Array PackedK) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if cur.isEmpty then none
        else
          let res := cur.foldl
            (fun acc w => if acc.found then acc else PackedKModel.expand emitTrace ctx w { acc with src := w })
            { parent, next := Array.mkEmpty 256, src := zeroP, target, found := false }
          if res.found then some (backtrack res.parent)
          else bfs fuel' res.parent res.next
    bfs maxDepth parent0 cur0

end Veil.ModelChecker.Packed

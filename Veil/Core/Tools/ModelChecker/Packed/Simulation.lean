module

public import Veil.Core.Tools.ModelChecker.TransitionSystem
public import Veil.Core.Tools.ModelChecker.Packed.Engine
public import Veil.Frontend.DSL.Action.Extract

/-!
# End-to-End Soundness & Refinement Theorem for Packed BFS (`PackedK`, all `K ≥ 1`)

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms (`propext`, `Classical.choice`, `Quot.sound`).
Connects `runPackedKSeq` directly to Veil's `RelationalTransitionSystem.reachable` and
`EnumerableTransitionSystem.reachable` via forward simulation (`PackedKRefinement`) and the
kernel-checked BFS invariant theorem `runPackedKSeq_sound`, together with reusable 3-axiom
`LawfulPackedKModel` and `VeilMultiExecM` forward-simulation combinators.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Forward simulation witness from a Veil `RelationalTransitionSystem` to a `PackedKModel`. -/
structure PackedKRefinement {ρ σ l Ctx : Type} [PackedKModel Ctx]
    (sys : Veil.RelationalTransitionSystem ρ σ l) (th : ρ) (ctx : Ctx) (inv : σ → Prop) where
  encode  : σ → PackedK
  init_ok : ∀ s, sys.init th s → encode s ∈ (PackedKModel.initStates ctx).toList
  step_ok : ∀ s s', sys.next th s s' →
    encode s' ∈ (PackedKModel.expand (fun acc x => acc.push x) ctx (encode s) #[]).toList
  inv_ok  : ∀ s, PackedKModel.checkInv ctx (encode s) = true → inv s

/-- Every reachable abstract state encodes to a reachable packed `K`-word state. -/
theorem PackedKRefinement.reachable_sound {ρ σ l Ctx : Type} [PackedKModel Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : PackedKRefinement sys th ctx inv) :
    ∀ s, sys.reachable th s → PackedK.reachable ctx (ref.encode s) := by
  intro s hreach
  induction hreach with
  | init s _ hinit => exact PackedK.reachable.init (ref.init_ok s hinit)
  | step s s' _ hnext ih => exact PackedK.reachable.step ih (ref.step_ok s s' hnext)

/-- **End-to-end safety theorem**: if `runPackedKSeq` terminates cleanly (`safe = true` and
    `capped = false`, i.e. empty frontier) on a lawful `PackedKModel` simulating `sys`, then
    every reachable abstract Veil state satisfies `inv`. -/
theorem PackedKRefinement.safety_of_packed {ρ σ l Ctx : Type}
    [PackedKModel Ctx] [LawfulPackedKModel Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : PackedKRefinement sys th ctx inv)
    (maxStates initPow2 maxLevels : Nat)
    (hsafe : (runPackedKSeq ctx maxStates initPow2 maxLevels).safe = true)
    (huncapped : (runPackedKSeq ctx maxStates initPow2 maxLevels).capped = false) :
    ∀ s, sys.reachable th s → inv s := by
  intro s hreach
  exact ref.inv_ok s (runPackedKSeq_sound ctx maxStates initPow2 maxLevels hsafe huncapped
    (ref.encode s) (ref.reachable_sound s hreach))

/-- **End-to-end safety theorem for Veil's `EnumerableTransitionSystem`**:
    combines `EnumerableTransitionSystem.reachable_equiv_relational` with
    `PackedKRefinement.safety_of_packed`. -/
theorem PackedKRefinement.safety_of_enumerable
    {ρ ρSet σ σSet ε l outcomeSet Ctx : Type}
    [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × Veil.ExecutionOutcome ε σ)]
    [Membership ρ ρSet] [Membership σ σSet] [Membership (l × Veil.ExecutionOutcome ε σ) outcomeSet]
    [PackedKModel Ctx] [LawfulPackedKModel Ctx]
    {th : ρ} {sys : Veil.EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th}
    {ctx : Ctx} {inv : σ → Prop}
    (ref : PackedKRefinement sys.toRelational th ctx inv)
    (maxStates initPow2 maxLevels : Nat)
    (hsafe : (runPackedKSeq ctx maxStates initPow2 maxLevels).safe = true)
    (huncapped : (runPackedKSeq ctx maxStates initPow2 maxLevels).capped = false) :
    ∀ s, sys.reachable s → inv s := by
  intro s hreach
  exact ref.safety_of_packed maxStates initPow2 maxLevels hsafe huncapped s
    ((Veil.EnumerableTransitionSystem.reachable_equiv_relational sys).mp hreach)

/-! ## Generic Congruence & `VeilMultiExecM` Forward-Simulation Combinators (Strictly 3 Axioms) -/

/-- A `VeilMultiExecM` result list contains a successful outcome `(a, s)` (for some pick log). -/
def HasOk {κ ε α σ : Type}
    (rs : List (List κ × DivM (Except ε α × σ))) (a : α) (s : σ) : Prop :=
  ∃ log, (log, DivM.res (Except.ok a, s)) ∈ rs

/-- Every successful post-state produced by `rs` has `words.size = K`. -/
def AllOkSize {κ ε α : Type} (K : Nat)
    (rs : List (List κ × DivM (Except ε α × PackedK))) : Prop :=
  ∀ a p', HasOk rs a p' → p'.words.size = K

/-- Forward simulation between two `VeilMultiExecM` result lists across `enc : σ₁ → σ₂`. -/
def SimRes {κ₁ κ₂ ε α σ₁ σ₂ : Type} (enc : σ₁ → σ₂)
    (rs₁ : List (List κ₁ × DivM (Except ε α × σ₁)))
    (rs₂ : List (List κ₂ × DivM (Except ε α × σ₂))) : Prop :=
  ∀ a s', HasOk rs₁ a s' → HasOk rs₂ a (enc s')

theorem forall_congr_eq {α : Sort u} {p q : α → Prop} (h : ∀ a, p a = q a) :
    (∀ a, p a) = (∀ a, q a) :=
  propext ⟨fun hp a => (h a) ▸ hp a, fun hq a => (h a) ▸ hq a⟩

theorem imp_congr_eq {p₁ p₂ q₁ q₂ : Prop} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (p₁ → q₁) = (p₂ → q₂) := by
  subst hp; subst hq; rfl

theorem apply_ite_eq {α : Sort u} {β : Sort v} (f : α → β) {c : Prop} [Decidable c] (t e : α) :
    (if c then f t else f e) = f (if c then t else e) := by
  by_cases h : c <;> simp [h]

theorem ite_words_size {K : Nat} {c : Prop} [Decidable c] {t e : PackedK}
    (ht : c → t.words.size = K) (he : ¬ c → e.words.size = K) :
    (if c then t else e).words.size = K := by
  by_cases h : c <;> simp [h, ht, he]

theorem dite_words_size {K : Nat} {c : Prop} [Decidable c] {t : c → PackedK} {e : ¬ c → PackedK}
    (ht : ∀ h, (t h).words.size = K) (he : ∀ h, (e h).words.size = K) :
    (if h : c then t h else e h).words.size = K := by
  by_cases h : c <;> simp [h, ht, he]

theorem decide_congr_eq {p q : Prop} [dp : Decidable p] [dq : Decidable q] (h : p = q) :
    @decide p dp = @decide q dq := by
  subst h; exact congrArg (@decide p) (Subsingleton.elim dp dq)

theorem ite_congr_eq {α : Sort u} {c1 c2 : Prop} [d1 : Decidable c1] [d2 : Decidable c2]
    {t1 t2 e1 e2 : α} (hc : c1 = c2) (ht : c1 → t1 = t2) (he : ¬ c1 → e1 = e2) :
    @ite α c1 d1 t1 e1 = @ite α c2 d2 t2 e2 := by
  subst hc
  have hd : d1 = d2 := Subsingleton.elim d1 d2
  subst hd
  by_cases h : c1
  · simp [h, ht h]
  · simp [h, he h]

theorem dite_congr_eq {α : Sort u} {c1 c2 : Prop} [d1 : Decidable c1] [d2 : Decidable c2]
    {t1 : c1 → α} {t2 : c2 → α} {e1 : ¬ c1 → α} {e2 : ¬ c2 → α}
    (hc : c1 = c2) (ht : ∀ h1 : c1, t1 h1 = t2 (hc ▸ h1)) (he : ∀ h1 : ¬ c1, e1 h1 = e2 (hc ▸ h1)) :
    @dite α c1 d1 t1 e1 = @dite α c2 d2 t2 e2 := by
  subst hc
  have hd : d1 = d2 := Subsingleton.elim d1 d2
  subst hd
  by_cases h : c1
  · simp [h, ht h]
  · simp [h, he h]

theorem mem_findOfCandidates_of_imp {κ τ : Type} {p₁ p₂ : τ → Prop}
    [ec₁ : MultiExtractor.ExtCandidates MultiExtractor.Candidates κ p₁]
    [ec₂ : MultiExtractor.ExtCandidates MultiExtractor.Candidates κ p₂]
    (h : ∀ x, p₁ x → p₂ x) (x : τ) :
    x ∈ MultiExtractor.findOfCandidates κ p₁ ec₁ () →
    x ∈ MultiExtractor.findOfCandidates κ p₂ ec₂ () := by
  intro hx
  exact (ec₂.core.find_iff x).mpr (h x ((ec₁.core.find_iff x).mp hx))

/-! ### Bridging `foldMultiExec` / `transitionsOfLabelsRev` / `extractValidStates` / `PackedKModel` -/

private theorem foldlIdx_ignore_idx {α β : Type} (f : α → β → α) (l : List β) (init : α) (start : Nat) :
    l.foldlIdx (fun _ a b => f a b) init start = l.foldl f init := by
  induction l generalizing init start with
  | nil => rfl
  | cons x xs ih => exact ih (f init x) (start + 1)

private theorem foldl_push_toList {α : Type} (l : List α) (acc : Array α) :
    (l.foldl Array.push acc).toList = acc.toList ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons]

private theorem mem_prependResults_iff {κ κᵣ σ : Type} (l : κ)
    (rs : List (List κᵣ × DivM (Except Int Unit × σ))) (acc : Veil.Transitions κ Int σ)
    (lbl : κ) (s' : σ) :
    (lbl, s') ∈ (Veil.Extract.transitionsOfLabelsRev.prependResults (fun l _ => l) l rs acc).successes ↔
      (lbl, s') ∈ acc.successes ∨ (lbl = l ∧ HasOk rs () s') := by
  induction rs with
  | nil =>
    simp [Veil.Extract.transitionsOfLabelsRev.prependResults, HasOk]
  | cons hd tl ih =>
    rcases hd with ⟨log, r⟩
    rcases r with ⟨e | u, s⟩ | _
    · simp only [Veil.Extract.transitionsOfLabelsRev.prependResults,
        Veil.Extract.transitionsOfLabelsRev.prependResult, ih, HasOk, List.mem_cons]
      constructor
      · rintro (h | ⟨rfl, lg, hmem⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, lg, Or.inr hmem⟩
      · rintro (h | ⟨rfl, lg, heq | hmem⟩)
        · exact Or.inl h
        · cases heq
        · exact Or.inr ⟨rfl, lg, hmem⟩
    · cases u
      simp only [Veil.Extract.transitionsOfLabelsRev.prependResults,
        Veil.Extract.transitionsOfLabelsRev.prependResult, List.mem_cons, ih, HasOk]
      constructor
      · rintro (heq | h | ⟨rfl, lg, hmem⟩)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact Or.inr ⟨rfl, log, Or.inl rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨rfl, lg, Or.inr hmem⟩
      · rintro (h | ⟨rfl, lg, heq | hmem⟩)
        · exact Or.inr (Or.inl h)
        · cases heq; exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, lg, hmem⟩)
    · simp only [Veil.Extract.transitionsOfLabelsRev.prependResults,
        Veil.Extract.transitionsOfLabelsRev.prependResult, ih, HasOk, List.mem_cons]
      constructor
      · rintro (h | ⟨rfl, lg, hmem⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, lg, Or.inr hmem⟩
      · rintro (h | ⟨rfl, lg, heq | hmem⟩)
        · exact Or.inl h
        · cases heq
        · exact Or.inr ⟨rfl, lg, hmem⟩

theorem mem_transitionsOfLabelsRev_success_iff {κ κᵣ ρ σ : Type}
    (next : κ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (ls : List κ) (acc : Veil.Transitions κ Int σ) (lbl : κ) (s' : σ) :
    (lbl, s') ∈ (Veil.Extract.transitionsOfLabelsRev next (fun l _ => l) rd st ls acc).successes ↔
      (lbl, s') ∈ acc.successes ∨ (lbl ∈ ls ∧ HasOk (next lbl rd st) () s') := by
  induction ls generalizing acc with
  | nil => simp [Veil.Extract.transitionsOfLabelsRev]
  | cons l ls ih =>
    unfold Veil.Extract.transitionsOfLabelsRev
    cases h : next l rd st with
    | nil =>
      simp only [ih, List.mem_cons]
      constructor
      · rintro (hacc | ⟨hmem, hok⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨Or.inr hmem, hok⟩
      · rintro (hacc | ⟨rfl | hmem, hok⟩)
        · exact Or.inl hacc
        · rcases hok with ⟨_, hnil⟩; rw [h] at hnil; cases hnil
        · exact Or.inr ⟨hmem, hok⟩
    | cons hd tl =>
      rcases hd with ⟨log, r⟩
      cases tl with
      | nil =>
        dsimp only
        rw [ih]
        rcases r with ⟨e | u, s⟩ | _
        · simp only [Veil.Extract.transitionsOfLabelsRev.prependResult, List.mem_cons]
          constructor
          · rintro (hacc | ⟨hmem, hok⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨Or.inr hmem, hok⟩
          · rintro (hacc | ⟨rfl | hmem, hok⟩)
            · exact Or.inl hacc
            · rcases hok with ⟨_, hmem'⟩; rw [h] at hmem'; simp at hmem'
            · exact Or.inr ⟨hmem, hok⟩
        · cases u
          simp only [Veil.Extract.transitionsOfLabelsRev.prependResult, List.mem_cons]
          constructor
          · rintro ((heq | hacc) | ⟨hmem, hok⟩)
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact Or.inr ⟨Or.inl rfl, log, by rw [h]; exact List.mem_cons_self⟩
            · exact Or.inl hacc
            · exact Or.inr ⟨Or.inr hmem, hok⟩
          · rintro (hacc | ⟨rfl | hmem, hok⟩)
            · exact Or.inl (Or.inr hacc)
            · rcases hok with ⟨lg, hmem'⟩
              rw [h] at hmem'
              simp only [List.mem_singleton, Prod.mk.injEq, DivM.res.injEq] at hmem'
              rcases hmem' with ⟨_, _, rfl⟩
              exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hmem, hok⟩
        · simp only [Veil.Extract.transitionsOfLabelsRev.prependResult, List.mem_cons]
          constructor
          · rintro (hacc | ⟨hmem, hok⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨Or.inr hmem, hok⟩
          · rintro (hacc | ⟨rfl | hmem, hok⟩)
            · exact Or.inl hacc
            · rcases hok with ⟨_, hmem'⟩; rw [h] at hmem'; simp at hmem'
            · exact Or.inr ⟨hmem, hok⟩
      | cons hd2 tl2 =>
        dsimp only
        rw [ih, mem_prependResults_iff]
        simp only [List.mem_cons]
        constructor
        · rintro ((hacc | ⟨rfl, hok⟩) | ⟨hmem, hok⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inl rfl, by rw [h]; exact hok⟩
          · exact Or.inr ⟨Or.inr hmem, hok⟩
        · rintro (hacc | ⟨rfl | hmem, hok⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr ⟨rfl, by rw [← h]; exact hok⟩)
          · exact Or.inr ⟨hmem, hok⟩

theorem mem_extractValidStates_filterMap_iff {κ ρ σ : Type}
    (exec : Veil.VeilMultiExecM κ Int ρ σ Unit) (rd : ρ) (st s' : σ) :
    s' ∈ (Veil.Extract.extractValidStates exec rd st).filterMap id ↔
      HasOk (exec rd st) () s' := by
  unfold Veil.Extract.extractValidStates Veil.Extract.getAllPostStates HasOk
  simp only [List.mem_filterMap, List.mem_map, id_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨log, r⟩, hmem, rfl⟩, rfl⟩, hget⟩
    rcases r with ⟨e | u, s⟩ | _
    · simp [Veil.Extract.getPostState, Veil.Extract.getExecutionResult, Veil.ExecutionResult.toPostState] at hget
    · cases u
      simp [Veil.Extract.getPostState, Veil.Extract.getExecutionResult, Veil.ExecutionResult.toPostState] at hget
      subst hget
      exact ⟨log, hmem⟩
    · simp [Veil.Extract.getPostState, Veil.Extract.getExecutionResult, Veil.ExecutionResult.toPostState] at hget
  · rintro ⟨log, hmem⟩
    exact ⟨some s', ⟨DivM.res (Except.ok (), s'), ⟨(log, DivM.res (Except.ok (), s')), hmem, rfl⟩, rfl⟩, rfl⟩

theorem packedExpand_eq_transitions_foldl {Ctx ActLabel Theory α : Type}
    (getTh : Ctx → Theory) (getLabels : Ctx → Array ActLabel)
    (nextExtracted : ActLabel → Veil.VeilMultiExecM Veil.Choice Int Theory PackedK Unit)
    (nextFold : {α β : Type} → ActLabel → Theory → PackedK → Veil.Extract.FoldAcc α β →
      (Nat → α → ActLabel → PackedK → α) →
      (β → Veil.FailedTransition ActLabel Int PackedK → β) → Veil.Extract.FoldAcc α β)
    (hfold : ∀ {α β : Type} (l : ActLabel) (rd : Theory) (st : PackedK) (acc : Veil.Extract.FoldAcc α β)
      (onS : Nat → α → ActLabel → PackedK → α)
      (onF : β → Veil.FailedTransition ActLabel Int PackedK → β),
      nextFold l rd st acc onS onF = Veil.Extract.foldMultiExec (nextExtracted l rd st) l acc onS onF)
    (emit : α → PackedK → α) (ctx : Ctx) (p : PackedK) (acc : α) :
    ((getLabels ctx).foldl (fun facc l =>
        nextFold l (getTh ctx) p facc (fun _ a _ p' => emit a p') (fun u _ => u))
      (Veil.Extract.FoldAcc.mk 0 acc ())).accS =
    ((Veil.Extract.transitionsOfLabelsRev nextExtracted (fun l _ => l) (getTh ctx) p
        (getLabels ctx).toList.reverse ⟨[], []⟩).successes.map Prod.snd).foldl emit acc := by
  have hEq := Veil.Extract.foldTransitionsOfLabelsArray_eq nextExtracted nextFold
    (fun l rd st acc onS onF => hfold l rd st acc onS onF)
    (getTh ctx) p (getLabels ctx).toList acc (fun _ a _ p' => emit a p') () (fun u _ => u)
  have h1 := congrArg (fun x => x.2.1) hEq
  dsimp only [Veil.Extract.foldTransitionsOfLabelsArray] at h1
  rw [Array.toArray_toList] at h1
  rw [h1, foldlIdx_ignore_idx (fun a (x : ActLabel × PackedK) => emit a x.2), List.foldl_map]

theorem packedExpand_eq_foldl {Ctx ActLabel Theory α : Type}
    (getTh : Ctx → Theory) (getLabels : Ctx → Array ActLabel)
    (nextExtracted : ActLabel → Veil.VeilMultiExecM Veil.Choice Int Theory PackedK Unit)
    (nextFold : {α β : Type} → ActLabel → Theory → PackedK → Veil.Extract.FoldAcc α β →
      (Nat → α → ActLabel → PackedK → α) →
      (β → Veil.FailedTransition ActLabel Int PackedK → β) → Veil.Extract.FoldAcc α β)
    (hfold : ∀ {α β : Type} (l : ActLabel) (rd : Theory) (st : PackedK) (acc : Veil.Extract.FoldAcc α β)
      (onS : Nat → α → ActLabel → PackedK → α)
      (onF : β → Veil.FailedTransition ActLabel Int PackedK → β),
      nextFold l rd st acc onS onF = Veil.Extract.foldMultiExec (nextExtracted l rd st) l acc onS onF)
    (emit : α → PackedK → α) (ctx : Ctx) (p : PackedK) (acc : α) :
    ((getLabels ctx).foldl (fun facc l =>
        nextFold l (getTh ctx) p facc (fun _ a _ p' => emit a p') (fun u _ => u))
      (Veil.Extract.FoldAcc.mk 0 acc ())).accS =
    ((getLabels ctx).foldl (fun facc l =>
        nextFold l (getTh ctx) p facc (fun _ a _ p' => a.push p') (fun u _ => u))
      (Veil.Extract.FoldAcc.mk 0 #[] ())).accS.foldl emit acc := by
  rw [packedExpand_eq_transitions_foldl getTh getLabels nextExtracted nextFold hfold emit ctx p acc,
      ← Array.foldl_toList,
      packedExpand_eq_transitions_foldl getTh getLabels nextExtracted nextFold hfold Array.push ctx p #[],
      foldl_push_toList]
  simp

theorem mem_packedExpand_push_iff {Ctx ActLabel Theory : Type}
    (getTh : Ctx → Theory) (getLabels : Ctx → Array ActLabel)
    (nextExtracted : ActLabel → Veil.VeilMultiExecM Veil.Choice Int Theory PackedK Unit)
    (nextFold : {α β : Type} → ActLabel → Theory → PackedK → Veil.Extract.FoldAcc α β →
      (Nat → α → ActLabel → PackedK → α) →
      (β → Veil.FailedTransition ActLabel Int PackedK → β) → Veil.Extract.FoldAcc α β)
    (hfold : ∀ {α β : Type} (l : ActLabel) (rd : Theory) (st : PackedK) (acc : Veil.Extract.FoldAcc α β)
      (onS : Nat → α → ActLabel → PackedK → α)
      (onF : β → Veil.FailedTransition ActLabel Int PackedK → β),
      nextFold l rd st acc onS onF = Veil.Extract.foldMultiExec (nextExtracted l rd st) l acc onS onF)
    (ctx : Ctx) (p p' : PackedK) :
    p' ∈ ((getLabels ctx).foldl (fun facc l =>
        nextFold l (getTh ctx) p facc (fun _ a _ p' => a.push p') (fun u _ => u))
      (Veil.Extract.FoldAcc.mk 0 #[] ())).accS.toList ↔
    ∃ l ∈ (getLabels ctx).toList, HasOk (nextExtracted l (getTh ctx) p) () p' := by
  rw [packedExpand_eq_transitions_foldl getTh getLabels nextExtracted nextFold hfold Array.push ctx p #[],
      foldl_push_toList]
  simp only [List.nil_append, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨l, _, hmem, rfl⟩
    rw [mem_transitionsOfLabelsRev_success_iff] at hmem
    rcases hmem with hnil | ⟨hl, hok⟩
    · cases hnil
    · exact ⟨l, List.mem_reverse.mp hl, hok⟩
  · rintro ⟨l, hl, hok⟩
    refine ⟨l, p', ?_, rfl⟩
    rw [mem_transitionsOfLabelsRev_success_iff]
    exact Or.inr ⟨List.mem_reverse.mpr hl, hok⟩

/-! ### `HasOk` Lemmas for `VeilMultiExecM` -/

theorem hasOk_prependAll_iff {κ ε α σ : Type} (l : List κ)
    (rs : List (List κ × DivM (Except ε α × σ))) (a : α) (s' : σ) :
    HasOk (PeDivM.prependAll l rs) a s' ↔ HasOk rs a s' := by
  rw [PeDivM.prependAll_eq]
  unfold HasOk
  simp only [List.mem_map]
  constructor
  · rintro ⟨lg, ⟨lg0, r⟩, hmem, heq⟩
    rcases Prod.mk.inj heq with ⟨_, hr⟩
    subst hr; exact ⟨lg0, hmem⟩
  · rintro ⟨lg0, hmem⟩
    exact ⟨l ++ lg0, (lg0, DivM.res (Except.ok a, s')), hmem, rfl⟩

theorem hasOk_log_bind_iff {κ ε ρ σ α : Type} [sw : Veil.LogSwitch]
    (w : κ) (k : PUnit → Veil.VeilMultiExecM κ ε ρ σ α) (rd : ρ) (st : σ) (a : α) (s' : σ) :
    HasOk (((MonadPersistentLog.log w : Veil.VeilMultiExecM κ ε ρ σ PUnit) >>= k) rd st) a s' ↔
      HasOk (k PUnit.unit rd st) a s' := by
  change HasOk (if Loom.LogMonoid.isEmpty (if sw.enabled then [w] else [])
    then k PUnit.unit rd st
    else PeDivM.prependAll (if sw.enabled then [w] else []) (k PUnit.unit rd st)) a s' ↔ _
  by_cases h : Loom.LogMonoid.isEmpty (if sw.enabled then [w] else []) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hasOk_prependAll_iff _ _ a s'

theorem hasOk_opMap_iff {κ ε ρ σ τ α : Type}
    (xs : List τ) (f : τ → Veil.VeilMultiExecM κ ε ρ σ α) (rd : ρ) (st : σ) (a : α) (s' : σ) :
    HasOk (MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κ ε ρ σ) xs f rd st) a s' ↔
      ∃ x ∈ xs, HasOk (f x rd st) a s' := by
  change (∃ log, (log, DivM.res (Except.ok a, s')) ∈ xs.flatMap fun x => f x rd st) ↔ _
  simp only [List.mem_flatMap, HasOk]
  exact ⟨fun ⟨log, x, hx, hmem⟩ => ⟨x, hx, log, hmem⟩, fun ⟨x, hx, log, hmem⟩ => ⟨log, x, hx, hmem⟩⟩

theorem hasOk_bind_iff {κ ε ρ σ α β : Type}
    (m : Veil.VeilMultiExecM κ ε ρ σ α) (k : α → Veil.VeilMultiExecM κ ε ρ σ β)
    (rd : ρ) (st : σ) (b : β) (s' : σ) :
    HasOk ((m >>= k) rd st) b s' ↔
      ∃ a s₁, HasOk (m rd st) a s₁ ∧ HasOk (k a rd s₁) b s' := by
  have hbind : ((m >>= k) rd st) =
      (m rd st).flatMap fun x =>
        match x.2 with
        | .res (.ok a, s₁) =>
          if Loom.LogMonoid.isEmpty x.1 then k a rd s₁ else PeDivM.prependAll x.1 (k a rd s₁)
        | .res (.error e, s₁) => [(x.1, .res (.error e, s₁))]
        | .div => [(x.1, .div)] := by
    change Bind.bind (m := TsilT (PeDivM (List κ))) (m rd st) _ = _
    rw [TsilTCore.bind_eq_flatMap]
    congr 1; funext ⟨l, r⟩
    rcases r with ⟨e | a, s₁⟩ | _
    · rw [PeDivM.tsilTCore_op_res]
      simp [ExceptT.bindCont, StateT.pure, pure, PeDivM.prepend]
    · rfl
    · rfl
  rw [hbind]
  constructor
  · rintro ⟨log, hmem⟩
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨⟨l, r⟩, hmr, hkr⟩
    rcases r with ⟨e | a, s₁⟩ | _
    · simp at hkr
    · dsimp only at hkr
      have hokK : HasOk (k a rd s₁) b s' := by
        split at hkr
        · exact ⟨log, hkr⟩
        · exact (hasOk_prependAll_iff l (k a rd s₁) b s').mp ⟨log, hkr⟩
      exact ⟨a, s₁, ⟨l, hmr⟩, hokK⟩
    · simp at hkr
  · rintro ⟨a, s₁, ⟨l, hmr⟩, hokK⟩
    by_cases hemp : Loom.LogMonoid.isEmpty l = true
    · rcases hokK with ⟨logK, hmemK⟩
      refine ⟨logK, List.mem_flatMap.mpr ⟨(l, .res (.ok a, s₁)), hmr, ?_⟩⟩
      simp [hemp, hmemK]
    · have hprep := (hasOk_prependAll_iff l (k a rd s₁) b s').mpr hokK
      rcases hprep with ⟨logP, hmemP⟩
      refine ⟨logP, List.mem_flatMap.mpr ⟨(l, .res (.ok a, s₁)), hmr, ?_⟩⟩
      simp [hemp, hmemP]

/-! ### Single-Sided `HasOkEq` Normalization Combinators -/

/-- Two `VeilMultiExecM` result lists have the same successful `(value, post-state)` pairs
    (ignoring pick logs). Every `AllOkSize` and `SimRes` normalization factors through `HasOkEq`. -/
def HasOkEq {κ ε α σ : Type} (rs₁ rs₂ : List (List κ × DivM (Except ε α × σ))) : Prop :=
  ∀ a s', HasOk rs₁ a s' ↔ HasOk rs₂ a s'

theorem HasOkEq.refl {κ ε α σ : Type} (rs : List (List κ × DivM (Except ε α × σ))) :
    HasOkEq rs rs :=
  fun _ _ => Iff.rfl

theorem getFrom_refl {σ : Type} (s : σ) :
    @IsSubStateOf.getFrom σ σ (@instIsSubStateOfRefl σ) s = s := rfl

theorem setIn_refl {σ : Type} (x s : σ) :
    @IsSubStateOf.setIn σ σ (@instIsSubStateOfRefl σ) x s = x := rfl

theorem readFrom_refl {ρ : Type} (r : ρ) :
    @IsSubReaderOf.readFrom ρ ρ (@instIsSubReaderOfRefl ρ) r = r := rfl

theorem hasOkEq_empty {κ ε ρ σ α : Type} {rd : ρ} {st : σ} :
    HasOkEq ((liftM (Veil.Extract.TsilT.empty : TsilT (PeDivM (List κ)) α) :
      Veil.VeilMultiExecM κ ε ρ σ α) rd st) [] := by
  intro _ _; constructor <;> rintro ⟨_, h⟩ <;> cases h

theorem hasOkEq_getThen {κ ε ρ σ τ α : Type} [IsSubStateOf τ σ]
    {k : τ → Veil.VeilMultiExecM κ ε ρ σ α} {rd : ρ} {st : σ} {t : τ}
    (ht : getFrom st = t) :
    HasOkEq (Veil.Extract.VeilMultiExecM.getThen k rd st) (k t rd st) := by
  change HasOkEq (k (getFrom st) rd st) (k t rd st)
  rw [ht]; exact HasOkEq.refl _

theorem hasOkEq_readThen {κ ε ρ ρ₀ σ α : Type} [IsSubReaderOf ρ₀ ρ]
    {k : ρ₀ → Veil.VeilMultiExecM κ ε ρ σ α} {rd : ρ} {st : σ} {r : ρ₀}
    (hr : readFrom rd = r) :
    HasOkEq (Veil.Extract.VeilMultiExecM.readThen k rd st) (k r rd st) := by
  change HasOkEq (k (readFrom rd) rd st) (k r rd st)
  rw [hr]; exact HasOkEq.refl _

theorem hasOkEq_modifyGetThen {κ ε ρ σ τ α β : Type} [IsSubStateOf τ σ]
    {f : τ → α × τ} {k : α → Veil.VeilMultiExecM κ ε ρ σ β} {rd : ρ} {st : σ}
    {t : τ} {a : α} {x' : τ} {st' : σ}
    (ht : getFrom st = t) (hf : f t = (a, x')) (hset : setIn x' st = st') :
    HasOkEq (Veil.Extract.VeilMultiExecM.modifyGetThen f k rd st) (k a rd st') := by
  change HasOkEq (match f (getFrom st) with | (a, x') => k a rd (setIn x' st)) (k a rd st')
  rw [ht, hf]; dsimp only; rw [hset]; exact HasOkEq.refl _

theorem hasOkEq_go_get {κ ρ σ τ : Type} {m : Veil.Mode} [IsSubStateOf τ σ]
    {rd : ρ} {st : σ} {t : τ} (ht : getFrom st = t) :
    HasOkEq ((MonadFlatMapGo.go (m := Veil.VeilExecM m ρ σ)
        (n := Veil.VeilMultiExecM κ Int ρ σ) (MonadState.get (σ := τ))) rd st)
      ((pure t : Veil.VeilMultiExecM κ Int ρ σ τ) rd st) := by
  subst ht; exact HasOkEq.refl _

theorem hasOkEq_go_read {κ ρ ρ₀ σ : Type} {m : Veil.Mode} [IsSubReaderOf ρ₀ ρ]
    {rd : ρ} {st : σ} {r : ρ₀} (hr : readFrom rd = r) :
    HasOkEq ((MonadFlatMapGo.go (m := Veil.VeilExecM m ρ σ)
        (n := Veil.VeilMultiExecM κ Int ρ σ) (MonadReader.read (ρ := ρ₀))) rd st)
      ((pure r : Veil.VeilMultiExecM κ Int ρ σ ρ₀) rd st) := by
  subst hr; exact HasOkEq.refl _

theorem hasOkEq_go_modifyGet {κ ρ σ τ α : Type} {m : Veil.Mode} [IsSubStateOf τ σ]
    {f : τ → α × τ} {rd : ρ} {st : σ} {t : τ} {a : α} {x' : τ} {st' : σ}
    (ht : getFrom st = t) (hf : f t = (a, x')) (hset : setIn x' st = st') :
    HasOkEq ((MonadFlatMapGo.go (m := Veil.VeilExecM m ρ σ)
        (n := Veil.VeilMultiExecM κ Int ρ σ) (MonadState.modifyGet f)) rd st)
      ((pure a : Veil.VeilMultiExecM κ Int ρ σ α) rd st') := by
  intro a' s'
  change HasOk [([], DivM.res (Except.ok (f (getFrom st)).1, setIn (f (getFrom st)).2 st))] a' s' ↔
    HasOk [([], DivM.res (Except.ok a, st'))] a' s'
  rw [ht, hf, hset]

theorem hasOkEq_ite_app {κ ε ρ σ α : Type} {c : Prop} [Decidable c]
    {t e : Veil.VeilMultiExecM κ ε ρ σ α} {rd : ρ} {st : σ} :
    HasOkEq ((if c then t else e) rd st) (if c then t rd st else e rd st) := by
  by_cases hc : c <;> simp [hc, HasOkEq.refl]

theorem hasOkEq_dite_app {κ ε ρ σ α : Type} {c : Prop} [Decidable c]
    {t : c → Veil.VeilMultiExecM κ ε ρ σ α} {e : ¬ c → Veil.VeilMultiExecM κ ε ρ σ α}
    {rd : ρ} {st : σ} :
    HasOkEq ((if h : c then t h else e h) rd st) (if h : c then t h rd st else e h rd st) := by
  by_cases hc : c <;> simp [hc, HasOkEq.refl]

theorem hasOkEq_bind_left {κ ε ρ σ α β : Type}
    {m₁ m₂ : Veil.VeilMultiExecM κ ε ρ σ α} {k : α → Veil.VeilMultiExecM κ ε ρ σ β}
    {rd : ρ} {st₁ st₂ : σ}
    (hm : HasOkEq (m₁ rd st₁) (m₂ rd st₂)) :
    HasOkEq ((m₁ >>= k) rd st₁) ((m₂ >>= k) rd st₂) := by
  intro b s'
  rw [hasOk_bind_iff, hasOk_bind_iff]
  exact ⟨fun ⟨a, s₁, h1, h2⟩ => ⟨a, s₁, (hm a s₁).mp h1, h2⟩,
         fun ⟨a, s₁, h1, h2⟩ => ⟨a, s₁, (hm a s₁).mpr h1, h2⟩⟩

theorem hasOkEq_pure_bind {κ ε ρ σ α β : Type}
    {x : α} {k : α → Veil.VeilMultiExecM κ ε ρ σ β} {rd : ρ} {st : σ} :
    HasOkEq (((pure x : Veil.VeilMultiExecM κ ε ρ σ α) >>= k) rd st) (k x rd st) :=
  HasOkEq.refl _

theorem hasOkEq_empty_bind {κ ε ρ σ α β : Type}
    {k : α → Veil.VeilMultiExecM κ ε ρ σ β} {rd : ρ} {st : σ} :
    HasOkEq (((liftM (Veil.Extract.TsilT.empty : TsilT (PeDivM (List κ)) α) :
      Veil.VeilMultiExecM κ ε ρ σ α) >>= k) rd st) [] := by
  intro _ _; constructor <;> rintro ⟨_, h⟩ <;> cases h

theorem hasOkEq_log_bind {κ ε ρ σ α : Type} [Veil.LogSwitch]
    {w : κ} {k : PUnit → Veil.VeilMultiExecM κ ε ρ σ α} {rd : ρ} {st : σ} :
    HasOkEq (((MonadPersistentLog.log w : Veil.VeilMultiExecM κ ε ρ σ PUnit) >>= k) rd st)
      (k PUnit.unit rd st) :=
  hasOk_log_bind_iff w k rd st

theorem hasOkEq_bind_assoc {κ ε ρ σ α₁ α₂ β : Type}
    {m : Veil.VeilMultiExecM κ ε ρ σ α₁}
    {f : α₁ → Veil.VeilMultiExecM κ ε ρ σ α₂}
    {g : α₂ → Veil.VeilMultiExecM κ ε ρ σ β} {rd : ρ} {st : σ} :
    HasOkEq (((m >>= f) >>= g) rd st) ((m >>= fun x => f x >>= g) rd st) := by
  rw [bind_assoc]; exact HasOkEq.refl _

theorem hasOkEq_opMap_bind {κ ε ρ σ τ γ α : Type}
    {xs : List τ} {f : τ → Veil.VeilMultiExecM κ ε ρ σ γ}
    {k : γ → Veil.VeilMultiExecM κ ε ρ σ α} {rd : ρ} {st : σ} :
    HasOkEq (((MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κ ε ρ σ) xs f) >>= k) rd st)
      (MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κ ε ρ σ) xs (fun x => f x >>= k) rd st) := by
  have hdist : ((MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κ ε ρ σ) xs f) >>= k) =
      MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κ ε ρ σ) xs (fun x => f x >>= k) := by
    rw [MonadFlatMap'.opMap_eq, MonadFlatMap'.opMap_eq, ← MonadFlatMap'BindDistributive.bind_distrib, List.map_map]
    rfl
  rw [hdist]; exact HasOkEq.refl _

theorem hasOkEq_ite_bind {κ ε ρ σ γ α : Type} {c : Prop} [Decidable c]
    {t e : Veil.VeilMultiExecM κ ε ρ σ γ} {k : γ → Veil.VeilMultiExecM κ ε ρ σ α}
    {rd : ρ} {st : σ} :
    HasOkEq (((if c then t else e) >>= k) rd st)
      (if c then (t >>= k) rd st else (e >>= k) rd st) := by
  by_cases hc : c <;> simp [hc, HasOkEq.refl]

theorem hasOkEq_dite_bind {κ ε ρ σ γ α : Type} {c : Prop} [Decidable c]
    {t : c → Veil.VeilMultiExecM κ ε ρ σ γ} {e : ¬ c → Veil.VeilMultiExecM κ ε ρ σ γ}
    {k : γ → Veil.VeilMultiExecM κ ε ρ σ α} {rd : ρ} {st : σ} :
    HasOkEq (((if h : c then t h else e h) >>= k) rd st)
      (if h : c then (t h >>= k) rd st else (e h >>= k) rd st) := by
  by_cases hc : c <;> simp [hc, HasOkEq.refl]

/-! ### `AllOkSize` Combinators -/

theorem allOkSize_of_hasOkEq {κ ε α : Type} {K : Nat}
    {rs₁ rs₂ : List (List κ × DivM (Except ε α × PackedK))}
    (heq : HasOkEq rs₁ rs₂) (h : AllOkSize K rs₂) : AllOkSize K rs₁ :=
  fun a p' hok => h a p' ((heq a p').mp hok)

theorem allOkSize_nil {κ ε α : Type} {K : Nat} :
    AllOkSize (κ := κ) (ε := ε) (α := α) K [] := by
  rintro _ _ ⟨_, hmem⟩; cases hmem

theorem allOkSize_pure {κ ε ρ α : Type} {K : Nat} {x : α} {rd : ρ} {st : PackedK}
    (hsz : st.words.size = K) :
    AllOkSize K ((pure x : Veil.VeilMultiExecM κ ε ρ PackedK α) rd st) := by
  rintro a p' ⟨_, hmem⟩
  change (_, DivM.res (Except.ok a, p')) ∈ [([], DivM.res (Except.ok x, st))] at hmem
  simp only [List.mem_singleton, Prod.mk.injEq, DivM.res.injEq, Except.ok.injEq] at hmem
  rw [hmem.2.2]; exact hsz

theorem allOkSize_bind {κ ε ρ α β : Type} {K : Nat}
    {m : Veil.VeilMultiExecM κ ε ρ PackedK α} {k : α → Veil.VeilMultiExecM κ ε ρ PackedK β}
    {rd : ρ} {st : PackedK}
    (hm : AllOkSize K (m rd st))
    (hk : ∀ a p₁, p₁.words.size = K → AllOkSize K (k a rd p₁)) :
    AllOkSize K ((m >>= k) rd st) := by
  intro b p' hok
  obtain ⟨a, p₁, hokM, hokK⟩ := (hasOk_bind_iff m k rd st b p').mp hok
  exact hk a p₁ (hm a p₁ hokM) b p' hokK

theorem allOkSize_opMap {κ ε ρ τ α : Type} {K : Nat}
    {xs : List τ} {f : τ → Veil.VeilMultiExecM κ ε ρ PackedK α} {rd : ρ} {st : PackedK}
    (hf : ∀ x, AllOkSize K (f x rd st)) :
    AllOkSize K (MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κ ε ρ PackedK) xs f rd st) := by
  intro a p' hok
  obtain ⟨x, _, hokX⟩ := (hasOk_opMap_iff xs f rd st a p').mp hok
  exact hf x a p' hokX

theorem allOkSize_ite {κ ε α : Type} {K : Nat} {c : Prop} [Decidable c]
    {t e : List (List κ × DivM (Except ε α × PackedK))}
    (ht : c → AllOkSize K t) (he : ¬ c → AllOkSize K e) :
    AllOkSize K (if c then t else e) := by
  by_cases hc : c <;> simp [hc, ht, he]

theorem allOkSize_dite {κ ε α : Type} {K : Nat} {c : Prop} [Decidable c]
    {t : c → List (List κ × DivM (Except ε α × PackedK))}
    {e : ¬ c → List (List κ × DivM (Except ε α × PackedK))}
    (ht : ∀ h, AllOkSize K (t h)) (he : ∀ h, AllOkSize K (e h)) :
    AllOkSize K (if h : c then t h else e h) := by
  by_cases hc : c <;> simp [hc, ht, he]

/-! ### `SimRes` Combinators -/

theorem simRes_of_hasOkEq_left {κ₁ κ₂ ε α σ₁ σ₂ : Type} {enc : σ₁ → σ₂}
    {rs₁ rs₁' : List (List κ₁ × DivM (Except ε α × σ₁))}
    {rs₂ : List (List κ₂ × DivM (Except ε α × σ₂))}
    (heq : HasOkEq rs₁ rs₁') (h : SimRes enc rs₁' rs₂) : SimRes enc rs₁ rs₂ :=
  fun a s' hok => h a s' ((heq a s').mp hok)

theorem simRes_of_hasOkEq_right {κ₁ κ₂ ε α σ₁ σ₂ : Type} {enc : σ₁ → σ₂}
    {rs₁ : List (List κ₁ × DivM (Except ε α × σ₁))}
    {rs₂ rs₂' : List (List κ₂ × DivM (Except ε α × σ₂))}
    (heq : HasOkEq rs₂ rs₂') (h : SimRes enc rs₁ rs₂') : SimRes enc rs₁ rs₂ :=
  fun a s' hok => (heq a (enc s')).mpr (h a s' hok)

theorem simRes_of_eq_right {κ₁ κ₂ ε α σ₁ σ₂ : Type} {enc : σ₁ → σ₂}
    {rs₁ : List (List κ₁ × DivM (Except ε α × σ₁))}
    {rs₂ rs₂' : List (List κ₂ × DivM (Except ε α × σ₂))}
    (heq : rs₂ = rs₂') (h : SimRes enc rs₁ rs₂') : SimRes enc rs₁ rs₂ :=
  heq ▸ h

theorem simRes_nil_left {κ₁ κ₂ ε α σ₁ σ₂ : Type} {enc : σ₁ → σ₂}
    {rs₂ : List (List κ₂ × DivM (Except ε α × σ₂))} :
    SimRes (κ₁ := κ₁) enc [] rs₂ := by
  rintro _ _ ⟨_, hmem⟩; cases hmem

theorem simRes_pure {κ₁ κ₂ ε ρ σ₁ σ₂ α : Type} {enc : σ₁ → σ₂}
    {x₁ x₂ : α} {rd : ρ} {st₁ : σ₁} {st₂ : σ₂}
    (hx : x₁ = x₂) (hst : st₂ = enc st₁) :
    SimRes enc ((pure x₁ : Veil.VeilMultiExecM κ₁ ε ρ σ₁ α) rd st₁)
               ((pure x₂ : Veil.VeilMultiExecM κ₂ ε ρ σ₂ α) rd st₂) := by
  subst hx; subst hst
  rintro a s' ⟨_, hmem⟩
  change (_, DivM.res (Except.ok a, s')) ∈ [([], DivM.res (Except.ok x₁, st₁))] at hmem
  simp only [List.mem_singleton, Prod.mk.injEq, DivM.res.injEq, Except.ok.injEq] at hmem
  rcases hmem with ⟨_, rfl, rfl⟩
  exact ⟨[], List.mem_cons_self⟩

theorem simRes_bind {κ₁ κ₂ ε ρ σ₁ σ₂ α β : Type} {enc : σ₁ → σ₂}
    {m₁ : Veil.VeilMultiExecM κ₁ ε ρ σ₁ α} {k₁ : α → Veil.VeilMultiExecM κ₁ ε ρ σ₁ β}
    {m₂ : Veil.VeilMultiExecM κ₂ ε ρ σ₂ α} {k₂ : α → Veil.VeilMultiExecM κ₂ ε ρ σ₂ β}
    {rd : ρ} {st₁ : σ₁} {st₂ : σ₂}
    (hm : SimRes enc (m₁ rd st₁) (m₂ rd st₂))
    (hk : ∀ a s₁, SimRes enc (k₁ a rd s₁) (k₂ a rd (enc s₁))) :
    SimRes enc ((m₁ >>= k₁) rd st₁) ((m₂ >>= k₂) rd st₂) := by
  intro b s' hok
  obtain ⟨a, s₁, hokM, hokK⟩ := (hasOk_bind_iff m₁ k₁ rd st₁ b s').mp hok
  exact (hasOk_bind_iff m₂ k₂ rd st₂ b (enc s')).mpr ⟨a, enc s₁, hm a s₁ hokM, hk a s₁ b s' hokK⟩

theorem simRes_opMap {κ₁ κ₂ ε ρ σ₁ σ₂ τ α : Type} {enc : σ₁ → σ₂}
    {xs₁ xs₂ : List τ}
    {f₁ : τ → Veil.VeilMultiExecM κ₁ ε ρ σ₁ α} {f₂ : τ → Veil.VeilMultiExecM κ₂ ε ρ σ₂ α}
    {rd : ρ} {st₁ : σ₁} {st₂ : σ₂}
    (hxs : ∀ x, x ∈ xs₁ → x ∈ xs₂)
    (hf : ∀ x, SimRes enc (f₁ x rd st₁) (f₂ x rd st₂)) :
    SimRes enc
      (MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κ₁ ε ρ σ₁) xs₁ f₁ rd st₁)
      (MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κ₂ ε ρ σ₂) xs₂ f₂ rd st₂) := by
  intro a s' hok
  obtain ⟨x, hx, hokX⟩ := (hasOk_opMap_iff xs₁ f₁ rd st₁ a s').mp hok
  exact (hasOk_opMap_iff xs₂ f₂ rd st₂ a (enc s')).mpr ⟨x, hxs x hx, hf x a s' hokX⟩

theorem simRes_ite {κ₁ κ₂ ε α σ₁ σ₂ : Type} {enc : σ₁ → σ₂}
    {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    {t₁ e₁ : List (List κ₁ × DivM (Except ε α × σ₁))}
    {t₂ e₂ : List (List κ₂ × DivM (Except ε α × σ₂))}
    (hc : c₁ = c₂) (ht : c₁ → SimRes enc t₁ t₂) (he : ¬ c₁ → SimRes enc e₁ e₂) :
    SimRes enc (if c₁ then t₁ else e₁) (if c₂ then t₂ else e₂) := by
  subst hc
  by_cases h : c₁
  · simp [h, ht h]
  · simp [h, he h]

theorem simRes_dite {κ₁ κ₂ ε α σ₁ σ₂ : Type} {enc : σ₁ → σ₂}
    {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    {t₁ : c₁ → List (List κ₁ × DivM (Except ε α × σ₁))}
    {e₁ : ¬ c₁ → List (List κ₁ × DivM (Except ε α × σ₁))}
    {t₂ : c₂ → List (List κ₂ × DivM (Except ε α × σ₂))}
    {e₂ : ¬ c₂ → List (List κ₂ × DivM (Except ε α × σ₂))}
    (hc : c₁ = c₂)
    (ht : ∀ h₁ : c₁, SimRes enc (t₁ h₁) (t₂ (hc ▸ h₁)))
    (he : ∀ h₁ : ¬ c₁, SimRes enc (e₁ h₁) (e₂ (hc ▸ h₁))) :
    SimRes enc (if h : c₁ then t₁ h else e₁ h) (if h : c₂ then t₂ h else e₂ h) := by
  subst hc
  by_cases h : c₁
  · simp [h, ht h]
  · simp [h, he h]

/-! ### Top-Level Builders for Per-Model `LawfulPackedKModel` & `PackedKRefinement` -/

/-- Build a `LawfulPackedKModel` witness for any packed model emitted by `BridgeCore.lean`. -/
theorem mkLawfulPackedKModel {Ctx ActLabel Theory : Type} [pm : PackedKModel Ctx]
    (K : Nat) (hKpos : 0 < K) (hnum : pm.numWords = K)
    (getTh : Ctx → Theory) (getLabels : Ctx → Array ActLabel)
    (initPacked initPackedSA : Veil.VeilMultiExecM Veil.Choice Int Theory PackedK Unit)
    (initStart : PackedK)
    (nextExtracted : ActLabel → Veil.VeilMultiExecM Veil.Choice Int Theory PackedK Unit)
    (nextFold : {α β : Type} → ActLabel → Theory → PackedK → Veil.Extract.FoldAcc α β →
      (Nat → α → ActLabel → PackedK → α) →
      (β → Veil.FailedTransition ActLabel Int PackedK → β) → Veil.Extract.FoldAcc α β)
    (hinitDef : ∀ ctx, pm.initStates ctx =
      ((Veil.Extract.extractValidStates initPacked (getTh ctx) initStart).filterMap id).toArray)
    (hinitEq : ∀ rd st, initPacked rd st = initPackedSA rd st)
    (hexpDef : ∀ {α : Type} (emit : α → PackedK → α) ctx p acc,
      pm.expand emit ctx p acc =
        ((getLabels ctx).foldl (fun facc l =>
          nextFold l (getTh ctx) p facc (fun _ a _ p' => emit a p') (fun u _ => u))
          (Veil.Extract.FoldAcc.mk 0 acc ())).accS)
    (hfold : ∀ {α β : Type} (l : ActLabel) (rd : Theory) (st : PackedK) (acc : Veil.Extract.FoldAcc α β)
      (onS : Nat → α → ActLabel → PackedK → α)
      (onF : β → Veil.FailedTransition ActLabel Int PackedK → β),
      nextFold l rd st acc onS onF = Veil.Extract.foldMultiExec (nextExtracted l rd st) l acc onS onF)
    (hinitSz : ∀ rd, AllOkSize K (initPackedSA rd initStart))
    (hstepSz : ∀ l rd p, p.words.size = K → AllOkSize K (nextExtracted l rd p)) :
    LawfulPackedKModel Ctx where
  init_words_size ctx p hp := by
    have hmax : max pm.numWords 1 = K := by rw [hnum]; omega
    rw [hmax]
    rw [hinitDef ctx, List.toList_toArray, mem_extractValidStates_filterMap_iff, hinitEq] at hp
    exact hinitSz (getTh ctx) () p hp
  step_words_size ctx p p' hpsz hp' := by
    have hmax : max pm.numWords 1 = K := by rw [hnum]; omega
    rw [hmax] at hpsz ⊢
    rw [hexpDef (fun a x => a.push x) ctx p #[],
        mem_packedExpand_push_iff getTh getLabels nextExtracted nextFold hfold ctx p p'] at hp'
    rcases hp' with ⟨l, _, hok⟩
    exact hstepSz l (getTh ctx) p hpsz () p' hok
  expand_eq_foldl emit ctx p acc := by
    rw [hexpDef emit ctx p acc, hexpDef (fun a x => a.push x) ctx p #[]]
    exact packedExpand_eq_foldl getTh getLabels nextExtracted nextFold hfold emit ctx p acc

/-- Build a `PackedKRefinement` witness from Veil's `EnumerableTransitionSystem` to an emitted
    `PackedKModel` (strictly 3 axioms). -/
def mkPackedKRefinement {Theory State ActLabel Ctx : Type} [pm : PackedKModel Ctx]
    (th : Theory) (ctx : Ctx) (inv : Theory → State → Prop)
    (sys : Veil.EnumerableTransitionSystem Theory (List Theory) State (List State)
      Int ActLabel (Veil.Transitions ActLabel Int State) th)
    (encode : State → PackedK)
    (getTh : Ctx → Theory) (getLabels : Ctx → Array ActLabel)
    (hTh : getTh ctx = th)
    (lbls : List ActLabel) (hLbls : (getLabels ctx).toList = lbls)
    (initConc : Veil.VeilMultiExecM Veil.Choice Int Theory State Unit)
    (initConcStart : State)
    (nextConc : ActLabel → Veil.VeilMultiExecM Veil.Choice Int Theory State Unit)
    (initPacked initPackedSA : Veil.VeilMultiExecM Veil.Choice Int Theory PackedK Unit)
    (nextExtracted : ActLabel → Veil.VeilMultiExecM Veil.Choice Int Theory PackedK Unit)
    (nextFold : {α β : Type} → ActLabel → Theory → PackedK → Veil.Extract.FoldAcc α β →
      (Nat → α → ActLabel → PackedK → α) →
      (β → Veil.FailedTransition ActLabel Int PackedK → β) → Veil.Extract.FoldAcc α β)
    (checkInv checkInvSA : Theory → PackedK → Bool)
    (hSysInit : sys.initStates = (Veil.Extract.extractValidStates initConc th initConcStart).filterMap id)
    (hSysTr : ∀ s, sys.tr th s =
      Veil.Extract.transitionsOfLabelsRev nextConc (fun l _ => l) th s lbls.reverse ⟨[], []⟩)
    (hinitDef : pm.initStates ctx =
      ((Veil.Extract.extractValidStates initPacked (getTh ctx) (encode initConcStart)).filterMap id).toArray)
    (hinitEq : ∀ rd st, initPacked rd st = initPackedSA rd st)
    (hexpDef : ∀ p, pm.expand (fun a x => a.push x) ctx p #[] =
      ((getLabels ctx).foldl (fun facc l =>
        nextFold l (getTh ctx) p facc (fun _ a _ p' => a.push p') (fun u _ => u))
        (Veil.Extract.FoldAcc.mk 0 #[] ())).accS)
    (hinvDef : ∀ p, pm.checkInv ctx p = checkInv (getTh ctx) p)
    (hinvEq : ∀ rd st, checkInv rd st = checkInvSA rd st)
    (hfold : ∀ {α β : Type} (l : ActLabel) (rd : Theory) (st : PackedK) (acc : Veil.Extract.FoldAcc α β)
      (onS : Nat → α → ActLabel → PackedK → α)
      (onF : β → Veil.FailedTransition ActLabel Int PackedK → β),
      nextFold l rd st acc onS onF = Veil.Extract.foldMultiExec (nextExtracted l rd st) l acc onS onF)
    (hInitSim : SimRes encode (initConc th initConcStart) (initPackedSA th (encode initConcStart)))
    (hStepSim : ∀ l s, SimRes encode (nextConc l th s) (nextExtracted l th (encode s)))
    (hInvOk : ∀ s, checkInvSA th (encode s) = true → inv th s) :
    PackedKRefinement sys.toRelational th ctx (inv th) where
  encode := encode
  init_ok s hinit := by
    change s ∈ sys.initStates at hinit
    rw [hSysInit, mem_extractValidStates_filterMap_iff] at hinit
    rw [hinitDef, hTh, List.toList_toArray, mem_extractValidStates_filterMap_iff, hinitEq]
    exact hInitSim () s hinit
  step_ok s s' hnext := by
    rcases hnext with ⟨l, htr⟩
    change (l, s') ∈ (sys.tr th s).successes at htr
    rw [hSysTr s, mem_transitionsOfLabelsRev_success_iff] at htr
    rcases htr with hnil | ⟨hl, hok⟩
    · cases hnil
    · rw [hexpDef (encode s),
          mem_packedExpand_push_iff getTh getLabels nextExtracted nextFold hfold ctx (encode s) (encode s'),
          hTh, hLbls]
      exact ⟨l, List.mem_reverse.mp hl, hStepSim l s () s' hok⟩
  inv_ok s hinv := by
    rw [hinvDef, hTh, hinvEq] at hinv
    exact hInvOk s hinv

end Veil.ModelChecker.Packed

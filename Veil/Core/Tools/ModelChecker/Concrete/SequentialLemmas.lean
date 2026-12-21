module

public import Veil.Core.Tools.ModelChecker.Concrete.SearchContext
public import Veil.Util.List

public section

namespace Veil.ModelChecker.Concrete

variable {ρ σ κ σₕ : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ]
  [LabelTable κ T]
  [sl : SequentialLog σₕ]
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (params : SearchParameters ρ σ)

@[expose, inline]
def initialLogAndRepresentativesCoreSequential (i : Nat)
    (acc : (List (QueueItem σₕ σ)) × sl.Table κ) (s : σ) :
    (List (QueueItem σₕ σ)) × sl.Table κ :=
  let (a, l) := acc
  let x := fp.view s
  let (isNew, l') := sl.insertIfNew l x (fun () => .init i)
  if isNew then (⟨x, s, 0⟩ :: a, l') else (a, l')

@[expose, inline]
def initialLogAndRepresentativesSequential (initialStates : List σ) :
    Nat × (List (QueueItem σₕ σ)) × sl.Table κ :=
  Veil.List.foldlIdxWithLengthReturned
    (f := initialLogAndRepresentativesCoreSequential)
    (init := ([], sl.empty)) (final := Prod.mk) initialStates

private theorem initialLog_foldlIdx_spec (l : List σ) (start : Nat)
    (reps0 : List (QueueItem σₕ σ)) (log0 : sl.Table κ)
    (hwf0 : sl.WF log0)
    (hlen0 : reps0.length = sl.size log0)
    (hrep0 : ∀ item ∈ reps0, item.depth = 0 ∧ item.fingerprint = fp.view item.state ∧
      item.fingerprint ∈ log0 ∧ ∃ i, sys.initStates[i]? = some item.state ∧ sl.lookup log0 item.fingerprint = some (.init i))
    (hlook0 : ∀ x e, sl.lookup log0 x = some e →
      ∃ i s, e = .init i ∧ sys.initStates[i]? = some s ∧ fp.view s = x ∧ ⟨x, s, 0⟩ ∈ reps0)
    (hl_match : ∀ j (hj : j < l.length), sys.initStates[start + j]? = some l[j]) :
    let (reps, log) := l.foldlIdx (initialLogAndRepresentativesCoreSequential (fp := fp) (κ := κ)) (reps0, log0) start
    sl.WF log ∧
    reps.length = sl.size log ∧
    (∀ x, x ∈ log ↔ x ∈ log0 ∨ ∃ s ∈ l, fp.view s = x) ∧
    (∀ item ∈ reps, item.depth = 0 ∧ item.fingerprint = fp.view item.state ∧
      item.fingerprint ∈ log ∧ ∃ i, sys.initStates[i]? = some item.state ∧ sl.lookup log item.fingerprint = some (.init i)) ∧
    (∀ x e, sl.lookup log x = some e →
      ∃ i s, e = .init i ∧ sys.initStates[i]? = some s ∧ fp.view s = x ∧ ⟨x, s, 0⟩ ∈ reps) := by
  induction l generalizing start reps0 log0 with
  | nil =>
    simp only [List.foldlIdx_nil, List.not_mem_nil, false_and, exists_false, or_false]
    exact ⟨hwf0, hlen0, fun _ => trivial, hrep0, hlook0⟩
  | cons hd tl ih =>
    simp only [List.foldlIdx_cons, initialLogAndRepresentativesCoreSequential]
    have hhd_idx : sys.initStates[start]? = some hd := by
      have := hl_match 0 (by simp)
      simpa using this
    have htl_match : ∀ j (hj : j < tl.length), sys.initStates[(start + 1) + j]? = some tl[j] := by
      intro j hj
      have := hl_match (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    have hwf1 : sl.WF (sl.insertIfNew log0 (fp.view hd) (fun () => .init start)).2 :=
      sl.insertIfNew_wf hwf0 _ _
    cases hres : (sl.insertIfNew log0 (fp.view hd) (fun () => .init start)).1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hmem_hd, hmem_eq, hlook_eq⟩ := sl.insertIfNew_existing hwf0 (fp.view hd) _ hres
      have hsz_eq := sl.size_insertIfNew_existing hwf0 (fp.view hd) _ hres
      have hrec := ih (start + 1) reps0 (sl.insertIfNew log0 (fp.view hd) (fun () => .init start)).2
        hwf1 (by rw [hsz_eq]; exact hlen0)
        (fun item hi => by
          obtain ⟨hd0, hfp, hm, i, his, hl⟩ := hrep0 item hi
          exact ⟨hd0, hfp, (hmem_eq _).mpr hm, i, his, hlook_eq ▸ hl⟩)
        (fun x e hx => by rw [hlook_eq] at hx; exact hlook0 x e hx)
        htl_match
      refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2⟩
      intro x
      rw [hrec.2.2.1 x, hmem_eq x]
      constructor
      · rintro (hx | ⟨s, hs, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨s, List.mem_cons_of_mem hd hs, rfl⟩
      · rintro (hx | ⟨s, hs, rfl⟩)
        · exact Or.inl hx
        · rcases List.mem_cons.mp hs with rfl | htl
          · exact Or.inl hmem_hd
          · exact Or.inr ⟨s, htl, rfl⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hnot_hd, hmem_new, hlook_new⟩ := sl.insertIfNew_new hwf0 (fp.view hd) _ hres
      have hsz_new := sl.size_insertIfNew_new hwf0 (fp.view hd) _ hres
      have hrec := ih (start + 1) (⟨fp.view hd, hd, 0⟩ :: reps0)
        (sl.insertIfNew log0 (fp.view hd) (fun () => .init start)).2
        hwf1 (by simp [hsz_new, hlen0])
        (fun item hi => by
          rcases List.mem_cons.mp hi with rfl | htail
          · refine ⟨rfl, rfl, (hmem_new _).mpr (Or.inr rfl), start, hhd_idx, ?_⟩
            rw [hlook_new]; simp [lookUpdate]
          · obtain ⟨hd0, hfp, hm, i, his, hl⟩ := hrep0 item htail
            have hne : fp.view hd ≠ item.fingerprint := fun heq => hnot_hd (heq ▸ hm)
            refine ⟨hd0, hfp, (hmem_new _).mpr (Or.inl hm), i, his, ?_⟩
            rw [hlook_new]; unfold lookUpdate
            have hkb : (fp.view hd == item.fingerprint) = false := beq_false_of_ne hne
            simp [hkb, hl])
        (fun x e hx => by
          rw [hlook_new] at hx; unfold lookUpdate at hx
          by_cases hkx : fp.view hd = x
          · subst hkx; simp at hx; subst e
            exact ⟨start, hd, rfl, hhd_idx, rfl, List.mem_cons_self ..⟩
          · have hkb : (fp.view hd == x) = false := beq_false_of_ne hkx
            simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hx
            obtain ⟨i, s, he, his, hfps, hmem⟩ := hlook0 x e hx
            exact ⟨i, s, he, his, hfps, List.mem_cons_of_mem _ hmem⟩)
        htl_match
      refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2⟩
      intro x
      rw [hrec.2.2.1 x, hmem_new x]
      constructor
      · rintro ((hx | rfl) | ⟨s, hs, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨hd, List.mem_cons_self .., rfl⟩
        · exact Or.inr ⟨s, List.mem_cons_of_mem hd hs, rfl⟩
      · rintro (hx | ⟨s, hs, rfl⟩)
        · exact Or.inl (Or.inl hx)
        · rcases List.mem_cons.mp hs with rfl | htl
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨s, htl, rfl⟩

/-- Sequential initialization keeps the initial-state indices only in the log. -/
@[expose] def SequentialSearchContext.initial : SequentialSearchContext σ κ σₕ T :=
  let (eq := hres) (len, reps, log) := initialLogAndRepresentativesSequential (κ := κ) sys.initStates
  ⟨BaseSearchContext.initial len, LabelTable.replicate (κ := κ) 0, LabelTable.replicate (κ := κ) 0, log,
    fQueue.ofListWithKnownLength reps ⟨sl.size log, by
      have hspec := initialLog_foldlIdx_spec (fp := fp) (κ := κ) sys sys.initStates 0 [] sl.empty
        sl.wf_empty (by simp [sl.size_empty]) (by simp)
        (fun x e h => by rw [sl.lookup_empty] at h; cases h)
        (fun j hj => by simp [hj])
      rw [initialLogAndRepresentativesSequential, Veil.List.foldlIdxWithLengthReturned_eq_foldlIdx] at hres
      have hreps_eq : reps = (sys.initStates.foldlIdx (initialLogAndRepresentativesCoreSequential (fp := fp) (κ := κ)) ([], sl.empty) 0).1 := by
        simpa using congrArg (fun p => p.2.1) hres.symm
      have hlog_eq : log = (sys.initStates.foldlIdx (initialLogAndRepresentativesCoreSequential (fp := fp) (κ := κ)) ([], sl.empty) 0).2 := by
        simpa using congrArg (fun p => p.2.2) hres.symm
      rw [hreps_eq, hlog_eq]
      exact hspec.2.1.symm⟩⟩

theorem SequentialSearchContext.initial_invs :
  SequentialSearchContextInvariants sys params .none (SequentialSearchContext.initial (fp := fp) sys) ∧
    ∃ rep dep, (SequentialSearchContext.initial (fp := fp) sys).LogSound sys params rep dep := by
  have hspec := initialLog_foldlIdx_spec (fp := fp) (κ := κ) sys sys.initStates 0 [] sl.empty
    sl.wf_empty (by simp [sl.size_empty]) (by simp)
    (fun x e h => by rw [sl.lookup_empty] at h; cases h)
    (fun j hj => by simp [hj])
  simp only [SequentialSearchContext.initial, fQueue.ofListWithKnownLength_eq_ofList,
    BaseSearchContext.initial, initialLogAndRepresentativesSequential,
    Veil.List.foldlIdxWithLengthReturned_eq_foldlIdx]
  generalize sys.initStates.foldlIdx (initialLogAndRepresentativesCoreSequential (fp := fp) (κ := κ)) ([], sl.empty) 0 = res at hspec ⊢
  rcases res with ⟨reps, log⟩
  obtain ⟨hwf, -, hmem_log, hrep_items, hlook_log⟩ := hspec
  have hmem_iff : ∀ x, x ∈ log ↔ ∃ s ∈ sys.initStates, fp.view s = x := by
    intro x; rw [hmem_log x]; exact ⟨fun h => h.elim (fun hm => absurd hm (sl.not_mem_empty x)) id, Or.inr⟩
  constructor
  · constructor
    · constructor
      · intro x st ⟨d, hd⟩
        rw [← fQueue.mem_ofList] at hd
        obtain ⟨-, hfp, hml, i, his, -⟩ := hrep_items ⟨x, st, d⟩ hd
        exact ⟨.init st (List.mem_of_getElem? his), hml, hfp⟩
      · intro x hx
        obtain ⟨s, hs, rfl⟩ := (hmem_iff x).mp hx
        exact ⟨s, .init s hs, rfl⟩
    · exact hwf
    · intro s hs; exact (hmem_iff (fp.view s)).mpr ⟨s, hs, rfl⟩
    · intro h; simp at h
    · intro hinj _ u hu _ hlog hnotq
      obtain ⟨i, s, -, his, hfps, hmem_reps⟩ := hlook_log (fp.view u) _
        (Option.get_mem ((sl.mem_iff_isSome_lookup hwf (fp.view u)).mp hlog))
      have hs_reach : sys.reachable s := .init s (List.mem_of_getElem? his)
      have hsu : s = u := hinj hs_reach hu hfps
      subst s
      have hq : ⟨fp.view u, u, 0⟩ ∈ fQueue.ofList reps := (fQueue.mem_ofList _ _).mpr hmem_reps
      exact False.elim (hnotq 0 hq)
  · let rep (a : σₕ) := (sl.lookup log a).bind fun
      | .init j => sys.initStates[j]?
      | .step .. => none
    refine ⟨rep, fun _ => 0, ⟨by simp, by simp [TerminationSound]⟩, hwf, ?_, ?_⟩
    · exact {
        rep_fp := fun {x s} hx => by
          dsimp only [rep] at hx
          cases hl : sl.lookup log x with
          | none => simp [hl] at hx
          | some e =>
            obtain ⟨i', s', heq, his, hfps, -⟩ := hlook_log x e hl
            subst heq
            simp only [hl, Option.bind_some, his, Option.some.injEq] at hx
            subst hx; exact hfps
        rep_mem := fun {x} hx => by
          dsimp only [rep] at hx
          cases hl : sl.lookup log x with
          | none => simp [hl] at hx
          | some e => simp
        init_ok := fun {x i} hx => by
          dsimp only at hx
          obtain ⟨i', s, heq, his, -, -⟩ := hlook_log x (.init i) hx
          cases heq
          exact ⟨s, by simp [rep, hx, his], his⟩
        step_ok := fun {x p l i} hx => by
          dsimp only at hx
          obtain ⟨i', s, heq, -⟩ := hlook_log x (.step p l i) hx
          cases heq
      }
    · intro item hitem
      dsimp only at hitem
      rw [← fQueue.mem_ofList] at hitem
      obtain ⟨-, -, -, i, his, hl⟩ := hrep_items item hitem
      simp [rep, hl, his]

theorem SequentialSearchContextInvariants.setCancelled
  {ctx : BaseSearchContext σ κ σₕ} {sg ds : T Nat} {log : sl.Table κ}
  {sq : fQueue (QueueItem σₕ σ)}
  (h : SequentialSearchContextInvariants sys params .none ⟨ctx, sg, ds, log, sq⟩) :
  SequentialSearchContextInvariants sys params .none ⟨{ ctx with finished := some (.earlyTermination .cancelled) }, sg, ds, log, sq⟩ := by
  rcases h with ⟨⟨h_q_sound, h_vis_sound⟩, h_wf, h_init_incl, h_q_emp, h_closed⟩
  constructor ; on_goal 1 => constructor
  all_goals dsimp only at * ; try solve | assumption | grind

theorem SequentialSearchContext.LogSound.setCancelled
  {ctx : BaseSearchContext σ κ σₕ} {sg ds : T Nat} {log : sl.Table κ}
  {sq : fQueue (QueueItem σₕ σ)}
  {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h : SequentialSearchContext.LogSound sys params ⟨ctx, sg, ds, log, sq⟩ rep dep) :
  SequentialSearchContext.LogSound sys params ⟨{ ctx with finished := some (.earlyTermination .cancelled) }, sg, ds, log, sq⟩ rep dep := by
  rcases h with ⟨⟨hv, _⟩, hwf, hlog, hq⟩ ; exact ⟨⟨hv, by simp [TerminationSound]⟩, hwf, hlog, hq⟩

theorem SequentialSearchContextInvariants.setReachedStateBound
  {ctx : BaseSearchContext σ κ σₕ} {sg ds : T Nat} {log : sl.Table κ}
  {sq : fQueue (QueueItem σₕ σ)} {states : Nat}
  (h : SequentialSearchContextInvariants sys params .none ⟨ctx, sg, ds, log, sq⟩) :
  SequentialSearchContextInvariants sys params .none ⟨{ ctx with finished := some (.earlyTermination (.reachedStateBound states)) }, sg, ds, log, sq⟩ := by
  rcases h with ⟨⟨h_q_sound, h_vis_sound⟩, h_wf, h_init_incl, h_q_emp, h_closed⟩
  constructor ; on_goal 1 => constructor
  all_goals dsimp only at * ; try solve | assumption | grind

theorem SequentialSearchContext.LogSound.setReachedStateBound
  {ctx : BaseSearchContext σ κ σₕ} {sg ds : T Nat} {log : sl.Table κ}
  {sq : fQueue (QueueItem σₕ σ)} {states : Nat}
  {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h : SequentialSearchContext.LogSound sys params ⟨ctx, sg, ds, log, sq⟩ rep dep) :
  SequentialSearchContext.LogSound sys params ⟨{ ctx with finished := some (.earlyTermination (.reachedStateBound states)) }, sg, ds, log, sq⟩ rep dep := by
  rcases h with ⟨⟨hv, _⟩, hwf, hlog, hq⟩ ; exact ⟨⟨hv, by simp [TerminationSound]⟩, hwf, hlog, hq⟩

/-- When finishing processing a state, we move from having that state `curr`
in transit to having no state in transit, provided that all successfully
reachable neighbors of `curr` in transit have been seen. -/
theorem SequentialSearchContextInvariants.finish_stateInTransit
  {sctx : SequentialSearchContext σ κ σₕ T}
  {curr : σ}
  (sctx_invs : SequentialSearchContextInvariants sys params (.some curr) sctx)
  (h_neighbors_seen : ∀ l v, (l, ExecutionOutcome.success v) ∈ sys.tr th curr →
    (fp.view v) ∈ sctx.log) :
  SequentialSearchContextInvariants sys params .none sctx := by
  rcases sctx with ⟨ctx, sg, ds, log, sq⟩ ; rcases sctx_invs with ⟨h1, hwf, h2, h3, h_closed⟩ ; dsimp only at *
  constructor <;> try assumption
  simp [SequentialSearchContext.isStableClosed] at h_closed ⊢
  intro ha hb u h_reachable hc hd l v hin
  by_cases heq : curr = u
  on_goal 2=> grind
  subst u ; eapply h_neighbors_seen ; assumption

theorem SequentialSearchContext.bfs_completeness
  {sctx : SequentialSearchContext σ κ σₕ T}
  (sctx_invs : SequentialSearchContextInvariants sys params .none sctx)
  (h_explore_all : sctx.base.finished = some (.exploredAllReachableStates))
  (h_view_inj : Function.InjectiveOn fp.view sys.reachable) :
  ∀ s : σ, sys.reachable s → (fp.view s) ∈ sctx.log := by
  rcases sctx with ⟨ctx, sg, ds, log, sq⟩ ; rcases sctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, hwf, h_init_incl, h_q_emp, h_closed⟩ ; dsimp only at *
  intro s h_reachable
  induction h_reachable with
  | init s h_s_in_initStates => grind   -- using the initial seen set
  | step u v h_u_reach h_transition ih =>
    -- The key is to apply `stable_closed`, but `grind` is too powerful
    simp [fQueue.not_mem_iff_isEmpty] at h_q_emp ; grind

end Veil.ModelChecker.Concrete

module

public import Veil.Core.Tools.ModelChecker.Concrete.Core
public import Veil.Core.Tools.ModelChecker.Concrete.Progress
public import Veil.Core.Tools.ModelChecker.Concrete.SequentialLemmas

public section

namespace Veil.ModelChecker.Concrete
open Veil fQueue

variable {ρ σ κ σₕ : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T] [sl : SequentialLog σₕ]
  (params : SearchParameters ρ σ) (th : ρ)

-- CHECK inline this later? seems a good target to inline
/-- Process a single neighbor node during BFS traversal: the `idx`-th success of the state with
fingerprint `fpSt`, at depth `nextDepth`. If the neighbor has been seen, return the current
context unchanged. Otherwise, add it to the log and enqueue it. -/
-- @[inline, specialize]
def SequentialSearchContext.tryExploreNeighbor
  (fpSt : @& σₕ)         -- fingerprint of state we're coming from (pre-state), for logging
  (nextDepth : @& Nat)   -- depth of the current state + 1
  (idx : Nat)         -- position of the transition among the successes of the pre-state
  (sctx : SequentialSearchContext σ κ σₕ T)
  (label : @& κ)
  (succ : σ)
  : SequentialSearchContext σ κ σₕ T :=
  let ⟨ctx, sg, ds, log, sq⟩ := sctx
  let fingerprint := fp.view succ
  let (isNew, log') := sl.insertIfNew log fingerprint (fun () => .step fpSt label idx)
  if isNew then
    ⟨ctx, LabelTable.inc label sg, LabelTable.inc label ds,
      log', sq.enqueue ⟨fingerprint, succ, nextDepth⟩⟩
  else
    ⟨ctx, LabelTable.inc label sg, ds, log', sq⟩

-- CHECK inline this later? seems a good target to inline
-- @[inline, specialize]
def SequentialSearchContext.processSuccessors
  (fpSt : σₕ)     -- fingerprint of curr
  (depth : Nat)   -- depth of curr
  (start : Nat)     -- usually 0
  (successors : List (κ × σ))
  (sctx : SequentialSearchContext σ κ σₕ T) : SequentialSearchContext σ κ σₕ T :=
  let nextDepth := depth + 1
  successors.foldlIdx (start := start) (init := sctx) fun i current_sctx (tr, postState) =>
    SequentialSearchContext.tryExploreNeighbor fpSt nextDepth i current_sctx tr postState

def SequentialSearchContext.processState
  (fpSt : σₕ)
  (depth : Nat)  -- depth of the current state
  (curr : σ)
  (trs : Transitions κ Int σ)
  (sctx : SequentialSearchContext σ κ σₕ T)
  -- Depth tracking information computed by caller
  (newFrontierDepth : Nat) :
  SequentialSearchContext σ κ σₕ T :=
  let ⟨ctx, sg, ds, log, sq⟩ := sctx
  let (ctx', outcomesOpt) := ctx.processState params th fpSt curr trs
  match outcomesOpt with
  | none =>
    -- Early termination case: processState returned none, meaning we're terminating early
    -- CHECK What does this update mean?
    ⟨{ ctx' with
      currentFrontierDepth := newFrontierDepth
    }, sg, ds, log, sq⟩
  | some successfulTransitions =>
    -- CHECK Is it useful/possible to remove the call to `successfulTransitions.length`?
    let newStatesFound := ctx'.statesFound + successfulTransitions.length
    let ctx'' := { ctx' with
      currentFrontierDepth := newFrontierDepth
      statesFound := newStatesFound
    }
    SequentialSearchContext.processSuccessors fpSt depth 0 successfulTransitions ⟨ctx'', sg, ds, log, sq⟩

/-- Perform one step of BFS. -/
-- @[inline, specialize]
def SequentialSearchContext.bfsStep
  (outcomesComputer : ρ → σ → Transitions κ Int σ)
  (sctx : SequentialSearchContext σ κ σₕ T) : SequentialSearchContext σ κ σₕ T :=
  let ⟨ctx, sg, ds, log, sq⟩ := sctx
  match sq.dequeue? with
  | none =>
    -- Queue is empty: finished searching
    ⟨{ ctx with finished := some (.exploredAllReachableStates) }, sg, ds, log, sq⟩
  | some (⟨fpSt, curr, depth⟩, q_tail) =>
    -- Update the frontier depth when we move to a new frontier level
    let newFrontierDepth :=
      if depth > ctx.currentFrontierDepth then
        depth  -- All states at previous depth are now fully explored
      else
        ctx.currentFrontierDepth
    -- Process curr: add successors to seen, enqueue them, and dequeue curr
    -- processState handles the complete lifecycle of processing a state
    SequentialSearchContext.processState params th fpSt depth curr (outcomesComputer th curr)
      ⟨ctx, sg, ds, log, q_tail⟩ newFrontierDepth

/-- Monomorphic streaming fold function specialized for sequential BFS contexts. -/
abbrev SequentialFoldTr (ρ σ κ σₕ : Type) (T : Type → Type) [StateFingerprint σ σₕ] [LabelTable κ T] [SequentialLog σₕ] :=
  ρ → σ → SequentialSearchContext σ κ σₕ T →
  (Nat → SequentialSearchContext σ κ σₕ T → κ → σ → SequentialSearchContext σ κ σₕ T) →
  List (FailedTransition κ Int σ) →
  (List (FailedTransition κ Int σ) → FailedTransition κ Int σ → List (FailedTransition κ Int σ)) →
  Nat × SequentialSearchContext σ κ σₕ T × List (FailedTransition κ Int σ)

/-- Process `curr` by streaming its transitions through `foldTr` directly into `sctx`,
avoiding intermediate `Transitions` (`List (κ × σ)`) allocations and extra list traversals.
On rare pre-transition termination triggers (safety violation or depth bound), delegates to
`processState` with `sys.tr th curr` for exact parity. -/
@[inline]
def SequentialSearchContext.processStateStreaming
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : SequentialFoldTr ρ σ κ σₕ T)
  (fpSt : σₕ)
  (depth : Nat)
  (curr : σ)
  (sctx : SequentialSearchContext σ κ σₕ T)
  (newFrontierDepth : Nat) :
  SequentialSearchContext σ κ σₕ T :=
  let safetyViolations := violatedInvariantNames params th curr
  let completedDepth := sctx.base.completedDepth
  let depthBoundHit := params.earlyTerminationConditions.any fun
    | .reachedDepthBound bound => completedDepth >= bound
    | _ => false
  if !safetyViolations.isEmpty || depthBoundHit then
    sctx.processState params th fpSt depth curr (sys.tr th curr) newFrontierDepth
  else
    let nextDepth := depth + 1
    let (numSuccs, ⟨ctx', sg', ds', log', sq'⟩, failuresRev) :=
      foldTr th curr sctx
        (fun i current_sctx label postState =>
          SequentialSearchContext.tryExploreNeighbor fpSt nextDepth i current_sctx label postState)
        ([] : List (FailedTransition κ Int σ))
        (fun fs f => f :: fs)
    if numSuccs > 0 && failuresRev.isEmpty then
      ⟨{ ctx' with
        currentFrontierDepth := newFrontierDepth
        statesFound := ctx'.statesFound + numSuccs
      }, sg', ds', log', sq'⟩
    else
      let failures := failuresRev.reverse
      let hasSuccessfulTransition := numSuccs > 0
      let (newViolations, earlyTermination) :=
        checkViolationsAndMaybeTerminate params th fpSt curr completedDepth hasSuccessfulTransition failures
      let ctx'' : BaseSearchContext σ κ σₕ := { ctx' with violatingStates := newViolations ++ ctx'.violatingStates }
      match earlyTermination with
      | some x =>
        ⟨{ ctx'' with
          finished := some (.earlyTermination x)
          currentFrontierDepth := newFrontierDepth
        }, sg', ds', log', sq'⟩
      | none =>
        ⟨{ ctx'' with
          currentFrontierDepth := newFrontierDepth
          statesFound := ctx''.statesFound + numSuccs
        }, sg', ds', log', sq'⟩

/-- Perform one step of BFS using the streaming transition fold `foldTr`. -/
@[inline]
def SequentialSearchContext.bfsStepStreaming
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : SequentialFoldTr ρ σ κ σₕ T)
  (sctx : SequentialSearchContext σ κ σₕ T) : SequentialSearchContext σ κ σₕ T :=
  let ⟨ctx, sg, ds, log, sq⟩ := sctx
  match sq.dequeue? with
  | none =>
    ⟨{ ctx with finished := some (.exploredAllReachableStates) }, sg, ds, log, sq⟩
  | some (⟨fpSt, curr, depth⟩, q_tail) =>
    let newFrontierDepth :=
      if depth > ctx.currentFrontierDepth then
        depth
      else
        ctx.currentFrontierDepth
    SequentialSearchContext.processStateStreaming (sys := sys) params th foldTr fpSt depth curr
      ⟨ctx, sg, ds, log, q_tail⟩ newFrontierDepth

/-! ### The search invariants -/

theorem SequentialSearchContext.processSuccessors_preserves_invs
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  {sctx : SequentialSearchContext σ κ σₕ T}
  (h_not_finished : sctx.base.finished = .none)
  {fpSt depth} (start : Nat) (curr : σ) {succs}
  (h_reachable : sys.reachable curr)
  (h_succs : ∀ (label : κ) (st : σ),
    (label, st) ∈ succs ↔ (label, ExecutionOutcome.success st) ∈ sys.tr th curr)
  (sctx_invs : SequentialSearchContextInvariants sys params (.some curr) sctx) :
  SequentialSearchContextInvariants sys params (.some curr) (sctx.processSuccessors fpSt depth start succs) := by
  unfold processSuccessors ; dsimp
  -- need to attach some proofs
  have htmp := List.unattach_attachWith (p := fun a => (a.1, ExecutionOutcome.success a.2) ∈ sys.tr th curr)
    (l := succs) (H := by simp [← h_succs])
  generalize succs.attachWith _ _ = succs' at htmp
  rw [← htmp] ; clear htmp h_succs
  induction succs' generalizing sctx start with
  | nil => simp ; assumption
  | cons x succs ih =>
    rcases x with ⟨⟨label, postState⟩, h⟩ ; dsimp [List.foldlIdx] ; apply ih
    · rcases sctx with ⟨ctx, sg, ds, log, sq⟩
      dsimp only [tryExploreNeighbor] at *
      split <;> exact h_not_finished
    · clear ih
      rcases sctx with ⟨ctx, sg, ds, log, sq⟩
      rcases sctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_wf, h_init_incl, h_q_emp, h_closed⟩
      dsimp only [tryExploreNeighbor] at *
      have hwf' := sl.insertIfNew_wf h_wf (fp.view postState) (fun () => .step fpSt label start)
      cases hres : (sl.insertIfNew log (fp.view postState) (fun () => .step fpSt label start)).1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨-, hmem_eq, -⟩ := sl.insertIfNew_existing h_wf (fp.view postState) _ hres
        constructor
        · constructor
          · intro x st hq
            obtain ⟨hr, hm, hf⟩ := h_q_sound x st hq
            exact ⟨hr, (hmem_eq x).mpr hm, hf⟩
          · intro x hx
            exact h_vis_sound x ((hmem_eq x).mp hx)
        · exact hwf'
        · intro s hs; exact (hmem_eq _).mpr (h_init_incl s hs)
        · exact h_q_emp
        · intro hinj hfin u hu hne hlog hnotq l v htr
          exact (hmem_eq _).mpr (h_closed hinj hfin u hu hne ((hmem_eq _).mp hlog) hnotq l v htr)
      | true =>
        simp only [↓reduceIte]
        obtain ⟨-, hmem_new, -⟩ := sl.insertIfNew_new h_wf (fp.view postState) _ hres
        have h_post_reachable : sys.reachable postState :=
          .step curr postState h_reachable ⟨label, h⟩
        constructor
        · constructor
          · intro x st ⟨d, hd⟩
            rw [fQueue.mem_enqueue_iff] at hd
            rcases hd with hd | heq
            · obtain ⟨hr, hm, hf⟩ := h_q_sound x st ⟨d, hd⟩
              exact ⟨hr, (hmem_new x).mpr (Or.inl hm), hf⟩
            · cases heq
              exact ⟨h_post_reachable, (hmem_new _).mpr (Or.inr rfl), rfl⟩
          · intro x hx
            rcases (hmem_new x).mp hx with hm | rfl
            · exact h_vis_sound x hm
            · exact ⟨postState, h_post_reachable, rfl⟩
        · exact hwf'
        · intro s hs; exact (hmem_new _).mpr (Or.inl (h_init_incl s hs))
        · intro hfin; simp [h_not_finished] at hfin
        · intro hinj hfin u hu hne hlog hnotq l v htr
          rcases (hmem_new _).mp hlog with hm | heq
          · apply (hmem_new _).mpr; left
            apply h_closed hinj hfin u hu hne hm _ l v htr
            intro d hd
            exact hnotq d ((fQueue.mem_enqueue_iff ..).mpr (Or.inl hd))
          · exfalso
            have hu_eq : u = postState := hinj hu h_post_reachable heq
            subst hu_eq
            exact hnotq (depth + 1) ((fQueue.mem_enqueue_iff ..).mpr (Or.inr rfl))

theorem SequentialSearchContext.processSuccessors_add_to_seen
  {sctx : SequentialSearchContext σ κ σₕ T}
  (hwf : sl.WF sctx.log)
  {fpSt depth start succs} :
  letI res := sctx.processSuccessors fpSt depth start succs
  ∀ l v, (l, v) ∈ succs ∨ fp.view v ∈ sctx.log → (fp.view v) ∈ res.log := by
  unfold processSuccessors ; dsimp
  induction succs generalizing sctx start with
  | nil => simp
  | cons x succs ih =>
    rcases x with ⟨label, postState⟩
    rcases sctx with ⟨ctx, sg, ds, log, sq⟩
    dsimp [processSuccessors, List.foldlIdx, tryExploreNeighbor]
    have hwf' := sl.insertIfNew_wf hwf (fp.view postState) (fun () => .step fpSt label start)
    intro l v hv
    cases hres : (sl.insertIfNew log (fp.view postState) (fun () => .step fpSt label start)).1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hmem_p, hmem_eq, -⟩ := sl.insertIfNew_existing hwf (fp.view postState) _ hres
      apply ih hwf' l v
      rcases hv with hmem | hlog
      · rcases List.mem_cons.mp hmem with heq | htl
        · cases heq; exact Or.inr ((hmem_eq _).mpr hmem_p)
        · exact Or.inl htl
      · exact Or.inr ((hmem_eq _).mpr hlog)
    | true =>
      simp only [↓reduceIte]
      obtain ⟨-, hmem_new, -⟩ := sl.insertIfNew_new hwf (fp.view postState) _ hres
      apply ih hwf' l v
      rcases hv with hmem | hlog
      · rcases List.mem_cons.mp hmem with heq | htl
        · cases heq; exact Or.inr ((hmem_new _).mpr (Or.inr rfl))
        · exact Or.inl htl
      · exact Or.inr ((hmem_new _).mpr (Or.inl hlog))

theorem SequentialSearchContext.bfsStep_preserves_invs
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  {sctx : SequentialSearchContext σ κ σₕ T}
  (h_not_finished : sctx.base.hasFinished = false)
  (sctx_invs : SequentialSearchContextInvariants sys params .none sctx) :
  SequentialSearchContextInvariants sys params .none (sctx.bfsStep params th sys.tr) := by
  rcases sctx with ⟨ctx, sg, ds, log, sq⟩ ; rcases sctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_wf, h_init_incl, h_q_emp, h_closed⟩ ; dsimp only at * ; simp at h_q_sound
  simp [BaseSearchContext.hasFinished] at h_not_finished
  unfold SequentialSearchContext.bfsStep ; dsimp only
  rcases h_deq : sq.dequeue? with _ | ⟨⟨fpSt, curr, depth⟩, q_tail⟩ <;> dsimp only
  on_goal 1=>
    -- easy case
    constructor ; on_goal 1=> constructor
    all_goals (try dsimp only) ; try solve | assumption | grind
  -- simplify the depth expression
  generalize h_eq_nfd : (if depth > ctx.currentFrontierDepth then depth else ctx.currentFrontierDepth) = newFrontierDepth
  -- now process the state
  dsimp [SequentialSearchContext.processState]
  fun_cases BaseSearchContext.processState params th fpSt curr (sys.tr th curr) ctx
  rename_i hasSuccessfulTransition completedDepth newViolations
    earlyTermination h_eq_checkvio ctx' ctx''
  subst completedDepth ; dsimp only
  revert h_eq_checkvio ; fun_cases checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth hasSuccessfulTransition (sys.tr th curr).failures
  rename_i safetyViolations safetyViolation deadlock tmp1 tmp2
  intro htmp ; injection htmp with h_eq_newvio h_eq_earlyterm ; subst tmp1 tmp2
  -- see if early termination happened
  rcases earlyTermination with _ | earlyTermination
  on_goal 2=>
    -- early termination case
    subst ctx' ctx'' ; dsimp
    cases earlyTermination
    all_goals (try solve
      | dsimp
        constructor ; on_goal 1=> constructor
        -- nothing may be left for `dsimp only` to do: `trs` is `sys.tr th curr`, not a pair to project
        all_goals (try dsimp only at *) ; (try solve | assumption | grind))
  subst ctx' ctx'' ; dsimp ; rw [h_not_finished]
  -- normal case, in transit
  apply SequentialSearchContextInvariants.finish_stateInTransit (curr := curr)
  · apply SequentialSearchContext.processSuccessors_preserves_invs
    · rfl
    · grind
    · introv ; exact Transitions.mem_success_iff.symm
    · constructor ; on_goal 1=> constructor
      all_goals dsimp only [isStableClosed] at * ; try solve | assumption | grind
  · introv ; intro h1 ; apply SequentialSearchContext.processSuccessors_add_to_seen h_wf l v
    simp ; grind [Transitions.mem_success_iff]

/-! ### The log: what it says about the queued states and the recorded violations -/

section LogSound

variable {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}

theorem SequentialSearchContext.processSuccessors_log_sound_mono
  {sctx : SequentialSearchContext σ κ σₕ T} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (hls : SequentialSearchContext.LogSound sys params sctx rep dep)
  {fpSt : σₕ} {curr : σ} {depth : Nat}
  (hrep : rep fpSt = some curr) :
  ∃ rep' dep', (∀ x s, rep x = some s → rep' x = some s) ∧
    SequentialSearchContext.LogSound sys params
      (sctx.processSuccessors fpSt depth 0 (sys.tr th curr).successes) rep' dep' := by
  unfold processSuccessors ; dsimp
  rw [List.foldlIdx_eq_foldl_zipIdx, ← List.foldl_attach]
  generalize (sys.tr th curr).successes.zipIdx.attach = succs
  induction succs generalizing sctx rep dep with
  | nil => exact ⟨rep, dep, fun _ _ h => h, hls⟩
  | cons x succs ih =>
    rcases x with ⟨⟨⟨label, succ⟩, idx⟩, hmem⟩
    rcases sctx with ⟨ctx, sg, ds, log, sq⟩
    rcases hls with ⟨⟨hv, hf⟩, hwf, hlog, hq⟩
    dsimp only [List.foldl, tryExploreNeighbor] at *
    have hwf' := sl.insertIfNew_wf hwf (fp.view succ) (fun () => .step fpSt label idx)
    cases hres : (sl.insertIfNew log (fp.view succ) (fun () => .step fpSt label idx)).1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨-, -, hlook_eq⟩ := sl.insertIfNew_existing hwf (fp.view succ) _ hres
      exact ih ⟨⟨hv, hf⟩, hwf', hlook_eq ▸ hlog, hq⟩ hrep
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hnotseen, -, hlook_new⟩ := sl.insertIfNew_new hwf (fp.view succ) _ hres
      have hlook_none : sl.lookup log (fp.view succ) = none := by
        cases hl : sl.lookup log (fp.view succ) with
        | none => rfl
        | some e => exact absurd ((sl.mem_iff_isSome_lookup hwf _).mpr (by rw [hl]; rfl)) hnotseen
      have hrep_none : rep (fp.view succ) = none := by
        cases hr : rep (fp.view succ) with
        | none => rfl
        | some s =>
          have his := hlog.rep_mem (x := fp.view succ) (by rw [hr]; rfl)
          rw [hlook_none] at his; cases his
      have hle : ∀ x s, rep x = some s → repUpdate rep (fp.view succ) succ x = some s := by
        intro x s hxs; unfold repUpdate
        by_cases hxe : x = fp.view succ
        · subst hxe; rw [hrep_none] at hxs; cases hxs
        · have hkb : (x == fp.view succ) = false := beq_false_of_ne hxe
          simp [hkb, hxs]
      have hls1 : SequentialSearchContext.LogSound sys params
          ⟨ctx, LabelTable.inc label sg, LabelTable.inc label ds,
            (sl.insertIfNew log (fp.view succ) (fun () => .step fpSt label idx)).2,
            sq.enqueue ⟨fp.view succ, succ, depth + 1⟩⟩
          (repUpdate rep (fp.view succ) succ) (depUpdate dep (fp.view succ) (dep fpSt + 1)) :=
        ⟨⟨fun v hv' => (hv v hv').mono sys hle, hf.mono sys hle⟩,
         hwf',
         by rw [hlook_new] ; apply hlog.update_step <;> try trivial
            all_goals grind [List.mem_zipIdx_iff_getElem?],
         fun item hi => by
           rw [fQueue.mem_enqueue_iff] at hi
           rcases hi with hi | rfl
           · exact hle _ _ (hq item hi)
           · simp [repUpdate]⟩
      obtain ⟨rep', dep', hmono, hls'⟩ := ih hls1 (hle fpSt curr hrep)
      exact ⟨rep', dep', fun x s hs => hmono x s (hle x s hs), hls'⟩

theorem SequentialSearchContext.processSuccessors_log_sound
  {sctx : SequentialSearchContext σ κ σₕ T} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (hls : SequentialSearchContext.LogSound sys params sctx rep dep)
  {fpSt : σₕ} {curr : σ} {depth : Nat}
  (hrep : rep fpSt = some curr) :
  ∃ rep' dep', SequentialSearchContext.LogSound sys params
    (sctx.processSuccessors fpSt depth 0 (sys.tr th curr).successes) rep' dep' := by
  obtain ⟨rep', dep', _, hls'⟩ := processSuccessors_log_sound_mono params th hls hrep
  exact ⟨rep', dep', hls'⟩

theorem SequentialSearchContext.processState_log_sound
  {sctx : SequentialSearchContext σ κ σₕ T} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (hls : SequentialSearchContext.LogSound sys params sctx rep dep)
  {fpSt : σₕ} {depth : Nat} {curr : σ}
  (hrep : rep fpSt = some curr)
  {newFrontierDepth : Nat} :
  ∃ rep' dep', SequentialSearchContext.LogSound sys params
    (sctx.processState params th fpSt depth curr (sys.tr th curr) newFrontierDepth) rep' dep' := by
  rcases sctx with ⟨ctx, sg, ds, log, sq⟩
  rcases hls with ⟨⟨hv, hf⟩, hwf, hlog, hq⟩ ; dsimp only at *
  have hsound := BaseSearchContext.processState_sound sys params (fpSt := fpSt) (curr := curr) ctx hrep hv hf
  have hsnd := BaseSearchContext.processState_snd params th fpSt curr (sys.tr th curr) ctx
  unfold SequentialSearchContext.processState ; dsimp only
  generalize ctx.processState params th fpSt curr (sys.tr th curr) = pr at hsound hsnd ⊢
  rcases pr with ⟨ctx', outcomesOpt⟩
  dsimp only at *
  obtain ⟨hv', hf'⟩ := hsound
  rcases outcomesOpt with _ | succs
  · exact ⟨rep, dep, ⟨hv', hf'⟩, hwf, hlog, hq⟩
  · obtain rfl := hsnd _ rfl
    exact processSuccessors_log_sound params th ⟨⟨hv', hf'⟩, hwf, hlog, hq⟩ hrep

theorem SequentialSearchContext.bfsStep_log_sound
  {sctx : SequentialSearchContext σ κ σₕ T}
  (h : ∃ rep dep, SequentialSearchContext.LogSound sys params sctx rep dep) :
  ∃ rep dep, SequentialSearchContext.LogSound sys params (sctx.bfsStep params th sys.tr) rep dep := by
  obtain ⟨rep, dep, hls⟩ := h
  rcases sctx with ⟨ctx, sg, ds, log, sq⟩
  unfold bfsStep ; dsimp only
  rcases hdeq : sq.dequeue? with _ | ⟨⟨fpSt, curr, depth⟩, q_tail⟩ <;> dsimp only
  · rcases hls with ⟨⟨hv, _⟩, hwf, hlog, hq⟩ ; dsimp only at *
    exact ⟨rep, dep, ⟨hv, by simp [TerminationSound]⟩, hwf, hlog, hq⟩
  · have hmem : (⟨fpSt, curr, depth⟩ : QueueItem σₕ σ) ∈ sq := fQueue.mem_of_dequeue _ _ _ hdeq
    have hrep := hls.queue_rep _ hmem
    have hls' : SequentialSearchContext.LogSound sys params ⟨ctx, sg, ds, log, q_tail⟩ rep dep :=
      ⟨hls.toViolationTerminationSound, hls.log_wf, hls.log_invs,
        fun item hitem => hls.queue_rep item (fQueue.mem_of_mem_dequeue_tail _ _ _ _ hdeq hitem)⟩
    exact processState_log_sound params th hls' hrep

end LogSound

section StreamingProofs

private theorem foldl_flip_cons_eq_reverse {α : Type} (l : List α) :
    l.foldl (fun acc x => x :: acc) [] = l.reverse := by
  simp [List.foldl_flip_cons_eq_append]

private theorem processSuccessors_base_eq
    (fpSt : σₕ) (depth start : Nat) (succs : List (κ × σ))
    (sctx : SequentialSearchContext σ κ σₕ T) :
    (sctx.processSuccessors fpSt depth start succs).base = sctx.base := by
  unfold SequentialSearchContext.processSuccessors
  induction succs generalizing sctx start with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨label, postState⟩
    simp only [List.foldlIdx_cons]
    rw [ih]
    rcases sctx with ⟨ctx, sg, ds, log, sq⟩
    dsimp only [SequentialSearchContext.tryExploreNeighbor]
    split <;> rfl

private theorem processSuccessors_with_base
    (fpSt : σₕ) (depth start : Nat) (succs : List (κ × σ))
    (ctx₁ ctx₂ : BaseSearchContext σ κ σₕ) (sg ds : T Nat)
    (log : sl.Table κ) (sq : fQueue (QueueItem σₕ σ)) :
    let res := (SequentialSearchContext.mk ctx₁ sg ds log sq).processSuccessors fpSt depth start succs
    (SequentialSearchContext.mk ctx₂ sg ds log sq).processSuccessors fpSt depth start succs =
      ⟨ctx₂, res.statesGenerated, res.distinctStates, res.log, res.queue⟩ := by
  unfold SequentialSearchContext.processSuccessors
  induction succs generalizing sg ds log sq start with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨label, postState⟩
    simp only [List.foldlIdx_cons, SequentialSearchContext.tryExploreNeighbor]
    split <;> exact ih (start + 1) _ _ _ _

theorem SequentialSearchContext.bfsStepStreaming_preserves_invs
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : SequentialFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  {sctx : SequentialSearchContext σ κ σₕ T}
  (h_not_finished : sctx.base.hasFinished = false)
  (sctx_invs : SequentialSearchContextInvariants sys params .none sctx) :
  SequentialSearchContextInvariants sys params .none (sctx.bfsStepStreaming (sys := sys) params th foldTr) := by
  rcases sctx with ⟨ctx, sg, ds, log, sq⟩
  unfold SequentialSearchContext.bfsStepStreaming
  rcases h_deq : sq.dequeue? with _ | ⟨⟨fpSt, curr, depth⟩, q_tail⟩
  · have hstep := SequentialSearchContext.bfsStep_preserves_invs (sys := sys) params th h_not_finished sctx_invs
    simpa [SequentialSearchContext.bfsStep, h_deq] using hstep
  · simp only [h_deq]
    generalize h_eq_nfd : (if depth > ctx.currentFrontierDepth then depth else ctx.currentFrontierDepth) = newFrontierDepth
    unfold SequentialSearchContext.processStateStreaming
    by_cases hpre : !(violatedInvariantNames params th curr).isEmpty ||
        params.earlyTerminationConditions.any (fun
          | .reachedDepthBound bound => ctx.completedDepth >= bound
          | _ => false)
    · simp only [hpre]
      have hstep := SequentialSearchContext.bfsStep_preserves_invs (sys := sys) params th h_not_finished sctx_invs
      simpa [SequentialSearchContext.bfsStep, h_deq, h_eq_nfd] using hstep
    · simp only [hpre]
      have hpre' : (violatedInvariantNames params th curr).isEmpty = true ∧
          (params.earlyTerminationConditions.any fun
            | .reachedDepthBound bound => ctx.completedDepth >= bound
            | _ => false) = false := by
        simpa [Bool.or_eq_true, Bool.not_eq_true'] using hpre
      simp only [hfold, foldl_flip_cons_eq_reverse]
      have hbase : ((SequentialSearchContext.mk ctx sg ds log q_tail).processSuccessors fpSt depth 0 (sys.tr th curr).successes).base = ctx :=
        processSuccessors_base_eq _ _ _ _ _
      change SequentialSearchContextInvariants sys params .none
        (let res := (SequentialSearchContext.mk ctx sg ds log q_tail).processSuccessors fpSt depth 0 (sys.tr th curr).successes
         if ((sys.tr th curr).successes.length > 0 && (sys.tr th curr).failures.reverse.isEmpty) = true then
           ⟨{ res.base with currentFrontierDepth := newFrontierDepth, statesFound := res.base.statesFound + (sys.tr th curr).successes.length },
            res.statesGenerated, res.distinctStates, res.log, res.queue⟩
         else
           let failures := (sys.tr th curr).failures.reverse.reverse
           let hasSuccessfulTransition := decide ((sys.tr th curr).successes.length > 0)
           let (newViolations, earlyTermination) :=
             checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth hasSuccessfulTransition failures
           let ctx'' : BaseSearchContext σ κ σₕ := { res.base with violatingStates := newViolations ++ res.base.violatingStates }
           match earlyTermination with
           | some x => ⟨{ ctx'' with finished := some (.earlyTermination x), currentFrontierDepth := newFrontierDepth }, res.statesGenerated, res.distinctStates, res.log, res.queue⟩
           | none => ⟨{ ctx'' with currentFrontierDepth := newFrontierDepth, statesFound := ctx''.statesFound + (sys.tr th curr).successes.length }, res.statesGenerated, res.distinctStates, res.log, res.queue⟩)
      generalize hres : (SequentialSearchContext.mk ctx sg ds log q_tail).processSuccessors fpSt depth 0 (sys.tr th curr).successes = res at hbase ⊢
      rcases res with ⟨ctx', sg', ds', log', sq'⟩
      dsimp only at hbase; subst ctx'
      by_cases hfast : (sys.tr th curr).successes.length > 0 && (sys.tr th curr).failures.reverse.isEmpty
      · simp only [hfast]
        have ⟨hlen, hfail⟩ : 0 < (sys.tr th curr).successes.length ∧ (sys.tr th curr).failures = [] := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.reverse_eq_nil_iff] at hfast
          exact hfast
        have hnonempty : (!(sys.tr th curr).successes.isEmpty) = true := by
          cases h : (sys.tr th curr).successes with
          | nil => simp [h] at hlen
          | cons _ _ => rfl
        have hchk := checkViolationsAndMaybeTerminate_no_violation (κ := κ) params th fpSt curr ctx.completedDepth hpre'.1 hpre'.2
        have hstep := SequentialSearchContext.bfsStep_preserves_invs (sys := sys) params th h_not_finished sctx_invs
        simp only [SequentialSearchContext.bfsStep, h_deq, h_eq_nfd, SequentialSearchContext.processState,
          BaseSearchContext.processState, hnonempty, hfail, hchk, List.nil_append, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at hstep
        have hcomm := processSuccessors_with_base fpSt depth 0 (sys.tr th curr).successes
          ctx { ctx with currentFrontierDepth := newFrontierDepth, statesFound := ctx.statesFound + (sys.tr th curr).successes.length }
          sg ds log q_tail
        simp only [hres] at hcomm
        simpa [hcomm] using hstep
      · simp only [hfast]
        have hrev : (sys.tr th curr).failures.reverse.reverse = (sys.tr th curr).failures := List.reverse_reverse _
        have hnonempty : decide ((sys.tr th curr).successes.length > 0) = !(sys.tr th curr).successes.isEmpty := by
          cases (sys.tr th curr).successes <;> rfl
        rw [hrev, hnonempty]
        rcases hchk : checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth
            (!(sys.tr th curr).successes.isEmpty) (sys.tr th curr).failures with ⟨newViolations, earlyTermination⟩
        rcases earlyTermination with _ | earlyReason
        · dsimp only
          have hstep := SequentialSearchContext.bfsStep_preserves_invs (sys := sys) params th h_not_finished sctx_invs
          simp only [SequentialSearchContext.bfsStep, h_deq, h_eq_nfd, SequentialSearchContext.processState,
            BaseSearchContext.processState, hchk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hstep
          have hcomm := processSuccessors_with_base fpSt depth 0 (sys.tr th curr).successes
            ctx { ctx with
              violatingStates := newViolations ++ ctx.violatingStates
              currentFrontierDepth := newFrontierDepth
              statesFound := ctx.statesFound + (sys.tr th curr).successes.length }
            sg ds log q_tail
          simp only [hres] at hcomm
          simpa [hcomm] using hstep
        · dsimp only
          simp [BaseSearchContext.hasFinished] at h_not_finished
          rcases sctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_wf, h_init_incl, h_q_emp, h_closed⟩
          simp only at h_q_sound h_vis_sound h_wf h_init_incl h_q_emp h_closed
          have h_curr_mem : (⟨fpSt, curr, depth⟩ : QueueItem σₕ σ) ∈ sq := fQueue.mem_of_dequeue _ _ _ h_deq
          have h_curr_reach : sys.reachable curr := (h_q_sound fpSt curr ⟨depth, h_curr_mem⟩).1
          have h_qtail_invs : SequentialSearchContextInvariants sys params (.some curr) ⟨ctx, sg, ds, log, q_tail⟩ := by
            constructor
            · constructor
              · intro x st ⟨d, hd⟩
                exact h_q_sound x st ⟨d, fQueue.mem_of_mem_dequeue_tail _ _ _ _ h_deq hd⟩
              · exact h_vis_sound
            · exact h_wf
            · exact h_init_incl
            · intro hfin; simp [h_not_finished] at hfin
            · intro hinj hfin u hu hne hlog hnotq l v htr
              apply h_closed hinj hfin u hu (by simp) hlog _ l v htr
              intro d hd
              rcases (fQueue.mem_dequeue_iff _ _ _ _ h_deq).mp hd with htail | heq
              · exact hnotq d htail
              · cases heq; exact hne (Option.mem_some_self _)
          have h_succ_invs := SequentialSearchContext.processSuccessors_preserves_invs (sys := sys) params th
            (fpSt := fpSt) (depth := depth)
            h_not_finished 0 curr h_curr_reach (fun _ _ => Transitions.mem_success_iff.symm) h_qtail_invs
          rw [hres] at h_succ_invs
          rcases h_succ_invs with ⟨⟨hqs', hvs'⟩, hwf', hinit', -, -⟩
          constructor
          · exact ⟨hqs', hvs'⟩
          · exact hwf'
          · exact hinit'
          · intro h; simp at h
          · intro _ h; simp at h

theorem SequentialSearchContext.bfsStepStreaming_log_sound
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : SequentialFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  {sctx : SequentialSearchContext σ κ σₕ T}
  (h : ∃ rep dep, SequentialSearchContext.LogSound sys params sctx rep dep) :
  ∃ rep dep, SequentialSearchContext.LogSound sys params (sctx.bfsStepStreaming (sys := sys) params th foldTr) rep dep := by
  obtain ⟨rep, dep, hls⟩ := h
  rcases sctx with ⟨ctx, sg, ds, log, sq⟩
  unfold SequentialSearchContext.bfsStepStreaming
  rcases h_deq : sq.dequeue? with _ | ⟨⟨fpSt, curr, depth⟩, q_tail⟩
  · have hstep := SequentialSearchContext.bfsStep_log_sound (sys := sys) params th ⟨rep, dep, hls⟩
    simpa [SequentialSearchContext.bfsStep, h_deq] using hstep
  · simp only [h_deq]
    generalize h_eq_nfd : (if depth > ctx.currentFrontierDepth then depth else ctx.currentFrontierDepth) = newFrontierDepth
    unfold SequentialSearchContext.processStateStreaming
    by_cases hpre : !(violatedInvariantNames params th curr).isEmpty ||
        params.earlyTerminationConditions.any (fun
          | .reachedDepthBound bound => ctx.completedDepth >= bound
          | _ => false)
    · simp only [hpre]
      have hstep := SequentialSearchContext.bfsStep_log_sound (sys := sys) params th ⟨rep, dep, hls⟩
      simpa [SequentialSearchContext.bfsStep, h_deq, h_eq_nfd] using hstep
    · simp only [hpre]
      have hpre' : (violatedInvariantNames params th curr).isEmpty = true ∧
          (params.earlyTerminationConditions.any fun
            | .reachedDepthBound bound => ctx.completedDepth >= bound
            | _ => false) = false := by
        simpa [Bool.or_eq_true, Bool.not_eq_true'] using hpre
      simp only [hfold, foldl_flip_cons_eq_reverse]
      have hbase : ((SequentialSearchContext.mk ctx sg ds log q_tail).processSuccessors fpSt depth 0 (sys.tr th curr).successes).base = ctx :=
        processSuccessors_base_eq _ _ _ _ _
      change ∃ rep' dep', SequentialSearchContext.LogSound sys params
        (let res := (SequentialSearchContext.mk ctx sg ds log q_tail).processSuccessors fpSt depth 0 (sys.tr th curr).successes
         if ((sys.tr th curr).successes.length > 0 && (sys.tr th curr).failures.reverse.isEmpty) = true then
           ⟨{ res.base with currentFrontierDepth := newFrontierDepth, statesFound := res.base.statesFound + (sys.tr th curr).successes.length },
            res.statesGenerated, res.distinctStates, res.log, res.queue⟩
         else
           let failures := (sys.tr th curr).failures.reverse.reverse
           let hasSuccessfulTransition := decide ((sys.tr th curr).successes.length > 0)
           let (newViolations, earlyTermination) :=
             checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth hasSuccessfulTransition failures
           let ctx'' : BaseSearchContext σ κ σₕ := { res.base with violatingStates := newViolations ++ res.base.violatingStates }
           match earlyTermination with
           | some x => ⟨{ ctx'' with finished := some (.earlyTermination x), currentFrontierDepth := newFrontierDepth }, res.statesGenerated, res.distinctStates, res.log, res.queue⟩
           | none => ⟨{ ctx'' with currentFrontierDepth := newFrontierDepth, statesFound := ctx''.statesFound + (sys.tr th curr).successes.length }, res.statesGenerated, res.distinctStates, res.log, res.queue⟩) rep' dep'
      generalize hres : (SequentialSearchContext.mk ctx sg ds log q_tail).processSuccessors fpSt depth 0 (sys.tr th curr).successes = res at hbase ⊢
      rcases res with ⟨ctx', sg', ds', log', sq'⟩
      dsimp only at hbase; subst ctx'
      by_cases hfast : (sys.tr th curr).successes.length > 0 && (sys.tr th curr).failures.reverse.isEmpty
      · simp only [hfast]
        have ⟨hlen, hfail⟩ : 0 < (sys.tr th curr).successes.length ∧ (sys.tr th curr).failures = [] := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.reverse_eq_nil_iff] at hfast
          exact hfast
        have hnonempty : (!(sys.tr th curr).successes.isEmpty) = true := by
          cases h : (sys.tr th curr).successes with
          | nil => simp [h] at hlen
          | cons _ _ => rfl
        have hchk := checkViolationsAndMaybeTerminate_no_violation (κ := κ) params th fpSt curr ctx.completedDepth hpre'.1 hpre'.2
        have hstep := SequentialSearchContext.bfsStep_log_sound (sys := sys) params th ⟨rep, dep, hls⟩
        simp only [SequentialSearchContext.bfsStep, h_deq, h_eq_nfd, SequentialSearchContext.processState,
          BaseSearchContext.processState, hnonempty, hfail, hchk, List.nil_append, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at hstep
        have hcomm := processSuccessors_with_base fpSt depth 0 (sys.tr th curr).successes
          ctx { ctx with currentFrontierDepth := newFrontierDepth, statesFound := ctx.statesFound + (sys.tr th curr).successes.length }
          sg ds log q_tail
        simp only [hres] at hcomm
        simpa [hcomm] using hstep
      · simp only [hfast]
        have hrev : (sys.tr th curr).failures.reverse.reverse = (sys.tr th curr).failures := List.reverse_reverse _
        have hnonempty : decide ((sys.tr th curr).successes.length > 0) = !(sys.tr th curr).successes.isEmpty := by
          cases (sys.tr th curr).successes <;> rfl
        rw [hrev, hnonempty]
        rcases hchk : checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth
            (!(sys.tr th curr).successes.isEmpty) (sys.tr th curr).failures with ⟨newViolations, earlyTermination⟩
        rcases earlyTermination with _ | earlyReason
        · dsimp only
          have hstep := SequentialSearchContext.bfsStep_log_sound (sys := sys) params th ⟨rep, dep, hls⟩
          simp only [SequentialSearchContext.bfsStep, h_deq, h_eq_nfd, SequentialSearchContext.processState,
            BaseSearchContext.processState, hchk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hstep
          have hcomm := processSuccessors_with_base fpSt depth 0 (sys.tr th curr).successes
            ctx { ctx with
              violatingStates := newViolations ++ ctx.violatingStates
              currentFrontierDepth := newFrontierDepth
              statesFound := ctx.statesFound + (sys.tr th curr).successes.length }
            sg ds log q_tail
          simp only [hres] at hcomm
          simpa [hcomm] using hstep
        · dsimp only
          have hmem : (⟨fpSt, curr, depth⟩ : QueueItem σₕ σ) ∈ sq := fQueue.mem_of_dequeue _ _ _ h_deq
          have hrep : rep fpSt = some curr := hls.queue_rep _ hmem
          have hls_tail : SequentialSearchContext.LogSound sys params ⟨ctx, sg, ds, log, q_tail⟩ rep dep :=
            ⟨hls.toViolationTerminationSound, hls.log_wf, hls.log_invs,
              fun item hitem => hls.queue_rep item (fQueue.mem_of_mem_dequeue_tail _ _ _ _ h_deq hitem)⟩
          obtain ⟨rep', dep', hmono, hls'⟩ :=
            SequentialSearchContext.processSuccessors_log_sound_mono params th hls_tail hrep
          rw [hres] at hls'
          have hrep' : rep' fpSt = some curr := hmono fpSt curr hrep
          have hchk_sound := checkViolationsAndMaybeTerminate_sound sys params (fpSt := fpSt) (curr := curr) ctx.completedDepth hrep'
          rw [hchk] at hchk_sound
          obtain ⟨hvio_new, hterm_new⟩ := hchk_sound
          refine ⟨rep', dep', ⟨?_, ?_⟩, hls'.log_wf, hls'.log_invs, hls'.queue_rep⟩
          · intro v hv
            rcases List.mem_append.mp hv with hv | hv
            · exact hvio_new v hv
            · exact hls'.violations_sound v hv
          · exact hterm_new earlyReason rfl

end StreamingProofs

omit th in
/-- `sctx` marked as cancelled, which finishes it. -/
def LawfulSequentialSearchContext.setCancelled {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (sctx : LawfulSequentialSearchContext (fp := fp) sys params) :
  { sctx : LawfulSequentialSearchContext (fp := fp) sys params // sctx.val.base.finished.isSome } :=
  let ⟨⟨ctx, sg, ds, log, sq⟩, h_sctx⟩ := sctx
  ⟨⟨⟨{ ctx with finished := some (.earlyTermination .cancelled) }, sg, ds, log, sq⟩,
    ⟨SequentialSearchContextInvariants.setCancelled sys params h_sctx.1,
      h_sctx.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, SequentialSearchContext.LogSound.setCancelled sys params h⟩⟩⟩,
    rfl⟩

omit th in
/-- `sctx` marked as having reached the configured state bound, which finishes it. -/
def LawfulSequentialSearchContext.setReachedStateBound {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (sctx : LawfulSequentialSearchContext (fp := fp) sys params) (states : Nat) :
  { sctx : LawfulSequentialSearchContext (fp := fp) sys params // sctx.val.base.finished.isSome } :=
  let ⟨⟨ctx, sg, ds, log, sq⟩, h_sctx⟩ := sctx
  ⟨⟨⟨{ ctx with finished := some (.earlyTermination (.reachedStateBound states)) }, sg, ds, log, sq⟩,
    ⟨SequentialSearchContextInvariants.setReachedStateBound sys params h_sctx.1,
      h_sctx.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, SequentialSearchContext.LogSound.setReachedStateBound sys params h⟩⟩⟩,
    rfl⟩

omit th in
/-- The search loop of `breadthFirstSearchSequential`, from `sctx`. It returns only once the search
has finished, so the context it returns records why. Marked `@[specialize]` so the monomorphic
streaming `foldTr` function specializes directly into the BFS loop and eliminates closure/indirect-call
overhead per state and per transition. -/
@[specialize]
def breadthFirstSearchSequential.loop {m : Type → Type}
  [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] [Display κ]
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (foldTr : SequentialFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  (updateTimeInterval : Nat)
  (progressInstanceId : Nat)
  (cancelToken : IO.CancelToken)
  (maxStates : Nat)
  (sctx : LawfulSequentialSearchContext (fp := fp) sys params)
  (lastUpdateTime : Nat)
  (stepsSinceCheck : UInt32) :
  m { sctx : LawfulSequentialSearchContext (fp := fp) sys params // sctx.val.base.finished.isSome } := do
  if h_finished : sctx.val.base.finished.isSome then
    return ⟨sctx, h_finished⟩
  else
    have h_not_finished : sctx.val.base.hasFinished = false := by
      simpa [BaseSearchContext.hasFinished] using h_finished
    let sctx_val := sctx.val
    have h_sctx := sctx.property
    let oldFrontierDepth := sctx_val.base.currentFrontierDepth
    let sctx' := sctx_val.bfsStepStreaming (sys := sys) params th foldTr
    have h_sctx' : SequentialSearchContextInvariants sys params .none sctx' ∧
        ∃ rep dep, SequentialSearchContext.LogSound sys params sctx' rep dep :=
      ⟨SequentialSearchContext.bfsStepStreaming_preserves_invs params th foldTr hfold h_not_finished h_sctx.1,
        SequentialSearchContext.bfsStepStreaming_log_sound params th foldTr hfold h_sctx.2⟩
    match heq : sctx' with
    | ⟨ctx', sg', ds', log', sq'⟩ =>
      -- If we found a violation, mark it so handoff is prevented
      if ctx'.finished.isSome then
        trySetViolationFound progressInstanceId ctx'
      if ctx'.currentFrontierDepth > oldFrontierDepth then
        updateProgressDuringBFS progressInstanceId ctx' (LabelTable.zipWith (κ := κ) ActionStat.mk sg' ds') sq'.size (sl.size log')
      let sctx : LawfulSequentialSearchContext (fp := fp) sys params := Subtype.mk ⟨ctx', sg', ds', log', sq'⟩ (heq.symm ▸ h_sctx')
      if maxStates > 0 && sl.size log' >= maxStates && !ctx'.finished.isSome then
        return sctx.setReachedStateBound params (sl.size log')
      let nextSteps := stepsSinceCheck + 1
      if nextSteps < 4096 then
        breadthFirstSearchSequential.loop sys foldTr hfold updateTimeInterval progressInstanceId cancelToken maxStates sctx lastUpdateTime nextSteps
      else
        let newtime? ← checkCancellationWithPeriodicUpdate progressInstanceId lastUpdateTime updateTimeInterval cancelToken ctx' (LabelTable.zipWith (κ := κ) ActionStat.mk sg' ds') sq'.size (sl.size log')
        match newtime? with
        | .updateTime t => breadthFirstSearchSequential.loop sys foldTr hfold updateTimeInterval progressInstanceId cancelToken maxStates sctx t 0
        | .searchCancelled => return sctx.setCancelled params
        | .noUpdate => breadthFirstSearchSequential.loop sys foldTr hfold updateTimeInterval progressInstanceId cancelToken maxStates sctx lastUpdateTime 0
partial_fixpoint

omit th in
@[inline]
def breadthFirstSearchSequential {m : Type → Type}
  [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] [Display κ]
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (updateTimeInterval : Nat)
  (progressInstanceId : Nat)
  (cancelToken : IO.CancelToken)
  (folder : TransitionFolder sys := .ofTr sys) :
  m { sctx : LawfulSequentialSearchContext (fp := fp) sys params // sctx.val.base.finished.isSome } := do
  let maxStates := params.earlyTerminationConditions.foldl (init := 0) fun acc c =>
    match c with
    | .reachedStateBound n => if acc == 0 then n else min acc n
    | _ => acc
  let res ← breadthFirstSearchSequential.loop (fp := fp) params sys
    (fun th' st initS onS initF onF => folder.foldTr th' st initS onS initF onF)
    (fun th' st initS onS initF onF => folder.foldTr_eq th' st initS onS initF onF)
    updateTimeInterval progressInstanceId cancelToken maxStates
    (Subtype.mk (SequentialSearchContext.initial sys) (SequentialSearchContext.initial_invs sys params)) 0 0
  let ⟨⟨⟨ctx, sg, ds, log, sq⟩, _⟩, _⟩ := res
  updateProgressDuringBFS progressInstanceId ctx (LabelTable.zipWith (κ := κ) ActionStat.mk sg ds) sq.size (sl.size log)
  return res

end Veil.ModelChecker.Concrete

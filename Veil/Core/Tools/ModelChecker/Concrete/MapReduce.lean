module

public import Veil.Core.Tools.ModelChecker.Concrete.MapReduceLemmas
public import Veil.Core.Tools.ModelChecker.Concrete.Progress
public import Veil.Core.Tools.ModelChecker.Concrete.Subtypes
public import Veil.Util.ListSplit

public section

namespace Veil.ModelChecker.Concrete
open Veil

attribute [local grind =] ShardedUSize.contains_iff_mem
attribute [local simp] ShardedUSize.contains_iff_mem ShardedUSize.not_mem_empty

-- NOTE: Before the section variables, since `numShards` cannot name a declaration while it names one.
private theorem not_too_small_not_too_large (n : Nat) :
  let t := max 1 (min n 4294967295)
  0 < USize.ofNat t ∧ t < USize.size := by
  apply (fun (p : _ → _) q => And.intro (p q) q)
  · intro h ; simp [USize.lt_ofNat_iff h]; omega
  · cases USize.size_eq <;> rename_i h <;> rw [h] <;> omega

/-- The number of shards of the parallel search's seen set: the number of sub-tasks, between 1 and
`2³² - 1`. -/
def _root_.Veil.ModelChecker.ParallelConfig.numShards (cfg : ParallelConfig) : PosUSize :=
  ⟨USize.ofNat (max 1 (min cfg.numSubTasks 4294967295)), (not_too_small_not_too_large cfg.numSubTasks).1⟩

variable {ρ σ κ σₕ : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] [MapShard σₕ (LogEntry σₕ κ) Shard] {numShards : PosUSize}

@[inline]
def MapReduceSearchContextLocal.hasFinished (lctx : MapReduceSearchContextLocal σ κ σₕ T) : Bool :=
  lctx.base.hasFinished

/-- Non-erased single-threaded box around `globalSeen` allocated once per worker task.
Capturing this box (instead of the multi-threaded `globalSeen` directly) in the `foldTr`
callback ensures `lean_apply_4` only touches a thread-local non-atomic refcount instead of
bouncing `globalSeen`'s atomic refcount across all cores on every transition. -/
private structure LocalGlobalSeenBox (σₕ κ Shard : Type) [Hashable σₕ] [Membership σₕ Shard]
    (numShards : PosUSize) where
  val : MapReduceGlobalSeen σₕ κ Shard numShards
  tag : UInt8 := 0

/-- Out-of-line borrowed membership check on `globalSeen`. Keeping this `@[noinline]` prevents
Lean's reuse analysis from taking an owned reference to `globalSeen` or its shard inside the
worker's hot loop, eliminating cross-thread atomic RC traffic on every generated transition. -/
@[noinline, specialize]
private def globalSeenContains {σₕ κ Shard : Type} [BEq σₕ] [Hashable σₕ] [Membership σₕ Shard]
    [KeyShard σₕ Shard] {numShards : PosUSize}
    (gs : @& MapReduceGlobalSeen σₕ κ Shard numShards) (k : @& σₕ) : Bool :=
  gs.contains k

private theorem globalSeenContains_eq {σₕ κ Shard : Type} [BEq σₕ] [Hashable σₕ] [Membership σₕ Shard]
    [KeyShard σₕ Shard] {numShards : PosUSize}
    (gs : MapReduceGlobalSeen σₕ κ Shard numShards) (k : σₕ) :
    globalSeenContains gs k = gs.contains k := rfl

attribute [local simp] globalSeenContains_eq
attribute [local grind =] globalSeenContains_eq

section

variable (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)

-- FIXME: The logic of `tryExploreNeighbor`, `processSuccessors`, and `processState`
-- seems very similar to the sequential processing logic. We should try to unify them

/-- Process a single neighbor in the local context: the `idx`-th success of the state with
fingerprint `fpSt`. `globalSeen` is the main context's seen set, used to check if a state is
already globally seen. The new item carries its log entry, so that the merge of the round keeps
the entry together with the state. The worker counts the transition only, not the neighbor as a
distinct state even when it is new to the worker: other workers may find it in the same round, so
the merge counts it (`mergeShard`). -/
def MapReduceSearchContextLocal.tryExploreNeighbor
  (fpSt : @& σₕ) (idx : Nat)
  (lctx : MapReduceSearchContextLocal σ κ σₕ T)
  (label : @& κ) (succ : σ) : MapReduceSearchContextLocal σ κ σₕ T :=
  let ⟨ctx, generated, seen, q⟩ := lctx
  let generated := LabelTable.modify label (· + 1) generated
  let fingerprint := fp.view succ
  if globalSeenContains globalSeen fingerprint || seen.contains fingerprint then
    ⟨ctx, generated, seen, q⟩
  else
    ⟨ctx, generated, seen.insert fingerprint, ⟨fingerprint, succ, .step fpSt label idx⟩ :: q⟩

/-- Borrowed-box variant of `tryExploreNeighbor` for the streaming `foldTr` callback. -/
@[inline]
private def MapReduceSearchContextLocal.tryExploreNeighborBoxed
  (gsBox : @& LocalGlobalSeenBox σₕ κ Shard numShards)
  (fpSt : @& σₕ) (idx : Nat)
  (lctx : MapReduceSearchContextLocal σ κ σₕ T)
  (label : @& κ) (succ : σ) : MapReduceSearchContextLocal σ κ σₕ T :=
  let ⟨ctx, generated, seen, q⟩ := lctx
  let generated := LabelTable.modify label (· + 1) generated
  let fingerprint := fp.view succ
  if globalSeenContains gsBox.val fingerprint || seen.contains fingerprint then
    ⟨ctx, generated, seen, q⟩
  else
    ⟨ctx, generated, seen.insert fingerprint, ⟨fingerprint, succ, .step fpSt label idx⟩ :: q⟩

/-- Process all successors of a state in the local context, recording their indices from `start`. -/
@[inline]
def MapReduceSearchContextLocal.processSuccessors
  (fpSt : σₕ)
  (start : Nat)
  (successors : List (κ × σ))
  (lctx : MapReduceSearchContextLocal σ κ σₕ T) : MapReduceSearchContextLocal σ κ σₕ T :=
  successors.foldlIdx (start := start) (init := lctx) fun i current_lctx (label, postState) =>
    MapReduceSearchContextLocal.tryExploreNeighbor globalSeen fpSt i current_lctx label postState

/-- Process a single state: check violations via BaseSearchContext.processState,
    then process successors if no early termination. -/
def MapReduceSearchContextLocal.processState
  (params : SearchParameters ρ σ) (th : ρ)
  (fpSt : σₕ) (curr : σ)
  (trs : Transitions κ Int σ)
  (lctx : MapReduceSearchContextLocal σ κ σₕ T) : MapReduceSearchContextLocal σ κ σₕ T :=
  let ⟨ctx, generated, seen, q⟩ := lctx
  let (ctx', outcomesOpt) := ctx.processState params th fpSt curr trs
  match outcomesOpt with
  | none => ⟨ctx', generated, seen, q⟩
  | some successfulTransitions =>
    -- CHECK Is it useful/possible to remove the call to `successfulTransitions.length`?
    let ctx'' := { ctx' with statesFound := ctx'.statesFound + successfulTransitions.length }
    MapReduceSearchContextLocal.processSuccessors globalSeen fpSt 0 successfulTransitions
      ⟨ctx'', generated, seen, q⟩

/-- Monomorphic streaming fold function specialized for parallel MapReduce worker contexts. -/
abbrev MapReduceFoldTr (ρ σ κ σₕ : Type) (T : Type → Type) [StateFingerprint σ σₕ] [LabelTable κ T] :=
  ρ → σ → MapReduceSearchContextLocal σ κ σₕ T →
  (Nat → MapReduceSearchContextLocal σ κ σₕ T → κ → σ → MapReduceSearchContextLocal σ κ σₕ T) →
  List (FailedTransition κ Int σ) →
  (List (FailedTransition κ Int σ) → FailedTransition κ Int σ → List (FailedTransition κ Int σ)) →
  Nat × MapReduceSearchContextLocal σ κ σₕ T × List (FailedTransition κ Int σ)

/-- Process a single state in a parallel worker by streaming its transitions through `foldTr`
directly into `lctx`, avoiding intermediate `Transitions` (`List (κ × σ)`) allocations. -/
@[inline]
def MapReduceSearchContextLocal.processStateStreaming
  (params : SearchParameters ρ σ) (th : ρ)
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (fpSt : σₕ) (curr : σ)
  (lctx : MapReduceSearchContextLocal σ κ σₕ T) : MapReduceSearchContextLocal σ κ σₕ T :=
  let safetyViolations := violatedInvariantNames params th curr
  let completedDepth := lctx.base.completedDepth
  let depthBoundHit := params.earlyTerminationConditions.any fun
    | .reachedDepthBound bound => completedDepth >= bound
    | _ => false
  if !safetyViolations.isEmpty || depthBoundHit then
    lctx.processState globalSeen params th fpSt curr (sys.tr th curr)
  else
    let (numSuccs, ⟨ctx', generated', seen', q'⟩, failuresRev) :=
      foldTr th curr lctx
        (fun i current_lctx label postState =>
          MapReduceSearchContextLocal.tryExploreNeighbor globalSeen fpSt i current_lctx label postState)
        ([] : List (FailedTransition κ Int σ))
        (fun fs f => f :: fs)
    if numSuccs > 0 && failuresRev.isEmpty then
      ⟨{ ctx' with statesFound := ctx'.statesFound + numSuccs }, generated', seen', q'⟩
    else
      let failures := failuresRev.reverse
      let hasSuccessfulTransition := numSuccs > 0
      let (newViolations, earlyTermination) :=
        checkViolationsAndMaybeTerminate params th fpSt curr completedDepth hasSuccessfulTransition failures
      let ctx'' : BaseSearchContext σ κ σₕ := { ctx' with violatingStates := newViolations ++ ctx'.violatingStates }
      match earlyTermination with
      | some x =>
        ⟨{ ctx'' with finished := some (.earlyTermination x) }, generated', seen', q'⟩
      | none =>
        ⟨{ ctx'' with statesFound := ctx''.statesFound + numSuccs }, generated', seen', q'⟩

/-- Process a single state in a parallel worker by streaming its transitions through `foldTr`
directly into `lctx`, capturing the thread-local `gsBox` instead of the multi-threaded
`globalSeen` directly so `lean_apply_4` never bounces `globalSeen`'s atomic refcount. -/
@[inline]
private def MapReduceSearchContextLocal.processStateStreamingBoxed
  (gsBox : @& LocalGlobalSeenBox σₕ κ Shard numShards)
  (params : SearchParameters ρ σ) (th : ρ)
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (fpSt : σₕ) (curr : σ)
  (lctx : MapReduceSearchContextLocal σ κ σₕ T) : MapReduceSearchContextLocal σ κ σₕ T :=
  let safetyViolations := violatedInvariantNames params th curr
  let completedDepth := lctx.base.completedDepth
  let depthBoundHit := params.earlyTerminationConditions.any fun
    | .reachedDepthBound bound => completedDepth >= bound
    | _ => false
  if !safetyViolations.isEmpty || depthBoundHit then
    lctx.processState gsBox.val params th fpSt curr (sys.tr th curr)
  else
    let (numSuccs, ⟨ctx', generated', seen', q'⟩, failuresRev) :=
      foldTr th curr lctx
        (fun i current_lctx label postState =>
          MapReduceSearchContextLocal.tryExploreNeighborBoxed gsBox fpSt i current_lctx label postState)
        ([] : List (FailedTransition κ Int σ))
        (fun fs f => f :: fs)
    if numSuccs > 0 && failuresRev.isEmpty then
      ⟨{ ctx' with statesFound := ctx'.statesFound + numSuccs }, generated', seen', q'⟩
    else
      let failures := failuresRev.reverse
      let hasSuccessfulTransition := numSuccs > 0
      let (newViolations, earlyTermination) :=
        checkViolationsAndMaybeTerminate params th fpSt curr completedDepth hasSuccessfulTransition failures
      let ctx'' : BaseSearchContext σ κ σₕ := { ctx' with violatingStates := newViolations ++ ctx'.violatingStates }
      match earlyTermination with
      | some x =>
        ⟨{ ctx'' with finished := some (.earlyTermination x) }, generated', seen', q'⟩
      | none =>
        ⟨{ ctx'' with statesFound := ctx''.statesFound + numSuccs }, generated', seen', q'⟩

private theorem MapReduceSearchContextLocal.processStateStreamingBoxed_eq
  (gsBox : LocalGlobalSeenBox σₕ κ Shard numShards)
  (params : SearchParameters ρ σ) (th : ρ)
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (fpSt : σₕ) (curr : σ)
  (lctx : MapReduceSearchContextLocal σ κ σₕ T) :
  lctx.processStateStreamingBoxed (sys := sys) gsBox params th foldTr fpSt curr =
    lctx.processStateStreaming (sys := sys) gsBox.val params th foldTr fpSt curr := rfl

end

section

-- FIXME: The proofs are also very similar to the sequential one

variable {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  {lctx : MapReduceSearchContextLocal σ κ σₕ T}
  {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}

theorem MapReduceSearchContextLocalInvariants.processSuccessors_preserves_invs
  {p : MapReduceQueueItem σₕ σ κ → Prop}
  {fpSt} (start : Nat) (curr : σ) {succs}
  (h_not_finished : lctx.base.finished = .none)
  (h_reachable : sys.reachable curr)
  (h_succs : ∀ (label : κ) (st : σ),
    (label, st) ∈ succs ↔ (label, ExecutionOutcome.success st) ∈ sys.tr th curr)
  (lctx_invs : MapReduceSearchContextLocalInvariants sys params globalSeen p lctx) :
  MapReduceSearchContextLocalInvariants sys params globalSeen p
    (lctx.processSuccessors globalSeen fpSt start succs) := by
  unfold MapReduceSearchContextLocal.processSuccessors ; dsimp
  -- need to attach some proofs
  have htmp := List.unattach_attachWith (p := fun a => (a.1, ExecutionOutcome.success a.2) ∈ sys.tr th curr)
    (l := succs) (H := by simp [← h_succs])
  generalize succs.attachWith _ _ = succs' at htmp
  rw [← htmp] ; clear htmp h_succs
  induction succs' generalizing lctx start with
  | nil => simp ; assumption
  | cons x succs ih =>
    rcases x with ⟨⟨label, postState⟩, h⟩ ; dsimp [List.foldlIdx] ; apply ih
    · fun_cases MapReduceSearchContextLocal.tryExploreNeighbor <;> dsimp at h_not_finished <;> simp [h_not_finished]
    · clear ih
      fun_cases MapReduceSearchContextLocal.tryExploreNeighbor
      on_goal 1=> cases lctx_invs ; constructor <;> assumption
      -- enqueue case
      rename_i ctx generated seen sq generated' fingerprint h_not_seen ; subst fingerprint
      simp at h_not_seen h_not_finished
      rcases lctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_not_explored_all, h_dj, h_same_dom, h_succ_coll⟩ ; dsimp only at *
      simp at h_q_sound
      constructor ; on_goal 1=> constructor
      all_goals dsimp only at * ; simp ; grind

omit params th sys in
theorem MapReduceSearchContextLocalInvariants.processSuccessors_successors_collected
  {fpSt start succs} :
  letI res := lctx.processSuccessors globalSeen fpSt start succs
  ∀ l v, (l, v) ∈ succs ∨ fp.view v ∈ globalSeen ∨ fp.view v ∈ lctx.seen →
    fp.view v ∈ globalSeen ∨ fp.view v ∈ res.seen := by
  unfold MapReduceSearchContextLocal.processSuccessors ; dsimp
  induction succs generalizing lctx start with
  | nil => simp
  | cons x succs ih =>
    rcases x with ⟨label, postState⟩ ; dsimp [List.foldlIdx]
    intro l v hv
    apply ih l v
    fun_cases MapReduceSearchContextLocal.tryExploreNeighbor <;> dsimp only at * <;> grind

theorem MapReduceSearchContextLocalInvariants.processState_progress
  {p : MapReduceQueueItem σₕ σ κ → Prop}
  (fpSt : σₕ) (curr : σ) (entry : LogEntry σₕ κ)
  (h_reachable : sys.reachable curr)
  (h_not_finished : lctx.base.finished = .none)
  (lctx_invs : MapReduceSearchContextLocalInvariants sys params globalSeen p lctx) :
  MapReduceSearchContextLocalInvariants sys params globalSeen (fun x => p x ∨ x = ⟨fpSt, curr, entry⟩)
    (MapReduceSearchContextLocal.processState globalSeen params th fpSt curr (sys.tr th curr) lctx) := by
  rcases lctx with ⟨ctx, generated, seen, q⟩ ; rcases lctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_not_explored_all, h_dj, h_succ_coll⟩ ; dsimp only at *

  dsimp [MapReduceSearchContextLocal.processState]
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
        all_goals dsimp only at * ; try solve | assumption | grind)
  subst ctx' ctx'' ; dsimp ; rw [h_not_finished]
  -- normal case
  apply MapReduceSearchContextLocalInvariants.progress_by_one_state (p := p) (curr := curr) (fpSt := fpSt) (e := entry)
  · apply MapReduceSearchContextLocalInvariants.processSuccessors_preserves_invs
    · rfl
    · exact h_reachable
    · introv ; exact Transitions.mem_success_iff.symm
    · constructor ; on_goal 1=> constructor
      all_goals dsimp only at * ; try solve | assumption | grind
  · introv ; intro h1
    exact MapReduceSearchContextLocalInvariants.processSuccessors_successors_collected l v (.inl (Transitions.mem_success_iff.mp h1))
  · simp

/-! ### What a worker's results say -/

theorem MapReduceSearchContextLocal.processSuccessors_log_sound {rep : σₕ → Option σ}
  (hls : lctx.LogSound sys params rep) {fpSt : σₕ} {curr : σ} (hrep : rep fpSt = some curr) :
  (lctx.processSuccessors globalSeen fpSt 0 (sys.tr th curr).successes).LogSound sys params rep := by
  unfold MapReduceSearchContextLocal.processSuccessors
  rw [List.foldlIdx_eq_foldl_zipIdx, ← List.foldl_attach]
  generalize (sys.tr th curr).successes.zipIdx.attach = succs
  induction succs generalizing lctx with
  | nil => exact hls
  | cons x succs ih =>
    rcases x with ⟨⟨⟨label, succ⟩, idx⟩, hmem⟩
    dsimp [List.foldl] ; apply ih
    fun_cases MapReduceSearchContextLocal.tryExploreNeighbor
    · rcases hls with ⟨⟨hv, hf⟩, hent⟩ ; exact ⟨⟨hv, hf⟩, hent⟩    -- `hls` is not affected by the changed fields
    · rename_i ctx generated seen q generated' fingerprint _ ; subst fingerprint
      rcases hls with ⟨⟨hv, hf⟩, hent⟩
      refine ⟨⟨hv, hf⟩, ?_⟩
      intro item hi ; rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨fpSt, label, idx, curr, rfl, hrep, by grind [List.mem_zipIdx_iff_getElem?]⟩
      · exact hent item hi

theorem MapReduceSearchContextLocal.processState_log_sound {rep : σₕ → Option σ}
  (hls : lctx.LogSound sys params rep) {fpSt : σₕ} {curr : σ} (hrep : rep fpSt = some curr) :
  (lctx.processState globalSeen params th fpSt curr (sys.tr th curr)).LogSound sys params rep := by
  rcases lctx with ⟨ctx, generated, seen, q⟩
  rcases hls with ⟨⟨hv, hf⟩, hent⟩ ; dsimp only at *
  have hsound := BaseSearchContext.processState_sound sys params (fpSt := fpSt) (curr := curr) ctx hrep hv hf
  have hsnd := BaseSearchContext.processState_snd params th fpSt curr (sys.tr th curr) ctx
  unfold MapReduceSearchContextLocal.processState ; dsimp only
  generalize ctx.processState params th fpSt curr (sys.tr th curr) = pr at hsound hsnd ⊢
  rcases pr with ⟨ctx', outcomesOpt⟩
  dsimp only at *
  obtain ⟨hv', hf'⟩ := hsound
  rcases outcomesOpt with _ | succs
  · exact ⟨⟨hv', hf'⟩, hent⟩
  · obtain rfl := hsnd _ rfl
    exact processSuccessors_log_sound ⟨⟨hv', hf'⟩, hent⟩ hrep

private theorem mr_foldl_flip_cons_eq_reverse {α : Type} (l : List α) :
    l.foldl (fun acc x => x :: acc) [] = l.reverse := by
  simp [List.foldl_flip_cons_eq_append]

private theorem mr_processSuccessors_base_eq
    (fpSt : σₕ) (start : Nat) (succs : List (κ × σ))
    (lctx : MapReduceSearchContextLocal σ κ σₕ T) :
    (lctx.processSuccessors globalSeen fpSt start succs).base = lctx.base := by
  unfold MapReduceSearchContextLocal.processSuccessors
  induction succs generalizing lctx start with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨label, postState⟩
    simp only [List.foldlIdx_cons]
    rw [ih]
    rcases lctx with ⟨ctx, gen, seen, q⟩
    dsimp only [MapReduceSearchContextLocal.tryExploreNeighbor]
    split <;> rfl

private theorem mr_processSuccessors_with_base
    (fpSt : σₕ) (start : Nat) (succs : List (κ × σ))
    (ctx₁ ctx₂ : BaseSearchContext σ κ σₕ) (generated : T Nat)
    (seen : Std.HashSet σₕ) (q : List (MapReduceQueueItem σₕ σ κ)) :
    let res := (MapReduceSearchContextLocal.mk ctx₁ generated seen q).processSuccessors globalSeen fpSt start succs
    (MapReduceSearchContextLocal.mk ctx₂ generated seen q).processSuccessors globalSeen fpSt start succs =
      ⟨ctx₂, res.statesGenerated, res.seen, res.queue⟩ := by
  unfold MapReduceSearchContextLocal.processSuccessors
  induction succs generalizing generated seen q start with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨label, postState⟩
    simp only [List.foldlIdx_cons, MapReduceSearchContextLocal.tryExploreNeighbor]
    split <;> exact ih (start + 1) _ _ _

theorem MapReduceSearchContextLocalInvariants.processStateStreaming_progress
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  {p : MapReduceQueueItem σₕ σ κ → Prop}
  (fpSt : σₕ) (curr : σ) (entry : LogEntry σₕ κ)
  (h_reachable : sys.reachable curr)
  (h_not_finished : lctx.base.finished = .none)
  (lctx_invs : MapReduceSearchContextLocalInvariants sys params globalSeen p lctx) :
  MapReduceSearchContextLocalInvariants sys params globalSeen (fun x => p x ∨ x = ⟨fpSt, curr, entry⟩)
    (MapReduceSearchContextLocal.processStateStreaming (sys := sys) globalSeen params th foldTr fpSt curr lctx) := by
  rcases lctx with ⟨ctx, generated, seen, q⟩
  unfold MapReduceSearchContextLocal.processStateStreaming
  by_cases hpre : !(violatedInvariantNames params th curr).isEmpty ||
      params.earlyTerminationConditions.any (fun
        | .reachedDepthBound bound => ctx.completedDepth >= bound
        | _ => false)
  · simp only [hpre]
    exact MapReduceSearchContextLocalInvariants.processState_progress fpSt curr entry h_reachable h_not_finished lctx_invs
  · simp only [hpre]
    have hpre' : (violatedInvariantNames params th curr).isEmpty = true ∧
        (params.earlyTerminationConditions.any fun
          | .reachedDepthBound bound => ctx.completedDepth >= bound
          | _ => false) = false := by
      simpa [Bool.or_eq_true, Bool.not_eq_true'] using hpre
    simp only [hfold, mr_foldl_flip_cons_eq_reverse]
    have hbase : ((MapReduceSearchContextLocal.mk ctx generated seen q).processSuccessors globalSeen fpSt 0 (sys.tr th curr).successes).base = ctx :=
      mr_processSuccessors_base_eq (globalSeen := globalSeen) _ _ _ _
    change MapReduceSearchContextLocalInvariants sys params globalSeen (fun x => p x ∨ x = ⟨fpSt, curr, entry⟩)
      (let res := (MapReduceSearchContextLocal.mk ctx generated seen q).processSuccessors globalSeen fpSt 0 (sys.tr th curr).successes
       if ((sys.tr th curr).successes.length > 0 && (sys.tr th curr).failures.reverse.isEmpty) = true then
         ⟨{ res.base with statesFound := res.base.statesFound + (sys.tr th curr).successes.length }, res.statesGenerated, res.seen, res.queue⟩
       else
         let failures := (sys.tr th curr).failures.reverse.reverse
         let hasSuccessfulTransition := decide ((sys.tr th curr).successes.length > 0)
         let (newViolations, earlyTermination) :=
           checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth hasSuccessfulTransition failures
         let ctx'' : BaseSearchContext σ κ σₕ := { res.base with violatingStates := newViolations ++ res.base.violatingStates }
         match earlyTermination with
         | some x => ⟨{ ctx'' with finished := some (.earlyTermination x) }, res.statesGenerated, res.seen, res.queue⟩
         | none => ⟨{ ctx'' with statesFound := ctx''.statesFound + (sys.tr th curr).successes.length }, res.statesGenerated, res.seen, res.queue⟩)
    generalize hres : (MapReduceSearchContextLocal.mk ctx generated seen q).processSuccessors globalSeen fpSt 0 (sys.tr th curr).successes = res at hbase ⊢
    rcases res with ⟨ctx', generated', seen', q'⟩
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
      have hprog := MapReduceSearchContextLocalInvariants.processState_progress fpSt curr entry h_reachable h_not_finished lctx_invs
      simp only [MapReduceSearchContextLocal.processState, BaseSearchContext.processState, hnonempty, hfail, hchk,
        List.nil_append, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hprog
      have hcomm := mr_processSuccessors_with_base (globalSeen := globalSeen) fpSt 0 (sys.tr th curr).successes
        ctx { ctx with statesFound := ctx.statesFound + (sys.tr th curr).successes.length } generated seen q
      simp only [hres] at hcomm
      simpa [hcomm] using hprog
    · simp only [hfast]
      have hrev : (sys.tr th curr).failures.reverse.reverse = (sys.tr th curr).failures := List.reverse_reverse _
      have hnonempty : decide ((sys.tr th curr).successes.length > 0) = !(sys.tr th curr).successes.isEmpty := by
        cases (sys.tr th curr).successes <;> rfl
      rw [hrev, hnonempty]
      rcases hchk : checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth
          (!(sys.tr th curr).successes.isEmpty) (sys.tr th curr).failures with ⟨newViolations, earlyTermination⟩
      rcases earlyTermination with _ | earlyReason
      · dsimp only
        have hprog := MapReduceSearchContextLocalInvariants.processState_progress fpSt curr entry h_reachable h_not_finished lctx_invs
        simp only [MapReduceSearchContextLocal.processState, BaseSearchContext.processState, hchk,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hprog
        have hcomm := mr_processSuccessors_with_base (globalSeen := globalSeen) fpSt 0 (sys.tr th curr).successes
          ctx { ctx with
            violatingStates := newViolations ++ ctx.violatingStates
            statesFound := ctx.statesFound + (sys.tr th curr).successes.length } generated seen q
        simp only [hres] at hcomm
        simpa [hcomm] using hprog
      · dsimp only
        have hsucc := MapReduceSearchContextLocalInvariants.processSuccessors_preserves_invs
          (fpSt := fpSt) 0 curr h_not_finished h_reachable (fun _ _ => Transitions.mem_success_iff.symm) lctx_invs
        rw [hres] at hsucc
        rcases hsucc with ⟨⟨hqs', hvs'⟩, -, hdj', hdom', -⟩
        constructor
        · exact ⟨hqs', hvs'⟩
        · simp
        · exact hdj'
        · exact hdom'
        · intro h; simp at h

theorem MapReduceSearchContextLocal.processStateStreaming_log_sound {rep : σₕ → Option σ}
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  (hls : lctx.LogSound sys params rep) {fpSt : σₕ} {curr : σ} (hrep : rep fpSt = some curr) :
  (lctx.processStateStreaming (sys := sys) globalSeen params th foldTr fpSt curr).LogSound sys params rep := by
  rcases lctx with ⟨ctx, generated, seen, q⟩
  unfold MapReduceSearchContextLocal.processStateStreaming
  by_cases hpre : !(violatedInvariantNames params th curr).isEmpty ||
      params.earlyTerminationConditions.any (fun
        | .reachedDepthBound bound => ctx.completedDepth >= bound
        | _ => false)
  · simp only [hpre]
    exact MapReduceSearchContextLocal.processState_log_sound hls hrep
  · simp only [hpre]
    have hpre' : (violatedInvariantNames params th curr).isEmpty = true ∧
        (params.earlyTerminationConditions.any fun
          | .reachedDepthBound bound => ctx.completedDepth >= bound
          | _ => false) = false := by
      simpa [Bool.or_eq_true, Bool.not_eq_true'] using hpre
    simp only [hfold, mr_foldl_flip_cons_eq_reverse]
    have hbase : ((MapReduceSearchContextLocal.mk ctx generated seen q).processSuccessors globalSeen fpSt 0 (sys.tr th curr).successes).base = ctx :=
      mr_processSuccessors_base_eq (globalSeen := globalSeen) _ _ _ _
    change MapReduceSearchContextLocal.LogSound sys params
      (let res := (MapReduceSearchContextLocal.mk ctx generated seen q).processSuccessors globalSeen fpSt 0 (sys.tr th curr).successes
       if ((sys.tr th curr).successes.length > 0 && (sys.tr th curr).failures.reverse.isEmpty) = true then
         ⟨{ res.base with statesFound := res.base.statesFound + (sys.tr th curr).successes.length }, res.statesGenerated, res.seen, res.queue⟩
       else
         let failures := (sys.tr th curr).failures.reverse.reverse
         let hasSuccessfulTransition := decide ((sys.tr th curr).successes.length > 0)
         let (newViolations, earlyTermination) :=
           checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth hasSuccessfulTransition failures
         let ctx'' : BaseSearchContext σ κ σₕ := { res.base with violatingStates := newViolations ++ res.base.violatingStates }
         match earlyTermination with
         | some x => ⟨{ ctx'' with finished := some (.earlyTermination x) }, res.statesGenerated, res.seen, res.queue⟩
         | none => ⟨{ ctx'' with statesFound := ctx''.statesFound + (sys.tr th curr).successes.length }, res.statesGenerated, res.seen, res.queue⟩) rep
    generalize hres : (MapReduceSearchContextLocal.mk ctx generated seen q).processSuccessors globalSeen fpSt 0 (sys.tr th curr).successes = res at hbase ⊢
    rcases res with ⟨ctx', generated', seen', q'⟩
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
      have hlog := MapReduceSearchContextLocal.processState_log_sound (globalSeen := globalSeen) hls hrep
      simp only [MapReduceSearchContextLocal.processState, BaseSearchContext.processState, hnonempty, hfail, hchk,
        List.nil_append, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlog
      have hcomm := mr_processSuccessors_with_base (globalSeen := globalSeen) fpSt 0 (sys.tr th curr).successes
        ctx { ctx with statesFound := ctx.statesFound + (sys.tr th curr).successes.length } generated seen q
      simp only [hres] at hcomm
      simpa [hcomm] using hlog
    · simp only [hfast]
      have hrev : (sys.tr th curr).failures.reverse.reverse = (sys.tr th curr).failures := List.reverse_reverse _
      have hnonempty : decide ((sys.tr th curr).successes.length > 0) = !(sys.tr th curr).successes.isEmpty := by
        cases (sys.tr th curr).successes <;> rfl
      rw [hrev, hnonempty]
      rcases hchk : checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth
          (!(sys.tr th curr).successes.isEmpty) (sys.tr th curr).failures with ⟨newViolations, earlyTermination⟩
      rcases earlyTermination with _ | earlyReason
      · dsimp only
        have hlog := MapReduceSearchContextLocal.processState_log_sound (globalSeen := globalSeen) hls hrep
        simp only [MapReduceSearchContextLocal.processState, BaseSearchContext.processState, hchk,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlog
        have hcomm := mr_processSuccessors_with_base (globalSeen := globalSeen) fpSt 0 (sys.tr th curr).successes
          ctx { ctx with
            violatingStates := newViolations ++ ctx.violatingStates
            statesFound := ctx.statesFound + (sys.tr th curr).successes.length } generated seen q
        simp only [hres] at hcomm
        simpa [hcomm] using hlog
      · dsimp only
        have hsucc := MapReduceSearchContextLocal.processSuccessors_log_sound (globalSeen := globalSeen) hls hrep
        rw [hres] at hsucc
        have hchk_sound := checkViolationsAndMaybeTerminate_sound sys params (fpSt := fpSt) (curr := curr) ctx.completedDepth hrep
        rw [hchk] at hchk_sound
        obtain ⟨hvio_new, hterm_new⟩ := hchk_sound
        refine ⟨⟨?_, ?_⟩, hsucc.entries_sound⟩
        · intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hvio_new v hv
          · exact hsucc.violations_sound v hv
        · exact hterm_new earlyReason rfl

end

namespace LawfulMapReduceSearchContextLocal

-- CHECK For now, separate proofs out to reduce the risk of having weird performance
private theorem processWorkQueue.subproof1 {α : Type u}
  -- (p : α → Prop) : p = (fun x => p x ∨ x ∈ ([] : List α)) := by simp
  {p q : α → Prop} (h : ∀ x, q x ↔ p x ∨ x ∈ ([] : List α)) : p = q := by simp at h ; grind

private theorem processWorkQueue.subproof2 {α : Type u}
  {p q : α → Prop} {a : α} {l : List α}
  (h : ∀ x, q x ↔ p x ∨ x ∈ a :: l) : ∀ x, q x ↔ (p x ∨ x = a) ∨ x ∈ l := by grind

private theorem processWorkQueue.subproof3
  {α : Type u}
  {a : Option α} : (¬ a.isSome = true) → a = none := by simp

private theorem processWorkQueue.subproof4 {α : Type u}
  {p : α → Prop} {a : α} {l : List α}
  (h : ∀ x ∈ a :: l, p x) : ∀ x ∈ l, p x := by grind

private theorem processWorkQueue.subproof5 {α : Type u}
  {p : α → Prop} {a : α} {l : List α}
  (h : ∀ x ∈ a :: l, p x) : p a := by grind

private theorem processWorkQueue.subproof6 {α : Type u} {l : List α} :
  ∀ x, x ∈ l ↔ False ∨ x ∈ l := by grind

-- NOTE: A different way to reason about this is to use a subtype like
-- `{ a // a = f b }`, where `f` is like "applying `processState` for multiple iterations".
-- Then the proof about the invariant can be extrinsic.

@[specialize]
def processWorkQueue
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
  (queue : List (MapReduceQueueItem σₕ σ κ))
  {p q : MapReduceQueueItem σₕ σ κ → Prop} (h : ∀ x, q x ↔ p x ∨ x ∈ queue)
  (h_inqueue_reachable : ∀ item ∈ queue, sys.reachable item.state)
  (lctx : LawfulMapReduceSearchContextLocal (κ := κ) sys params globalSeen p) :
    LawfulMapReduceSearchContextLocal (κ := κ) sys params globalSeen q :=
  let ⟨v, hl⟩ := lctx
  match queue with
  | [] => ⟨v, by simpa [← processWorkQueue.subproof1 h] using hl⟩
  | item :: rest =>
    if h_finished : v.hasFinished
    then ⟨v, hl.1.finished_change_visited_pred_in_invs h_finished,
      fun rep hrep => hl.2 rep fun c hc => hrep c ((h c).mpr (.inl hc))⟩
    else
      let ⟨fpSt, curr, entry⟩ := item
      let v' := v.processStateStreaming (sys := sys) globalSeen params th foldTr fpSt curr
      -- CHECK Is this proper tail-recursive?
      processWorkQueue foldTr hfold rest
        (by exact processWorkQueue.subproof2 h)
        (by exact processWorkQueue.subproof4 h_inqueue_reachable)
        <| Subtype.mk v' ⟨hl.1.processStateStreaming_progress foldTr hfold fpSt curr entry
          (by exact processWorkQueue.subproof5 (α := MapReduceQueueItem σₕ σ κ) h_inqueue_reachable)
          (by exact processWorkQueue.subproof3 h_finished),
          fun rep hrep => MapReduceSearchContextLocal.processStateStreaming_log_sound foldTr hfold
            (hl.2 rep fun c hc => hrep c (.inl hc)) (hrep ⟨fpSt, curr, entry⟩ (.inr rfl))⟩

/-- Main worker entry point. Creates a neutral context and processes the work queue.
    This function is called by each parallel task. -/
@[specialize]
def bfsBigStep
  [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
  (params : SearchParameters ρ σ) {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
  (completedDepth : Nat)
  (queue : List (MapReduceQueueItem σₕ σ κ))
  (h_inqueue_reachable : ∀ item ∈ queue, sys.reachable item.state) :
  m (LawfulMapReduceSearchContextLocal (κ := κ) sys params globalSeen (· ∈ queue)) :=
  let lctx : LawfulMapReduceSearchContextLocal sys params globalSeen (fun _ => False) :=
    ⟨MapReduceSearchContextLocal.initial completedDepth,
      MapReduceSearchContextLocalInvariants.initial sys params globalSeen completedDepth,
      fun rep _ => MapReduceSearchContextLocal.LogSound.initial sys params completedDepth rep⟩
  let res := lctx.processWorkQueue foldTr hfold queue (by exact processWorkQueue.subproof6) h_inqueue_reachable
  pure res

/-- Compact worker output returned across the task boundary. Unlike `MapReduceSearchContextLocal`,
it omits the worker-local deduplication `seen : Std.HashSet σₕ` so `seen` is freed in parallel on
the worker's own thread and never walked by `lean_mark_mt` under the global task-manager mutex. -/
structure MapReduceWorkerResult (σ κ σₕ : Type) (T : Type → Type) [fp : StateFingerprint σ σₕ]
    [LabelTable κ T] where
  base : BaseSearchContext σ κ σₕ
  statesGenerated : T Nat
  queue : List (MapReduceQueueItem σₕ σ κ)

abbrev LawfulMapReduceWorkerResult
    {params : SearchParameters ρ σ} {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (visited : MapReduceQueueItem σₕ σ κ → Prop) : Type :=
  Subtype (α := MapReduceWorkerResult σ κ σₕ T) fun res =>
    ∃ seen : Std.HashSet σₕ,
      let lctx : MapReduceSearchContextLocal σ κ σₕ T := ⟨res.base, res.statesGenerated, seen, res.queue⟩
      MapReduceSearchContextLocalInvariants sys params globalSeen visited lctx ∧
      ∀ rep : σₕ → Option σ, (∀ c, visited c → rep c.fingerprint = some c.state) → lctx.LogSound sys params rep

@[specialize]
private def processWorkQueueBoxed
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  (gsBox : @& LocalGlobalSeenBox σₕ κ Shard numShards)
  (queue : List (MapReduceQueueItem σₕ σ κ))
  {p q : MapReduceQueueItem σₕ σ κ → Prop} (h : ∀ x, q x ↔ p x ∨ x ∈ queue)
  (h_inqueue_reachable : ∀ item ∈ queue, sys.reachable item.state)
  (lctx : LawfulMapReduceSearchContextLocal (κ := κ) sys params gsBox.val p) :
    LawfulMapReduceSearchContextLocal (κ := κ) sys params gsBox.val q :=
  let ⟨v, hl⟩ := lctx
  match queue with
  | [] => ⟨v, by simpa [← processWorkQueue.subproof1 h] using hl⟩
  | item :: rest =>
    if h_finished : v.hasFinished
    then ⟨v, hl.1.finished_change_visited_pred_in_invs h_finished,
      fun rep hrep => hl.2 rep fun c hc => hrep c ((h c).mpr (.inl hc))⟩
    else
      let ⟨fpSt, curr, entry⟩ := item
      let v' := v.processStateStreamingBoxed (sys := sys) gsBox params th foldTr fpSt curr
      processWorkQueueBoxed foldTr hfold gsBox rest
        (by exact processWorkQueue.subproof2 h)
        (by exact processWorkQueue.subproof4 h_inqueue_reachable)
        <| Subtype.mk v' ⟨hl.1.processStateStreaming_progress foldTr hfold fpSt curr entry
          (by exact processWorkQueue.subproof5 (α := MapReduceQueueItem σₕ σ κ) h_inqueue_reachable)
          (by exact processWorkQueue.subproof3 h_finished),
          fun rep hrep => MapReduceSearchContextLocal.processStateStreaming_log_sound foldTr hfold
            (hl.2 rep fun c hc => hrep c (.inl hc)) (hrep ⟨fpSt, curr, entry⟩ (.inr rfl))⟩

/-- Create an empty local context with a pre-sized `seen` hash set to avoid repeated resizing. -/
@[inline]
private def initialLocalWithCap (completedDepth : Nat) (seenCap : Nat) : MapReduceSearchContextLocal σ κ σₕ T :=
  ⟨{ violatingStates := [],
     finished := none,
     currentFrontierDepth := completedDepth + 1,
     statesFound := 0 }, LabelTable.replicate (κ := κ) 0, Std.HashSet.emptyWithCapacity seenCap, []⟩

/-- Worker entry point that wraps `globalSeen` in a thread-local `LocalGlobalSeenBox` (eliminating
atomic RC bouncing in `lean_apply_4`), pre-sizes `seen`, and drops `seen` on the worker thread
before returning (eliminating `lean_mark_mt` on `seen` and cross-thread freeing). -/
@[specialize]
def bfsBigStepWorker
  [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
  (params : SearchParameters ρ σ) {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
  (completedDepth : Nat)
  (seenCap : Nat)
  (queue : List (MapReduceQueueItem σₕ σ κ))
  (h_inqueue_reachable : ∀ item ∈ queue, sys.reachable item.state) :
  m (LawfulMapReduceWorkerResult (fp := fp) (T := T) (Shard := Shard) (numShards := numShards)
      (params := params) sys globalSeen (· ∈ queue)) :=
  let gsBox : LocalGlobalSeenBox σₕ κ Shard numShards := ⟨globalSeen, 0⟩
  let lctx : LawfulMapReduceSearchContextLocal sys params gsBox.val (fun _ => False) :=
    ⟨initialLocalWithCap completedDepth seenCap,
      by
        simp [initialLocalWithCap]
        constructor; on_goal 1 => constructor
        all_goals (try solve | intros; grind),
      fun rep _ => by
        constructor; on_goal 1 => constructor
        all_goals simp [initialLocalWithCap, TerminationSound]⟩
  let ⟨⟨base, generated, seen, q⟩, hl⟩ :=
    processWorkQueueBoxed foldTr hfold gsBox queue (by exact processWorkQueue.subproof6) h_inqueue_reachable lctx
  pure ⟨⟨base, generated, q⟩, ⟨seen, hl⟩⟩

end LawfulMapReduceSearchContextLocal

/-! ### The merge of a layer, shard by shard

The items of a layer are numbered in the order of `lists.flatten` and kept in an array by number, on
the main thread, and their numbers are put in buckets by the shard of their fingerprint, one hash per
item. Each bucket is then merged into its shard of the seen set in a task of its own: the items whose
fingerprints the shard does not have yet are added to it with their log entries, and the task returns
their numbers. The kept items are then marked by number, and the next frontier takes them in the order
of their numbers (`keptInOrder`).

That order, not the shards', is what the next layer's split needs: states that a worker found one after
another stay together, and the split hands them to one worker again. A successor that several of them
share is then found again by that worker, whose own seen set drops it, instead of by several workers
that each pass it on to the merge. -/

section DistributeIndexesByHash

/-- The items of a layer, numbered by their position in `lists.flatten`, and their numbers in buckets
by the shard of their fingerprint. -/
structure LayerBuckets (σ κ σₕ : Type) (numShards : PosUSize) where
  /-- The items, by number. -/
  items : Array (MapReduceQueueItem σₕ σ κ)
  /-- For each shard, the numbers of its items, in increasing order. -/
  buckets : VectorUSize (Array Nat) numShards

/-- Add `x` as the item numbered `i`. -/
@[inline]
def LayerBuckets.add (b : LayerBuckets σ κ σₕ numShards) (i : Nat) (x : MapReduceQueueItem σₕ σ κ) :
    LayerBuckets σ κ σₕ numShards :=
  ⟨b.items.push x, b.buckets.umodifyViaHash x.fingerprint (·.push i) numShards.property⟩

-- CHECK Might be easier to prove by connecting to `distributeInto`?
/-- Number the items of `lists` in the order of `lists.flatten` and put the numbers in buckets by
the shard of the item's fingerprint, pre-sizing `items` and each shard bucket to avoid repeated
array reallocations. -/
@[inline]
def bucketsOf (numShards : PosUSize) (lists : List (List (MapReduceQueueItem σₕ σ κ))) :
    LayerBuckets σ κ σₕ numShards :=
  let total := lists.foldl (init := 0) fun acc l => acc + l.length
  let perShard := total / numShards.val.toNat + 16
  let initBuckets : VectorUSize (Array Nat) numShards :=
    ⟨Array.ofFn (n := numShards.val.toNat) fun _ => Array.emptyWithCapacity perShard, by simp⟩
  lists.foldl (init := ⟨Array.emptyWithCapacity total, initBuckets⟩) fun acc l =>
    -- the items of `l` come after those of the lists before it
    l.foldlIdx (start := acc.items.size) (init := acc) fun i acc x => acc.add i x

theorem LayerBuckets.size_add {b : LayerBuckets σ κ σₕ numShards} {i : Nat} {x : MapReduceQueueItem σₕ σ κ} :
    (b.add i x).items.size = b.items.size + 1 := by
  simp [LayerBuckets.add]

open ShardedSetUInt in
/-- Each bucket of `b` has the numbers of the items of its shard. -/
def LayerBuckets.Spec (b : LayerBuckets σ κ σₕ numShards) : Prop :=
  ∀ (s : USize) (hs : s < numShards) (j : Nat),
    j ∈ b.buckets.uget s hs ↔ ∃ x, b.items[j]? = some x ∧ shardIdxOfUSize numShards x.fingerprint = s

/-- The numbers in the buckets of `b` are numbers of items. -/
theorem LayerBuckets.Spec.lt_size {b : LayerBuckets σ κ σₕ numShards} (hb : b.Spec) :
    ∀ bk ∈ b.buckets.val, ∀ i ∈ bk, i < b.items.size := by
  unfold LayerBuckets.Spec at hb
  simp only [← Array.mem_toList_iff, VectorUSize.mem_toList_iff]
  grind

/-- Adding an item with the next number keeps each bucket the numbers of the items of its shard. -/
theorem LayerBuckets.spec_add {b : LayerBuckets σ κ σₕ numShards} (hb : b.Spec) (x : MapReduceQueueItem σₕ σ κ) :
    (b.add b.items.size x).Spec := by
  grind [LayerBuckets.Spec, LayerBuckets.add, VectorUSize.uget_umodifyViaHash]

theorem LayerBuckets.spec_foldlIdx (l : List (MapReduceQueueItem σₕ σ κ)) :
    ∀ b : LayerBuckets σ κ σₕ numShards, b.Spec →
      (l.foldlIdx (fun i acc x => acc.add i x) b b.items.size).Spec := by
  induction l <;> grind only [List.foldlIdx, LayerBuckets.spec_add, LayerBuckets.size_add]

theorem LayerBuckets.items_foldlIdx (l : List (MapReduceQueueItem σₕ σ κ)) :
    ∀ b : LayerBuckets σ κ σₕ numShards,
      (l.foldlIdx (fun i acc x => acc.add i x) b b.items.size).items.toList = b.items.toList ++ l := by
  induction l <;> grind [List.foldlIdx, LayerBuckets.add, LayerBuckets.size_add]

theorem bucketsOf_spec (numShards : PosUSize) (lists : List (List (MapReduceQueueItem σₕ σ κ))) :
    (bucketsOf numShards lists).Spec := by
  apply List.foldlRecOn (motive := LayerBuckets.Spec)
  · intro s hs j ; simp [VectorUSize.uget, Array.uget]
  · intro b hb l _ ; exact LayerBuckets.spec_foldlIdx l b hb

omit σ κ σₕ fp in
abbrev LawfulLayerBuckets (σ κ σₕ : Type) [fp : StateFingerprint σ σₕ] (numShards : PosUSize) :=
  { b : LayerBuckets σ κ σₕ numShards // @LayerBuckets.Spec σ κ σₕ fp numShards b }

@[inline]
def lawfulBucketsOf (numShards : PosUSize) (lists : List (List (MapReduceQueueItem σₕ σ κ))) :
    LawfulLayerBuckets σ κ σₕ numShards :=
  ⟨bucketsOf numShards lists, bucketsOf_spec numShards lists⟩

/-- The items of `bucketsOf` are those of `lists`, in their order. -/
theorem lawfulBucketsOf_items (numShards : PosUSize) (lists : List (List (MapReduceQueueItem σₕ σ κ))) :
    (lawfulBucketsOf numShards lists).val.items.toList = lists.flatten := by
  unfold lawfulBucketsOf bucketsOf
  rw [← List.foldl_hom (fun b : LayerBuckets σ κ σₕ numShards => b.items.toList)
    (fun b l => (LayerBuckets.items_foldlIdx l b).symm)]
  simpa using (List.foldl_append_eq_append (l := lists) (l' := []) (f := id))

end DistributeIndexesByHash

-- CHECK Will this leave a reference to `n`?
/-- An array of indices below `n`. -/
abbrev IndexArray (n : Nat) := {ks : Array Nat // ∀ i ∈ ks, i < n}

namespace IndexArray

-- NOTE: Using `Fin` also works here, but it seems that `attach` does not directly work for `Fin`?
-- So `map` into `Fin` might introduce additional time consumption?

/-- Push the `· < n` proof of `ns` onto every element. This is a spec only. -/
def toFinList {n : Nat} (ns : IndexArray n) : List (Fin n) :=
  ns.val.toList.pmap (fun i h => ⟨i, h⟩) (fun i hi => ns.property i (Array.mem_toList_iff.mp hi))

theorem mem_toFinList {n : Nat} {ns : IndexArray n} {j : Fin n} :
    j ∈ toFinList ns ↔ j.val ∈ ns.val := by simp [toFinList, List.mem_pmap, Fin.ext_iff]

theorem map_val_toFinList {n : Nat} (ns : IndexArray n) :
    ns.toFinList.map Fin.val = ns.val.toList := by
  simp [toFinList, List.map_pmap, List.pmap_eq_map]

@[inline]
def toItemsList {items : Array α} (ns : IndexArray items.size) : List α :=
  ns.val.attach.toList.map fun ⟨a, ha⟩ => items[a]'(ns.property _ ha)

theorem toItemsList_eq_map_toFinList {items : Array α} (ns : IndexArray items.size) :
    ns.toItemsList = ns.toFinList.map (items[·]) := by
  simp only [toItemsList, toFinList, Array.toList_attach, List.map_attachWith_eq_pmap, List.map_pmap]
  apply List.pmap_congr_left
  intros ; rfl

/-- Distinct referenced items imply distinct indices, even across buckets. -/
theorem nodup_indices_of_nodup_items {items : Array α} (buckets : List (IndexArray items.size))
    (h : (buckets.flatMap toItemsList).Nodup) :
    (buckets.flatMap (·.val.toList)).Nodup := by
  rw [funext (toItemsList_eq_map_toFinList (items := items)), ← List.map_flatMap] at h
  have h_fin : (buckets.flatMap toFinList).Nodup :=
    List.Pairwise.of_map _ (fun a b h hab => h (congrArg _ hab)) h
  have h_nat := List.Pairwise.map (S := (· ≠ ·)) Fin.val (fun _ _ h heq => h (Fin.ext heq)) h_fin
  simpa only [List.nodup_iff_pairwise_ne, List.map_flatMap, map_val_toFinList] using h_nat

end IndexArray

/-- The buckets of `b`, each with the fact that its numbers are numbers of items. -/
@[inline]
def LawfulLayerBuckets.boundedBuckets (b : LawfulLayerBuckets σ κ σₕ numShards) :
    VectorUSize (IndexArray b.val.items.size) numShards :=
  ⟨b.val.buckets.val.attachWith _ (b.property.lt_size), by simp [b.val.buckets.property]⟩

theorem LawfulLayerBuckets.uget_boundedBuckets {b : LawfulLayerBuckets σ κ σₕ numShards} {s : USize}
    {hs : s < numShards} : (b.boundedBuckets.uget s hs).val = b.val.buckets.uget s hs := by
  simp [LawfulLayerBuckets.boundedBuckets, VectorUSize.uget, Array.uget]

/-- The items of a bucket of `b`, by the numbers in it. -/
def LawfulLayerBuckets.getBucketItemsListByIndices (b : LawfulLayerBuckets σ κ σₕ numShards) (s : USize) (hs : s < numShards) :
    List (MapReduceQueueItem σₕ σ κ) :=
  b.boundedBuckets.uget s hs |>.toItemsList

open ShardedSetUInt in
theorem mem_lawfulBucketsOf {numShards : PosUSize} {lists : List (List (MapReduceQueueItem σₕ σ κ))}
    {s : USize} {hs : s < numShards} {x : MapReduceQueueItem σₕ σ κ} :
    x ∈ (lawfulBucketsOf numShards lists).getBucketItemsListByIndices s hs ↔
      x ∈ lists.flatten ∧ shardIdxOfUSize numShards x.fingerprint = s := by
  have hspec := (lawfulBucketsOf numShards lists).property s hs
  rw [← lawfulBucketsOf_items numShards lists]
  simp only [LawfulLayerBuckets.getBucketItemsListByIndices, IndexArray.toItemsList,
    List.mem_map, Subtype.exists, Array.mem_toList_iff, Array.mem_attach, true_and]
  grind only [LawfulLayerBuckets.uget_boundedBuckets, Array.getElem?_eq_some_iff,
    Array.mem_iff_getElem]

section MergeShardByIndex

/-- The result of merging the bucket of a shard into it, for items numbered below `n`. -/
structure ShardMerge (Shard : Type) (T : Type → Type) (n : Nat) where
  /-- The numbers of the kept items: the first item of each fingerprint that the shard did not have. -/
  kept : IndexArray n
  /-- The shard with the log entries of the kept items. -/
  shard : Shard
  /-- The kept items counted as distinct states, by the labels of their log entries. -/
  distinctStates : T Nat

/-- Count the state of a log entry as a distinct state of the label of its transition. An initial
state has no transition. -/
@[inline]
def LogEntry.countDistinct (e : LogEntry σₕ κ) (distinctStates : T Nat) : T Nat :=
  match e with
  | .step _ label _ => LabelTable.modify label (· + 1) distinctStates
  | .init _ => distinctStates

/-- Merge a bucket into its shard of the seen set: add each item whose fingerprint the shard does
not have yet, with its log entry, keep its number, and count it as a distinct state of the label
of its entry. A state that several workers found in the round is thus counted once, as the log
records it. -/
@[inline]
def mergeShard (items : Array (MapReduceQueueItem σₕ σ κ))
    (bucket : IndexArray items.size) (shard : Shard) : ShardMerge Shard T items.size :=
  bucket.val.attach.foldl
    (init := ⟨⟨Array.emptyWithCapacity bucket.val.size, by simp⟩, shard, LabelTable.replicate (κ := κ) 0⟩)
    fun acc ⟨i, hi⟩ =>
    have hlt := bucket.property i hi
    let x := items[i]
    if KeyShard.contains acc.shard x.fingerprint then acc
    else
      ⟨⟨acc.kept.val.push i, fun j hj => (Array.mem_push.mp hj).elim (acc.kept.property j) (· ▸ hlt)⟩,
        MapShard.insert acc.shard x.fingerprint x.entry, x.entry.countDistinct acc.distinctStates⟩

/-- The kept items of `m`, last first. This is a spec only. -/
def ShardMerge.keptItems (items : Array (MapReduceQueueItem σₕ σ κ)) (m : ShardMerge Shard T items.size) :
    List (MapReduceQueueItem σₕ σ κ) :=
  m.kept.toItemsList.reverse

/-- Merging a bucket into a shard is a deduplicating fold whose map is the shard. -/
theorem mergeShard_description (items : Array (MapReduceQueueItem σₕ σ κ))
    (bucket : IndexArray items.size) (shard : Shard) :
    DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := ShardMerge.keptItems items)
      (look := fun acc k => MapShard.get? acc.shard k)
      bucket.toItemsList
      ⟨⟨#[], by simp⟩, shard, LabelTable.replicate (κ := κ) 0⟩ (mergeShard items bucket shard) := by
  apply DedupFoldDescriptionWithAcc.map
  unfold mergeShard
  rw [← Array.foldl_toList]
  apply DedupFoldDescriptionWithAcc.of_foldl <;> intro acc ⟨i, hi⟩ h
  · simp [← MapShard.mem_iff_isSome_get?] at h
    open Classical in simp [KeyShard.contains_iff_mem, h]
  · have hc : KeyShard.contains acc.shard (items[i]'(bucket.property i hi)).fingerprint = false := by
      rw [Bool.eq_false_iff, ne_eq, KeyShard.contains_iff_mem, MapShard.mem_iff_isSome_get? (β := LogEntry σₕ κ)]
      simp only [Function.comp_apply] at h ; simp [h]
    simp only [hc, Bool.false_eq_true, ite_false, Function.comp_apply, id, MapShard.get?_insert, implies_true,
      and_true]
    simp [ShardMerge.keptItems, IndexArray.toItemsList_eq_map_toFinList,
      IndexArray.toFinList, List.pmap_append]

/-- A kept item comes from the input bucket and its fingerprint was absent from the shard. -/
theorem mergeShard_kept (items : Array (MapReduceQueueItem σₕ σ κ))
    (bucket : IndexArray items.size) (shard : Shard) {a : MapReduceQueueItem σₕ σ κ}
    (ha : a ∈ ShardMerge.keptItems items (mergeShard items bucket shard)) :
    a ∈ bucket.toItemsList ∧ MapShard.get? shard a.fingerprint = none := by
  obtain ⟨pfx, h_lst, -, -, h_inQ, -⟩ := mergeShard_description items bucket shard
  have h_empty : ShardMerge.keptItems items ⟨⟨#[], by simp⟩, shard, LabelTable.replicate (κ := κ) 0⟩ = [] := rfl
  simp only [List.map_id, h_empty, List.append_nil] at h_lst
  exact h_inQ a (h_lst ▸ ha)

-- CHECK Is this proof necessary?
open ShardedSetUInt in
/-- Each merged shard of the seen set `gs` holds the keys of its own index only. -/
theorem mergeShards_keys {numShards : PosUSize} {lists : List (List (MapReduceQueueItem σₕ σ κ))}
    (gs : MapReduceGlobalSeen σₕ κ Shard numShards) (i : USize) (hi : i < numShards) (k : σₕ)
    (hk :
      let b := lawfulBucketsOf numShards lists
      let res := b.boundedBuckets.zipPar gs.shards (mergeShard b.val.items)
      k ∈ (res.uget i hi).shard) :
    shardIdxOfUSize numShards k = i := by
  simp only [VectorUSize.uget_zipPar, MapShard.mem_iff_isSome_get? (β := LogEntry σₕ κ), Option.isSome_iff_exists] at hk
  obtain ⟨v, hv⟩ := hk
  obtain ⟨pfx, -, -, -, h_inQ, h_content⟩ :=
    mergeShard_description _
      ((lawfulBucketsOf numShards lists).boundedBuckets |>.uget i hi)
      (gs.shards.uget i hi)
  have := gs.h_in_correct_shard i hi k
  change ∀ a ∈ pfx, a ∈ (lawfulBucketsOf numShards lists).getBucketItemsListByIndices i hi ∧ _ at h_inQ
  grind [mem_lawfulBucketsOf, MapShard.mem_iff_isSome_get?]

end MergeShardByIndex

section ReorderMergedElementsByIndex

-- NOTE: `ByteArray` saves more memory than `Array Bool`, so using it here
theorem size_byteArray_set {a : ByteArray} {i : Nat} {v : UInt8} (h : i < a.size) :
    (a.set i v h).size = a.size := ByteArray.size_set _ ⟨i, h⟩ v

/-- One byte per item, 1 for the items whose numbers are in `kept`. -/
@[inline]
def keptMarks (items : Array (MapReduceQueueItem σₕ σ κ)) (kept : Array (IndexArray items.size))
    (init : {marks : ByteArray // marks.size = items.size} := ⟨ByteArray.ofFn (n := items.size) fun _ => (0 : UInt8), ByteArray.size_ofFn _⟩)  :
    {marks : ByteArray // marks.size = items.size} :=
  kept.foldl
    (β := {marks : ByteArray // marks.size = items.size})
    (init := init) fun marks ks =>
      ks.val.attach.foldl (init := marks) fun ⟨marks, hsize⟩ ⟨i, hi⟩ =>
        have hlt := hsize ▸ ks.property i hi
        ⟨marks.set i (1 : UInt8) hlt, Eq.trans (size_byteArray_set hlt) hsize⟩

omit fp in
theorem keptMarks_spec (items : Array (MapReduceQueueItem σₕ σ κ)) (kept : Array (IndexArray items.size))
    (init : {marks : ByteArray // marks.size = items.size}) :
    ∀ j, (keptMarks items kept init).val.data[j]? =
      if ∃ ks ∈ kept.toList, j ∈ ks.val then some (1 : UInt8) else init.val.data[j]? := by
  classical
  intro j
  unfold keptMarks
  simp only [← Array.foldl_toList, List.foldl_eq_foldr_reverse]
  simp only [← List.mem_reverse (as := kept.toList)]
  generalize kept.toList.reverse = buckets
  induction buckets with
  | nil => simp
  | cons ks buckets ih =>
    simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
    have hmem : j ∈ ks.val ↔ ∃ i ∈ ks.val.attach.toList.reverse, i.val = j := by simp
    simp only [hmem]
    generalize ks.val.attach.toList.reverse = indices
    induction indices with
    | nil => simpa using ih
    | cons i indices ih' =>
      simp only [List.foldr_cons, ByteArray.data_set, Array.getElem?_set,
        List.mem_cons, exists_eq_or_imp]
      rw [ih'] ; grind only

/-- The kept items in front of `q`, in the reverse of the order of their numbers: as a fold over
`lists.flatten` that puts each kept item in front leaves them, and as the original serial merge did.
`kept` has the numbers of the kept items of each shard. -/
@[inline]
def keptInOrder (items : Array (MapReduceQueueItem σₕ σ κ))
    (marks : {marks : ByteArray // marks.size = items.size})
    (init : List (MapReduceQueueItem σₕ σ κ)) : List (MapReduceQueueItem σₕ σ κ) :=
  -- let marks := keptMarks items kept
  Nat.fold items.size (init := init) fun i h acc =>
    if marks.val.get i (marks.property.symm ▸ h) == (1 : UInt8) then items[i] :: acc else acc

omit fp in
/-- The frontier that `keptInOrder` builds: the items of the numbers in `kept`, last number first, in front
of `q`. -/
theorem keptInOrder_eq (items : Array (MapReduceQueueItem σₕ σ κ))
    (marks : {marks : ByteArray // marks.size = items.size})
    (init : List (MapReduceQueueItem σₕ σ κ)) :
    keptInOrder items marks init =
      ((List.finRange items.size).filter fun j => marks.val.get j.val (marks.property.symm ▸ j.isLt) == (1 : UInt8)).reverse.map
        (items[·]) ++ init := by
  unfold keptInOrder
  rw [Nat.fold_eq_finRange_foldl, List.map_reverse, ← List.foldl_flip_cons_eq_append, List.foldl_filter]
  rfl

@[inline]
def reorderUsingMarks (items : Array (MapReduceQueueItem σₕ σ κ)) (kept : Array (IndexArray items.size))
    (init : List (MapReduceQueueItem σₕ σ κ)) := keptInOrder items (keptMarks items kept) init

/-- Spec only -/
def flattenNestedIndexArray (arr : Array (IndexArray n)) : List Nat :=
  arr.toList.flatMap (·.val.toList)

omit fp [Membership σₕ Shard] [MapShard σₕ (LogEntry σₕ κ) Shard] in
/-- Reordering by marks preserves the kept items when their indices are distinct. -/
theorem reorderUsingMarks_perm (items : Array (MapReduceQueueItem σₕ σ κ))
    (kept : Array (IndexArray items.size)) (init : List (MapReduceQueueItem σₕ σ κ))
    (hnd : (flattenNestedIndexArray kept).Nodup) :
    -- `P` is known, but just hidden for convenience
    ∃ P, reorderUsingMarks items kept init = P ++ init ∧
      List.Perm P (kept.toList.flatMap IndexArray.toItemsList) := by
  refine ⟨_, keptInOrder_eq items _ init, ?_⟩
  rw [funext (IndexArray.toItemsList_eq_map_toFinList (items := items)), ← List.map_flatMap]
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup]
  · intro j
    have hd := keptMarks_spec items kept
      ⟨ByteArray.ofFn (n := items.size) (fun _ => 0), ByteArray.size_ofFn _⟩ j.val
    rw [Array.getElem?_eq_getElem (by simpa only [ByteArray.size_data,
      (keptMarks items kept).property] using j.isLt)] at hd
    change some ((keptMarks items kept).val.get j.val _) = _ at hd
    simp [j.isLt] at hd
    simp only [List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
      List.mem_flatMap, IndexArray.mem_toFinList, beq_iff_eq]
    change (keptMarks items kept).val.get j.val _ = 1 ↔ ∃ ks ∈ kept.toList, j.val ∈ ks.val
    split at hd <;> simp_all
  · exact (List.reverse_perm _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
  · have hv : (kept.toList.flatMap IndexArray.toFinList).map Fin.val =
        flattenNestedIndexArray kept := by
      simp only [flattenNestedIndexArray, List.map_flatMap, IndexArray.map_val_toFinList]
    rw [← hv] at hnd
    exact List.Pairwise.of_map _ (fun a b h hab => h (congrArg Fin.val hab)) hnd

end ReorderMergedElementsByIndex

/-- Add the per-label counts that `counts` gives for `b` to `acc`: the step of the folds that sum the
per-label counts of the shards (`mergeLayer`) and of the workers (`mergeWithLocalOnes`). -/
@[inline]
def addLabelCountsOf {β : Type} (counts : β → T Nat) (acc : T Nat) (b : β) : T Nat :=
  LabelTable.zipWith (κ := κ) (· + ·) acc (counts b)

/-- Merge the items of `lists` into the main context: keep one item of each fingerprint that the
seen set does not have yet, add it to the frontier, and its fingerprint with its log entry to the
seen set. The merge of a BFS layer (`mergeWithLocalOnes`) and of the initial states
(`MapReduceSearchContextMain.initial`). Each shard is merged in a task of its own, which also counts
the kept items as distinct states. The frontier grows by as many items as the seen set. -/
def MapReduceSearchContextMain.mergeLayer (mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards)
    (lists : List (List (MapReduceQueueItem σₕ σ κ))) : MapReduceSearchContextMain σ κ σₕ T Shard numShards :=
  let ⟨ctx, generated, dist, len, q, globalSeen⟩ := mctx
  -- before the tasks take over the shards, to update them in place
  let size := globalSeen.size
  let b := lawfulBucketsOf numShards lists
  let merges := b.boundedBuckets.zipPar globalSeen.shards (mergeShard b.val.items)
  let seen : MapReduceGlobalSeen σₕ κ Shard numShards := .ofMap merges ShardMerge.shard (mergeShards_keys globalSeen)
  let dist := merges.val.foldl (init := dist) (addLabelCountsOf (κ := κ) (·.distinctStates))
  ⟨ctx, generated, dist, len + (seen.size - size),
    reorderUsingMarks b.val.items (merges.val.map (·.kept)) q, seen⟩

-- CHECK Still don't believe this proof is this long, but go back to this later
open ShardedSetUInt in
/-- The merge of a layer keeps one input item for each fingerprint absent from the seen set,
puts it in front of the frontier, and adds its log entry to the seen set. The frontier's length
grows with the seen set. This description does not specify which representative is chosen or
the order of the kept items. -/
theorem MapReduceSearchContextMain.mergeLayer_description
    (mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards) (lists : List (List (MapReduceQueueItem σₕ σ κ))) :
    (mctx.mergeLayer lists).base = mctx.base ∧
    (mctx.mergeLayer lists).tovisitLen + mctx.tovisit.length = mctx.tovisitLen + (mctx.mergeLayer lists).tovisit.length ∧
    DedupFoldDescriptionWithAcc (key := MapReduceQueueItem.fingerprint) (val := MapReduceQueueItem.entry)
      (proj := id) (lst := MapReduceSearchContextMain.tovisit) (look := fun m k => m.globalSeen.get? k)
      lists.flatten mctx (mctx.mergeLayer lists) := by
  suffices hd : DedupFoldDescriptionWithAcc (key := MapReduceQueueItem.fingerprint) (val := MapReduceQueueItem.entry)
      (proj := id) (lst := MapReduceSearchContextMain.tovisit) (look := fun m k => m.globalSeen.get? k)
      lists.flatten mctx (mctx.mergeLayer lists) by
    refine ⟨by rcases mctx ; rfl, ?_, hd⟩
    -- the seen set grows by the fingerprints of the kept items, and the frontier by the kept items
    have h_keys := hd.length_keys ShardedUSize.nodup_toList ShardedUSize.nodup_toList
      (fun _ => ShardedUSize.mem_toList.trans ShardedMapUSize.mem_iff_isSome_get?)
      (fun _ => ShardedUSize.mem_toList.trans ShardedMapUSize.mem_iff_isSome_get?)
    have h_len : (mctx.mergeLayer lists).tovisitLen =
        mctx.tovisitLen + ((mctx.mergeLayer lists).globalSeen.size - mctx.globalSeen.size) := by
      rcases mctx ; rfl
    obtain ⟨pfx, h_lst, -⟩ := hd
    simp only [← ShardedUSize.length_toList, h_lst, List.length_append] at h_keys
    simp only [h_len, h_lst, List.length_append]
    omega
  rcases mctx with ⟨ctx, generated, dist, len, q, gs⟩
  unfold mergeLayer ; dsimp only
  let b := lawfulBucketsOf numShards lists
  let merges := b.boundedBuckets.zipPar gs.shards (mergeShard b.val.items)
  have hdesc (i : USize) (hi : i < numShards) :
      DedupFoldDescriptionWithAcc MapReduceQueueItem.fingerprint MapReduceQueueItem.entry id
        (ShardMerge.keptItems b.val.items) (fun acc k => MapShard.get? acc.shard k)
        (b.getBucketItemsListByIndices i hi) ⟨⟨#[], by simp⟩, gs.shards.uget i hi, LabelTable.replicate (κ := κ) 0⟩
        (merges.uget i hi) := by
    simpa only [merges, VectorUSize.uget_zipPar, LawfulLayerBuckets.getBucketItemsListByIndices] using
      mergeShard_description b.val.items (b.boundedBuckets.uget i hi) (gs.shards.uget i hi)
  have h_empty (shard : Shard) (dist : T Nat) :
      ShardMerge.keptItems b.val.items ⟨⟨#[], by simp⟩, shard, dist⟩ = [] := rfl
  simp only [DedupFoldDescriptionWithAcc, List.map_id, h_empty, List.append_nil, exists_eq_left'] at hdesc
  have hkept (i : USize) (hi : i < numShards) (a : MapReduceQueueItem σₕ σ κ)
      (ha : a ∈ ShardMerge.keptItems b.val.items (merges.uget i hi)) :
      (a ∈ lists.flatten ∧ shardIdxOfUSize numShards a.fingerprint = i) ∧
        MapShard.get? (gs.shards.uget i hi) a.fingerprint = none := by
    have h := mergeShard_kept b.val.items (b.boundedBuckets.uget i hi) (gs.shards.uget i hi)
      (by simpa only [merges, VectorUSize.uget_zipPar] using ha)
    exact ⟨mem_lawfulBucketsOf.mp h.1, h.2⟩
  have h_nodup : ((merges.val.toList.flatMap (ShardMerge.keptItems b.val.items)).map
      MapReduceQueueItem.fingerprint).Nodup := by
    have h := VectorUSize.nodup_flatMap_of_shards (v := merges)
      (fun r => (ShardMerge.keptItems b.val.items r).map MapReduceQueueItem.fingerprint)
      (fun i hi k hk => by grind only [List.mem_map])
      (fun i hi => (hdesc i hi).1)
    simpa only [List.map_flatMap] using h
  -- Each shard lists its kept items in reverse order; this preserves their permutation.
  have h_order : ((merges.val.map (·.kept)).toList.flatMap IndexArray.toItemsList).Perm
      (merges.val.toList.flatMap (ShardMerge.keptItems b.val.items)) := by
    unfold ShardMerge.keptItems
    simpa only [Array.toList_map, List.flatMap_map, List.map_map, List.flatMap_def,
      Function.comp_def] using
      (ListSplit.flatten_map_reverse_perm (merges.val.toList.map fun m => m.kept.toItemsList)).symm
  -- Distinct fingerprints imply distinct indices, which is all reordering needs.
  have h_indices : (flattenNestedIndexArray (merges.val.map (·.kept))).Nodup := by
    apply IndexArray.nodup_indices_of_nodup_items
    have h := (h_order.map MapReduceQueueItem.fingerprint).nodup_iff.mpr h_nodup
    exact List.Pairwise.of_map _ (fun a b h hab => h (congrArg _ hab)) h
  obtain ⟨P, hP, h_perm⟩ := reorderUsingMarks_perm b.val.items (merges.val.map (·.kept)) q h_indices
  have h_perm := h_perm.trans h_order
  refine DedupFoldDescriptionWithAcc.of_perm h_perm (by rw [hP] ; simp) h_nodup ?_ ?_ ?_
  · -- each new fingerprint is kept by its shard
    intro a ha h_new
    obtain ⟨-, h_cov, -⟩ := hdesc
      (shardIdxOfUSize numShards a.fingerprint) (shardIdxOfUSize_lt _ numShards.property)
    have := h_cov a (mem_lawfulBucketsOf.mpr ⟨ha, rfl⟩) h_new
    grind only [List.mem_map, List.mem_flatMap, VectorUSize.mem_toList_iff]
  · -- kept items came from the layer and their fingerprints were new
    intro a ha
    obtain ⟨m, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := VectorUSize.mem_toList_iff.mp hm
    obtain ⟨⟨h_in, h_shard⟩, h_new⟩ := hkept i hi a ha
    refine ⟨h_in, ?_⟩
    change MapShard.get? (gs.shards.uget (shardIdxOfUSize numShards a.fingerprint)
      (shardIdxOfUSize_lt _ numShards.property)) a.fingerprint = none
    simpa only [h_shard] using h_new
  · -- lookup agrees with the kept item in the fingerprint's shard
    intro k v
    simp only [ShardedMapUSize.get?_ofMap]
    obtain ⟨-, -, -, h_content⟩ := hdesc
      (shardIdxOfUSize numShards k) (shardIdxOfUSize_lt _ numShards.property)
    rw [h_content]
    apply or_congr Iff.rfl
    grind only [List.mem_map, List.mem_flatMap, VectorUSize.mem_toList_iff]

/-- Merge a worker's violations and found states into the main context's. -/
@[inline]
def BaseSearchContext.mergeWorker (acc : BaseSearchContext σ κ σₕ) (lctx : MapReduceSearchContextLocal σ κ σₕ T) :
    BaseSearchContext σ κ σₕ :=
  acc.mergeWithoutDepthChange lctx.base

/-- Merge the workers' results into the main context: their violations and found states into the
base context, the transitions they generated into its `statesGenerated`, and their new states into
the frontier, the seen set and the log (`mergeLayer`), which counts the distinct states. -/
def MapReduceSearchContextMain.mergeWithLocalOnes
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards)
  {preds : List (MapReduceQueueItem σₕ σ κ → Prop)}
  {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
  (lctxs : IteratedProd (preds.map fun P => LawfulMapReduceSearchContextLocal (κ := κ) sys params globalSeen P)) :
  MapReduceSearchContextMain σ κ σₕ T Shard numShards :=
  let workers := IteratedProd.subtypesToList lctxs
  -- CHECK Will unzipping `workers` first be better?
  let mbase := workers.foldl (init := mctx.base) BaseSearchContext.mergeWorker
  let statesGenerated := workers.foldl (init := mctx.statesGenerated) (addLabelCountsOf (κ := κ) (·.statesGenerated))
  MapReduceSearchContextMain.mergeLayer { mctx with base := mbase, statesGenerated } (workers.map (·.queue))

/-- Spawn a thunked `IO` action on a background task, handing its result back through a dedicated
`IO.Ref` so `lean_mark_mt` runs in parallel on the worker thread *outside* Lean's global
`task_manager` mutex (the `Task` itself returns scalar `Unit`).
Marked `@[noinline]` with a `Unit → IO α` thunk so Lean's compiler can NEVER hoist pure work
out of `IO.asTask` onto the spawning thread! -/
@[noinline]
private def spawnViaRef {α : Type} (act : Unit → IO α) :
    IO (IO.Ref (Option α) × Task (Except IO.Error Unit)) := do
  let ref ← IO.mkRef (none : Option α)
  let task ← IO.asTask do
    let v ← act ()
    ref.set (some v)
  pure (ref, task)

/-- Spawn one `IO.asTask` per element via `spawnViaRef`. -/
@[specialize]
private def taskSplitViaRef {α : Type} {β : α → Type}
    [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
    (as : List α) (f : (a : α) → a ∈ as → IO (β a)) :
    m (IteratedProd (as.map fun a => IO.Ref (Option (β a)) × Task (Except IO.Error Unit))) :=
  IteratedProd.ofListMWithMem (as := as) fun a ha => liftM (m := IO) (spawnViaRef fun () => f a ha)

/-- Join tasks spawned by `taskSplitViaRef` and take their results out of their `IO.Ref`s. -/
@[specialize]
private def awaitViaRef {α : Type} {as : List α} {β : α → Type}
    [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
    (handles : IteratedProd (as.map fun a => IO.Ref (Option (β a)) × Task (Except IO.Error Unit))) :
    m (IteratedProd (as.map β)) :=
  IteratedProd.mapM (as := as) (T₁ := fun a => IO.Ref (Option (β a)) × Task (Except IO.Error Unit)) (T₂ := β)
    (fun (ref, task) => liftM (m := IO) do
      IO.ofExcept task.get
      match ← ref.swap none with
      | some v => pure v
      | none => throw (IO.userError "parallel worker task finished without writing result"))
    handles

/-- Proof-carrying parallel `VectorUSize` zip using `IO.Ref` handoff so `lean_mark_mt` on each
updated shard runs concurrently on all cores instead of serializing under Lean's global
`task_manager` mutex. Consumes `v.val.toList.zip w.val.toList` so each shard is unshared when
passed to `f` (matching `VectorUSize.zipPar`). -/
@[specialize]
private def zipParViaRefVerified {α β γ : Type} {n : PosUSize}
    (v : VectorUSize α n) (w : VectorUSize β n) (f : α → β → γ) (usePar : Bool) :
    IO { r : VectorUSize γ n // r = v.zipPar w f } := do
  let pairs := v.val.toList.zip w.val.toList
  if !usePar then
    let listVals := pairs.map fun (a, b) => f a b
    let arr := listVals.toArray
    have hsz : arr.size = n.val.toNat := by simp [arr, listVals, pairs, v.property, w.property]
    pure ⟨⟨arr, hsz⟩, VectorUSize.ext_uget fun i hi => by
      rw [VectorUSize.uget_zipPar]
      simp [arr, listVals, pairs, VectorUSize.uget, Array.uget]⟩
  else
    let handles ← IteratedProd.ofListM (as := pairs)
      (β := fun p => IO.Ref (Option { g : γ // g = f p.1 p.2 }) × Task (Except IO.Error Unit))
      (fun (a, b) => spawnViaRef fun () => pure ⟨f a b, rfl⟩)
    -- Index by erased predicates `(· = f p.1 p.2)` instead of `pairs`, so `pairs` is dropped
    -- immediately and does not hold a second reference to the shards while tasks run!
    let pPreds : List (γ → Prop) := pairs.map fun p g => g = f p.1 p.2
    let handles : IteratedProd (pPreds.map fun P =>
        IO.Ref (Option (Subtype P)) × Task (Except IO.Error Unit)) := by
      simp only [pPreds, List.map_map]; exact handles
    let vals ← IteratedProd.mapM (as := pPreds)
      (T₁ := fun P => IO.Ref (Option (Subtype P)) × Task (Except IO.Error Unit))
      (T₂ := fun P => Subtype P)
      (fun (ref, task) => do
        IO.ofExcept task.get
        match ← ref.swap none with
        | some v => pure v
        | none => throw (IO.userError "shard merge task finished without writing result"))
      handles
    let listVals := IteratedProd.subtypesToList vals
    have h_ext := IteratedProd.externalize_proofs vals
    let arr := listVals.toArray
    have hplen : pairs.length = n.val.toNat := by simp [pairs, v.property, w.property]
    have hsz : arr.size = n.val.toNat := by simp [arr, listVals, h_ext.1, pPreds, hplen]
    let r : VectorUSize γ n := ⟨arr, hsz⟩
    pure ⟨r, VectorUSize.ext_uget fun i hi => by
      have hi_idx : i.toNat < pPreds.length := by simp [pPreds, hplen]; exact hi
      have hle : pPreds.length ≤ listVals.length := by simp [listVals, h_ext.1]
      have hzip : (pPreds[i.toNat]'hi_idx, listVals[i.toNat]'(Nat.lt_of_lt_of_le hi_idx hle)) ∈ pPreds.zip listVals := by
        clear hsz r arr h_ext hplen
        generalize pPreds = l1 at hi_idx hle ⊢
        generalize listVals = l2 at hle ⊢
        generalize i.toNat = k at hi_idx ⊢
        induction l1 generalizing k l2 with
        | nil => simp at hi_idx
        | cons a l1 ih =>
          cases l2 with
          | nil => simp at hle
          | cons b l2 =>
            cases k with
            | zero => exact .head _
            | succ k =>
              simp only [List.length_cons] at hle hi_idx
              exact .tail _ (ih l2 (by omega) k (by omega))
      have heq := h_ext.2 _ _ hzip
      have hp : pPreds[i.toNat]'hi_idx = (fun g => g = f (v.uget i hi) (w.uget i hi)) := by
        simp [pPreds, pairs, VectorUSize.uget, Array.uget]
      rw [hp] at heq
      have hget : r.uget i hi = listVals[i.toNat]'(Nat.lt_of_lt_of_le hi_idx hle) := rfl
      rw [hget, VectorUSize.uget_zipPar]
      exact heq⟩

/-- `IO` counterpart of `mergeLayer` that executes shard merges via `zipParViaRefVerified`
and returns a kernel-verified proof of equality with `mctx.mergeLayer lists`. -/
@[specialize]
private def MapReduceSearchContextMain.mergeLayerIO :
    (mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards) →
    (lists : List (List (MapReduceQueueItem σₕ σ κ))) → (usePar : Bool) →
    IO { res : MapReduceSearchContextMain σ κ σₕ T Shard numShards // res = mctx.mergeLayer lists }
  | ⟨ctx, generated, dist, len, q, globalSeen⟩, lists, usePar => do
  let size := globalSeen.size
  let b := lawfulBucketsOf numShards lists
  let ⟨merges, hmerges⟩ ← zipParViaRefVerified b.boundedBuckets globalSeen.shards (mergeShard b.val.items) usePar
  let seen : MapReduceGlobalSeen σₕ κ Shard numShards :=
    .ofMap merges ShardMerge.shard (by rw [hmerges]; exact mergeShards_keys globalSeen)
  let dist' := merges.val.foldl (init := dist) (addLabelCountsOf (κ := κ) (·.distinctStates))
  let res : MapReduceSearchContextMain σ κ σₕ T Shard numShards :=
    ⟨ctx, generated, dist', len + (seen.size - size),
      reorderUsingMarks b.val.items (merges.val.map (·.kept)) q, seen⟩
  pure ⟨res, by
    unfold MapReduceSearchContextMain.mergeLayer
    dsimp only [res, seen, dist', size, b]
    cases hmerges
    rfl⟩

/-- Merge the compact worker results (`MapReduceWorkerResult`, without `seen`) into the main context. -/
def MapReduceSearchContextMain.mergeWithWorkerResults
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards)
  {preds : List (MapReduceQueueItem σₕ σ κ → Prop)}
  {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
  (lctxs : IteratedProd (preds.map fun P =>
    LawfulMapReduceSearchContextLocal.LawfulMapReduceWorkerResult (fp := fp) (T := T)
      (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen P)) :
  MapReduceSearchContextMain σ κ σₕ T Shard numShards :=
  let workers := IteratedProd.subtypesToList lctxs
  let mbase := workers.foldl (init := mctx.base) fun acc w => acc.mergeWithoutDepthChange w.base
  let statesGenerated := workers.foldl (init := mctx.statesGenerated) (addLabelCountsOf (κ := κ) (·.statesGenerated))
  MapReduceSearchContextMain.mergeLayer { mctx with base := mbase, statesGenerated } (workers.map (·.queue))

/-- `IO` counterpart of `mergeWithWorkerResults` using `mergeLayerIO`. -/
@[specialize]
private def MapReduceSearchContextMain.mergeWithWorkerResultsIO
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards)
  {preds : List (MapReduceQueueItem σₕ σ κ → Prop)}
  {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
  (lctxs : IteratedProd (preds.map fun P =>
    LawfulMapReduceSearchContextLocal.LawfulMapReduceWorkerResult (fp := fp) (T := T)
      (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen P))
  (usePar : Bool) :
  IO { res : MapReduceSearchContextMain σ κ σₕ T Shard numShards // res = mctx.mergeWithWorkerResults lctxs } := do
  let workers := IteratedProd.subtypesToList lctxs
  let mbase := workers.foldl (init := mctx.base) fun acc w => acc.mergeWithoutDepthChange w.base
  let statesGenerated := workers.foldl (init := mctx.statesGenerated) (addLabelCountsOf (κ := κ) (·.statesGenerated))
  let ⟨res, hres⟩ ← MapReduceSearchContextMain.mergeLayerIO { mctx with base := mbase, statesGenerated } (workers.map (·.queue)) usePar
  pure ⟨res, by simpa [MapReduceSearchContextMain.mergeWithWorkerResults] using hres⟩

/-- Spec-only lift of compact worker results back to full `LawfulMapReduceSearchContextLocal`s,
used solely to reuse `mergeWithLocalOnes_preserves_invs` and `mergeWithLocalOnes_log_sound`
without carrying `seen : Std.HashSet` at runtime. -/
private noncomputable def liftWorkerResults
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
  : {preds : List (MapReduceQueueItem σₕ σ κ → Prop)} →
    IteratedProd (preds.map fun P =>
      LawfulMapReduceSearchContextLocal.LawfulMapReduceWorkerResult (fp := fp) (T := T)
        (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen P) →
    IteratedProd (preds.map fun P => LawfulMapReduceSearchContextLocal (κ := κ) sys params globalSeen P)
  | [], _ => ()
  | _ :: _, (⟨res, h⟩, rest) =>
    (⟨⟨res.base, res.statesGenerated, Classical.choose h, res.queue⟩, Classical.choose_spec h⟩,
     liftWorkerResults rest)

private theorem mergeWithWorkerResults_eq_mergeWithLocalOnes
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards)
  {preds : List (MapReduceQueueItem σₕ σ κ → Prop)}
  {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
  (lctxs : IteratedProd (preds.map fun P =>
    LawfulMapReduceSearchContextLocal.LawfulMapReduceWorkerResult (fp := fp) (T := T)
      (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen P)) :
  mctx.mergeWithWorkerResults lctxs = mctx.mergeWithLocalOnes (liftWorkerResults lctxs) := by
  have hsub : ∀ (ps : List (MapReduceQueueItem σₕ σ κ → Prop))
      (xs : IteratedProd (ps.map fun P =>
        LawfulMapReduceSearchContextLocal.LawfulMapReduceWorkerResult (fp := fp) (T := T)
          (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen P)),
      (IteratedProd.subtypesToList (liftWorkerResults xs)).map (fun l => (l.base, l.statesGenerated, l.queue)) =
      (IteratedProd.subtypesToList xs).map (fun w => (w.base, w.statesGenerated, w.queue)) := by
    intro ps xs
    induction ps with
    | nil => rfl
    | cons _ ps ih =>
      rcases xs with ⟨⟨res, h⟩, rest⟩
      simp [liftWorkerResults, IteratedProd.subtypesToList, IteratedProd.foldr, ih rest]
  have hbase : ∀ (acc : BaseSearchContext σ κ σₕ)
      (ws : List (LawfulMapReduceSearchContextLocal.MapReduceWorkerResult σ κ σₕ T))
      (ls : List (MapReduceSearchContextLocal σ κ σₕ T)),
      ls.map (fun l => (l.base, l.statesGenerated, l.queue)) = ws.map (fun w => (w.base, w.statesGenerated, w.queue)) →
      ws.foldl (fun a w => a.mergeWithoutDepthChange w.base) acc =
        ls.foldl BaseSearchContext.mergeWorker acc ∧
      ws.foldl (addLabelCountsOf (κ := κ) (·.statesGenerated)) mctx.statesGenerated =
        ls.foldl (addLabelCountsOf (κ := κ) (·.statesGenerated)) mctx.statesGenerated ∧
      ws.map (·.queue) = ls.map (·.queue) := by
    intro acc ws ls heq
    have h1 : ls.map (·.base) = ws.map (·.base) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) heq
    have h2 : ls.map (·.statesGenerated) = ws.map (·.statesGenerated) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map (fun x => x.2.1)) heq
    have h3 : ls.map (·.queue) = ws.map (·.queue) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map (fun x => x.2.2)) heq
    refine ⟨?_, ?_, h3.symm⟩
    · clear h2 h3 heq
      induction ws generalizing ls acc with
      | nil => cases ls <;> simp_all
      | cons w ws ih =>
        cases ls with
        | nil => simp at h1
        | cons l ls =>
          simp only [List.map_cons, List.cons.injEq] at h1
          simp only [List.foldl_cons, BaseSearchContext.mergeWorker, ← h1.1]
          exact ih _ _ h1.2
    · clear h1 h3 heq acc
      generalize mctx.statesGenerated = gacc
      induction ws generalizing ls gacc with
      | nil => cases ls <;> simp_all
      | cons w ws ih =>
        cases ls with
        | nil => simp at h2
        | cons l ls =>
          simp only [List.map_cons, List.cons.injEq] at h2
          simp only [List.foldl_cons, addLabelCountsOf, ← h2.1]
          exact ih _ h2.2 _
  obtain ⟨hb, hg, hq⟩ := hbase mctx.base (IteratedProd.subtypesToList lctxs)
    (IteratedProd.subtypesToList (liftWorkerResults lctxs)) (hsub preds lctxs)
  unfold MapReduceSearchContextMain.mergeWithWorkerResults MapReduceSearchContextMain.mergeWithLocalOnes
  dsimp only
  rw [hb, hg, hq]

/-- Count the initial states while building their items in input order. Each item carries its
fingerprint and an `init` entry recording its position in `initStates`. -/
@[expose] def initialMapReduceQueueItems (initStates : List σ) : Nat × List (MapReduceQueueItem σₕ σ κ) :=
  Veil.List.foldlIdxWithLengthReturned
    (f := fun i items s => items.push ⟨fp.view s, s, .init i⟩)
    (init := #[]) (final := fun len items => (len, items.toList)) initStates

theorem initialMapReduceQueueItems_eq_mapIdx (initStates : List σ) :
    initialMapReduceQueueItems (κ := κ) initStates =
      (initStates.length, initStates.mapIdx fun i s => ⟨fp.view s, s, .init i⟩) := by
  rw [initialMapReduceQueueItems, Veil.List.foldlIdxWithLengthReturned_eq_foldlIdx,
    List.foldlIdx_eq_foldl_zipIdx]
  simp [List.foldl_push_eq_append, List.mapIdx_eq_zipIdx_map]

/-- The main context before any state is processed: the initial states merged as round 0, into an
empty seen set, so that each kept item and the seen set share its entry. -/
@[expose] def MapReduceSearchContextMain.initial (initStates : List σ) :
    MapReduceSearchContextMain σ κ σₕ T Shard numShards :=
  let (len, items) := initialMapReduceQueueItems (κ := κ) initStates
  MapReduceSearchContextMain.mergeLayer
    ⟨BaseSearchContext.initial len, LabelTable.replicate (κ := κ) 0, LabelTable.replicate (κ := κ) 0,
      0, [], ShardedUSize.empty⟩ [items]

/-- Merging the initial items into a context that has seen nothing yet establishes the invariants. -/
theorem MapReduceSearchContextMainInvariants.of_mergeLayer_initialMapReduceQueueItems
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {params : SearchParameters ρ σ} (m0 : MapReduceSearchContextMain σ κ σₕ T Shard numShards)
    (h_tv : m0.tovisit = []) (h_len : m0.tovisitLen = 0)
    (h_gs : ∀ x, x ∉ m0.globalSeen) (h_fin : m0.base.finished = none) :
    MapReduceSearchContextMainInvariants sys params (m0.mergeLayer [(initialMapReduceQueueItems sys.initStates).2]) := by
  obtain ⟨h_base, h_tvl, hd⟩ := m0.mergeLayer_description [(initialMapReduceQueueItems sys.initStates).2]
  replace hd := DedupFoldDescription.ofDedupFoldDescriptionWithAcc hd h_tv
    (fun x => ShardedMapUSize.not_mem_iff_get?_none.mp (h_gs x))
  have h_seen := hd.isSome_iff (key' := MapReduceQueueItem.fingerprint) (fun _ _ => rfl)
  generalize m0.mergeLayer [(initialMapReduceQueueItems sys.initStates).2] = res at *
  rcases res with ⟨base, generated, dist, len, tovisit, seen⟩
  simp only [← ShardedMapUSize.mem_iff_isSome_get?] at h_seen
  obtain ⟨pfx, h_pfx, h_nodup, h_cov, h_inQ, h_content⟩ := hd
  dsimp only at h_base h_tvl h_pfx h_seen
  simp only [h_tv, h_len, List.length_nil, Nat.add_zero, Nat.zero_add, List.map_id] at h_tvl h_pfx
  subst h_base h_tvl h_pfx
  simp [initialMapReduceQueueItems_eq_mapIdx] at h_cov h_inQ
  constructor ; on_goal 1=> constructor
  all_goals (try simp [h_seen, h_fin]) ; try grind
  intro s hs ; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  exact h_cov ⟨fp.view sys.initStates[i], sys.initStates[i], .init i⟩ i hi rfl

theorem MapReduceSearchContextMainInvariants.initial
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (params : SearchParameters ρ σ) :
    MapReduceSearchContextMainInvariants sys params
      (MapReduceSearchContextMain.initial (fp := fp) (Shard := Shard) (T := T) (numShards := numShards)
        sys.initStates) := by
  unfold MapReduceSearchContextMain.initial
  apply MapReduceSearchContextMainInvariants.of_mergeLayer_initialMapReduceQueueItems <;> try rfl
  intro x ; exact ShardedUSize.not_mem_empty

/-- Merging the initial items into a context that has seen nothing yet makes its log sound: the
representative of a fingerprint is the initial state that its `init` entry points to. -/
theorem MapReduceSearchContextMain.LogSound.of_mergeLayer_initialMapReduceQueueItems
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {params : SearchParameters ρ σ} (m0 : MapReduceSearchContextMain σ κ σₕ T Shard numShards)
    (h_tv : m0.tovisit = []) (h_gs : ∀ x, x ∉ m0.globalSeen)
    (h_vs : m0.base.violatingStates = []) (h_fin : m0.base.finished = none) :
    ∃ rep dep, (m0.mergeLayer [(initialMapReduceQueueItems sys.initStates).2]).LogSound sys params rep dep := by
  obtain ⟨h_base, -, hd⟩ := m0.mergeLayer_description [(initialMapReduceQueueItems sys.initStates).2]
  replace hd := DedupFoldDescription.ofDedupFoldDescriptionWithAcc hd h_tv
    (fun x => ShardedMapUSize.not_mem_iff_get?_none.mp (h_gs x))
  generalize m0.mergeLayer [(initialMapReduceQueueItems sys.initStates).2] = res at *
  rcases res with ⟨base, generated, dist, len, tovisit, seen⟩
  obtain ⟨pfx, h_pfx, h_nodup, h_cov, h_inQ, h_content⟩ := hd
  simp [initialMapReduceQueueItems_eq_mapIdx] at h_pfx h_inQ h_content
  dsimp only at h_base ; subst_vars
  let rep (a : σₕ) := (seen.get? a).bind fun
    | .init j => sys.initStates[j]?
    | .step .. => none
  exists rep, fun _ => 0 ; dsimp [rep]
  refine ⟨⟨by simp [h_vs], by simp [h_fin, TerminationSound]⟩, ?_, ?_⟩    -- nothing recorded yet
  on_goal 1=> constructor
  all_goals (try simp [Option.bind_eq_some_iff]) ; try grind
  · intro x ; cases ShardedMapUSize.get? seen x <;> simp
  · intro x i hx
    obtain ⟨a, ha, -, he⟩ := (h_content _ _).mp hx ; obtain ⟨j, hj, rfl⟩ := h_inQ a ha
    cases he ; simp [hx, hj]
  · intro item hitem ; obtain ⟨j, hj, rfl⟩ := h_inQ item hitem
    exact ⟨_, (h_content _ _).mpr ⟨_, hitem, rfl, rfl⟩, by simp [hj]⟩

theorem MapReduceSearchContextMain.LogSound.initial
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (params : SearchParameters ρ σ) :
    ∃ rep dep, (MapReduceSearchContextMain.initial (fp := fp) (Shard := Shard) (T := T)
      (numShards := numShards) sys.initStates).LogSound sys params rep dep := by
  unfold MapReduceSearchContextMain.initial
  apply MapReduceSearchContextMain.LogSound.of_mergeLayer_initialMapReduceQueueItems <;> try rfl
  intro x ; exact ShardedUSize.not_mem_empty

private theorem List.zip_mem {α : Type u} {β : Type v} {l1 : List α} {l2 : List β}
  (hl : l1.length ≤ l2.length) (h : i < l1.length) :
  (l1[i], l2[i]) ∈ l1.zip l2 := by
  induction l1 generalizing i l2 with
  | nil => simp at h
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at hl
    | cons b l2 =>
      cases i with
      | zero => exact .head _
      | succ i =>
        simp only [List.length_cons] at hl h
        exact .tail _ (ih (by omega) (by omega))

-- FIXME: Later make this update of `depth` a reusable definition

theorem MapReduceSearchContextMain.mergeWithLocalOnes_preserves_invs
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  {mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards}
  (h_not_finished : mctx.base.hasFinished = false)
  (h_mctx : MapReduceSearchContextMainInvariants sys params mctx)
  {numSplits chunkSize numLarge : Nat}
  (lctxs :
    let preds := (ListSplit.splitList numSplits chunkSize numLarge mctx.tovisit).map fun a item => item ∈ a
    IteratedProd (preds.map fun P => LawfulMapReduceSearchContextLocal (κ := κ) sys params mctx.globalSeen P)) :
  let mctx' := MapReduceSearchContextMain.mergeWithLocalOnes
    ⟨{ mctx.base with currentFrontierDepth := mctx.base.currentFrontierDepth + 1 }, mctx.statesGenerated,
      mctx.distinctStates, 0, [], mctx.globalSeen⟩ lctxs
  MapReduceSearchContextMainInvariants sys params mctx' := by
  rcases mctx with ⟨ctx, generated, dist, mlen_orig, tovisit, gs⟩
  let ctx' : BaseSearchContext σ κ σₕ :=
    { ctx with currentFrontierDepth := ctx.currentFrontierDepth + 1 }
  dsimp ; unfold mergeWithLocalOnes ; dsimp only
  have h_local_invs := IteratedProd.externalize_proofs lctxs ; dsimp at h_local_invs
  rcases h_local_invs with ⟨h_length_eq, h_local_invs⟩
  replace h_local_invs := fun x b h => (h_local_invs x b h).1
  generalize IteratedProd.subtypesToList lctxs = lctxs' at *
  -- the merge of the bases
  have h_base_desc := BaseSearchContext.mergeWithoutDepthChange_foldl_description ctx' (lctxs'.map (·.base))
  rw [List.foldl_map] at h_base_desc
  change (lctxs'.foldl BaseSearchContext.mergeWorker ctx').finished = _ at h_base_desc
  simp [BaseSearchContext.hasFinished] at h_not_finished
  try dsimp at h_base_desc
  rw [h_not_finished] at h_base_desc ; try dsimp at h_base_desc
  generalize lctxs'.foldl BaseSearchContext.mergeWorker ctx' = mbase at *
  generalize lctxs'.foldl (addLabelCountsOf (κ := κ) (·.statesGenerated)) generated = generated' at *
  -- the merge of the layer
  obtain ⟨h_base', h_tvl, ⟨pfx, h_pfx, h_nodup, h_cov, h_inQ, h_content⟩⟩ :=
    mergeLayer_description ⟨mbase, generated', dist, 0, [], gs⟩ (lctxs'.map (·.queue))
  generalize mergeLayer ⟨mbase, generated', dist, 0, [], gs⟩ (lctxs'.map (·.queue)) = res at *
  rcases res with ⟨base', generated'', distinct', len', tovisit', seen'⟩
  dsimp only at h_base' h_tvl h_pfx h_content h_inQ h_cov
  simp only [List.map_id, List.append_nil, List.length_nil, Nat.add_zero, Nat.zero_add] at h_pfx h_tvl
  subst base' h_tvl ; subst tovisit'
  -- the merged seen set: the old one, with the fingerprints of the kept items
  have h_fps : ∀ x, x ∈ seen' ↔ x ∈ gs ∨ x ∈ pfx.map MapReduceQueueItem.fingerprint := by
    intro x
    simp only [ShardedMapUSize.mem_iff_isSome_get?, Option.isSome_iff_exists, h_content, List.mem_map,
      Prod.mk.injEq]
    grind
  -- each item of the layer has its fingerprint in the old seen set, or kept
  have h_in_pfx : ∀ a ∈ (lctxs'.map (·.queue)).flatten,
      a.fingerprint ∈ gs ∨ a.fingerprint ∈ pfx.map MapReduceQueueItem.fingerprint := by
    intro a ha
    by_cases h : a.fingerprint ∈ gs
    · exact .inl h
    · exact .inr (h_cov a ha (ShardedMapUSize.not_mem_iff_get?_none.mp h))
  replace h_inQ := fun a ha => (h_inQ a ha).1
  simp [List.mem_flatten] at h_inQ h_fps h_in_pfx

  rcases h_mctx with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, h_q_emp, h_closed, h_orig_len⟩
  whnf at h_closed ; dsimp only at *
  clear h_q_emp

  -- prove a theorem first, since it will be used in both `terminate_empty_queue` and `stable_closed`
  have h_not_explored_all : mbase.finished ≠ Option.some (TerminationReason.exploredAllReachableStates) := by
    intro h ; rw [h_base_desc, Option.bind_eq_some_iff] at h
    rcases h with ⟨lbctx, h_find, h_finished⟩
    rw [List.find?_map, Option.map_eq_some_iff] at h_find
    rcases h_find with ⟨lctx, h_find, rfl⟩
    -- deriving false here
    rw [List.find?_eq_some_iff_getElem] at h_find
    rcases h_find with ⟨_, i, h_i, h_getElem, _⟩
    -- NOTE: This is repeating
    have h_in_zip := List.zip_mem (by apply Nat.le_of_eq ; symm ; apply h_length_eq) (by rw [← h_length_eq] ; apply h_i)
    rw [h_getElem] at h_in_zip
    specialize h_local_invs _ _ h_in_zip
    have := h_local_invs.not_explored_all ; grind

  constructor ; on_goal 1=> constructor
  · simp [h_fps]
    intro fpSt curr e hh
    specialize h_inQ _ hh
    rcases h_inQ with ⟨_, ⟨lctx, h_in_lctxs', rfl⟩, h_in_q⟩
    -- This is annoying ...
    rw [List.mem_iff_getElem] at h_in_lctxs'
    rcases h_in_lctxs' with ⟨i, h_i, h_getElem⟩
    have h_in_zip := List.zip_mem (by apply Nat.le_of_eq ; symm ; apply h_length_eq) (by rw [← h_length_eq] ; apply h_i)
    rw [h_getElem] at h_in_zip
    specialize h_local_invs _ _ h_in_zip
    rcases h_local_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_not_explored_all, h_dj, h_same_dom, h_succ_coll⟩
    have := h_q_sound fpSt curr ⟨e, h_in_q⟩
    grind
  · simp [h_fps]
    intro x hh ; rcases hh with hh | hh
    · grind
    · rcases hh with ⟨⟨fpSt, curr, e⟩, hh, heq⟩ ; dsimp at heq ; subst fpSt
      -- NOTE: This is repeating
      specialize h_inQ _ hh
      rcases h_inQ with ⟨_, ⟨lctx, h_in_lctxs', rfl⟩, h_in_q⟩
      rw [List.mem_iff_getElem] at h_in_lctxs'
      rcases h_in_lctxs' with ⟨i, h_i, h_getElem⟩
      have h_in_zip := List.zip_mem (by apply Nat.le_of_eq ; symm ; apply h_length_eq) (by rw [← h_length_eq] ; apply h_i)
      rw [h_getElem] at h_in_zip
      specialize h_local_invs _ _ h_in_zip
      rcases h_local_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_not_explored_all, h_dj, h_same_dom, h_succ_coll⟩
      exact h_vis_sound x ⟨curr, e, h_in_q⟩
  · simp [h_fps] ; grind
  · simp ; grind
  · whnf ; simp [h_fps]
    intro hinj hor u h_reachable hh h_not_in_pfx
    rcases hor with _ | h_not_finished_mbase
    on_goal 1=> grind
    rcases hh with hh | hh
    · by_cases h_in_tovisit? : (∀ item ∈ tovisit, item.fingerprint ≠ StateView.view u)
      · grind  -- easy case
      · clear h_closed
        simp at h_in_tovisit? ; rcases h_in_tovisit? with ⟨⟨fpSt, curr, ent⟩, h_in_tovisit, heq⟩
        dsimp at heq ; subst fpSt
        have := hinj h_reachable (h_q_sound _ _ ⟨ent, h_in_tovisit⟩ |>.left)
          (h_q_sound _ _ ⟨ent, h_in_tovisit⟩ |>.right.right) ; subst curr -- unify `curr` with `u`
        -- here, need the split covering theorem
        obtain ⟨chunk, h_chunk_in, h_in_chunk⟩ := ListSplit.splitList_mem numSplits chunkSize numLarge tovisit ⟨fp.view u, u, ent⟩ h_in_tovisit
        rw [List.mem_iff_getElem] at h_chunk_in
        rcases h_chunk_in with ⟨j, h_j, h_getElem_chunk⟩
        have h_in_zip := List.zip_mem (by apply Nat.le_of_eq ; symm ; apply h_length_eq) (by simpa using h_j)
        simp [h_getElem_chunk] at h_in_zip
        specialize h_local_invs _ _ h_in_zip ; try simp at h_local_invs
        -- show that no `lctx` has finished
        have h_unfinished : ∀ lctx ∈ lctxs', lctx.base.finished = none := by
          simp only [h_base_desc, List.find?_map, Option.bind_map, Function.comp_def] at h_not_finished_mbase
          cases h_find : lctxs'.find? (fun lctx => lctx.base.hasFinished) <;>
            grind only [Option.bind_none, Option.bind_some, List.find?_eq_none, List.find?_some,
              BaseSearchContext.hasFinished, Option.isSome_iff_ne_none]
        rcases h_local_invs with ⟨_, _, h_dj, h_same_dom, h_succ_coll⟩
        specialize h_succ_coll (h_unfinished _ (List.getElem_mem _))
          (fp.view u) u ent (h_getElem_chunk ▸ h_in_chunk)
        grind
    · grind
  · rfl

/-- Merging the workers' results keeps the log sound, for representatives extended with the states
of the new frontier: each new entry is a transition from a state of the old frontier. -/
theorem MapReduceSearchContextMain.mergeWithLocalOnes_log_sound
  {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  {mctx : MapReduceSearchContextMain σ κ σₕ T Shard numShards}
  (h_ls : ∃ rep dep, mctx.LogSound sys params rep dep)
  {numSplits chunkSize numLarge : Nat}
  (lctxs :
    let preds := (ListSplit.splitList numSplits chunkSize numLarge mctx.tovisit).map fun a item => item ∈ a
    IteratedProd (preds.map fun P => LawfulMapReduceSearchContextLocal (κ := κ) sys params mctx.globalSeen P)) :
  let mctx' := MapReduceSearchContextMain.mergeWithLocalOnes
    ⟨{ mctx.base with currentFrontierDepth := mctx.base.currentFrontierDepth + 1 }, mctx.statesGenerated,
      mctx.distinctStates, 0, [], mctx.globalSeen⟩ lctxs
  ∃ rep dep, mctx'.LogSound sys params rep dep := by
  obtain ⟨rep, dep, hls⟩ := h_ls
  let workers := IteratedProd.subtypesToList lctxs
  let ctx' : BaseSearchContext σ κ σₕ :=
    { mctx.base with currentFrontierDepth := mctx.base.currentFrontierDepth + 1 }
  obtain ⟨h_length, h_local⟩ : workers.length = _ ∧ _ := IteratedProd.externalize_proofs lctxs
  have h_workers : ∀ lctx ∈ workers,
      (∃ P, MapReduceSearchContextLocalInvariants sys params mctx.globalSeen P lctx) ∧ lctx.LogSound sys params rep := by
    intro lctx h_in
    rw [← List.map_snd_zip (Nat.le_of_eq h_length)] at h_in
    obtain ⟨⟨P, lctx⟩, h_zip, rfl⟩ := List.mem_map.mp h_in
    obtain ⟨h_inv, h_sound⟩ := h_local _ _ h_zip
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.of_mem_zip h_zip).1
    refine ⟨⟨_, h_inv⟩, h_sound rep fun c hc => hls.tovisit_rep c ?_⟩
    exact (ListSplit.splitList_mem_iff numSplits chunkSize numLarge mctx.tovisit c).mp ⟨a, ha, hc⟩
  have h_base := BaseSearchContext.mergeWithoutDepthChange_foldl_sound sys params (acc := ctx')
    (ctxs := workers.map (·.base)) ⟨hls.violations_sound, hls.termination_sound⟩ (by
      simp only [List.mem_map] ; rintro _ ⟨lctx, h_in, rfl⟩
      exact (h_workers lctx h_in).2.toViolationTerminationSound)
  rw [List.foldl_map] at h_base
  obtain ⟨h_base', -, ⟨pfx, h_pfx, h_nodup, -, h_inQ, h_content⟩⟩ :=
    mergeLayer_description ⟨workers.foldl BaseSearchContext.mergeWorker ctx',
      workers.foldl (addLabelCountsOf (κ := κ) (·.statesGenerated)) mctx.statesGenerated, mctx.distinctStates, 0, [], mctx.globalSeen⟩
      (workers.map (·.queue))
  dsimp only [mergeWithLocalOnes]
  generalize mergeLayer ⟨workers.foldl BaseSearchContext.mergeWorker ctx',
    workers.foldl (addLabelCountsOf (κ := κ) (·.statesGenerated)) mctx.statesGenerated, mctx.distinctStates, 0, [], mctx.globalSeen⟩
    (workers.map (·.queue)) = res at *
  rcases res with ⟨base', generated', dist', len', tovisit', seen'⟩
  dsimp only at h_base' h_pfx h_content h_inQ
  subst h_base' ; simp only [List.map_id, List.append_nil] at h_pfx ; subst tovisit'
  simp only [List.mem_flatten, List.mem_map] at h_inQ
  -- each kept item is new, is a transition from the old frontier, and has its fingerprint
  have h_items : ∀ item ∈ pfx, mctx.globalSeen.get? item.fingerprint = none ∧
      fp.view item.state = item.fingerprint ∧ ∃ p l i sp,
      item.entry = .step p l i ∧ rep p = some sp ∧ (sys.tr th sp).successes[i]? = some (l, item.state) := by
    intro item hitem
    obtain ⟨⟨_, ⟨lctx, h_in, rfl⟩, h_q⟩, h_new⟩ := h_inQ item hitem
    obtain ⟨⟨_, h_inv⟩, h_sound⟩ := h_workers lctx h_in
    exact ⟨h_new, (h_inv.queue_sound _ _ ⟨item.entry, h_q⟩).2.2.symm, h_sound.entries_sound item h_q⟩
  obtain ⟨rep', dep', hinv, hitems, hmono⟩ := hls.log_invs.update_layer sys pfx h_nodup
    (fun item hi => (h_items item hi).1) (fun item hi => (h_items item hi).2.1)
    (fun item hi => (h_items item hi).2.2)
    (look' := ShardedMapUSize.get? seen')
    (fun item hi => (h_content _ _).mpr (.inr (List.mem_map_of_mem hi)))
    (fun x hx => by
      apply Option.ext ; intro v
      rw [h_content] ; simp only [List.mem_map, Prod.mk.injEq, or_iff_left_iff_imp]
      rintro ⟨item, hitem, rfl, -⟩ ; exact absurd rfl (hx item hitem))
  exact ⟨rep', dep', ⟨fun v hv => (h_base.violations_sound v hv).mono sys hmono,
    h_base.termination_sound.mono sys hmono⟩, hinv, hitems⟩

omit [LabelTable κ T] in
private theorem breadthFirstSearchParallel.subproof1 {ρ σₕ σ : Type}
  [fp : StateFingerprint σ σₕ]
  {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  {seen : σₕ → Prop}
  {tovisit : List (MapReduceQueueItem σₕ σ κ)}
  (h : ∀ x st, (∃ e, ⟨x, st, e⟩ ∈ tovisit) → sys.reachable st ∧ seen x ∧ x = fp.view st)
  (splitLists : List (List (MapReduceQueueItem σₕ σ κ)))
  (h_mem_inv : ∀ item, (∃ l ∈ splitLists, item ∈ l) → item ∈ tovisit) :
  ∀ sublist ∈ splitLists,
    ∀ item ∈ sublist, sys.reachable item.state := by
  intro sublist h_sublist_in item h_item_in
  exact (h item.fingerprint item.state ⟨item.entry, h_mem_inv _ ⟨sublist, h_sublist_in, h_item_in⟩⟩).1

/-- `mctx` marked as cancelled, which finishes it. -/
def LawfulMapReduceSearchContextMain.setCancelled {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := numShards) sys params) :
  { mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := numShards) sys params //
    mctx.val.base.finished.isSome } :=
  ⟨⟨{ mctx.val with base := { mctx.val.base with finished := some (.earlyTermination .cancelled) } },
    ⟨mctx.property.1.setCancelled, mctx.property.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.setCancelled⟩⟩⟩,
    rfl⟩

/-- `mctx` marked as having reached the configured state bound, which finishes it. -/
def LawfulMapReduceSearchContextMain.setReachedStateBound {params : SearchParameters ρ σ} {th : ρ}
  {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
  (mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := numShards) sys params)
  (states : Nat) :
  { mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := numShards) sys params //
    mctx.val.base.finished.isSome } :=
  ⟨⟨{ mctx.val with base := { mctx.val.base with finished := some (.earlyTermination (.reachedStateBound states)) } },
    ⟨mctx.property.1.setReachedStateBound, mctx.property.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.setReachedStateBound⟩⟩⟩,
    rfl⟩

/-- The search loop of `breadthFirstSearchParallel`, from `mctx`. It returns only once the search
has finished, so the context it returns records why. Marked `@[specialize]` so the monomorphic
streaming `foldTr` function specializes directly into the parallel worker loop. -/
@[specialize]
def breadthFirstSearchParallel.loop {m : Type → Type}
  [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] [Display κ]
  (params : SearchParameters ρ σ)
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (foldTr : MapReduceFoldTr ρ σ κ σₕ T)
  (hfold : ∀ th' st initS onS initF onF,
    foldTr th' st initS onS initF onF =
      ((sys.tr th' st).successes.length,
       (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
       (sys.tr th' st).failures.foldl onF initF))
  (parallelCfg : ParallelConfig)
  (progressInstanceId : Nat)
  (cancelToken : IO.CancelToken)
  (maxStates : Nat)
  (mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := parallelCfg.numShards) sys params)
  (lastUpdateTime : Nat) :
  m { mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := parallelCfg.numShards)
        sys params // mctx.val.base.finished.isSome } := do
  if h_finished : mctx.val.base.finished.isSome then
    return ⟨mctx, h_finished⟩
  else
    let mctxVal := mctx.val
    have h_not_finished_val : mctxVal.base.hasFinished = false := by
      simpa [BaseSearchContext.hasFinished] using h_finished
    have h_mctx : MapReduceSearchContextMainInvariants sys params mctxVal := mctx.property.1
    have h_ls : ∃ rep dep, mctxVal.LogSound sys params rep dep := mctx.property.2
    let base := mctxVal.base
    let tovisitLen := mctxVal.tovisitLen
    let tovisit := mctxVal.tovisit
    let globalSeen := mctxVal.globalSeen
    let statesGenerated := mctxVal.statesGenerated
    let distinctStates := mctxVal.distinctStates
    -- Check if the frontier is empty
    if h_empty : tovisit.isEmpty then
      return ⟨Subtype.mk ⟨{ base with finished := some (.exploredAllReachableStates) }, statesGenerated,
          distinctStates, tovisitLen, tovisit, globalSeen⟩
        ⟨h_mctx.setExploredAll_preserves_invs h_not_finished_val h_empty,
          h_ls.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.setExploredAll⟩⟩, rfl⟩
    else
      let usePar := tovisitLen >= parallelCfg.thresholdToParallel
      let numSplits := if !usePar then 1 else max 1 parallelCfg.numSubTasks
      let chunkSize := tovisitLen / numSplits
      let numLarge := tovisitLen % numSplits
      let splitLists := ListSplit.splitList numSplits chunkSize numLarge tovisit
      let completedDepth := base.completedDepth
      let seenCap := max 64 (chunkSize * 2)
      let preds := splitLists.map fun a item => item ∈ a
      let results : IteratedProd (preds.map fun P =>
          LawfulMapReduceSearchContextLocal.LawfulMapReduceWorkerResult
            (fp := fp) (T := T) (Shard := Shard) (numShards := parallelCfg.numShards)
            (params := params) sys globalSeen P) ←
        if !usePar then do
          let resSeq ← IteratedProd.ofListMWithMem (as := splitLists) fun subList h_sublist_in =>
            LawfulMapReduceSearchContextLocal.bfsBigStepWorker params sys foldTr hfold globalSeen completedDepth seenCap subList
              (breadthFirstSearchParallel.subproof1 h_mctx.queue_sound splitLists
                (fun item hm => (ListSplit.splitList_mem_iff numSplits chunkSize numLarge tovisit item).mp hm) _ h_sublist_in)
          pure (by simp only [preds, List.map_map]; exact resSeq)
        else do
          let handles ← taskSplitViaRef splitLists fun subList h_sublist_in =>
            LawfulMapReduceSearchContextLocal.bfsBigStepWorker params sys foldTr hfold globalSeen completedDepth seenCap subList
              (breadthFirstSearchParallel.subproof1 h_mctx.queue_sound splitLists
                (fun item hm => (ListSplit.splitList_mem_iff numSplits chunkSize numLarge tovisit item).mp hm) _ h_sublist_in)
          let handles : IteratedProd (preds.map fun P =>
              IO.Ref (Option (LawfulMapReduceSearchContextLocal.LawfulMapReduceWorkerResult
                (fp := fp) (T := T) (Shard := Shard) (numShards := parallelCfg.numShards)
                (params := params) sys globalSeen P)) × Task (Except IO.Error Unit)) := by
            simp only [preds, List.map_map]; exact handles
          awaitViaRef (as := preds) handles
      -- Reduce step
      let mctxValForMerge : MapReduceSearchContextMain σ κ σₕ T Shard parallelCfg.numShards :=
        { base := { base with currentFrontierDepth := base.currentFrontierDepth + 1 },
          statesGenerated, distinctStates,
          tovisitLen := 0, tovisit := [], globalSeen := globalSeen }
      let ⟨mctxVal', hmctxVal'⟩ ← liftM (m := IO) (mctxValForMerge.mergeWithWorkerResultsIO (preds := preds) results usePar)
      have h_mctx' : MapReduceSearchContextMainInvariants sys params mctxVal' ∧
          ∃ rep dep, mctxVal'.LogSound sys params rep dep := by
        rw [hmctxVal', show mctxValForMerge.mergeWithWorkerResults results =
            mctxValForMerge.mergeWithLocalOnes (liftWorkerResults results) from
          mergeWithWorkerResults_eq_mergeWithLocalOnes mctxValForMerge results]
        exact ⟨MapReduceSearchContextMain.mergeWithLocalOnes_preserves_invs h_not_finished_val h_mctx (liftWorkerResults results),
          MapReduceSearchContextMain.mergeWithLocalOnes_log_sound h_ls (liftWorkerResults results)⟩
      match heq : mctxVal' with
      | ⟨base', statesGenerated', distinctStates', tovisitLen', tovisit', globalSeen'⟩ =>
        trySetViolationFound progressInstanceId base'
        -- Update progress on every diameter change
        updateProgressDuringBFS progressInstanceId base'
          (LabelTable.zipWith (κ := κ) ActionStat.mk statesGenerated' distinctStates') tovisitLen' globalSeen'.size
        -- Prove invariants are preserved using local invariants from `lawfulResults`
        let mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := parallelCfg.numShards)
            sys params := Subtype.mk ⟨base', statesGenerated', distinctStates', tovisitLen', tovisit', globalSeen'⟩ (heq.symm ▸ h_mctx')
        if maxStates > 0 && globalSeen'.size >= maxStates && !base'.finished.isSome then
          return mctx.setReachedStateBound globalSeen'.size
        -- Check for cancellation/handoff at most once per second
        let newtime? ← checkCancellationWithoutPeriodicUpdate progressInstanceId lastUpdateTime 1000 cancelToken
        match newtime? with
        | .updateTime t => breadthFirstSearchParallel.loop params sys foldTr hfold parallelCfg progressInstanceId cancelToken maxStates mctx t
        | .searchCancelled => return mctx.setCancelled
        | .noUpdate => breadthFirstSearchParallel.loop params sys foldTr hfold parallelCfg progressInstanceId cancelToken maxStates mctx lastUpdateTime
partial_fixpoint

@[inline]
def breadthFirstSearchParallel {m : Type → Type}
  [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] [Display κ]
  (params : SearchParameters ρ σ)
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (parallelCfg : ParallelConfig)
  (progressInstanceId : Nat)
  (cancelToken : IO.CancelToken)
  (folder : TransitionFolder sys := .ofTr sys) :
  m { mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := parallelCfg.numShards)
        sys params // mctx.val.base.finished.isSome } := do
  let maxStates := params.earlyTerminationConditions.foldl (init := 0) fun acc c =>
    match c with
    | .reachedStateBound n => if acc == 0 then n else min acc n
    | _ => acc
  let res ← breadthFirstSearchParallel.loop (fp := fp) params sys
    (fun th' st initS onS initF onF => folder.foldTr th' st initS onS initF onF)
    (fun th' st initS onS initF onF => folder.foldTr_eq th' st initS onS initF onF)
    parallelCfg progressInstanceId cancelToken maxStates
    (Subtype.mk (MapReduceSearchContextMain.initial sys.initStates)
      ⟨MapReduceSearchContextMainInvariants.initial sys params, MapReduceSearchContextMain.LogSound.initial sys params⟩) 0
  let mctxVal := res.val.val
  let displayBase : BaseSearchContext σ κ σₕ :=
    { mctxVal.base with currentFrontierDepth := mctxVal.base.completedDepth }
  updateProgressDuringBFS progressInstanceId displayBase
    (LabelTable.zipWith (κ := κ) ActionStat.mk mctxVal.statesGenerated mctxVal.distinctStates)
    mctxVal.tovisitLen mctxVal.globalSeen.size
  return res

end Veil.ModelChecker.Concrete

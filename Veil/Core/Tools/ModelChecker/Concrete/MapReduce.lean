module

public import Veil.Core.Tools.ModelChecker.Concrete.MapReduceLemmas
public import Veil.Core.Tools.ModelChecker.Concrete.ParFrontier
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

/-! ### Array-backed locality-preserving parallel BFS engine -/

section FastArrayFrontierParallel

open ParFrontier

/-- Thread-local box around `fastShards` so passing it into worker closures avoids atomic RC
traffic on the shared `VectorUSize (FlatKeySet σₕ)` header. -/
private structure LocalFastShardsBox (σₕ : Type) [BEq σₕ] [Hashable σₕ] (numShards : PosUSize) where
  val : VectorUSize (FlatKeySet σₕ) numShards
  pad : Nat := 0

/-- Sync invariant between the `FlatKeySet` fast-lookup sidecar and `globalSeen`. -/
private abbrev FastShardsSync {σₕ κ Shard : Type} [BEq σₕ] [Hashable σₕ] [Membership σₕ Shard]
    {numShards : PosUSize}
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (fastShards : VectorUSize (FlatKeySet σₕ) numShards) : Prop :=
  ∀ (s : USize) (hs : s < numShards),
    (fastShards.uget s hs).WF ∧ ∀ k, k ∈ fastShards.uget s hs ↔ k ∈ globalSeen.shards.uget s hs

/-- Fast unboxed membership check against the `FlatKeySet` sidecar (borrowed, zero RC traffic). -/
@[noinline, specialize]
private def fastShardsContains {σₕ : Type} [BEq σₕ] [Hashable σₕ] {numShards : PosUSize}
    (fs : @& VectorUSize (FlatKeySet σₕ) numShards) (k : @& σₕ) : Bool :=
  let shardIdx := ShardedSetUInt.shardIdxOfUSize (numShards := numShards) k
  (fs.uget shardIdx (ShardedSetUInt.shardIdxOfUSize_lt k numShards.property)).contains k

private theorem fastShardsContains_eq
    {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
    {fs : VectorUSize (FlatKeySet σₕ) numShards}
    (h_fast : FastShardsSync globalSeen fs) (k : σₕ) :
    fastShardsContains fs k = true ↔ k ∈ globalSeen := by
  unfold fastShardsContains
  have hs_lt := ShardedSetUInt.shardIdxOfUSize_lt k numShards.property
  rw [FlatKeySet.contains_iff_mem (h_fast _ hs_lt).1, (h_fast _ hs_lt).2,
      ← KeyShard.contains_iff_mem, ← ShardedUSize.contains_iff_mem]
  rfl

/-- Array-backed worker local context with unboxed `FlatKeySet` deduplication, eliminating
`List.cons` and `Std.HashSet` `AssocList` allocations per discovered state. -/
private structure ParWorkerLocal (σ κ σₕ : Type) (T : Type → Type)
    [fp : StateFingerprint σ σₕ] [LabelTable κ T] where
  base : BaseSearchContext σ κ σₕ
  statesGenerated : T Nat
  seen : FlatKeySet σₕ
  queue : Array (MapReduceQueueItem σₕ σ κ)

/-- Spec-only view of `ParWorkerLocal` as `MapReduceSearchContextLocal` (erased at runtime). -/
private def ParWorkerLocal.toLocal (w : ParWorkerLocal σ κ σₕ T) :
    MapReduceSearchContextLocal σ κ σₕ T :=
  ⟨w.base, w.statesGenerated, Std.HashSet.ofList (w.queue.toList.map (·.fingerprint)), w.queue.toList⟩

/-- Worker-local `FlatKeySet` invariant: well-formed and exact domain match with `queue`. -/
private abbrev ParWorkerLocal.Valid (w : ParWorkerLocal σ κ σₕ T) : Prop :=
  w.seen.WF ∧ ∀ k, k ∈ w.seen ↔ ∃ item ∈ w.queue.toList, item.fingerprint = k

private theorem mem_ofList_map_fp {α : Type} (items : List (MapReduceQueueItem σₕ α κ)) (k : σₕ) :
    k ∈ Std.HashSet.ofList (items.map (·.fingerprint)) ↔
      ∃ item ∈ items, item.fingerprint = k := by
  rw [Std.HashSet.mem_ofList]
  simp only [List.contains_iff_mem, List.mem_map]

/-- Monomorphic streaming fold function specialized for `ParWorkerLocal`. -/
private abbrev ParFoldTr (ρ σ κ σₕ : Type) (T : Type → Type) [StateFingerprint σ σₕ] [LabelTable κ T] :=
  ρ → σ → ParWorkerLocal σ κ σₕ T →
  (Nat → ParWorkerLocal σ κ σₕ T → κ → σ → ParWorkerLocal σ κ σₕ T) →
  List (FailedTransition κ Int σ) →
  (List (FailedTransition κ Int σ) → FailedTransition κ Int σ → List (FailedTransition κ Int σ)) →
  Nat × ParWorkerLocal σ κ σₕ T × List (FailedTransition κ Int σ)

/-- Hot-path neighbor exploration: `LabelTable.inc` (no closure), borrowed `fastShards`,
single-probe unboxed `FlatKeySet.containsThenInsert`, and contiguous `Array.push`. -/
@[inline]
private def ParWorkerLocal.tryExploreNeighborBoxed
    (fsBox : @& LocalFastShardsBox σₕ numShards)
    (fpSt : @& σₕ) (idx : Nat)
    (lctx : ParWorkerLocal σ κ σₕ T)
    (label : @& κ) (succ : σ) : ParWorkerLocal σ κ σₕ T :=
  let ⟨ctx, generated, seen, q⟩ := lctx
  let generated := LabelTable.inc label generated
  let fingerprint := fp.view succ
  if fastShardsContains fsBox.val fingerprint then
    ⟨ctx, generated, seen, q⟩
  else
    let (alreadySeen, seen') := seen.containsThenInsert fingerprint 1024
    if alreadySeen then
      ⟨ctx, generated, seen', q⟩
    else
      ⟨ctx, generated, seen', q.push ⟨fingerprint, succ, .step fpSt label idx⟩⟩

@[inline]
private def ParWorkerLocal.processSuccessorsBoxed
    (fsBox : @& LocalFastShardsBox σₕ numShards)
    (fpSt : @& σₕ) (start : Nat) (successors : List (κ × σ))
    (lctx : ParWorkerLocal σ κ σₕ T) : ParWorkerLocal σ κ σₕ T :=
  successors.foldlIdx (start := start) (init := lctx) fun i acc (label, postState) =>
    ParWorkerLocal.tryExploreNeighborBoxed fsBox fpSt i acc label postState

private def ParWorkerLocal.processStateBoxed
    (fsBox : @& LocalFastShardsBox σₕ numShards)
    (params : SearchParameters ρ σ) (th : ρ)
    (fpSt : σₕ) (curr : σ) (trs : Transitions κ Int σ)
    (lctx : ParWorkerLocal σ κ σₕ T) : ParWorkerLocal σ κ σₕ T :=
  let ⟨ctx, generated, seen, q⟩ := lctx
  let (ctx', outcomesOpt) := ctx.processState params th fpSt curr trs
  match outcomesOpt with
  | none => ⟨ctx', generated, seen, q⟩
  | some successfulTransitions =>
    let ctx'' := { ctx' with statesFound := ctx'.statesFound + successfulTransitions.length }
    ParWorkerLocal.processSuccessorsBoxed fsBox fpSt 0 successfulTransitions ⟨ctx'', generated, seen, q⟩

@[inline]
private def ParWorkerLocal.processStateStreamingBoxed
    (fsBox : @& LocalFastShardsBox σₕ numShards)
    (params : SearchParameters ρ σ) (th : ρ)
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    (foldTr : ParFoldTr ρ σ κ σₕ T)
    (fpSt : σₕ) (curr : σ)
    (lctx : ParWorkerLocal σ κ σₕ T) : ParWorkerLocal σ κ σₕ T :=
  let safetyViolations := violatedInvariantNames params th curr
  let completedDepth := lctx.base.completedDepth
  let depthBoundHit := params.earlyTerminationConditions.any fun
    | .reachedDepthBound bound => completedDepth >= bound
    | _ => false
  if !safetyViolations.isEmpty || depthBoundHit then
    lctx.processStateBoxed fsBox params th fpSt curr (sys.tr th curr)
  else
    let (numSuccs, ⟨ctx', generated', seen', q'⟩, failuresRev) :=
      foldTr th curr lctx
        (fun i acc label postState =>
          ParWorkerLocal.tryExploreNeighborBoxed fsBox fpSt i acc label postState)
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

private theorem par_processSuccessorsBoxed_base_eq
    (fsBox : LocalFastShardsBox σₕ numShards)
    (fpSt : σₕ) (start : Nat) (succs : List (κ × σ))
    (lctx : ParWorkerLocal σ κ σₕ T) :
    (lctx.processSuccessorsBoxed fsBox fpSt start succs).base = lctx.base := by
  unfold ParWorkerLocal.processSuccessorsBoxed
  induction succs generalizing lctx start with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨label, postState⟩
    simp only [List.foldlIdx_cons]
    rw [ih]
    rcases lctx with ⟨ctx, gen, seen, q⟩
    dsimp only [ParWorkerLocal.tryExploreNeighborBoxed]
    split
    · rfl
    · split <;> rfl

private theorem par_processSuccessorsBoxed_with_base
    (fsBox : LocalFastShardsBox σₕ numShards)
    (fpSt : σₕ) (start : Nat) (succs : List (κ × σ))
    (ctx₁ ctx₂ : BaseSearchContext σ κ σₕ) (generated : T Nat)
    (seen : FlatKeySet σₕ) (q : Array (MapReduceQueueItem σₕ σ κ)) :
    let res := (ParWorkerLocal.mk ctx₁ generated seen q).processSuccessorsBoxed fsBox fpSt start succs
    (ParWorkerLocal.mk ctx₂ generated seen q).processSuccessorsBoxed fsBox fpSt start succs =
      ⟨ctx₂, res.statesGenerated, res.seen, res.queue⟩ := by
  unfold ParWorkerLocal.processSuccessorsBoxed
  induction succs generalizing generated seen q start with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨label, postState⟩
    simp only [List.foldlIdx_cons, ParWorkerLocal.tryExploreNeighborBoxed]
    split
    · exact ih (start + 1) _ _ _
    · split <;> exact ih (start + 1) _ _ _

private theorem ParWorkerLocal.processSuccessorsBoxed_preserves_invs
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
    {fsBox : LocalFastShardsBox σₕ numShards}
    (h_fast : FastShardsSync globalSeen fsBox.val)
    {p : MapReduceQueueItem σₕ σ κ → Prop}
    {fpSt : σₕ} (start : Nat) (curr : σ) {succs : List (κ × σ)}
    {lctx : ParWorkerLocal σ κ σₕ T}
    (h_not_finished : lctx.base.finished = .none)
    (h_reachable : sys.reachable curr)
    (h_succs : ∀ (label : κ) (st : σ),
      (label, st) ∈ succs ↔ (label, ExecutionOutcome.success st) ∈ sys.tr th curr)
    (h_valid : lctx.Valid)
    (lctx_invs : MapReduceSearchContextLocalInvariants sys params globalSeen p lctx.toLocal) :
    (lctx.processSuccessorsBoxed fsBox fpSt start succs).Valid ∧
    MapReduceSearchContextLocalInvariants sys params globalSeen p
      (lctx.processSuccessorsBoxed fsBox fpSt start succs).toLocal := by
  unfold ParWorkerLocal.processSuccessorsBoxed; dsimp
  have htmp := List.unattach_attachWith (p := fun a => (a.1, ExecutionOutcome.success a.2) ∈ sys.tr th curr)
    (l := succs) (H := by simp [← h_succs])
  generalize succs.attachWith _ _ = succs' at htmp
  rw [← htmp]; clear htmp h_succs
  induction succs' generalizing lctx start with
  | nil => simp; exact ⟨h_valid, lctx_invs⟩
  | cons x succs ih =>
    rcases x with ⟨⟨label, postState⟩, h⟩; dsimp [List.foldlIdx]
    have hstep : (lctx.tryExploreNeighborBoxed fsBox fpSt start label postState).base.finished = .none ∧
        (lctx.tryExploreNeighborBoxed fsBox fpSt start label postState).Valid ∧
        MapReduceSearchContextLocalInvariants sys params globalSeen p
          (lctx.tryExploreNeighborBoxed fsBox fpSt start label postState).toLocal := by
      rcases lctx with ⟨ctx, gen, seen, q⟩
      unfold ParWorkerLocal.tryExploreNeighborBoxed
      dsimp only
      split
      · rcases lctx_invs with ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
        exact ⟨h_not_finished, h_valid, ⟨h1, h2⟩, h3, h4, h5, h6⟩
      · rename_i hfs
        have hspec := FlatKeySet.containsThenInsert_spec seen h_valid.1 (fp.view postState) 1024
        dsimp only at hspec
        rcases hpair : seen.containsThenInsert (fp.view postState) 1024 with ⟨alreadySeen, seen'⟩
        rw [hpair] at hspec
        dsimp only at hspec ⊢
        cases alreadySeen
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot_gs : fp.view postState ∉ globalSeen := by
            intro hm; exact hfs ((fastShardsContains_eq h_fast _).mpr hm)
          have hvalid' : (ParWorkerLocal.mk ctx (LabelTable.inc label gen) seen'
              (q.push ⟨fp.view postState, postState, .step fpSt label start⟩)).Valid := by
            refine ⟨hspec.1, fun k => ?_⟩
            rw [hspec.2.2 k, h_valid.2 k]
            simp only [Array.toList_push, List.mem_append, List.mem_singleton]
            constructor
            · rintro (rfl | ⟨item, hi, rfl⟩)
              · exact ⟨_, .inr rfl, rfl⟩
              · exact ⟨item, .inl hi, rfl⟩
            · rintro ⟨item, hi | rfl, rfl⟩
              · exact .inr ⟨item, hi, rfl⟩
              · exact .inl rfl
          refine ⟨h_not_finished, hvalid', ?_⟩
          rcases lctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_not_explored_all, h_dj, h_same_dom, h_succ_coll⟩
          dsimp only [ParWorkerLocal.toLocal] at *
          have hmem_push : ∀ k, k ∈ Std.HashSet.ofList ((q.push ⟨fp.view postState, postState, .step fpSt label start⟩).toList.map (·.fingerprint)) ↔
              k = fp.view postState ∨ k ∈ Std.HashSet.ofList (q.toList.map (·.fingerprint)) := by
            intro k
            rw [mem_ofList_map_fp, mem_ofList_map_fp]
            simp only [Array.toList_push, List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨item, hi | rfl, rfl⟩
              · exact .inr ⟨item, hi, rfl⟩
              · exact .inl rfl
            · rintro (rfl | ⟨item, hi, rfl⟩)
              · exact ⟨_, .inr rfl, rfl⟩
              · exact ⟨item, .inl hi, rfl⟩
          constructor; on_goal 1 => constructor
          · intro fp' st' ⟨e', hm⟩
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | heq
            · have := h_q_sound fp' st' ⟨e', hm⟩
              exact ⟨this.1, ⟨st', e', by simp [hm]⟩, this.2.2⟩
            · cases heq
              exact ⟨by grind, ⟨postState, .step fpSt label start, by simp⟩, rfl⟩
          · intro x ⟨st', e', hm⟩
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | heq
            · exact h_vis_sound x ⟨st', e', hm⟩
            · cases heq
              exact ⟨postState, by grind, rfl⟩
          · exact h_not_explored_all
          · intro item hm
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact h_dj item hm
            · exact hnot_gs
          · intro fp'; exact mem_ofList_map_fp _ fp'
          · intro hfin fp' st' e' hv l v htr
            rcases h_succ_coll hfin fp' st' e' hv l v htr with hg | hs
            · exact .inl hg
            · exact .inr ((hmem_push _).mpr (.inr hs))
        · simp only [↓reduceIte]
          have hmem : fp.view postState ∈ seen :=
            (FlatKeySet.contains_iff_mem h_valid.1 _).mp hspec.2.1.symm
          have hvalid' : (ParWorkerLocal.mk ctx (LabelTable.inc label gen) seen' q).Valid := by
            refine ⟨hspec.1, fun k => ?_⟩
            rw [hspec.2.2 k, h_valid.2 k]
            exact ⟨fun h => h.elim (fun heq => heq ▸ (h_valid.2 _).mp hmem) id, Or.inr⟩
          refine ⟨h_not_finished, hvalid', ?_⟩
          rcases lctx_invs with ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
          exact ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
    exact ih (start + 1) hstep.1 hstep.2.1 hstep.2.2

private theorem ParWorkerLocal.processSuccessorsBoxed_successors_collected
    {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
    {fsBox : LocalFastShardsBox σₕ numShards}
    (h_fast : FastShardsSync globalSeen fsBox.val)
    {lctx : ParWorkerLocal σ κ σₕ T} (h_wf : lctx.seen.WF) {fpSt start succs} :
    letI res := lctx.processSuccessorsBoxed fsBox fpSt start succs
    ∀ l v, (l, v) ∈ succs ∨ fp.view v ∈ globalSeen ∨ fp.view v ∈ lctx.seen →
      fp.view v ∈ globalSeen ∨ fp.view v ∈ res.seen := by
  unfold ParWorkerLocal.processSuccessorsBoxed; dsimp
  induction succs generalizing lctx start with
  | nil => simp
  | cons x succs ih =>
    rcases x with ⟨label, postState⟩; dsimp [List.foldlIdx]
    have hwf' : (lctx.tryExploreNeighborBoxed fsBox fpSt start label postState).seen.WF := by
      rcases lctx with ⟨ctx, gen, seen, q⟩
      unfold ParWorkerLocal.tryExploreNeighborBoxed; dsimp only
      split
      · exact h_wf
      · have hspec := FlatKeySet.containsThenInsert_spec seen h_wf (fp.view postState) 1024
        split <;> exact hspec.1
    intro l v hv
    apply ih hwf' l v
    rcases lctx with ⟨ctx, gen, seen, q⟩
    unfold ParWorkerLocal.tryExploreNeighborBoxed
    dsimp only
    split
    · rename_i hfs
      rcases hv with (hcons | hgs | hseen)
      · rcases List.mem_cons.mp hcons with heq | htl
        · cases heq
          exact .inr (.inl ((fastShardsContains_eq h_fast _).mp hfs))
        · exact .inl htl
      · exact .inr (.inl hgs)
      · exact .inr (.inr hseen)
    · have hspec := FlatKeySet.containsThenInsert_spec seen h_wf (fp.view postState) 1024
      dsimp only at hspec
      rcases hpair : seen.containsThenInsert (fp.view postState) 1024 with ⟨alreadySeen, seen'⟩
      rw [hpair] at hspec
      dsimp only at hspec ⊢
      have hsub : ∀ k, k = fp.view postState ∨ k ∈ seen → k ∈ seen' := fun k hk => (hspec.2.2 k).mpr hk
      cases alreadySeen <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals
        rcases hv with (hcons | hgs | hseen)
        · rcases List.mem_cons.mp hcons with heq | htl
          · cases heq; exact .inr (.inr (hsub _ (.inl rfl)))
          · exact .inl htl
        · exact .inr (.inl hgs)
        · exact .inr (.inr (hsub _ (.inr hseen)))

private theorem ParWorkerLocal.processStateBoxed_progress
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
    {fsBox : LocalFastShardsBox σₕ numShards}
    (h_fast : FastShardsSync globalSeen fsBox.val)
    {lctx : ParWorkerLocal σ κ σₕ T}
    {p : MapReduceQueueItem σₕ σ κ → Prop}
    (fpSt : σₕ) (curr : σ) (entry : LogEntry σₕ κ)
    (h_reachable : sys.reachable curr)
    (h_not_finished : lctx.base.finished = .none)
    (h_valid : lctx.Valid)
    (lctx_invs : MapReduceSearchContextLocalInvariants sys params globalSeen p lctx.toLocal) :
    (lctx.processStateBoxed fsBox params th fpSt curr (sys.tr th curr)).Valid ∧
    MapReduceSearchContextLocalInvariants sys params globalSeen (fun x => p x ∨ x = ⟨fpSt, curr, entry⟩)
      (lctx.processStateBoxed fsBox params th fpSt curr (sys.tr th curr)).toLocal := by
  rcases lctx with ⟨ctx, generated, seen, q⟩
  rcases lctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_not_explored_all, h_dj, h_same_dom, h_succ_coll⟩
  dsimp only [ParWorkerLocal.toLocal, ParWorkerLocal.processStateBoxed] at *
  fun_cases BaseSearchContext.processState params th fpSt curr (sys.tr th curr) ctx
  rename_i hasSuccessfulTransition completedDepth newViolations earlyTermination h_eq_checkvio ctx' ctx''
  subst completedDepth; dsimp only
  revert h_eq_checkvio
  fun_cases checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth hasSuccessfulTransition (sys.tr th curr).failures
  rename_i safetyViolations safetyViolation deadlock tmp1 tmp2
  intro htmp; injection htmp with h_eq_newvio h_eq_earlyterm; subst tmp1 tmp2
  rcases earlyTermination with _ | earlyTermination
  on_goal 2 =>
    subst ctx' ctx''; dsimp
    cases earlyTermination
    all_goals (try solve
      | refine ⟨h_valid, ?_⟩
        dsimp [ParWorkerLocal.toLocal]
        constructor; on_goal 1 => constructor
        all_goals dsimp only [ParWorkerLocal.toLocal] at *; try solve | assumption | grind)
  subst ctx' ctx''; dsimp; rw [h_not_finished]
  have hsucc := ParWorkerLocal.processSuccessorsBoxed_preserves_invs (params := params) (sys := sys)
    h_fast (fpSt := fpSt) 0 curr
    (lctx := ⟨{ ctx with
                violatingStates := newViolations ++ ctx.violatingStates
                finished := none
                statesFound := ctx.statesFound + (sys.tr th curr).successes.length }, generated, seen, q⟩)
    rfl h_reachable (fun _ _ => Transitions.mem_success_iff.symm) h_valid
    (by
      constructor; on_goal 1 => constructor
      all_goals dsimp only [ParWorkerLocal.toLocal] at *; try solve | assumption | exact fun _ => h_succ_coll h_not_finished | simp)
  refine ⟨hsucc.1, ?_⟩
  apply MapReduceSearchContextLocalInvariants.progress_by_one_state (p := p) (curr := curr) (fpSt := fpSt) (e := entry)
  · exact hsucc.2
  · introv; intro h1
    rcases ParWorkerLocal.processSuccessorsBoxed_successors_collected h_fast
        (lctx := ⟨{ ctx with
                    violatingStates := newViolations ++ ctx.violatingStates
                    finished := none
                    statesFound := ctx.statesFound + (sys.tr th curr).successes.length }, generated, seen, q⟩)
        (fpSt := fpSt) (start := 0) h_valid.1 l v
        (.inl (Transitions.mem_success_iff.mp h1)) with hgs | hseen
    · exact .inl hgs
    · exact .inr ((mem_ofList_map_fp _ _).mpr ((hsucc.1.2 _).mp hseen))
  · simp

private theorem ParWorkerLocal.processSuccessorsBoxed_log_sound
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {fsBox : LocalFastShardsBox σₕ numShards}
    {lctx : ParWorkerLocal σ κ σₕ T} {rep : σₕ → Option σ}
    (hls : lctx.toLocal.LogSound sys params rep) {fpSt : σₕ} {curr : σ} (hrep : rep fpSt = some curr) :
    (lctx.processSuccessorsBoxed fsBox fpSt 0 (sys.tr th curr).successes).toLocal.LogSound sys params rep := by
  unfold ParWorkerLocal.processSuccessorsBoxed
  rw [List.foldlIdx_eq_foldl_zipIdx, ← List.foldl_attach]
  generalize (sys.tr th curr).successes.zipIdx.attach = succs
  induction succs generalizing lctx with
  | nil => exact hls
  | cons x succs ih =>
    rcases x with ⟨⟨⟨label, succ⟩, idx⟩, hmem⟩
    dsimp [List.foldl]; apply ih
    rcases lctx with ⟨ctx, gen, seen, q⟩
    dsimp only [ParWorkerLocal.tryExploreNeighborBoxed]
    split
    · rcases hls with ⟨⟨hv, hf⟩, hent⟩; exact ⟨⟨hv, hf⟩, hent⟩
    · split
      · rcases hls with ⟨⟨hv, hf⟩, hent⟩; exact ⟨⟨hv, hf⟩, hent⟩
      · rcases hls with ⟨⟨hv, hf⟩, hent⟩
        refine ⟨⟨hv, hf⟩, ?_⟩
        intro item hi
        dsimp only [ParWorkerLocal.toLocal] at hi
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · exact hent item hi
        · exact ⟨fpSt, label, idx, curr, rfl, hrep, by grind [List.mem_zipIdx_iff_getElem?]⟩

private theorem ParWorkerLocal.processStateBoxed_log_sound
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {fsBox : LocalFastShardsBox σₕ numShards}
    {lctx : ParWorkerLocal σ κ σₕ T} {rep : σₕ → Option σ}
    (hls : lctx.toLocal.LogSound sys params rep) {fpSt : σₕ} {curr : σ} (hrep : rep fpSt = some curr) :
    (lctx.processStateBoxed fsBox params th fpSt curr (sys.tr th curr)).toLocal.LogSound sys params rep := by
  rcases lctx with ⟨ctx, generated, seen, q⟩
  rcases hls with ⟨⟨hv, hf⟩, hent⟩; dsimp only [ParWorkerLocal.toLocal] at *
  have hsound := BaseSearchContext.processState_sound sys params (fpSt := fpSt) (curr := curr) ctx hrep hv hf
  have hsnd := BaseSearchContext.processState_snd params th fpSt curr (sys.tr th curr) ctx
  unfold ParWorkerLocal.processStateBoxed; dsimp only
  generalize ctx.processState params th fpSt curr (sys.tr th curr) = pr at hsound hsnd ⊢
  rcases pr with ⟨ctx', outcomesOpt⟩
  dsimp only at *
  obtain ⟨hv', hf'⟩ := hsound
  rcases outcomesOpt with _ | succs
  · exact ⟨⟨hv', hf'⟩, hent⟩
  · obtain rfl := hsnd _ rfl
    exact ParWorkerLocal.processSuccessorsBoxed_log_sound ⟨⟨hv', hf'⟩, hent⟩ hrep

private theorem ParWorkerLocal.processStateStreamingBoxed_progress
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
    {fsBox : LocalFastShardsBox σₕ numShards}
    (h_fast : FastShardsSync globalSeen fsBox.val)
    {lctx : ParWorkerLocal σ κ σₕ T}
    (foldTr : ParFoldTr ρ σ κ σₕ T)
    (hfold : ∀ th' st initS onS initF onF,
      foldTr th' st initS onS initF onF =
        ((sys.tr th' st).successes.length,
         (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
         (sys.tr th' st).failures.foldl onF initF))
    {p : MapReduceQueueItem σₕ σ κ → Prop}
    (fpSt : σₕ) (curr : σ) (entry : LogEntry σₕ κ)
    (h_reachable : sys.reachable curr)
    (h_not_finished : lctx.base.finished = .none)
    (h_valid : lctx.Valid)
    (lctx_invs : MapReduceSearchContextLocalInvariants sys params globalSeen p lctx.toLocal) :
    (lctx.processStateStreamingBoxed (sys := sys) fsBox params th foldTr fpSt curr).Valid ∧
    MapReduceSearchContextLocalInvariants sys params globalSeen (fun x => p x ∨ x = ⟨fpSt, curr, entry⟩)
      (lctx.processStateStreamingBoxed (sys := sys) fsBox params th foldTr fpSt curr).toLocal := by
  rcases lctx with ⟨ctx, generated, seen, q⟩
  unfold ParWorkerLocal.processStateStreamingBoxed
  by_cases hpre : !(violatedInvariantNames params th curr).isEmpty ||
      params.earlyTerminationConditions.any (fun
        | .reachedDepthBound bound => ctx.completedDepth >= bound
        | _ => false)
  · simp only [hpre, ↓reduceIte]
    exact ParWorkerLocal.processStateBoxed_progress h_fast fpSt curr entry h_reachable h_not_finished h_valid lctx_invs
  · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
    have hpre' : (violatedInvariantNames params th curr).isEmpty = true ∧
        (params.earlyTerminationConditions.any fun
          | .reachedDepthBound bound => ctx.completedDepth >= bound
          | _ => false) = false := by
      simpa [Bool.or_eq_true, Bool.not_eq_true'] using hpre
    simp only [hfold, mr_foldl_flip_cons_eq_reverse]
    have hbase : ((ParWorkerLocal.mk ctx generated seen q).processSuccessorsBoxed fsBox fpSt 0 (sys.tr th curr).successes).base = ctx :=
      par_processSuccessorsBoxed_base_eq fsBox _ _ _ _
    change (let res := (ParWorkerLocal.mk ctx generated seen q).processSuccessorsBoxed fsBox fpSt 0 (sys.tr th curr).successes
      let out :=
        if ((sys.tr th curr).successes.length > 0 && (sys.tr th curr).failures.reverse.isEmpty) = true then
          ParWorkerLocal.mk { res.base with statesFound := res.base.statesFound + (sys.tr th curr).successes.length } res.statesGenerated res.seen res.queue
        else
          let failures := (sys.tr th curr).failures.reverse.reverse
          let hasSuccessfulTransition := decide ((sys.tr th curr).successes.length > 0)
          let (newViolations, earlyTermination) :=
            checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth hasSuccessfulTransition failures
          let ctx'' : BaseSearchContext σ κ σₕ := { res.base with violatingStates := newViolations ++ res.base.violatingStates }
          match earlyTermination with
          | some x => ParWorkerLocal.mk { ctx'' with finished := some (.earlyTermination x) } res.statesGenerated res.seen res.queue
          | none => ParWorkerLocal.mk { ctx'' with statesFound := ctx''.statesFound + (sys.tr th curr).successes.length } res.statesGenerated res.seen res.queue
      out.Valid ∧ MapReduceSearchContextLocalInvariants sys params globalSeen (fun x => p x ∨ x = ⟨fpSt, curr, entry⟩) out.toLocal)
    generalize hres : (ParWorkerLocal.mk ctx generated seen q).processSuccessorsBoxed fsBox fpSt 0 (sys.tr th curr).successes = res at hbase ⊢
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
      have hprog := ParWorkerLocal.processStateBoxed_progress h_fast fpSt curr entry h_reachable h_not_finished h_valid lctx_invs
      simp only [ParWorkerLocal.processStateBoxed, BaseSearchContext.processState, hnonempty, hfail, hchk,
        List.nil_append, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hprog
      have hcomm := par_processSuccessorsBoxed_with_base fsBox fpSt 0 (sys.tr th curr).successes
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
        have hprog := ParWorkerLocal.processStateBoxed_progress h_fast fpSt curr entry h_reachable h_not_finished h_valid lctx_invs
        simp only [ParWorkerLocal.processStateBoxed, BaseSearchContext.processState, hchk,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hprog
        have hcomm := par_processSuccessorsBoxed_with_base fsBox fpSt 0 (sys.tr th curr).successes
          ctx { ctx with
            violatingStates := newViolations ++ ctx.violatingStates
            statesFound := ctx.statesFound + (sys.tr th curr).successes.length } generated seen q
        simp only [hres] at hcomm
        simpa [hcomm] using hprog
      · dsimp only
        have hsucc := ParWorkerLocal.processSuccessorsBoxed_preserves_invs h_fast
          (fpSt := fpSt) 0 curr h_not_finished h_reachable (fun _ _ => Transitions.mem_success_iff.symm) h_valid lctx_invs
        rw [hres] at hsucc
        rcases hsucc with ⟨hvalid', ⟨⟨hqs', hvs'⟩, -, hdj', hdom', -⟩⟩
        refine ⟨hvalid', ?_⟩
        constructor
        · exact ⟨hqs', hvs'⟩
        · simp [ParWorkerLocal.toLocal]
        · exact hdj'
        · exact hdom'
        · intro h; simp [ParWorkerLocal.toLocal] at h

private theorem ParWorkerLocal.processStateStreamingBoxed_log_sound
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {fsBox : LocalFastShardsBox σₕ numShards}
    {lctx : ParWorkerLocal σ κ σₕ T} {rep : σₕ → Option σ}
    (foldTr : ParFoldTr ρ σ κ σₕ T)
    (hfold : ∀ th' st initS onS initF onF,
      foldTr th' st initS onS initF onF =
        ((sys.tr th' st).successes.length,
         (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
         (sys.tr th' st).failures.foldl onF initF))
    (hls : lctx.toLocal.LogSound sys params rep) {fpSt : σₕ} {curr : σ} (hrep : rep fpSt = some curr) :
    (lctx.processStateStreamingBoxed (sys := sys) fsBox params th foldTr fpSt curr).toLocal.LogSound sys params rep := by
  rcases lctx with ⟨ctx, generated, seen, q⟩
  unfold ParWorkerLocal.processStateStreamingBoxed
  by_cases hpre : !(violatedInvariantNames params th curr).isEmpty ||
      params.earlyTerminationConditions.any (fun
        | .reachedDepthBound bound => ctx.completedDepth >= bound
        | _ => false)
  · simp only [hpre]
    exact ParWorkerLocal.processStateBoxed_log_sound hls hrep
  · simp only [hpre]
    have hpre' : (violatedInvariantNames params th curr).isEmpty = true ∧
        (params.earlyTerminationConditions.any fun
          | .reachedDepthBound bound => ctx.completedDepth >= bound
          | _ => false) = false := by
      simpa [Bool.or_eq_true, Bool.not_eq_true'] using hpre
    simp only [hfold, mr_foldl_flip_cons_eq_reverse]
    have hbase : ((ParWorkerLocal.mk ctx generated seen q).processSuccessorsBoxed fsBox fpSt 0 (sys.tr th curr).successes).base = ctx :=
      par_processSuccessorsBoxed_base_eq fsBox _ _ _ _
    change MapReduceSearchContextLocal.LogSound sys params
      (ParWorkerLocal.toLocal <|
        let res := (ParWorkerLocal.mk ctx generated seen q).processSuccessorsBoxed fsBox fpSt 0 (sys.tr th curr).successes
        if ((sys.tr th curr).successes.length > 0 && (sys.tr th curr).failures.reverse.isEmpty) = true then
          ParWorkerLocal.mk { res.base with statesFound := res.base.statesFound + (sys.tr th curr).successes.length } res.statesGenerated res.seen res.queue
        else
          let failures := (sys.tr th curr).failures.reverse.reverse
          let hasSuccessfulTransition := decide ((sys.tr th curr).successes.length > 0)
          let (newViolations, earlyTermination) :=
            checkViolationsAndMaybeTerminate params th fpSt curr ctx.completedDepth hasSuccessfulTransition failures
          let ctx'' : BaseSearchContext σ κ σₕ := { res.base with violatingStates := newViolations ++ res.base.violatingStates }
          match earlyTermination with
          | some x => ParWorkerLocal.mk { ctx'' with finished := some (.earlyTermination x) } res.statesGenerated res.seen res.queue
          | none => ParWorkerLocal.mk { ctx'' with statesFound := ctx''.statesFound + (sys.tr th curr).successes.length } res.statesGenerated res.seen res.queue) rep
    generalize hres : (ParWorkerLocal.mk ctx generated seen q).processSuccessorsBoxed fsBox fpSt 0 (sys.tr th curr).successes = res at hbase ⊢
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
      have hlog := ParWorkerLocal.processStateBoxed_log_sound (fsBox := fsBox) hls hrep
      simp only [ParWorkerLocal.processStateBoxed, BaseSearchContext.processState, hnonempty, hfail, hchk,
        List.nil_append, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlog
      have hcomm := par_processSuccessorsBoxed_with_base fsBox fpSt 0 (sys.tr th curr).successes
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
        have hlog := ParWorkerLocal.processStateBoxed_log_sound (fsBox := fsBox) hls hrep
        simp only [ParWorkerLocal.processStateBoxed, BaseSearchContext.processState, hchk,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlog
        have hcomm := par_processSuccessorsBoxed_with_base fsBox fpSt 0 (sys.tr th curr).successes
          ctx { ctx with
            violatingStates := newViolations ++ ctx.violatingStates
            statesFound := ctx.statesFound + (sys.tr th curr).successes.length } generated seen q
        simp only [hres] at hcomm
        simpa [hcomm] using hlog
      · dsimp only
        have hsucc := ParWorkerLocal.processSuccessorsBoxed_log_sound (fsBox := fsBox) hls hrep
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

private abbrev LawfulParWorkerLocal
    {params : SearchParameters ρ σ} {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (visited : MapReduceQueueItem σₕ σ κ → Prop) : Type :=
  Subtype (α := ParWorkerLocal σ κ σₕ T) fun w =>
    w.Valid ∧
    MapReduceSearchContextLocalInvariants sys params globalSeen visited w.toLocal ∧
    ∀ rep : σₕ → Option σ, (∀ c, visited c → rep c.fingerprint = some c.state) → w.toLocal.LogSound sys params rep

/-- Tight tail-recursive index loop over a borrowed `ArraySlice`. -/
@[specialize]
private def processArrayRangeBoxed
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
    (foldTr : ParFoldTr ρ σ κ σₕ T)
    (hfold : ∀ th' st initS onS initF onF,
      foldTr th' st initS onS initF onF =
        ((sys.tr th' st).successes.length,
         (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
         (sys.tr th' st).failures.foldl onF initF))
    (fsBox : @& LocalFastShardsBox σₕ numShards)
    (h_fast : FastShardsSync globalSeen fsBox.val)
    (arr : @& Array (MapReduceQueueItem σₕ σ κ))
    (i stop : Nat) (hle : i ≤ stop) (hstop : stop ≤ arr.size)
    {p q : MapReduceQueueItem σₕ σ κ → Prop}
    (h : ∀ x, q x ↔ p x ∨ x ∈ (ArraySlice.mk arr i stop hle hstop).toList)
    (h_reach : ∀ item ∈ (ArraySlice.mk arr i stop hle hstop).toList, sys.reachable item.state)
    (lctx : LawfulParWorkerLocal (fp := fp) (T := T) (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen p) :
    LawfulParWorkerLocal (fp := fp) (T := T) (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen q :=
  let ⟨v, hl⟩ := lctx
  if hlt : i < stop then
    if h_finished : v.base.hasFinished then
      ⟨v, hl.1, hl.2.1.finished_change_visited_pred_in_invs h_finished,
        fun rep hrep => hl.2.2 rep fun c hc => hrep c ((h c).mpr (.inl hc))⟩
    else
      match hitem : arr[i]'(Nat.lt_of_lt_of_le hlt hstop) with
      | ⟨fpSt, curr, entry⟩ =>
        let v' := v.processStateStreamingBoxed (sys := sys) fsBox params th foldTr fpSt curr
        have hcons : (ArraySlice.mk arr i stop hle hstop).toList =
            ⟨fpSt, curr, entry⟩ :: (ArraySlice.mk arr (i + 1) stop hlt hstop).toList := by
          rw [ArraySlice.toList_cons hlt, hitem]
        have hprog := ParWorkerLocal.processStateStreamingBoxed_progress h_fast foldTr hfold fpSt curr entry
          (h_reach ⟨fpSt, curr, entry⟩ (by rw [hcons]; exact List.mem_cons_self))
          (by simpa [BaseSearchContext.hasFinished] using h_finished) hl.1 hl.2.1
        processArrayRangeBoxed foldTr hfold fsBox h_fast arr (i + 1) stop hlt hstop
          (fun x => by
            rw [h x, hcons, List.mem_cons]
            exact ⟨fun hq => by rcases hq with hp | rfl | hr <;> [exact .inl (.inl hp); exact .inl (.inr rfl); exact .inr hr],
                   fun hq => by rcases hq with (hp | rfl) | hr <;> [exact .inl hp; exact .inr (.inl rfl); exact .inr (.inr hr)]⟩)
          (fun x hx => h_reach x (by rw [hcons]; exact List.mem_cons_of_mem _ hx))
          ⟨v', hprog.1, hprog.2,
            fun rep hrep => ParWorkerLocal.processStateStreamingBoxed_log_sound foldTr hfold
              (hl.2.2 rep fun c hc => hrep c (.inl hc)) (hrep ⟨fpSt, curr, entry⟩ (.inr rfl))⟩
  else
    ⟨v, by
      have heq_is : i = stop := Nat.le_antisymm hle (Nat.not_lt.mp hlt)
      have hemp : (ArraySlice.mk arr i stop hle hstop).toList = [] :=
        ArraySlice.toList_empty heq_is
      have hpq : p = q := funext fun x => propext (by simpa [hemp] using (h x).symm)
      exact hpq ▸ hl⟩
termination_by stop - i

/-- Process a worker's list of `ArraySlice`s (typically 1-2 slices). -/
@[specialize]
private def processSlicesBoxed
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
    (foldTr : ParFoldTr ρ σ κ σₕ T)
    (hfold : ∀ th' st initS onS initF onF,
      foldTr th' st initS onS initF onF =
        ((sys.tr th' st).successes.length,
         (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
         (sys.tr th' st).failures.foldl onF initF))
    (fsBox : @& LocalFastShardsBox σₕ numShards)
    (h_fast : FastShardsSync globalSeen fsBox.val)
    (slices : List (ArraySlice (MapReduceQueueItem σₕ σ κ)))
    {p q : MapReduceQueueItem σₕ σ κ → Prop}
    (h : ∀ x, q x ↔ p x ∨ x ∈ flattenSlices slices)
    (h_reach : ∀ item ∈ flattenSlices slices, sys.reachable item.state)
    (lctx : LawfulParWorkerLocal (fp := fp) (T := T) (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen p) :
    LawfulParWorkerLocal (fp := fp) (T := T) (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen q :=
  match slices with
  | [] =>
    let ⟨v, hl⟩ := lctx
    ⟨v, by
      have hpq : p = q := funext fun x => propext (by simpa [flattenSlices] using (h x).symm)
      exact hpq ▸ hl⟩
  | s :: rest =>
    let lctx' := processArrayRangeBoxed foldTr hfold fsBox h_fast s.arr s.start s.stop s.h_le s.h_stop
      (p := p) (q := fun x => p x ∨ x ∈ s.toList)
      (fun _ => Iff.rfl)
      (fun x hx => h_reach x (by simp [flattenSlices, hx]))
      lctx
    processSlicesBoxed foldTr hfold fsBox h_fast rest
      (fun x => by rw [h x]; simp [flattenSlices]; grind)
      (fun x hx => h_reach x (by simp only [flattenSlices, List.flatMap_cons, List.mem_append]; exact .inr hx))
      lctx'

/-- Compact worker output: omits `seen` (freed on worker thread) and carries pre-computed
shard buckets (computed in parallel on worker thread). -/
private structure ParWorkerResult (σ κ σₕ : Type) (T : Type → Type) (numShards : PosUSize)
    [StateFingerprint σ σₕ] [LabelTable κ T] where
  base : BaseSearchContext σ κ σₕ
  statesGenerated : T Nat
  items : Array (MapReduceQueueItem σₕ σ κ)
  buckets : VectorUSize (Array Nat) numShards

private abbrev LawfulParWorkerResult
    {params : SearchParameters ρ σ} {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (visited : MapReduceQueueItem σₕ σ κ → Prop) : Type :=
  Subtype (α := ParWorkerResult σ κ σₕ T numShards) fun res =>
    WorkerBucketsSpec res.items res.buckets ∧
    ∃ seen : Std.HashSet σₕ,
      let lctx : MapReduceSearchContextLocal σ κ σₕ T := ⟨res.base, res.statesGenerated, seen, res.items.toList⟩
      MapReduceSearchContextLocalInvariants sys params globalSeen visited lctx ∧
      ∀ rep : σₕ → Option σ, (∀ c, visited c → rep c.fingerprint = some c.state) → lctx.LogSound sys params rep

/-- Parallel worker entry point: explores its `ArraySlice`s using unboxed `FlatKeySet`s, drops
`seen` on-thread, and buckets its discovered items by shard on-thread before returning. -/
@[specialize]
private def parWorkerStep
    [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
    (params : SearchParameters ρ σ) {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (foldTr : ParFoldTr ρ σ κ σₕ T)
    (hfold : ∀ th' st initS onS initF onF,
      foldTr th' st initS onS initF onF =
        ((sys.tr th' st).successes.length,
         (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
         (sys.tr th' st).failures.foldl onF initF))
    {globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards}
    (fastShards : VectorUSize (FlatKeySet σₕ) numShards)
    (h_fast : FastShardsSync globalSeen fastShards)
    (completedDepth : Nat)
    (seenCap : Nat)
    (slices : List (ArraySlice (MapReduceQueueItem σₕ σ κ)))
    (h_reach : ∀ item ∈ flattenSlices slices, sys.reachable item.state) :
    m (LawfulParWorkerResult (fp := fp) (T := T) (Shard := Shard) (numShards := numShards)
        (params := params) sys globalSeen (· ∈ flattenSlices slices)) :=
  let fsBox : LocalFastShardsBox σₕ numShards := ⟨fastShards, 0⟩
  let queueCap := max 64 (seenCap / 2)
  let initW : ParWorkerLocal σ κ σₕ T :=
    ⟨{ violatingStates := [], finished := none, currentFrontierDepth := completedDepth + 1, statesFound := 0 },
     LabelTable.replicate (κ := κ) 0,
     FlatKeySet.empty,
     Array.emptyWithCapacity queueCap⟩
  let lctx0 : LawfulParWorkerLocal (fp := fp) (T := T) (Shard := Shard) (numShards := numShards) (params := params) sys globalSeen (fun _ => False) :=
    ⟨initW,
      ⟨FlatKeySet.wf_empty, fun k => by simp [initW, FlatKeySet.not_mem_empty]⟩,
      by
        simp [initW, ParWorkerLocal.toLocal]
        constructor; on_goal 1 => constructor
        all_goals (try solve | intros; grind),
      fun rep _ => by
        constructor; on_goal 1 => constructor
        all_goals simp [initW, ParWorkerLocal.toLocal, TerminationSound]⟩
  let ⟨⟨base, generated, _seen, items⟩, hl⟩ :=
    processSlicesBoxed foldTr hfold fsBox h_fast slices (fun _ => by simp) h_reach lctx0
  let buckets := bucketWorkerItems numShards items
  pure ⟨⟨base, generated, items, buckets⟩,
    ⟨bucketWorkerItems_spec numShards items, ⟨Std.HashSet.ofList (items.toList.map (·.fingerprint)), hl.2⟩⟩⟩

/-- Array-chunked internal main state for `breadthFirstSearchParallel`, carrying a synchronized
unboxed `FlatKeySet` sidecar per shard for fast worker lookups and deduplication. -/
private structure ParMainState (σ κ σₕ : Type) (T : Type → Type) (Shard : Type)
    [fp : StateFingerprint σ σₕ] [LabelTable κ T] [Membership σₕ Shard]
    (numShards : PosUSize) where
  base : BaseSearchContext σ κ σₕ
  statesGenerated : T Nat
  distinctStates : T Nat
  tovisitLen : Nat
  chunks : Array (Array (MapReduceQueueItem σₕ σ κ))
  globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards
  fastShards : VectorUSize (FlatKeySet σₕ) numShards

/-- Spec-only view of `ParMainState` as `MapReduceSearchContextMain`. -/
private def ParMainState.toMain (s : ParMainState σ κ σₕ T Shard numShards) :
    MapReduceSearchContextMain σ κ σₕ T Shard numShards :=
  ⟨s.base, s.statesGenerated, s.distinctStates, s.tovisitLen, flattenChunks s.chunks, s.globalSeen⟩

/-- Runtime conversion at search exit (`O(1)` when `chunks` is empty). -/
private def ParMainState.toMainExec (s : ParMainState σ κ σₕ T Shard numShards) :
    MapReduceSearchContextMain σ κ σₕ T Shard numShards :=
  ⟨s.base, s.statesGenerated, s.distinctStates, s.tovisitLen, chunksToList s.chunks, s.globalSeen⟩

omit [MapShard σₕ (LogEntry σₕ κ) Shard] in
private theorem ParMainState.toMainExec_eq_toMain (s : ParMainState σ κ σₕ T Shard numShards) :
    s.toMainExec = s.toMain := by
  unfold toMainExec toMain
  rw [chunksToList_eq_flattenChunks]

private abbrev LawfulParMainState
    {params : SearchParameters ρ σ} {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th) : Type :=
  Subtype (α := ParMainState σ κ σₕ T Shard numShards) fun s =>
    FastShardsSync s.globalSeen s.fastShards ∧
    MapReduceSearchContextMainInvariants sys params s.toMain ∧
    ∃ rep dep, s.toMain.LogSound sys params rep dep

/-- Parallel map over a `List` via `IO.Ref`, moving each input element uniquely into its task so
unkept objects are freed in parallel on worker threads. -/
@[specialize]
private def mapParViaRefVerified {α β : Type} (as : List α) (f : α → β) (usePar : Bool) :
    IO { r : Array β // r.toList = as.map f } := do
  if !usePar then
    let listVals := as.map f
    pure ⟨listVals.toArray, by simp [listVals]⟩
  else
    let handles ← IteratedProd.ofListM (as := as)
      (β := fun a => IO.Ref (Option { b : β // b = f a }) × Task (Except IO.Error Unit))
      (fun a => spawnViaRef fun () => pure ⟨f a, rfl⟩)
    let pPreds : List (β → Prop) := as.map fun a b => b = f a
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
        | none => throw (IO.userError "parallel compaction task finished without writing result"))
      handles
    let listVals := IteratedProd.subtypesToList vals
    have h_ext := IteratedProd.externalize_proofs vals
    pure ⟨listVals.toArray, by
      apply List.ext_getElem
      · simp [listVals, h_ext.1, pPreds]
      · intro i hi1 hi2
        have hi_p : i < pPreds.length := by simpa [pPreds] using hi2
        have hle : pPreds.length ≤ listVals.length := by simp [listVals, h_ext.1]
        have hzip := List.zip_mem hle hi_p
        have heq := h_ext.2 _ _ hzip
        have hp : pPreds[i]'hi_p = (fun b => b = f (as[i]'(by simpa [pPreds] using hi_p))) := by
          simp [pPreds]
        rw [hp] at heq
        simpa using heq⟩

/-- Per-shard bucket of local indices from each worker, with bounds proofs. -/
private structure WorkerShardBucket {α : Type} (allItems : Array (Array α)) where
  val : Array (Array Nat)
  h_sz : val.size = allItems.size
  h_lt : ∀ (w : Nat) (hw : w < val.size), ∀ i ∈ val[w], i < (allItems[w]'(h_sz ▸ hw)).size

private def buildShardBuckets
    (workers : Array (ParWorkerResult σ κ σₕ T numShards))
    (h_buckets : ∀ (w : Nat) (hw : w < workers.size), WorkerBucketsSpec (workers[w]'hw).items (workers[w]'hw).buckets) :
    VectorUSize (WorkerShardBucket (workers.map (·.items))) numShards :=
  ⟨Array.ofFn (n := numShards.val.toNat) fun s =>
    let hs : USize.ofNat s.val < numShards.val := by
      have hlt : s.val < USize.size := Nat.lt_trans s.isLt (USize.toNat_lt_size numShards.val)
      change (USize.ofNat s.val).toNat < numShards.val.toNat
      rw [USize.toNat_ofNat_of_lt' hlt]
      exact s.isLt
    ⟨Array.ofFn (n := workers.size) fun w => (workers[w.val]'w.isLt).buckets.uget (USize.ofNat s.val) hs,
     by simp,
     fun w hw i hi => by
       simp only [Array.getElem_ofFn] at hi
       have hlt_w : w < workers.size := by simpa using hw
       simpa using (h_buckets w hlt_w).lt_size (USize.ofNat s.val) hs i hi⟩,
   by simp⟩

private theorem buildShardBuckets_mem
    (workers : Array (ParWorkerResult σ κ σₕ T numShards))
    (h_buckets : ∀ (w : Nat) (hw : w < workers.size), WorkerBucketsSpec (workers[w]'hw).items (workers[w]'hw).buckets)
    (s : USize) (hs : s < numShards) (x : MapReduceQueueItem σₕ σ κ) :
    let allItems := workers.map (·.items)
    let sb := (buildShardBuckets workers h_buckets).uget s hs
    x ∈ workerBucketsToItems allItems sb.val sb.h_sz sb.h_lt ↔
      x ∈ (workers.toList.map (fun w => w.items.toList)).flatten ∧ ShardedSetUInt.shardIdxOfUSize numShards x.fingerprint = s := by
  intro allItems sb
  have hsb_uget : sb.val =
      Array.ofFn (n := workers.size) fun w => (workers[w.val]'w.isLt).buckets.uget s hs := by
    unfold sb buildShardBuckets VectorUSize.uget Array.uget
    simp only [Array.getElem_ofFn]
    congr 1; funext w
    have hof : USize.ofNat s.toNat = s := USize.ofNat_toNat
    simp only [hof]
  unfold workerBucketsToItems
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨w, hw⟩
    unfold boundedIdxsToList at hw
    rw [List.mem_pmap] at hw
    obtain ⟨idx, hidx_mem, rfl⟩ := hw
    have hw_lt : w.val < workers.size := by
      have := sb.h_sz
      simp only [Array.size_map] at this
      omega
    have hidx_in : idx ∈ (workers[w.val]'hw_lt).buckets.uget s hs := by
      have h1 : idx ∈ sb.val[w.val]'w.isLt := Array.mem_toList_iff.mp hidx_mem
      simpa [hsb_uget] using h1
    obtain ⟨y, hy_get, hy_shard⟩ := (h_buckets w.val hw_lt s hs idx).mp hidx_in
    have hitem_eq : allItems[w.val]'(by simp [allItems]; exact hw_lt) = (workers[w.val]'hw_lt).items := by
      simp [allItems]
    have hy_eq : (allItems[w.val]'(by simp [allItems]; exact hw_lt))[idx]'(by
        have := (Array.getElem?_eq_some_iff.mp hy_get).1; simpa [hitem_eq] using this) = y := by
      have hval := (Array.getElem?_eq_some_iff.mp hy_get).2
      simpa [hitem_eq] using hval
    refine ⟨⟨(workers[w.val]'hw_lt).items.toList, ⟨workers[w.val]'hw_lt, Array.mem_toList_iff.mpr (Array.getElem_mem ..), rfl⟩, ?_⟩, ?_⟩
    · simp [hitem_eq]
    · simpa [hy_eq] using hy_shard
  · rintro ⟨⟨_, ⟨w, hw_mem, rfl⟩, hx_mem⟩, hx_shard⟩
    obtain ⟨wi, hwi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hw_mem)
    obtain ⟨idx, hidx, hx_eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx_mem)
    have hidx_in : idx ∈ (workers[wi]'hwi).buckets.uget s hs :=
      (h_buckets wi hwi s hs idx).mpr ⟨x, by rw [Array.getElem?_eq_some_iff]; exact ⟨hidx, hx_eq⟩, hx_shard⟩
    have hwi_sb : wi < sb.val.size := by
      rw [sb.h_sz]; simp [hwi]
    refine ⟨⟨wi, hwi_sb⟩, ?_⟩
    unfold boundedIdxsToList
    rw [List.mem_pmap]
    refine ⟨idx, ?_, ?_⟩
    · apply Array.mem_toList_iff.mpr
      simpa [hsb_uget] using hidx_in
    · simpa [allItems] using hx_eq

private structure ShardMergeInput (Shard σₕ : Type) [BEq σₕ] [Hashable σₕ] [Membership σₕ Shard] where
  shard : Shard
  fast : FlatKeySet σₕ
  h_wf : fast.WF
  h_sync : ∀ k, k ∈ fast ↔ k ∈ shard

private def buildShardMergeInputs
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (fastShards : VectorUSize (FlatKeySet σₕ) numShards)
    (h_fast : FastShardsSync globalSeen fastShards) :
    VectorUSize (ShardMergeInput Shard σₕ) numShards :=
  ⟨Array.ofFn (n := numShards.val.toNat) fun s =>
    let hs : USize.ofNat s.val < numShards.val := by
      have hlt : s.val < USize.size := Nat.lt_trans s.isLt (USize.toNat_lt_size numShards.val)
      change (USize.ofNat s.val).toNat < numShards.val.toNat
      rw [USize.toNat_ofNat_of_lt' hlt]
      exact s.isLt
    ⟨globalSeen.shards.uget (USize.ofNat s.val) hs,
     fastShards.uget (USize.ofNat s.val) hs,
     (h_fast (USize.ofNat s.val) hs).1,
     (h_fast (USize.ofNat s.val) hs).2⟩,
   by simp⟩

omit [MapShard σₕ (LogEntry σₕ κ) Shard] in
private theorem buildShardMergeInputs_uget_shard
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (fastShards : VectorUSize (FlatKeySet σₕ) numShards)
    (h_fast : FastShardsSync globalSeen fastShards)
    (s : USize) (hs : s < numShards) :
    ((buildShardMergeInputs globalSeen fastShards h_fast).uget s hs).shard =
      globalSeen.shards.uget s hs := by
  unfold buildShardMergeInputs VectorUSize.uget Array.uget
  simp only [Array.getElem_ofFn, USize.ofNat_toNat]

private theorem mergeShardWorkersFast_keys
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (fastShards : VectorUSize (FlatKeySet σₕ) numShards)
    (h_fast : FastShardsSync globalSeen fastShards)
    (workers : Array (ParWorkerResult σ κ σₕ T numShards))
    (h_buckets : ∀ (w : Nat) (hw : w < workers.size), WorkerBucketsSpec (workers[w]'hw).items (workers[w]'hw).buckets)
    (merges : VectorUSize (WorkerShardMergeFast Shard σₕ T ((workers.map (·.items)).map Array.size)) numShards)
    (hmerges : merges = (buildShardBuckets workers h_buckets).zipPar (buildShardMergeInputs globalSeen fastShards h_fast)
      (fun wb sp => mergeShardWorkersFast (T := T) (workers.map (·.items)) wb.val wb.h_sz wb.h_lt sp.shard sp.fast sp.h_wf sp.h_sync))
    (s : USize) (hs : s < numShards) (k : σₕ) (hk : k ∈ (merges.uget s hs).shard) :
    ShardedSetUInt.shardIdxOfUSize numShards k = s := by
  rw [MapShard.mem_iff_isSome_get? (S := Shard) (β := LogEntry σₕ κ), Option.isSome_iff_exists] at hk
  obtain ⟨v, hv⟩ := hk
  let sp := (buildShardMergeInputs globalSeen fastShards h_fast).uget s hs
  have hdesc := mergeShardWorkersFast_description (T := T) (workers.map (·.items))
    ((buildShardBuckets workers h_buckets).uget s hs).val
    ((buildShardBuckets workers h_buckets).uget s hs).h_sz
    ((buildShardBuckets workers h_buckets).uget s hs).h_lt sp.shard sp.fast sp.h_wf sp.h_sync
  rw [hmerges, VectorUSize.uget_zipPar] at hv
  obtain ⟨pfx, -, -, -, h_inQ, h_content⟩ := hdesc
  rcases (h_content k v).mp hv with hold | hnew
  · have hsh_eq : sp.shard = globalSeen.shards.uget s hs :=
      buildShardMergeInputs_uget_shard globalSeen fastShards h_fast s hs
    exact globalSeen.h_in_correct_shard s hs k
      ((MapShard.mem_iff_isSome_get? (S := Shard) (β := LogEntry σₕ κ)).mpr (by dsimp only at hold; rw [← hsh_eq, hold]; rfl))
  · obtain ⟨a, ha, hka⟩ := List.mem_map.mp hnew
    have hk_eq : a.fingerprint = k := congrArg Prod.fst hka
    rw [← hk_eq]
    exact ((buildShardBuckets_mem workers h_buckets s hs a).mp (h_inQ a ha).1).2

private structure CompactTaskInput (σ κ σₕ : Type) where
  items : Array (MapReduceQueueItem σₕ σ κ)
  kept : Array (Array Nat)
  h_lt : ∀ ks ∈ kept, ∀ i ∈ ks, i < items.size

private def buildCompactInputs
    (allItems : Array (Array (MapReduceQueueItem σₕ σ κ)))
    (merges : VectorUSize (WorkerShardMergeFast Shard σₕ T (allItems.map Array.size)) numShards) :
    List (CompactTaskInput σ κ σₕ) :=
  (List.finRange allItems.size).map fun w =>
    let keptW : Array (Array Nat) :=
      Array.ofFn (n := numShards.val.toNat) fun s =>
        have hs : s.val < merges.val.size := by rw [merges.property]; exact s.isLt
        let m := merges.val[s.val]'hs
        m.keptPerWorker[w.val]'(by rw [m.h_sz]; simp [w.isLt])
    ⟨allItems[w.val]'w.isLt, keptW, fun ks hks i hi => by
      obtain ⟨s, hs, rfl⟩ := Array.mem_iff_getElem.mp hks
      simp only [keptW, Array.size_ofFn] at hs
      simp only [keptW, Array.getElem_ofFn] at hi
      have hms : s < merges.val.size := by rw [merges.property]; exact hs
      let m := merges.val[s]'hms
      simpa [m] using m.h_lt w.val (by rw [m.h_sz]; simp [w.isLt]) i hi⟩

private theorem mergeLayerPar_spec
    (mbase : BaseSearchContext σ κ σₕ)
    (generated : T Nat)
    (dist : T Nat)
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (fastShards : VectorUSize (FlatKeySet σₕ) numShards)
    (h_fast : FastShardsSync globalSeen fastShards)
    (workers : Array (ParWorkerResult σ κ σₕ T numShards))
    (h_buckets : ∀ (w : Nat) (hw : w < workers.size), WorkerBucketsSpec (workers[w]'hw).items (workers[w]'hw).buckets)
    (merges : VectorUSize (WorkerShardMergeFast Shard σₕ T ((workers.map (·.items)).map Array.size)) numShards)
    (hmerges : merges = (buildShardBuckets workers h_buckets).zipPar (buildShardMergeInputs globalSeen fastShards h_fast)
      (fun wb sp => mergeShardWorkersFast (T := T) (workers.map (·.items)) wb.val wb.h_sz wb.h_lt sp.shard sp.fast sp.h_wf sp.h_sync))
    (nextChunks : Array (Array (MapReduceQueueItem σₕ σ κ)))
    (hnextChunks : nextChunks.toList = (buildCompactInputs (workers.map (·.items)) merges).map
      fun inp => compactWorkerItems inp.items inp.kept inp.h_lt) :
    let seen' : MapReduceGlobalSeen σₕ κ Shard numShards :=
      .ofMap merges WorkerShardMergeFast.shard (mergeShardWorkersFast_keys globalSeen fastShards h_fast workers h_buckets merges hmerges)
    let fastShards' : VectorUSize (FlatKeySet σₕ) numShards :=
      ⟨merges.val.map WorkerShardMergeFast.fastShard, by simp [merges.property]⟩
    let dist' := merges.val.foldl (init := dist) (addLabelCountsOf (κ := κ) (·.distinctStates))
    let res : ParMainState σ κ σₕ T Shard numShards :=
      ⟨mbase, generated, dist', seen'.size - globalSeen.size, nextChunks, seen', fastShards'⟩
    FastShardsSync res.globalSeen res.fastShards ∧
    res.base = mbase ∧
    res.tovisitLen = (flattenChunks res.chunks).length ∧
    DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := fun m : MapReduceSearchContextMain σ κ σₕ T Shard numShards => m.tovisit)
      (look := fun m k => m.globalSeen.get? k)
      (workers.toList.map (fun w => w.items.toList)).flatten
      ⟨mbase, generated, dist, 0, [], globalSeen⟩
      res.toMain := by
  intro seen' fastShards' dist' res
  let allItems := workers.map (·.items)
  have hsync' : FastShardsSync res.globalSeen res.fastShards := by
    intro s hs
    have h1 : fastShards'.uget s hs = (merges.uget s hs).fastShard := by
      unfold fastShards' VectorUSize.uget Array.uget; simp
    have h2 : seen'.shards.uget s hs = (merges.uget s hs).shard := by
      unfold seen' ShardedUSize.ofMap VectorUSize.uget VectorUSize.map Array.uget; simp
    change (fastShards'.uget s hs).WF ∧ ∀ k, k ∈ fastShards'.uget s hs ↔ k ∈ seen'.shards.uget s hs
    rw [h1, h2]
    exact ⟨(merges.uget s hs).h_wf, (merges.uget s hs).h_sync⟩
  have hdesc : ∀ (s : USize) (hs : s < numShards),
      DedupFoldDescriptionWithAcc
        (key := MapReduceQueueItem.fingerprint)
        (val := MapReduceQueueItem.entry)
        (proj := id)
        (lst := fun p : List (MapReduceQueueItem σₕ σ κ) × Shard => p.1)
        (look := fun p k => MapShard.get? p.2 k)
        (workerBucketsToItems allItems ((buildShardBuckets workers h_buckets).uget s hs).val
          ((buildShardBuckets workers h_buckets).uget s hs).h_sz ((buildShardBuckets workers h_buckets).uget s hs).h_lt)
        ([], globalSeen.shards.uget s hs)
        ((merges.uget s hs).keptItems allItems, (merges.uget s hs).shard) := by
    intro s hs
    rw [hmerges, VectorUSize.uget_zipPar]
    have hsh_eq := buildShardMergeInputs_uget_shard globalSeen fastShards h_fast s hs
    rw [← hsh_eq]
    exact mergeShardWorkersFast_description allItems ((buildShardBuckets workers h_buckets).uget s hs).val
      ((buildShardBuckets workers h_buckets).uget s hs).h_sz ((buildShardBuckets workers h_buckets).uget s hs).h_lt
      ((buildShardMergeInputs globalSeen fastShards h_fast).uget s hs).shard
      ((buildShardMergeInputs globalSeen fastShards h_fast).uget s hs).fast
      ((buildShardMergeInputs globalSeen fastShards h_fast).uget s hs).h_wf
      ((buildShardMergeInputs globalSeen fastShards h_fast).uget s hs).h_sync
  have h_nodup_shards : ((merges.val.toList.flatMap (WorkerShardMergeFast.keptItems allItems)).map
      MapReduceQueueItem.fingerprint).Nodup := by
    have h := VectorUSize.nodup_flatMap_of_shards (v := merges)
      (fun r => (r.keptItems allItems).map MapReduceQueueItem.fingerprint)
      (fun s hs k hk => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
        obtain ⟨pfx, hlst, -, -, h_inQ, -⟩ := hdesc s hs
        simp only [List.map_id, List.append_nil] at hlst
        exact ((buildShardBuckets_mem workers h_buckets s hs a).mp (h_inQ a (hlst ▸ ha)).1).2)
      (fun s hs => by
        obtain ⟨pfx, hlst, hnd, -, -, -⟩ := hdesc s hs
        simp only [List.map_id, List.append_nil] at hlst
        exact hlst ▸ hnd)
    simpa only [List.map_flatMap] using h
  have h_flatMap_perm : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g) := by
    intro _ _ l f g h
    induction l with
    | nil => exact .refl _
    | cons a l ih => exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  let cellItems (s : Fin numShards.val.toNat) (w : Fin allItems.size) : List (MapReduceQueueItem σₕ σ κ) :=
    have hs : s.val < merges.val.size := by rw [merges.property]; exact s.isLt
    let m := merges.val[s.val]'hs
    have hw_m : w.val < m.keptPerWorker.size := by rw [m.h_sz]; simpa [allItems] using w.isLt
    boundedIdxsToList (allItems[w.val]'w.isLt) (m.keptPerWorker[w.val]'hw_m)
      (fun i hi => by simpa [m, allItems] using m.h_lt w.val hw_m i hi)
  have h_shard_major_perm : (merges.val.toList.flatMap (WorkerShardMergeFast.keptItems allItems)).Perm
      ((List.finRange numShards.val.toNat).flatMap fun s =>
        (List.finRange allItems.size).flatMap fun w => cellItems s w) := by
    have hml : merges.val.toList = (List.finRange numShards.val.toNat).map fun s =>
        merges.val[s.val]'(by rw [merges.property]; exact s.isLt) := by
      apply List.ext_getElem
      · simp [merges.property]
      · intro i hi1 hi2; simp
    rw [hml, List.flatMap_map]
    have hrev : ∀ s : Fin numShards.val.toNat,
        ((merges.val[s.val]'(by rw [merges.property]; exact s.isLt)).keptItems allItems).Perm
          ((List.finRange allItems.size).flatMap fun w => cellItems s w) := by
      intro s
      unfold WorkerShardMergeFast.keptItems workerBucketsToItems
      refine (List.reverse_perm _).trans ?_
      have hsz_m : (merges.val[s.val]'(by rw [merges.property]; exact s.isLt)).keptPerWorker.size = allItems.size := by
        simpa [allItems] using (merges.val[s.val]'(by rw [merges.property]; exact s.isLt)).h_sz
      generalize_proofs hp1 hp2
      have hcast : ∀ (n₁ n₂ : Nat) (hn : n₁ = n₂) (f₁ : Fin n₁ → List (MapReduceQueueItem σₕ σ κ))
          (f₂ : Fin n₂ → List (MapReduceQueueItem σₕ σ κ)),
          (∀ (i : Fin n₁), f₁ i = f₂ ⟨i.val, hn ▸ i.isLt⟩) →
          (List.finRange n₁).flatMap f₁ = (List.finRange n₂).flatMap f₂ := by
        intro n₁ n₂ hn f₁ f₂ hf; subst hn; congr 1; funext i; exact hf i
      rw [hcast _ _ hsz_m _ (fun w => cellItems s w) (fun w => rfl)]
    exact h_flatMap_perm _ _ _ (fun s _ => hrev s)
  have h_transpose_perm := flatMap_transpose_perm (List.finRange numShards.val.toNat) (List.finRange allItems.size) cellItems
  let keptForW (w : Fin allItems.size) : Array (Array Nat) :=
    Array.ofFn (n := numShards.val.toNat) fun s =>
      let m := merges.val[s.val]'(by rw [merges.property]; exact s.isLt)
      m.keptPerWorker[w.val]'(by rw [m.h_sz]; simpa [allItems] using w.isLt)
  have h_keptForW_lt : ∀ (w : Fin allItems.size) (ks : Array Nat), ks ∈ keptForW w → ∀ i ∈ ks, i < (allItems[w.val]'w.isLt).size := by
    intro w ks hks i hi
    obtain ⟨s, hs, rfl⟩ := Array.mem_iff_getElem.mp hks
    simp only [keptForW, Array.size_ofFn] at hs
    simp only [keptForW, Array.getElem_ofFn] at hi
    let m := merges.val[s]'(by rw [merges.property]; exact hs)
    simpa [m, allItems] using m.h_lt w.val (by rw [m.h_sz]; simpa [allItems] using w.isLt) i hi
  have h_worker_major_eq : ∀ w : Fin allItems.size,
      ((List.finRange numShards.val.toNat).flatMap fun s => cellItems s w) =
        indicesToItems (allItems[w.val]'w.isLt) (keptForW w) (h_keptForW_lt w) := by
    intro w
    unfold indicesToItems cellItems
    have hkl : (keptForW w).toList =
        (List.finRange numShards.val.toNat).map fun s =>
          let m := merges.val[s.val]'(by rw [merges.property]; exact s.isLt)
          m.keptPerWorker[w.val]'(by rw [m.h_sz]; simpa [allItems] using w.isLt) := by
      apply List.ext_getElem
      · simp [keptForW]
      · intro i hi1 hi2; simp [keptForW]
    simp only [hkl, List.flatMap_map]
    unfold boundedIdxsToList
    have hpmap_flat : ∀ (l : List (Fin numShards.val.toNat))
        (g : Fin numShards.val.toNat → List Nat)
        (hg : ∀ s, ∀ i ∈ g s, i < (allItems[w.val]'w.isLt).size),
        (l.flatMap fun s => (g s).pmap (fun i h => (allItems[w.val]'w.isLt)[i]'h) (hg s)) =
        (l.flatMap g).pmap (fun i h => (allItems[w.val]'w.isLt)[i]'h)
          (fun i hi => by obtain ⟨s, _, his⟩ := List.mem_flatMap.mp hi; exact hg s i his) := by
      intro l g hg
      induction l with
      | nil => rfl
      | cons s rest ih => simp only [List.flatMap_cons, List.pmap_append, ih]
    exact hpmap_flat (List.finRange numShards.val.toNat)
      (fun s => (merges.val[s.val]'(by rw [merges.property]; exact s.isLt)).keptPerWorker[w.val]'(by
        have hm := (merges.val[s.val]'(by rw [merges.property]; exact s.isLt)).h_sz
        rw [hm]; simpa [allItems] using w.isLt) |>.toList)
      (fun s i hi => by
        let m := merges.val[s.val]'(by rw [merges.property]; exact s.isLt)
        simpa [m, allItems] using m.h_lt w.val (by rw [m.h_sz]; simpa [allItems] using w.isLt) i (Array.mem_toList_iff.mp hi))
  have h_worker_nd : ∀ w : Fin allItems.size,
      ((keptForW w).toList.flatMap Array.toList).Nodup := by
    intro w
    have h_all_nd : (((List.finRange allItems.size).flatMap fun w' =>
        (List.finRange numShards.val.toNat).flatMap fun s => cellItems s w').map
        MapReduceQueueItem.fingerprint).Nodup :=
      ((h_shard_major_perm.trans h_transpose_perm).map MapReduceQueueItem.fingerprint).nodup_iff.mp h_nodup_shards
    have h_w_nd : (((List.finRange numShards.val.toNat).flatMap fun s => cellItems s w).map
        MapReduceQueueItem.fingerprint).Nodup := by
      rw [List.map_flatMap] at h_all_nd
      rw [List.nodup_flatMap] at h_all_nd
      exact h_all_nd.1 w (List.mem_finRange w)
    rw [h_worker_major_eq w] at h_w_nd
    unfold indicesToItems at h_w_nd
    set flat := (keptForW w).toList.flatMap Array.toList
    have hflat_lt : ∀ i ∈ flat, i < (allItems[w.val]'w.isLt).size := by
      intro i hi
      obtain ⟨ks, hks, hiks⟩ := List.mem_flatMap.mp hi
      exact h_keptForW_lt w ks (Array.mem_toList_iff.mp hks) i (Array.mem_toList_iff.mp hiks)
    have hfin_eq : (flat.pmap (fun i h => (allItems[w.val]'w.isLt)[i]'h) hflat_lt).map MapReduceQueueItem.fingerprint =
        (flat.pmap (fun i h => (⟨i, h⟩ : Fin (allItems[w.val]'w.isLt).size)) hflat_lt).map
          (fun j => ((allItems[w.val]'w.isLt)[j]).fingerprint) := by
      rw [List.map_pmap, List.map_pmap]; rfl
    rw [hfin_eq] at h_w_nd
    have hfin_nd : (flat.pmap (fun i h => (⟨i, h⟩ : Fin (allItems[w.val]'w.isLt).size)) hflat_lt).Nodup :=
      List.Pairwise.of_map _ (fun a b h hab => h (congrArg (fun j => ((allItems[w.val]'w.isLt)[j]).fingerprint) hab)) h_w_nd
    have hval_nd := List.Pairwise.map (S := (· ≠ ·)) Fin.val (fun _ _ h heq => h (Fin.ext heq)) hfin_nd
    simpa [List.nodup_iff_pairwise_ne, List.map_pmap] using hval_nd
  have h_chunks_perm : (flattenChunks nextChunks).Perm (merges.val.toList.flatMap (WorkerShardMergeFast.keptItems allItems)) := by
    unfold flattenChunks
    rw [hnextChunks, List.flatMap_map]
    unfold buildCompactInputs
    rw [List.flatMap_map]
    have hcomp_perm : ((List.finRange allItems.size).flatMap fun w =>
        (compactWorkerItems (allItems[w.val]'w.isLt) (keptForW w) (h_keptForW_lt w)).toList).Perm
        ((List.finRange allItems.size).flatMap fun w =>
          (List.finRange numShards.val.toNat).flatMap fun s => cellItems s w) := by
      apply h_flatMap_perm
      intro w _
      rw [h_worker_major_eq w]
      exact compactWorkerItems_perm _ _ _ (h_worker_nd w)
    exact hcomp_perm.trans (h_shard_major_perm.trans h_transpose_perm).symm
  have hd : DedupFoldDescriptionWithAcc
      (key := MapReduceQueueItem.fingerprint)
      (val := MapReduceQueueItem.entry)
      (proj := id)
      (lst := fun m : MapReduceSearchContextMain σ κ σₕ T Shard numShards => m.tovisit)
      (look := fun m k => m.globalSeen.get? k)
      (workers.toList.map (fun w => w.items.toList)).flatten
      ⟨mbase, generated, dist, 0, [], globalSeen⟩
      res.toMain := by
    refine DedupFoldDescriptionWithAcc.of_perm h_chunks_perm (by simp [res, ParMainState.toMain]) h_nodup_shards ?_ ?_ ?_
    · intro a ha h_new
      have hs_lt := ShardedSetUInt.shardIdxOfUSize_lt a.fingerprint numShards.property
      obtain ⟨pfx, hlst, -, h_cov, -, -⟩ := hdesc (ShardedSetUInt.shardIdxOfUSize numShards a.fingerprint) hs_lt
      simp only [List.map_id, List.append_nil] at hlst
      have h1 := h_cov a ((buildShardBuckets_mem workers h_buckets _ hs_lt a).mpr ⟨ha, rfl⟩) h_new
      rw [← hlst] at h1
      grind only [List.mem_map, List.mem_flatMap, VectorUSize.mem_toList_iff]
    · intro a ha
      obtain ⟨m, hm, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨s, hs, rfl⟩ := VectorUSize.mem_toList_iff.mp hm
      obtain ⟨pfx, hlst, -, -, h_inQ, -⟩ := hdesc s hs
      simp only [List.map_id, List.append_nil] at hlst
      obtain ⟨h_in_s, h_new⟩ := h_inQ a (hlst ▸ ha)
      obtain ⟨h_in_all, h_shard⟩ := (buildShardBuckets_mem workers h_buckets s hs a).mp h_in_s
      refine ⟨h_in_all, ?_⟩
      change MapShard.get? (globalSeen.shards.uget (ShardedSetUInt.shardIdxOfUSize numShards a.fingerprint)
        (ShardedSetUInt.shardIdxOfUSize_lt _ numShards.property)) a.fingerprint = none
      simpa only [h_shard] using h_new
    · intro k v
      change seen'.get? k = some v ↔ _
      simp only [seen', ShardedMapUSize.get?_ofMap]
      have hs_lt := ShardedSetUInt.shardIdxOfUSize_lt k numShards.property
      obtain ⟨pfx, hlst, -, -, -, h_content⟩ := hdesc (ShardedSetUInt.shardIdxOfUSize numShards k) hs_lt
      simp only [List.map_id, List.append_nil] at hlst
      rw [h_content, ← hlst]
      apply or_congr Iff.rfl
      constructor
      · intro hm
        obtain ⟨a, ha, hkv⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨a, List.mem_flatMap.mpr ⟨merges.uget _ hs_lt,
          VectorUSize.mem_toList_iff.mpr ⟨_, hs_lt, rfl⟩, ha⟩, hkv⟩
      · intro hm
        obtain ⟨a, ha, hkv⟩ := List.mem_map.mp hm
        obtain ⟨m, hm_mem, ha_m⟩ := List.mem_flatMap.mp ha
        obtain ⟨s, hs, rfl⟩ := VectorUSize.mem_toList_iff.mp hm_mem
        obtain ⟨pfx_s, hlst_s, -, -, h_inQ_s, -⟩ := hdesc s hs
        simp only [List.map_id, List.append_nil] at hlst_s
        have hsh_a := ((buildShardBuckets_mem workers h_buckets s hs a).mp (h_inQ_s a (hlst_s ▸ ha_m)).1).2
        have hk_eq : a.fingerprint = k := congrArg Prod.fst hkv
        have hs_eq : s = ShardedSetUInt.shardIdxOfUSize numShards k := by rw [← hk_eq, hsh_a]
        subst hs_eq
        exact List.mem_map.mpr ⟨a, ha_m, hkv⟩
  have hlen_eq : res.tovisitLen = (flattenChunks res.chunks).length := by
    have h_keys := hd.length_keys ShardedUSize.nodup_toList ShardedUSize.nodup_toList
      (fun _ => ShardedUSize.mem_toList.trans ShardedMapUSize.mem_iff_isSome_get?)
      (fun _ => ShardedUSize.mem_toList.trans ShardedMapUSize.mem_iff_isSome_get?)
    obtain ⟨pfx, h_lst, -⟩ := hd
    dsimp only [res, ParMainState.toMain] at h_lst h_keys ⊢
    simp only [← ShardedUSize.length_toList, h_lst, List.map_id, List.append_nil, List.length_nil, Nat.add_zero] at h_keys
    rw [h_lst, List.map_id, List.append_nil]
    omega
  exact ⟨hsync', rfl, hlen_eq, hd⟩

/-- Merge all workers' pre-bucketed outputs into `(globalSeen, fastShards)` (shard-parallel) and
compact each worker's kept items into the next chunked frontier (worker-parallel). -/
@[specialize]
private def mergeLayerParIO
    (mbase : BaseSearchContext σ κ σₕ)
    (generated : T Nat)
    (dist : T Nat)
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (fastShards : VectorUSize (FlatKeySet σₕ) numShards)
    (h_fast : FastShardsSync globalSeen fastShards)
    (workers : Array (ParWorkerResult σ κ σₕ T numShards))
    (h_buckets : ∀ (w : Nat) (hw : w < workers.size), WorkerBucketsSpec (workers[w]'hw).items (workers[w]'hw).buckets)
    (usePar : Bool) :
    IO { res : ParMainState σ κ σₕ T Shard numShards //
      FastShardsSync res.globalSeen res.fastShards ∧
      res.base = mbase ∧
      res.tovisitLen = (flattenChunks res.chunks).length ∧
      DedupFoldDescriptionWithAcc
        (key := MapReduceQueueItem.fingerprint)
        (val := MapReduceQueueItem.entry)
        (proj := id)
        (lst := fun m : MapReduceSearchContextMain σ κ σₕ T Shard numShards => m.tovisit)
        (look := fun m k => m.globalSeen.get? k)
        (workers.toList.map (fun w => w.items.toList)).flatten
        ⟨mbase, generated, dist, 0, [], globalSeen⟩
        res.toMain } := do
  let size0 := globalSeen.size
  let allItems : Array (Array (MapReduceQueueItem σₕ σ κ)) := workers.map (·.items)
  let shardBuckets := buildShardBuckets workers h_buckets
  let shardInputs := buildShardMergeInputs globalSeen fastShards h_fast
  let ⟨merges, hmerges⟩ ← zipParViaRefVerified shardBuckets shardInputs
    (fun wb sp => mergeShardWorkersFast (T := T) allItems wb.val wb.h_sz wb.h_lt sp.shard sp.fast sp.h_wf sp.h_sync) usePar
  let seen' : MapReduceGlobalSeen σₕ κ Shard numShards :=
    .ofMap merges WorkerShardMergeFast.shard (mergeShardWorkersFast_keys globalSeen fastShards h_fast workers h_buckets merges hmerges)
  let fastShards' : VectorUSize (FlatKeySet σₕ) numShards :=
    ⟨merges.val.map WorkerShardMergeFast.fastShard, by simp [merges.property]⟩
  let dist' := merges.val.foldl (init := dist) (addLabelCountsOf (κ := κ) (·.distinctStates))
  let compactInputs := buildCompactInputs allItems merges
  let ⟨nextChunks, hnextChunks⟩ ← mapParViaRefVerified compactInputs
    (fun inp => compactWorkerItems inp.items inp.kept inp.h_lt) usePar
  let res : ParMainState σ κ σₕ T Shard numShards :=
    ⟨mbase, generated, dist', seen'.size - size0, nextChunks, seen', fastShards'⟩
  pure ⟨res, mergeLayerPar_spec mbase generated dist globalSeen fastShards h_fast workers h_buckets merges hmerges nextChunks hnextChunks⟩

/-- Merge `ParWorkerResult`s into `ParMainState`, proving `FastShardsSync`,
`MapReduceSearchContextMainInvariants`, and `LogSound` on `res.toMain`. Takes `slices` and
`oldChunks` implicitly (erased at runtime) so the old frontier is freed in parallel on workers. -/
@[specialize]
private def mergeWithParWorkersIO
    {params : SearchParameters ρ σ} {th : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th}
    (base : BaseSearchContext σ κ σₕ)
    (statesGenerated : T Nat)
    (distinctStates : T Nat)
    (globalSeen : MapReduceGlobalSeen σₕ κ Shard numShards)
    (fastShards : VectorUSize (FlatKeySet σₕ) numShards)
    (h_fast : FastShardsSync globalSeen fastShards)
    {oldTovisitLen : Nat}
    {oldChunks : Array (Array (MapReduceQueueItem σₕ σ κ))}
    (h_not_finished : base.hasFinished = false)
    (h_mctx : MapReduceSearchContextMainInvariants sys params
      (ParMainState.mk base statesGenerated distinctStates oldTovisitLen oldChunks globalSeen fastShards).toMain)
    (h_ls : ∃ rep dep, (ParMainState.mk base statesGenerated distinctStates oldTovisitLen oldChunks globalSeen fastShards).toMain.LogSound sys params rep dep)
    {slices : List (List (ArraySlice (MapReduceQueueItem σₕ σ κ)))}
    (preds : List (MapReduceQueueItem σₕ σ κ → Prop))
    (h_preds : preds = slices.map fun sl item => item ∈ flattenSlices sl)
    (h_slices_cov : ∀ item, (∃ sl ∈ slices, item ∈ flattenSlices sl) ↔ item ∈ flattenChunks oldChunks)
    (results : IteratedProd (preds.map fun P =>
      LawfulParWorkerResult (fp := fp) (T := T) (Shard := Shard) (numShards := numShards)
        (params := params) sys globalSeen P))
    (usePar : Bool) :
    IO (LawfulParMainState (fp := fp) (T := T) (Shard := Shard) (numShards := numShards) (params := params) sys) := do
  let workersList := IteratedProd.subtypesToList results
  have h_ext := IteratedProd.externalize_proofs results
  let ctx' : BaseSearchContext σ κ σₕ := { base with currentFrontierDepth := base.currentFrontierDepth + 1 }
  let mbase := workersList.foldl (init := ctx') fun acc w => acc.mergeWithoutDepthChange w.base
  let statesGenerated' := workersList.foldl (init := statesGenerated) (addLabelCountsOf (κ := κ) (·.statesGenerated))
  let workersArr := workersList.toArray
  have h_buckets : ∀ (w : Nat) (hw : w < workersArr.size),
      WorkerBucketsSpec (workersArr[w]'hw).items (workersArr[w]'hw).buckets := by
    intro w hw
    have hw' : w < workersList.length := by simpa [workersArr] using hw
    have hlen : preds.length = workersList.length := by simpa using h_ext.1.symm
    have hzip := List.zip_mem (Nat.le_of_eq hlen) (hlen ▸ hw')
    exact (h_ext.2 _ _ hzip).1
  let ⟨res, hsync', hbase_eq, hlen_eq, hd⟩ ← mergeLayerParIO mbase statesGenerated' distinctStates
    globalSeen fastShards h_fast workersArr h_buckets usePar
  -- Now prove `MapReduceSearchContextMainInvariants` and `LogSound` for `res.toMain`!
  have h_invs_and_sound : MapReduceSearchContextMainInvariants sys params res.toMain ∧
      ∃ rep dep, res.toMain.LogSound sys params rep dep := by
    let mctx : ParMainState σ κ σₕ T Shard numShards :=
      ⟨base, statesGenerated, distinctStates, oldTovisitLen, oldChunks, globalSeen, fastShards⟩
    have h_wlist : workersArr.toList = workersList := by simp [workersArr]
    rw [h_wlist] at hd
    -- Extract classical witnesses of `seen` for each worker to get `lctxs'`
    have h_length_eq : workersList.length = preds.length := h_ext.1
    have h_worker_props : ∀ (i : Nat) (hi : i < workersList.length),
        ∃ seen : Std.HashSet σₕ,
          let w := workersList[i]'hi
          let lctx : MapReduceSearchContextLocal σ κ σₕ T := ⟨w.base, w.statesGenerated, seen, w.items.toList⟩
          MapReduceSearchContextLocalInvariants sys params mctx.globalSeen (preds[i]'(h_length_eq ▸ hi)) lctx ∧
          ∀ rep : σₕ → Option σ, (∀ c, (preds[i]'(h_length_eq ▸ hi)) c → rep c.fingerprint = some c.state) →
            lctx.LogSound sys params rep := by
      intro i hi
      have hzip := List.zip_mem (Nat.le_of_eq h_length_eq.symm) (h_length_eq ▸ hi)
      exact (h_ext.2 _ _ hzip).2
    have h_base_desc := BaseSearchContext.mergeWithoutDepthChange_foldl_description ctx' (workersList.map (·.base))
    rw [List.foldl_map] at h_base_desc
    change mbase.finished = _ at h_base_desc
    simp [BaseSearchContext.hasFinished] at h_not_finished
    rw [h_not_finished] at h_base_desc
    obtain ⟨pfx, h_pfx, h_nodup, h_cov, h_inQ, h_content⟩ := hd
    dsimp only [ParMainState.toMain] at h_pfx h_content h_inQ h_cov h_mctx h_ls ⊢
    simp only [List.map_id, List.append_nil] at h_pfx
    have h_fps : ∀ x, x ∈ res.globalSeen ↔ x ∈ mctx.globalSeen ∨ x ∈ pfx.map MapReduceQueueItem.fingerprint := by
      intro x
      simp only [ShardedMapUSize.mem_iff_isSome_get?, Option.isSome_iff_exists, h_content, List.mem_map, Prod.mk.injEq]
      grind
    have h_in_pfx : ∀ a ∈ (workersList.map (fun w => w.items.toList)).flatten,
        a.fingerprint ∈ mctx.globalSeen ∨ a.fingerprint ∈ pfx.map MapReduceQueueItem.fingerprint := by
      intro a ha
      by_cases h : a.fingerprint ∈ mctx.globalSeen
      · exact .inl h
      · exact .inr (h_cov a ha (ShardedMapUSize.not_mem_iff_get?_none.mp h))
    have h_inQ1 := fun a ha => (h_inQ a ha).1
    simp only [List.mem_flatten, List.mem_map] at h_inQ1 h_in_pfx
    have h_not_explored_all : mbase.finished ≠ some .exploredAllReachableStates := by
      intro h; rw [h_base_desc] at h
      simp only [Option.none_or, Option.bind_eq_some_iff] at h
      rcases h with ⟨lbctx, h_find, h_fin⟩
      rw [List.find?_map, Option.map_eq_some_iff] at h_find
      rcases h_find with ⟨w, h_find, rfl⟩
      rw [List.find?_eq_some_iff_getElem] at h_find
      rcases h_find with ⟨_, i, hi, hget, _⟩
      obtain ⟨_, hinv, _⟩ := h_worker_props i hi
      rw [hget] at hinv
      exact hinv.not_explored_all h_fin
    -- Part 1: Invariants
    have h_inv : MapReduceSearchContextMainInvariants sys params res.toMain := by
      rcases h_mctx with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, _, h_closed, _⟩
      whnf at h_closed; dsimp only [ParMainState.toMain] at *
      constructor; on_goal 1 => constructor
      · dsimp only [ParMainState.toMain]; rw [h_pfx]; simp only [h_fps]
        intro fpSt curr ⟨e, hh⟩
        obtain ⟨_, ⟨w, hw_mem, rfl⟩, h_in_q⟩ := h_inQ1 _ hh
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw_mem
        obtain ⟨_, hinv, _⟩ := h_worker_props i hi
        have := hinv.queue_sound fpSt curr ⟨e, h_in_q⟩
        grind
      · dsimp only [ParMainState.toMain]; simp only [h_fps]
        intro x hh; rcases hh with hh | hh
        · exact h_vis_sound x hh
        · obtain ⟨⟨fpSt, curr, e⟩, hh_p, heq⟩ := List.mem_map.mp hh
          dsimp at heq; subst fpSt
          obtain ⟨_, ⟨w, hw_mem, rfl⟩, h_in_q⟩ := h_inQ1 _ hh_p
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw_mem
          obtain ⟨_, hinv, _⟩ := h_worker_props i hi
          exact hinv.visited_sound x ⟨curr, e, h_in_q⟩
      · dsimp only [ParMainState.toMain]; simp only [h_fps]
        intro s hs; exact .inl (h_init_incl s hs)
      · dsimp only [ParMainState.toMain]; rw [hbase_eq]
        intro hfin; exact absurd hfin h_not_explored_all
      · whnf; dsimp only [ParMainState.toMain]; rw [hbase_eq, h_pfx]; simp only [h_fps]
        intro hinj hor u h_reachable hh h_not_in_pfx
        rcases hor with h_exp | h_not_finished_mbase
        · exact absurd h_exp h_not_explored_all
        · rcases hh with hh | hh
          · by_cases h_in_tv : ∀ item ∈ flattenChunks mctx.chunks, item.fingerprint ≠ fp.view u
            · exact fun l v htr => .inl (h_closed hinj (.inr h_not_finished) u h_reachable hh h_in_tv l v htr)
            · simp at h_in_tv
              obtain ⟨⟨fpSt, curr, ent⟩, h_in_tovisit, heq⟩ := h_in_tv
              dsimp at heq; subst fpSt
              have hcurr_eq := hinj h_reachable (h_q_sound _ _ ⟨ent, h_in_tovisit⟩).1
                (h_q_sound _ _ ⟨ent, h_in_tovisit⟩).2.2
              subst curr
              obtain ⟨sl, hsl_in, h_in_sl⟩ := (h_slices_cov ⟨fp.view u, u, ent⟩).mpr h_in_tovisit
              obtain ⟨j, hj, hget_sl⟩ := List.mem_iff_getElem.mp hsl_in
              have hj_w : j < workersList.length := by rw [h_length_eq, h_preds]; simp [hj]
              obtain ⟨seen_j, hinv_j, _⟩ := h_worker_props j hj_w
              have h_unfin : (workersList[j]'hj_w).base.finished = none := by
                simp only [h_base_desc, List.find?_map, Option.bind_map, Function.comp_def] at h_not_finished_mbase
                cases h_find : workersList.find? (fun w => w.base.hasFinished) with
                | none =>
                  have hfalse := List.find?_eq_none.mp h_find (workersList[j]'hj_w) (List.getElem_mem ..)
                  simpa [BaseSearchContext.hasFinished] using hfalse
                | some w =>
                  rw [h_find] at h_not_finished_mbase
                  have htrue := List.find?_some h_find
                  simp only [Option.bind_some, BaseSearchContext.hasFinished, Option.isSome_iff_ne_none] at h_not_finished_mbase htrue
                  exact absurd h_not_finished_mbase htrue
              have hpred_j : (preds[j]'(h_length_eq ▸ hj_w)) ⟨fp.view u, u, ent⟩ := by
                subst h_preds; simp only [List.getElem_map, hget_sl]; exact h_in_sl
              intro l v htr
              rcases hinv_j.successor_collected h_unfin (fp.view u) u ent hpred_j l v htr with hgs | hseen_v
              · exact .inl hgs
              · obtain ⟨item, hitem_q, hitem_fp⟩ := (hinv_j.tovisit_seen_same_domain (fp.view v)).mp hseen_v
                rw [← hitem_fp]
                simpa [List.mem_map] using h_in_pfx item ⟨(workersList[j]'hj_w).items.toList, ⟨workersList[j]'hj_w, List.getElem_mem .., rfl⟩, hitem_q⟩
          · obtain ⟨⟨fpSt, curr, ent⟩, h_in_p, heq⟩ := List.mem_map.mp hh
            dsimp at heq; subst fpSt
            exact absurd rfl (h_not_in_pfx ⟨fp.view u, curr, ent⟩ h_in_p)
      · exact hlen_eq
    -- Part 2: LogSound
    have h_sound : ∃ rep dep, res.toMain.LogSound sys params rep dep := by
      obtain ⟨rep, dep, hls⟩ := h_ls
      have h_workers : ∀ (i : Nat) (hi : i < workersList.length),
          ∃ seen : Std.HashSet σₕ,
            let w := workersList[i]'hi
            let lctx : MapReduceSearchContextLocal σ κ σₕ T := ⟨w.base, w.statesGenerated, seen, w.items.toList⟩
            (∃ P, MapReduceSearchContextLocalInvariants sys params mctx.globalSeen P lctx) ∧
            lctx.LogSound sys params rep := by
        intro i hi
        obtain ⟨seen, hinv, hls_w⟩ := h_worker_props i hi
        refine ⟨seen, ⟨_, hinv⟩, hls_w rep fun c hc => hls.tovisit_rep c ?_⟩
        have hi_sl : i < slices.length := by
          have : i < preds.length := h_length_eq ▸ hi
          simpa [h_preds] using this
        have hmem_sl : c ∈ flattenSlices (slices[i]'hi_sl) := by
          subst h_preds; simpa using hc
        exact (h_slices_cov c).mp ⟨slices[i]'hi_sl, List.getElem_mem .., hmem_sl⟩
      have h_base := BaseSearchContext.mergeWithoutDepthChange_foldl_sound sys params (acc := ctx')
        (ctxs := workersList.map (·.base)) ⟨hls.violations_sound, hls.termination_sound⟩ (by
          simp only [List.mem_map]; rintro _ ⟨w, hw_mem, rfl⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw_mem
          obtain ⟨_, _, hsound_i⟩ := h_workers i hi
          exact hsound_i.toViolationTerminationSound)
      rw [List.foldl_map] at h_base
      have h_items : ∀ item ∈ pfx, mctx.globalSeen.get? item.fingerprint = none ∧
          fp.view item.state = item.fingerprint ∧ ∃ p l i sp,
          item.entry = .step p l i ∧ rep p = some sp ∧ (sys.tr th sp).successes[i]? = some (l, item.state) := by
        intro item hitem
        obtain ⟨h_in_flat, h_new⟩ := h_inQ item hitem
        simp only [List.mem_flatten, List.mem_map] at h_in_flat
        obtain ⟨_, ⟨w, hw_mem, rfl⟩, h_q⟩ := h_in_flat
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw_mem
        obtain ⟨_, ⟨_, hinv_i⟩, hsound_i⟩ := h_workers i hi
        exact ⟨h_new, (hinv_i.queue_sound _ _ ⟨item.entry, h_q⟩).2.2.symm, hsound_i.entries_sound item h_q⟩
      obtain ⟨rep', dep', hinv_log, hitems_rep, hmono⟩ := hls.log_invs.update_layer sys pfx h_nodup
        (fun item hi => (h_items item hi).1) (fun item hi => (h_items item hi).2.1)
        (fun item hi => (h_items item hi).2.2)
        (look' := ShardedMapUSize.get? res.globalSeen)
        (fun item hi => (h_content _ _).mpr (.inr (List.mem_map_of_mem hi)))
        (fun x hx => by
          apply Option.ext; intro v
          rw [h_content]; simp only [List.mem_map, Prod.mk.injEq, or_iff_left_iff_imp]
          rintro ⟨item, hitem, rfl, -⟩; exact absurd rfl (hx item hitem))
      refine ⟨rep', dep', ⟨?_, ?_⟩, hinv_log, ?_⟩
      · dsimp only [ParMainState.toMain]; rw [hbase_eq]
        exact fun v hv => (h_base.violations_sound v hv).mono sys hmono
      · dsimp only [ParMainState.toMain]; rw [hbase_eq]
        exact h_base.termination_sound.mono sys hmono
      · dsimp only [ParMainState.toMain]; rw [h_pfx]; exact hitems_rep
    exact ⟨h_inv, h_sound⟩
  pure ⟨res, hsync', h_invs_and_sound⟩

/-- Array-backed parallel BFS search loop: zero `List.cons` per state, zero-copy balanced slicing,
unboxed `FlatKeySet` lookups/dedup, worker-side parallel bucketing, shard-parallel merge, and
worker-parallel compaction + freeing. -/
@[specialize]
private def breadthFirstSearchParallel.parLoop {m : Type → Type}
    [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
    [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] [Display κ]
    (params : SearchParameters ρ σ)
    {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (foldTr : ParFoldTr ρ σ κ σₕ T)
    (hfold : ∀ th' st initS onS initF onF,
      foldTr th' st initS onS initF onF =
        ((sys.tr th' st).successes.length,
         (sys.tr th' st).successes.foldlIdx (fun i a (lbl, s') => onS i a lbl s') initS,
         (sys.tr th' st).failures.foldl onF initF))
    (parallelCfg : ParallelConfig)
    (progressInstanceId : Nat)
    (cancelToken : IO.CancelToken)
    (maxStates : Nat)
    (mctx : LawfulParMainState (fp := fp) (T := T) (Shard := Shard) (numShards := parallelCfg.numShards) (params := params) sys)
    (lastUpdateTime : Nat) :
    m { mctx : LawfulParMainState (fp := fp) (T := T) (Shard := Shard) (numShards := parallelCfg.numShards)
          (params := params) sys // mctx.val.base.finished.isSome } := do
  if h_finished : mctx.val.base.finished.isSome then
    return ⟨mctx, h_finished⟩
  else
    let mctxVal := mctx.val
    have h_not_finished_val : mctxVal.base.hasFinished = false := by
      simpa [BaseSearchContext.hasFinished] using h_finished
    have h_fast : FastShardsSync mctxVal.globalSeen mctxVal.fastShards := mctx.property.1
    have h_mctx : MapReduceSearchContextMainInvariants sys params mctxVal.toMain := mctx.property.2.1
    have h_ls : ∃ rep dep, mctxVal.toMain.LogSound sys params rep dep := mctx.property.2.2
    let base := mctxVal.base
    let tovisitLen := mctxVal.tovisitLen
    let chunks := mctxVal.chunks
    let globalSeen := mctxVal.globalSeen
    let fastShards := mctxVal.fastShards
    let statesGenerated := mctxVal.statesGenerated
    let distinctStates := mctxVal.distinctStates
    if h_empty_len : tovisitLen == 0 then
      have h_empty : mctxVal.toMain.tovisit.isEmpty = true := by
        have hlen0 : mctxVal.toMain.tovisit.length = 0 := by
          have htl := h_mctx.tovisit_len
          dsimp only [ParMainState.toMain] at htl
          have hz : tovisitLen = 0 := beq_iff_eq.mp h_empty_len
          dsimp only [ParMainState.toMain]
          omega
        simp [List.eq_nil_of_length_eq_zero hlen0]
      return ⟨Subtype.mk ⟨{ base with finished := some .exploredAllReachableStates }, statesGenerated,
          distinctStates, tovisitLen, chunks, globalSeen, fastShards⟩
        ⟨h_fast, h_mctx.setExploredAll_preserves_invs h_not_finished_val h_empty,
          h_ls.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.setExploredAll⟩⟩, rfl⟩
    else
      let usePar := tovisitLen >= parallelCfg.thresholdToParallel
      let numSplits := if !usePar then 1 else max 1 parallelCfg.numSubTasks
      let slices := sliceChunks numSplits tovisitLen chunks
      let completedDepth := base.completedDepth
      let chunkSize := tovisitLen / numSplits
      let seenCap := max 64 (chunkSize * 2)
      let preds := slices.map fun sl item => item ∈ flattenSlices sl
      have h_reach_slice : ∀ sl ∈ slices, ∀ item ∈ flattenSlices sl, sys.reachable item.state := by
        intro sl hsl item hitem
        have hmem := (sliceChunks_mem_iff numSplits tovisitLen chunks item).mp ⟨sl, hsl, hitem⟩
        exact (h_mctx.queue_sound item.fingerprint item.state ⟨item.entry, hmem⟩).1
      let results : IteratedProd (preds.map fun P =>
          LawfulParWorkerResult (fp := fp) (T := T) (Shard := Shard) (numShards := parallelCfg.numShards)
            (params := params) sys globalSeen P) ←
        if !usePar then do
          let resSeq ← IteratedProd.ofListMWithMem (as := slices) fun sl hsl =>
            parWorkerStep params sys foldTr hfold (globalSeen := globalSeen) fastShards h_fast completedDepth seenCap sl (h_reach_slice sl hsl)
          pure (by simp only [preds, List.map_map]; exact resSeq)
        else do
          let handles ← taskSplitViaRef slices fun sl hsl =>
            parWorkerStep params sys foldTr hfold (globalSeen := globalSeen) fastShards h_fast completedDepth seenCap sl (h_reach_slice sl hsl)
          let handles : IteratedProd (preds.map fun P =>
              IO.Ref (Option (LawfulParWorkerResult (fp := fp) (T := T) (Shard := Shard)
                (numShards := parallelCfg.numShards) (params := params) sys globalSeen P)) × Task (Except IO.Error Unit)) := by
            simp only [preds, List.map_map]; exact handles
          awaitViaRef (as := preds) handles
      let mctx' ← liftM (m := IO) (mergeWithParWorkersIO base statesGenerated distinctStates globalSeen fastShards h_fast
        (oldTovisitLen := tovisitLen) (oldChunks := chunks) h_not_finished_val h_mctx h_ls
        (slices := slices) preds rfl (sliceChunks_mem_iff numSplits tovisitLen chunks) results usePar)
      let mv := mctx'.val
      trySetViolationFound progressInstanceId mv.base
      updateProgressDuringBFS progressInstanceId mv.base
        (LabelTable.zipWith (κ := κ) ActionStat.mk mv.statesGenerated mv.distinctStates) mv.tovisitLen mv.globalSeen.size
      if maxStates > 0 && mv.globalSeen.size >= maxStates && !mv.base.finished.isSome then
        return ⟨⟨{ mv with base := { mv.base with finished := some (.earlyTermination (.reachedStateBound mv.globalSeen.size)) } },
          ⟨mctx'.property.1, mctx'.property.2.1.setReachedStateBound,
            mctx'.property.2.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.setReachedStateBound⟩⟩⟩, rfl⟩
      let newtime? ← checkCancellationWithoutPeriodicUpdate progressInstanceId lastUpdateTime 1000 cancelToken
      match newtime? with
      | .updateTime t => breadthFirstSearchParallel.parLoop params sys foldTr hfold parallelCfg progressInstanceId cancelToken maxStates mctx' t
      | .searchCancelled =>
        return ⟨⟨{ mv with base := { mv.base with finished := some (.earlyTermination .cancelled) } },
          ⟨mctx'.property.1, mctx'.property.2.1.setCancelled,
            mctx'.property.2.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.setCancelled⟩⟩⟩, rfl⟩
      | .noUpdate => breadthFirstSearchParallel.parLoop params sys foldTr hfold parallelCfg progressInstanceId cancelToken maxStates mctx' lastUpdateTime
partial_fixpoint

private def insertIntoFastShards {σₕ : Type} [BEq σₕ] [Hashable σₕ] {numShards : PosUSize}
    (fs : VectorUSize (FlatKeySet σₕ) numShards) (k : σₕ) :
    VectorUSize (FlatKeySet σₕ) numShards :=
  let s := ShardedSetUInt.shardIdxOfUSize numShards k
  let hs := ShardedSetUInt.shardIdxOfUSize_lt k numShards.property
  let cur := fs.uget s hs
  let (_, cur') := cur.containsThenInsert k 64
  ⟨fs.val.set s.toNat cur' (by rw [fs.property]; exact hs), by simp [fs.property]⟩

private theorem insertIntoFastShards_spec {σₕ : Type} [BEq σₕ] [LawfulBEq σₕ] [Hashable σₕ] {numShards : PosUSize}
    (fs : VectorUSize (FlatKeySet σₕ) numShards)
    (hwf : ∀ (s : USize) (hs : s < numShards), (fs.uget s hs).WF)
    (k : σₕ) (s : USize) (hs : s < numShards) :
    ((insertIntoFastShards fs k).uget s hs).WF ∧
    ∀ x, x ∈ (insertIntoFastShards fs k).uget s hs ↔
      (x = k ∧ ShardedSetUInt.shardIdxOfUSize numShards k = s) ∨ x ∈ fs.uget s hs := by
  unfold insertIntoFastShards VectorUSize.uget Array.uget
  dsimp only
  set sk := ShardedSetUInt.shardIdxOfUSize numShards k
  set hsk := ShardedSetUInt.shardIdxOfUSize_lt k numShards.property
  have hspec := FlatKeySet.containsThenInsert_spec (fs.uget sk hsk) (hwf sk hsk) k 64
  dsimp only [VectorUSize.uget, Array.uget] at hspec
  by_cases hseq : sk.toNat = s.toNat
  · have hsu : sk = s := by rw [← USize.ofNat_toNat (x := sk), ← USize.ofNat_toNat (x := s), hseq]
    subst hsu
    rw [Array.getElem_set_self]
    refine ⟨hspec.1, fun x => ?_⟩
    change x ∈ (fs.val[sk.toNat]'(by rw [fs.property]; exact hsk) |>.containsThenInsert k 64).2 ↔ _
    rw [hspec.2.2 x]
    simp [sk]
  · rw [Array.getElem_set_ne (h := hseq) (pj := by rw [fs.property]; exact hs)]
    have hne : ShardedSetUInt.shardIdxOfUSize numShards k ≠ s := fun h => hseq (congrArg USize.toNat h)
    refine ⟨hwf s hs, fun x => ?_⟩
    simp [hne]

private def initFastShardsOfItems {σ κ σₕ : Type} [BEq σₕ] [Hashable σₕ]
    (numShards : PosUSize) (items : List (MapReduceQueueItem σₕ σ κ)) :
    VectorUSize (FlatKeySet σₕ) numShards :=
  items.foldl (init := ⟨Array.replicate numShards.val.toNat FlatKeySet.empty, by simp⟩)
    fun fs item => insertIntoFastShards fs item.fingerprint

private theorem initFastShardsOfItems_spec {σ κ σₕ : Type} [BEq σₕ] [LawfulBEq σₕ] [Hashable σₕ]
    (numShards : PosUSize) (items : List (MapReduceQueueItem σₕ σ κ))
    (s : USize) (hs : s < numShards) :
    ((initFastShardsOfItems numShards items).uget s hs).WF ∧
    ∀ x, x ∈ (initFastShardsOfItems numShards items).uget s hs ↔
      (∃ item ∈ items, item.fingerprint = x) ∧ ShardedSetUInt.shardIdxOfUSize numShards x = s := by
  unfold initFastShardsOfItems
  suffices h : ∀ (acc : VectorUSize (FlatKeySet σₕ) numShards) (l : List (MapReduceQueueItem σₕ σ κ)),
      (∀ (s' : USize) (hs' : s' < numShards), (acc.uget s' hs').WF) →
      let res := l.foldl (init := acc) (fun fs item => insertIntoFastShards fs item.fingerprint)
      (∀ (s' : USize) (hs' : s' < numShards), (res.uget s' hs').WF) ∧
      ∀ (s' : USize) (hs' : s' < numShards) (x : σₕ),
        x ∈ res.uget s' hs' ↔
          ((∃ item ∈ l, item.fingerprint = x) ∧ ShardedSetUInt.shardIdxOfUSize numShards x = s') ∨ x ∈ acc.uget s' hs' by
    let fs0 : VectorUSize (FlatKeySet σₕ) numShards := ⟨Array.replicate numShards.val.toNat FlatKeySet.empty, by simp⟩
    have h0 : ∀ (s' : USize) (hs' : s' < numShards), (fs0.uget s' hs').WF := by
      intro s' hs'; unfold fs0 VectorUSize.uget Array.uget; simp [FlatKeySet.wf_empty]
    have hres := h fs0 items h0
    refine ⟨hres.1 s hs, fun x => ?_⟩
    rw [hres.2 s hs x]
    have hnot : x ∉ fs0.uget s hs := by
      unfold fs0 VectorUSize.uget Array.uget; simp [FlatKeySet.not_mem_empty]
    simp [hnot]
  intro acc l
  induction l generalizing acc with
  | nil =>
    intro hwf; exact ⟨hwf, fun _ _ _ => by simp⟩
  | cons hd tl ih =>
    intro hwf
    have hstep := insertIntoFastShards_spec acc hwf hd.fingerprint
    have hrec := ih (insertIntoFastShards acc hd.fingerprint) (fun s' hs' => (hstep s' hs').1)
    refine ⟨hrec.1, fun s' hs' x => ?_⟩
    simp only [List.foldl_cons]
    rw [hrec.2 s' hs' x, (hstep s' hs').2 x]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨⟨item, hi, rfl⟩, hsh⟩ | (⟨rfl, hsh⟩ | hacc))
      · exact .inl ⟨⟨item, .inr hi, rfl⟩, hsh⟩
      · exact .inl ⟨⟨hd, .inl rfl, rfl⟩, hsh⟩
      · exact .inr hacc
    · rintro (⟨⟨item, rfl | hi, rfl⟩, hsh⟩ | hacc)
      · exact .inr (.inl ⟨rfl, hsh⟩)
      · exact .inl ⟨⟨item, hi, rfl⟩, hsh⟩
      · exact .inr (.inr hacc)

end FastArrayFrontierParallel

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
  let initMain := MapReduceSearchContextMain.initial (fp := fp) (Shard := Shard) (T := T)
    (numShards := parallelCfg.numShards) sys.initStates
  let initArr := initMain.tovisit.toArray
  let initFast := initFastShardsOfItems parallelCfg.numShards initMain.tovisit
  let initPar : ParMainState σ κ σₕ T Shard parallelCfg.numShards :=
    ⟨initMain.base, initMain.statesGenerated, initMain.distinctStates, initMain.tovisitLen,
     if initArr.isEmpty then #[] else #[initArr], initMain.globalSeen, initFast⟩
  have h_init_eq : initPar.toMain = initMain := by
    have htv : ParFrontier.flattenChunks initPar.chunks = initMain.tovisit := by
      dsimp only [initPar, ParFrontier.flattenChunks]
      split
      · rename_i hemp
        have hsz0 : initArr.size = 0 := by simpa [Array.isEmpty_iff] using hemp
        have hnil : initMain.tovisit = [] := List.eq_nil_of_length_eq_zero (by simpa [initArr] using hsz0)
        simp [hnil]
      · simp [initArr]
    unfold ParMainState.toMain
    dsimp only [initPar]
    rw [htv]
  have h_init_sync : FastShardsSync initMain.globalSeen initFast := by
    intro s hs
    have hfs := initFastShardsOfItems_spec parallelCfg.numShards initMain.tovisit s hs
    refine ⟨hfs.1, fun k => ?_⟩
    rw [hfs.2 k]
    have hseen : ∀ x, x ∈ initMain.globalSeen ↔ ∃ item ∈ initMain.tovisit, item.fingerprint = x := by
      intro x
      unfold initMain MapReduceSearchContextMain.initial
      let m0 : MapReduceSearchContextMain σ κ σₕ T Shard parallelCfg.numShards :=
        ⟨BaseSearchContext.initial (initialMapReduceQueueItems (fp := fp) (κ := κ) sys.initStates).1,
         LabelTable.replicate (κ := κ) 0, LabelTable.replicate (κ := κ) 0, 0, [], ShardedUSize.empty⟩
      obtain ⟨-, -, hd⟩ := m0.mergeLayer_description [(initialMapReduceQueueItems (fp := fp) (κ := κ) sys.initStates).2]
      replace hd := DedupFoldDescription.ofDedupFoldDescriptionWithAcc hd rfl
        (fun y => ShardedMapUSize.not_mem_iff_get?_none.mp ShardedUSize.not_mem_empty)
      have his := hd.isSome_iff (key' := MapReduceQueueItem.fingerprint) (fun _ _ => rfl) x
      rw [← ShardedMapUSize.mem_iff_isSome_get?] at his
      obtain ⟨pfx, h_pfx, -, -, -, -⟩ := hd
      simp only [m0, List.map_id] at h_pfx
      rw [his, h_pfx, List.mem_map]
    constructor
    · rintro ⟨hmem_tv, hsh⟩
      have hmem_g : k ∈ initMain.globalSeen := (hseen k).mpr hmem_tv
      rw [← KeyShard.contains_iff_mem]
      rw [← ShardedUSize.contains_iff_mem] at hmem_g
      unfold ShardedUSize.contains ShardedUSize.getShard VectorUSize.ugetViaHash at hmem_g
      simpa only [hsh] using hmem_g
    · intro hmem_s
      have hsh : ShardedSetUInt.shardIdxOfUSize parallelCfg.numShards k = s :=
        initMain.globalSeen.h_in_correct_shard s hs k hmem_s
      have hmem_g : k ∈ initMain.globalSeen := by
        rw [← ShardedUSize.contains_iff_mem]
        unfold ShardedUSize.contains ShardedUSize.getShard VectorUSize.ugetViaHash
        rw [KeyShard.contains_iff_mem]
        simpa only [hsh] using hmem_s
      exact ⟨(hseen k).mp hmem_g, hsh⟩
  let initLawful : LawfulParMainState (fp := fp) (T := T) (Shard := Shard) (numShards := parallelCfg.numShards)
      (params := params) sys :=
    ⟨initPar, h_init_sync, h_init_eq.symm ▸ ⟨MapReduceSearchContextMainInvariants.initial sys params,
      MapReduceSearchContextMain.LogSound.initial sys params⟩⟩
  let ⟨resPar, hfin⟩ ← breadthFirstSearchParallel.parLoop (fp := fp) params sys
    (fun th' st initS onS initF onF => folder.foldTr th' st initS onS initF onF)
    (fun th' st initS onS initF onF => folder.foldTr_eq th' st initS onS initF onF)
    parallelCfg progressInstanceId cancelToken maxStates initLawful 0
  let mctxVal := resPar.val.toMainExec
  let displayBase : BaseSearchContext σ κ σₕ :=
    { mctxVal.base with currentFrontierDepth := mctxVal.base.completedDepth }
  updateProgressDuringBFS progressInstanceId displayBase
    (LabelTable.zipWith (κ := κ) ActionStat.mk mctxVal.statesGenerated mctxVal.distinctStates)
    mctxVal.tovisitLen mctxVal.globalSeen.size
  return ⟨⟨resPar.val.toMainExec, resPar.val.toMainExec_eq_toMain.symm ▸ resPar.property.2⟩, by
    simpa [ParMainState.toMainExec] using hfin⟩

end Veil.ModelChecker.Concrete

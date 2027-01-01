module

public import Veil.Core.Tools.ModelChecker.Concrete.SearchContext
public import Veil.Util.List

public section

namespace Veil.ModelChecker.Concrete

variable {ρ σ κ σₕ : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ]
  [LabelTable κ T]
  {Log Queue : Type} [Membership σₕ Log] [MapShard σₕ (LogEntry σₕ κ) Log]
  [Membership (QueueItem σₕ σ) Queue] [SearchQueue (QueueItem σₕ σ) Queue]
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (params : SearchParameters ρ σ)

@[expose, inline]
def initialLogAndRepresentativesCoreSequential (i : Nat)
    (acc : (List (QueueItem σₕ σ)) × Std.HashMap σₕ (LogEntry σₕ κ)) (s : σ) :=
  let (a, l) := acc
  let x := fp.view s
  if l.contains x then (a, l) else (⟨x, s, 0⟩ :: a, l.insert x (.init i))

@[expose, inline]
def initialLogAndRepresentativesSequential (initialStates : List σ) :
    Nat × (List (QueueItem σₕ σ)) × Std.HashMap σₕ (LogEntry σₕ κ) :=
  Veil.List.foldlIdxWithLengthReturned
    (f := initialLogAndRepresentativesCoreSequential)
    (init := ([], ∅)) (final := Prod.mk) initialStates

theorem initialLogAndRepresentativesSequential_eq_dedupFold (initialStates : List σ) :
    initialLogAndRepresentativesSequential (κ := κ) initialStates =
      (initialStates.length,
        dedupFold (fun x : σ × Nat => fp.view x.1) (fun x => .init x.2)
          (fun x => (⟨fp.view x.1, x.1, 0⟩ : QueueItem σₕ σ)) initialStates.zipIdx) := by
  rw [initialLogAndRepresentativesSequential, Veil.List.foldlIdxWithLengthReturned_eq_foldlIdx,
    List.foldlIdx_eq_foldl_zipIdx] ; simp only [Nat.zero_add] ; rfl

/-- Sequential initialization keeps the initial-state indices only in the log. -/
@[expose] def SequentialSearchContext.initial : SequentialSearchContext σ κ σₕ T Log Queue :=
  let (len, reps, log) := initialLogAndRepresentativesSequential (κ := κ) sys.initStates
  ⟨BaseSearchContext.initial len, LabelTable.replicate (κ := κ) default,
    MapShard.insertMany (KeyShard.empty σₕ) log, SearchQueue.ofList reps⟩

theorem SequentialSearchContext.initial_invs :
  SequentialSearchContextInvariants sys params .none (SequentialSearchContext.initial (fp := fp) (Log := Log) (Queue := Queue) sys) ∧
    ∃ rep dep, (SequentialSearchContext.initial (fp := fp) (Log := Log) (Queue := Queue) sys).LogSound sys params rep dep := by
  have h : DedupFoldDescription
      (key := fun x : σ × Nat => fp.view x.1)
      (val := fun x => (LogEntry.init x.2 : LogEntry σₕ κ))
      (proj := fun x => (⟨fp.view x.1, x.1, 0⟩ : QueueItem σₕ σ))
      (lst := Prod.fst) (look := fun acc y => acc.2[y]?)
      sys.initStates.zipIdx (initialLogAndRepresentativesSequential (κ := κ) sys.initStates).2 := by
    rw [initialLogAndRepresentativesSequential_eq_dedupFold] ; apply dedupFold_description
  simp only [SequentialSearchContext.initial, BaseSearchContext.initial]
  generalize (initialLogAndRepresentativesSequential (κ := κ) (fp := fp) sys.initStates) = res at h ⊢
  rcases h with ⟨reps, h0, h1, h2, h3, h4⟩ ; rcases res with ⟨len, states, log⟩
  dsimp only at * ; subst h0 ; simp at h3 h4
  have h_get (x : σₕ) : MapShard.get? (MapShard.insertMany (KeyShard.empty σₕ) log : Log) x = log[x]? := by
    rw [MapShard.get?_insertMany, MapShard.get?_empty, Option.or_none]
  have mem_log (x : σₕ) : x ∈ (MapShard.insertMany (KeyShard.empty σₕ) log : Log) ↔ ∃ e, log[x]? = some e := by
    rw [MapShard.mem_iff_isSome_get? (β := LogEntry σₕ κ), h_get, Option.isSome_iff_exists]
  constructor ; on_goal 1=> constructor ; on_goal 1=> constructor
  all_goals (try simp [SequentialSearchContext.isStableClosed, SearchQueue.mem_ofList]) ; (try solve | intros ; grind)
  · intros ; subst_vars ; simp
    simp only [mem_log, h4]
    grind
  · intros s hin ; simp only [mem_log, h4]
    simp [List.mk_mem_zipIdx_iff_getElem?] at h2
    replace ⟨i, hi⟩ := List.getElem?_of_mem hin
    specialize h2 _ _ hi ; aesop
  · let rep (a : σₕ) := (log[a]?).bind fun
      | .init j => sys.initStates[j]?
      | .step .. => none
    exists rep, fun _ => 0 ; dsimp [rep]
    refine ⟨⟨by simp, by simp [TerminationSound]⟩, ?_, ?_⟩    -- nothing recorded yet
    on_goal 1=> dsimp only ; rw [funext h_get] ; constructor
    all_goals (try simp [SearchQueue.mem_ofList, Option.bind_eq_some_iff]) ; try grind
    · intros ; subst_vars ; simp [h4] ; grind

omit [MapShard σₕ (LogEntry σₕ κ) Log] in
theorem SequentialSearchContextInvariants.setCancelled
  {ctx : BaseSearchContext σ κ σₕ} {stats : T ActionStat} {log : Log}
  {sq : Queue}
  (h : SequentialSearchContextInvariants sys params .none ⟨ctx, stats, log, sq⟩) :
  SequentialSearchContextInvariants sys params .none ⟨{ ctx with finished := some (.earlyTermination .cancelled) }, stats, log, sq⟩ := by
  rcases h with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, h_q_emp, h_closed⟩
  constructor ; on_goal 1 => constructor
  all_goals dsimp only at * ; try solve | assumption | grind

omit [SearchQueue (QueueItem σₕ σ) Queue] in
theorem SequentialSearchContext.LogSound.setCancelled
  {ctx : BaseSearchContext σ κ σₕ} {stats : T ActionStat} {log : Log}
  {sq : Queue}
  {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h : SequentialSearchContext.LogSound sys params ⟨ctx, stats, log, sq⟩ rep dep) :
  SequentialSearchContext.LogSound sys params ⟨{ ctx with finished := some (.earlyTermination .cancelled) }, stats, log, sq⟩ rep dep := by
  rcases h with ⟨⟨hv, _⟩, hlog, hq⟩ ; exact ⟨⟨hv, by simp [TerminationSound]⟩, hlog, hq⟩

omit [MapShard σₕ (LogEntry σₕ κ) Log] in
/-- When finishing processing a state, we move from having that state `curr`
in transit to having no state in transit, provided that all successfully
reachable neighbors of `curr` in transit have been seen. -/
theorem SequentialSearchContextInvariants.finish_stateInTransit
  {sctx : SequentialSearchContext σ κ σₕ T Log Queue}
  {curr : σ}
  (sctx_invs : SequentialSearchContextInvariants sys params (.some curr) sctx)
  (h_neighbors_seen : ∀ l v, (l, ExecutionOutcome.success v) ∈ sys.tr th curr →
    (fp.view v) ∈ sctx.log) :
  SequentialSearchContextInvariants sys params .none sctx := by
  rcases sctx with ⟨ctx, stats, log, sq⟩ ; rcases sctx_invs with ⟨h1, h2, h3, h_closed⟩ ; dsimp only at *
  constructor <;> try assumption
  simp [SequentialSearchContext.isStableClosed] at h_closed ⊢
  intro ha hb u h_reachable hc hd l v hin
  by_cases heq : curr = u
  on_goal 2=> grind
  subst u ; eapply h_neighbors_seen ; assumption

omit [MapShard σₕ (LogEntry σₕ κ) Log] in
theorem SequentialSearchContext.bfs_completeness
  {sctx : SequentialSearchContext σ κ σₕ T Log Queue}
  (sctx_invs : SequentialSearchContextInvariants sys params .none sctx)
  (h_explore_all : sctx.base.finished = some (.exploredAllReachableStates))
  (h_view_inj : Function.InjectiveOn fp.view sys.reachable) :
  ∀ s : σ, sys.reachable s → (fp.view s) ∈ sctx.log := by
  rcases sctx with ⟨ctx, stats, log, sq⟩ ; rcases sctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, h_q_emp, h_closed⟩ ; dsimp only at *
  intro s h_reachable
  induction h_reachable with
  | init s h_s_in_initStates => grind   -- using the initial seen set
  | step u v h_u_reach h_transition ih =>
    -- The key is to apply `stable_closed`, but `grind` is too powerful
    simp [SearchQueue.isEmpty_iff] at h_q_emp ; grind

end Veil.ModelChecker.Concrete

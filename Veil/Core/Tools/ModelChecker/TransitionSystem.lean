module

public import Veil.Core.Tools.ModelChecker.ExecutionOutcome
public import Batteries.Data.List.Basic

@[expose] public section

namespace Veil

structure TransitionSystem (ρ : Type) (σ : Type) (l : outParam Type) where

/-- A relational transition system is parametrised by:
  - `ρ` - the type of the background theory (immutable state) it operates in
  - `σ` - the type of the state it operates on
  - `l` - the type of the transition labels (including the names of the
  transitions and the parameters they take)
  - `assumptions` - the set of acceptable background theories
  - `init` - the set of initial states, indexed by background theory they
  operate in
  - `tr` - the transition relation

A relational transition system might or might be executable, depending on
whether `assumptions`, `init`, and `tr` are decidable.
-/
@[grind]
structure RelationalTransitionSystem (ρ : Type) (σ : Type) (l : outParam Type) extends TransitionSystem ρ σ l where
  /-- The set of acceptable background theories -/
  assumptions : ρ → Prop
  /-- The set of initial states, indexed by background theory -/
  init : ρ → σ → Prop
  /-- The transition relation -/
  tr : ρ → σ → l → σ → Prop

attribute [grind] RelationalTransitionSystem.assumptions RelationalTransitionSystem.init RelationalTransitionSystem.tr

structure LawfulRelationalTransitionSystem (ρ : Type) (σ : Type) (l : outParam Type) extends RelationalTransitionSystem ρ σ l where
  /-- The initial states satisfy the assumptions -/
  initSatisfiesAssumptions : ∀ (th : ρ) (s : σ), init th s → assumptions th

namespace RelationalTransitionSystem

/-- A version of the transition relation that "hides" which particular
transition was taken. -/
@[grind]
def next (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (s s' : σ) : Prop :=
  ∃ label, sys.tr th s label s'

/-- Reachability relation, indexed by background theory -/
@[grind cases, grind intro]
inductive reachable (sys : RelationalTransitionSystem ρ σ l) (th : ρ) : σ → Prop where
  | init : ∀ (s : σ), sys.assumptions th → sys.init th s → sys.reachable th s
  | step : ∀ (s s' : σ), sys.reachable th s → sys.next th s s' → sys.reachable th s'

/-- Assumptions hold in all reachable states. -/
@[grind .]
theorem reachable_assumptions (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (s : σ) (h : reachable sys th s) : sys.assumptions th := by
  induction h with
  | init s has hinit => assumption
  | step s s' h2 hn ih => assumption

/-- Reachability is preserved under inclusion of transition systems. -/
@[grind .]
theorem reachable_inclusion (sys : RelationalTransitionSystem ρ σ l) (sys' : RelationalTransitionSystem ρ σ l)
  (hass_implies : ∀ (r : ρ), sys.assumptions r → sys'.assumptions r)
  (hinit_implies : ∀ (r : ρ) (st : σ), sys.init r st → sys'.init r st)
  (hnext_implies : ∀ (r : ρ) (st st' : σ), sys.next r st st' → sys'.next r st st') :
  ∀ (r : ρ) (st : σ), sys.reachable r st → sys'.reachable r st := by
  intro r st h
  induction h with
  | init s has hinit => apply reachable.init _ (hass_implies r has) (hinit_implies r s hinit)
  | step s s' h2 hn ih => apply reachable.step ; apply ih ; apply hnext_implies ; assumption

end RelationalTransitionSystem

/-- An enumerable transition system that tracks execution outcomes including
assertion failures. The `tr` function returns a set of labeled outcomes,
where each outcome can be a successful transition, an assertion failure,
or divergence.

Parameters:
- `ρ` - the type of the background theory (immutable state)
- `σ` - the type of the mutable state
- `ε` - the type of exceptions/assertion failure identifiers
- `l` - the type of transition labels
- `th` - the specific background theory this system operates under -/
structure EnumerableTransitionSystem
  (ρ : Type) (ρSet : outParam Type) [Std.Stream ρSet ρ]
  (σ : Type) (σSet : outParam Type) [Std.Stream σSet σ]
  (ε : Type)
  (l : outParam Type)
  (outcomeSet : Type) [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  (th : ρ)
  extends TransitionSystem ρ σ l where
  /-- The (enumerable) set of initial states -/
  initStates : σSet
  /-- The (enumerable) set of transition labels and execution outcomes.
  Each outcome may be a successful post-state, an assertion failure, or divergence. -/
  tr : ρ → σ → outcomeSet

attribute [grind] EnumerableTransitionSystem.initStates EnumerableTransitionSystem.tr

namespace EnumerableTransitionSystem

/-- Extract only successful transitions (ignoring assertion failures and divergence). -/
@[grind]
def next
  [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  [Membership (l × ExecutionOutcome ε σ) outcomeSet]
  (sys : EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th) (s s' : σ) : Prop :=
  ∃ label, (label, ExecutionOutcome.success s') ∈ sys.tr th s

@[grind]
def toRelational
  [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  [Membership ρ ρSet] [Membership σ σSet] [Membership (l × ExecutionOutcome ε σ) outcomeSet]
  (sys : EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th) :
  RelationalTransitionSystem ρ σ l
where
  assumptions := fun th' => th' = th
  init := fun _ st => st ∈ sys.initStates
  tr := fun th st label st' => (label, ExecutionOutcome.success st') ∈ sys.tr th st


/-- Reachability relation, indexed by background theory.
Only considers successful transitions (assertion failures don't lead to new reachable states). -/
@[grind]
inductive reachable
  [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  [Membership ρ ρSet] [Membership σ σSet] [Membership (l × ExecutionOutcome ε σ) outcomeSet]
  (sys : EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th)
  : σ → Prop
where
  | init : ∀ (s : σ), s ∈ sys.initStates → sys.reachable s
  | step : ∀ (s s' : σ), sys.reachable s → sys.next s s' → sys.reachable s'

theorem reachable_equiv_relational
  [Std.Stream ρSet ρ] [Std.Stream σSet σ] [Std.Stream outcomeSet (l × ExecutionOutcome ε σ)]
  [Membership ρ ρSet] [Membership σ σSet] [Membership (l × ExecutionOutcome ε σ) outcomeSet]
  (sys : EnumerableTransitionSystem ρ ρSet σ σSet ε l outcomeSet th)
  :
  sys.reachable s ↔ (sys.toRelational.reachable th s) := by
  constructor
  · intro h
    induction h with
    | init s hinit =>
      exact RelationalTransitionSystem.reachable.init s rfl hinit
    | step s s' _ hnext ih =>
      exact RelationalTransitionSystem.reachable.step s s' ih hnext
  · intro h
    induction h with
    | init s _ hinit =>
      exact reachable.init s hinit
    | step s s' _ hnext ih =>
      exact reachable.step s s' ih hnext

end EnumerableTransitionSystem

private theorem foldlIdx_const_idx {α β : Type} (f : α → β → α) (l : List β) (init : α) (start : Nat) :
    l.foldlIdx (fun _ a b => f a b) init start = l.foldl f init := by
  induction l generalizing init start with
  | nil => rfl
  | cons x xs ih => exact ih (f init x) (start + 1)

/-- A streaming transition consumer for an `EnumerableTransitionSystem` whose outcomes are
`Transitions l ε σ`. Calling `foldTr` streams each successful transition `(idx, label, postState)`
and each assertion failure directly into accumulators without allocating intermediate
`Transitions` lists (`List (l × σ)`), certified equivalent to `sys.tr` by `foldTr_eq`. -/
structure TransitionFolder {ρ σ ε l : Type} {th₀ : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε l (Transitions l ε σ) th₀) where
  /-- Fold over all transitions from `(th, st)`, invoking `onSuccess` with the 0-based success
  index, label, and post-state in `(sys.tr th st).successes` order, and `onFailure` on each
  assertion failure in `(sys.tr th st).failures` order. Returns `(numSuccesses, accS, accF)`. -/
  foldTr : {α β : Type} → (th : ρ) → (st : σ) →
    (initS : α) → (onSuccess : Nat → α → l → σ → α) →
    (initF : β) → (onFailure : β → FailedTransition l ε σ → β) →
    Nat × α × β
  /-- Exact equivalence between streaming `foldTr` and folding over `sys.tr`. -/
  foldTr_eq : ∀ {α β : Type} (th : ρ) (st : σ)
    (initS : α) (onSuccess : Nat → α → l → σ → α)
    (initF : β) (onFailure : β → FailedTransition l ε σ → β),
    foldTr th st initS onSuccess initF onFailure =
      ((sys.tr th st).successes.length,
       (sys.tr th st).successes.foldlIdx (fun i a (lbl, s') => onSuccess i a lbl s') initS,
       (sys.tr th st).failures.foldl onFailure initF)

namespace TransitionFolder

/-- Default streaming folder that delegates to `sys.tr`, used when no specialized streaming
folder is provided. -/
@[inline]
def ofTr {ρ σ ε l : Type} {th₀ : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε l (Transitions l ε σ) th₀) :
    TransitionFolder sys where
  foldTr th st initS onSuccess initF onFailure :=
    let ts := sys.tr th st
    (ts.successes.length,
     ts.successes.foldlIdx (fun i a (lbl, s') => onSuccess i a lbl s') initS,
     ts.failures.foldl onFailure initF)
  foldTr_eq _ _ _ _ _ _ := rfl

/-- Stream only the successful `(label, postState)` transitions from `(th, st)` without
allocating intermediate lists. -/
@[inline]
def foldSucc {ρ σ ε l α : Type} {th₀ : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε l (Transitions l ε σ) th₀}
    (folder : TransitionFolder sys) (th : ρ) (st : σ) (init : α) (f : α → l → σ → α) : α :=
  (folder.foldTr th st init (fun _ a lbl s' => f a lbl s') () (fun _ _ => ())).2.1

theorem foldSucc_eq {ρ σ ε l α : Type} {th₀ : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε l (Transitions l ε σ) th₀}
    (folder : TransitionFolder sys) (th : ρ) (st : σ) (init : α) (f : α → l → σ → α) :
    folder.foldSucc th st init f =
      (sys.tr th st).successes.foldl (fun a (lbl, s') => f a lbl s') init := by
  simp only [foldSucc, folder.foldTr_eq]
  exact foldlIdx_const_idx (fun a (lbl, s') => f a lbl s') (sys.tr th st).successes init 0

/-- Lightweight view of successful transitions from `(th, st)` enabling `for (lbl, st') in ... do`
iteration in `Id`, backed directly by `foldSucc`. -/
structure Successors {ρ σ ε l : Type} {th₀ : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε l (Transitions l ε σ) th₀}
    (folder : TransitionFolder sys) (th : ρ) (st : σ) where

/-- Create a `ForIn`-iterable streaming view of the successful transitions from `(th, st)`. -/
@[inline]
def successors {ρ σ ε l : Type} {th₀ : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε l (Transitions l ε σ) th₀}
    (folder : TransitionFolder sys) (th : ρ) (st : σ) :
    Successors folder th st := ⟨⟩

instance {ρ σ ε l : Type} {th₀ : ρ}
    {sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε l (Transitions l ε σ) th₀}
    {folder : TransitionFolder sys} {th : ρ} {st : σ} :
    ForIn Id (Successors folder th st) (l × σ) where
  forIn _ init f :=
    match folder.foldSucc th st (ForInStep.yield init) fun step lbl s' =>
      match step with
      | .done b => .done b
      | .yield b => f (lbl, s') b
    with
    | .done b | .yield b => b

end TransitionFolder

end Veil

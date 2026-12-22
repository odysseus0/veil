module

public import Veil.Core.Tools.ModelChecker.TransitionSystem
public import Veil.Core.Tools.ModelChecker.Packed.Engine

/-!
# End-to-End Soundness & Refinement Theorem for Packed BFS (`PackedK`, all `K ≥ 1`)

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms (`propext`, `Classical.choice`, `Quot.sound`).
Connects `runPackedKSeq` directly to Veil's `RelationalTransitionSystem.reachable` via forward
simulation (`PackedKRefinement`) and the kernel-checked BFS invariant theorem `runPackedKSeq_sound`.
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

end Veil.ModelChecker.Packed

module

public import Veil.Core.Tools.ModelChecker.TransitionSystem
public import Veil.Core.Tools.ModelChecker.Packed.Engine

/-!
# Isabelle-Style Data Refinement & Simulation Theorems for Packed BFS

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms (`propext`, `Classical.choice`, `Quot.sound`).
Connects any `Packed1Model` (`K = 1`) or `PackedKModel` (arbitrary `K ≥ 2`) to Veil's
`RelationalTransitionSystem.reachable` via a forward simulation (`encode`, `init_ok`, `step_ok`, `inv_ok`).
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-! ## `Packed1` Forward Simulation -/

/-- Reachability of the packed 1-word transition system. -/
inductive Packed1.reachable {Ctx : Type} [Packed1Model Ctx] (ctx : Ctx) : UInt64 → Prop where
  | init {w : UInt64} :
      w ∈ (Packed1Model.initStates ctx).toList →
      Packed1.reachable ctx w
  | step {w w' : UInt64} :
      Packed1.reachable ctx w →
      w' ∈ (Packed1Model.expand (fun acc x => acc.push x) ctx w #[]).toList →
      Packed1.reachable ctx w'

/-- Forward simulation witness from a Veil `RelationalTransitionSystem` to a `Packed1Model`. -/
structure Packed1Refinement {ρ σ l Ctx : Type} [Packed1Model Ctx]
    (sys : Veil.RelationalTransitionSystem ρ σ l) (th : ρ) (ctx : Ctx) (inv : σ → Prop) where
  encode  : σ → UInt64
  init_ok : ∀ s, sys.init th s → encode s ∈ (Packed1Model.initStates ctx).toList
  step_ok : ∀ s s', sys.next th s s' →
    encode s' ∈ (Packed1Model.expand (fun acc x => acc.push x) ctx (encode s) #[]).toList
  inv_ok  : ∀ s, Packed1Model.checkInv ctx (encode s) = true → inv s

/-- Every reachable abstract state encodes to a reachable packed `UInt64` state. -/
theorem Packed1Refinement.reachable_sound {ρ σ l Ctx : Type} [Packed1Model Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : Packed1Refinement sys th ctx inv) :
    ∀ s, sys.reachable th s → Packed1.reachable ctx (ref.encode s) := by
  intro s hreach
  induction hreach with
  | init s _ hinit => exact Packed1.reachable.init (ref.init_ok s hinit)
  | step s s' _ hnext ih => exact Packed1.reachable.step ih (ref.step_ok s s' hnext)

/-- Safety transfer: if all reachable packed states satisfy `checkInv`, then all reachable
    abstract Veil states satisfy `inv`. -/
theorem Packed1Refinement.safety_of_packed {ρ σ l Ctx : Type} [Packed1Model Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : Packed1Refinement sys th ctx inv)
    (hpacked : ∀ w, Packed1.reachable ctx w → Packed1Model.checkInv ctx w = true) :
    ∀ s, sys.reachable th s → inv s := by
  intro s hreach
  exact ref.inv_ok s (hpacked (ref.encode s) (ref.reachable_sound s hreach))

/-! ## `PackedK` (Arbitrary `K ≥ 2`) Forward Simulation -/

/-- Reachability of the packed `K`-word transition system. -/
inductive PackedK.reachable {Ctx : Type} [PackedKModel Ctx] (ctx : Ctx) : PackedK → Prop where
  | init {p : PackedK} :
      p ∈ (PackedKModel.initStates ctx).toList →
      PackedK.reachable ctx p
  | step {p p' : PackedK} :
      PackedK.reachable ctx p →
      p' ∈ (PackedKModel.expand (fun acc x => acc.push x) ctx p #[]).toList →
      PackedK.reachable ctx p'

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

/-- Safety transfer for arbitrary `K`-word packed models. -/
theorem PackedKRefinement.safety_of_packed {ρ σ l Ctx : Type} [PackedKModel Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : PackedKRefinement sys th ctx inv)
    (hpacked : ∀ p, PackedK.reachable ctx p → PackedKModel.checkInv ctx p = true) :
    ∀ s, sys.reachable th s → inv s := by
  intro s hreach
  exact ref.inv_ok s (hpacked (ref.encode s) (ref.reachable_sound s hreach))

end Veil.ModelChecker.Packed

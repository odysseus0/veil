module

public import Veil.Core.Tools.ModelChecker.TransitionSystem
public import Veil.Core.Tools.ModelChecker.Packed.Engine

/-!
# Isabelle-Style Data Refinement & Simulation Theorems for Packed BFS

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms (`propext`, `Classical.choice`, `Quot.sound`).
Connects any `Packed1Model` or `Packed2Model` to Veil's `RelationalTransitionSystem.reachable`
via a forward simulation (`encode`, `init_ok`, `step_ok`, `inv_ok`).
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

/-! ## `Packed2` Forward Simulation -/

/-- Reachability of the packed 2-word transition system. -/
inductive Packed2.reachable {Ctx : Type} [Packed2Model Ctx] (ctx : Ctx) : Packed2 → Prop where
  | init {w : Packed2} :
      w ∈ (Packed2Model.initStates ctx).toList →
      Packed2.reachable ctx w
  | step {w w' : Packed2} :
      Packed2.reachable ctx w →
      w' ∈ (Packed2Model.expand (fun acc a b => acc.push ⟨a, b⟩) ctx w.w0 w.w1 #[]).toList →
      Packed2.reachable ctx w'

/-- Forward simulation witness from a Veil `RelationalTransitionSystem` to a `Packed2Model`. -/
structure Packed2Refinement {ρ σ l Ctx : Type} [Packed2Model Ctx]
    (sys : Veil.RelationalTransitionSystem ρ σ l) (th : ρ) (ctx : Ctx) (inv : σ → Prop) where
  encode  : σ → Packed2
  init_ok : ∀ s, sys.init th s → encode s ∈ (Packed2Model.initStates ctx).toList
  step_ok : ∀ s s', sys.next th s s' →
    encode s' ∈ (Packed2Model.expand (fun acc a b => acc.push ⟨a, b⟩) ctx (encode s).w0 (encode s).w1 #[]).toList
  inv_ok  : ∀ s, Packed2Model.checkInv ctx (encode s).w0 (encode s).w1 = true → inv s

/-- Every reachable abstract state encodes to a reachable packed 2-word state. -/
theorem Packed2Refinement.reachable_sound {ρ σ l Ctx : Type} [Packed2Model Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : Packed2Refinement sys th ctx inv) :
    ∀ s, sys.reachable th s → Packed2.reachable ctx (ref.encode s) := by
  intro s hreach
  induction hreach with
  | init s _ hinit => exact Packed2.reachable.init (ref.init_ok s hinit)
  | step s s' _ hnext ih => exact Packed2.reachable.step ih (ref.step_ok s s' hnext)

/-- Safety transfer for 2-word packed models. -/
theorem Packed2Refinement.safety_of_packed {ρ σ l Ctx : Type} [Packed2Model Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : Packed2Refinement sys th ctx inv)
    (hpacked : ∀ w, Packed2.reachable ctx w → Packed2Model.checkInv ctx w.w0 w.w1 = true) :
    ∀ s, sys.reachable th s → inv s := by
  intro s hreach
  exact ref.inv_ok s (hpacked (ref.encode s) (ref.reachable_sound s hreach))

/-! ## `Packed4` Forward Simulation -/

/-- Reachability of the packed 4-word transition system. -/
inductive Packed4.reachable {Ctx : Type} [Packed4Model Ctx] (ctx : Ctx) : Packed4 → Prop where
  | init {w : Packed4} :
      w ∈ (Packed4Model.initStates ctx).toList →
      Packed4.reachable ctx w
  | step {w w' : Packed4} :
      Packed4.reachable ctx w →
      w' ∈ (Packed4Model.expand (fun acc a b c d => acc.push ⟨a, b, c, d⟩) ctx w.w0 w.w1 w.w2 w.w3 #[]).toList →
      Packed4.reachable ctx w'

/-- Forward simulation witness from a Veil `RelationalTransitionSystem` to a `Packed4Model`. -/
structure Packed4Refinement {ρ σ l Ctx : Type} [Packed4Model Ctx]
    (sys : Veil.RelationalTransitionSystem ρ σ l) (th : ρ) (ctx : Ctx) (inv : σ → Prop) where
  encode  : σ → Packed4
  init_ok : ∀ s, sys.init th s → encode s ∈ (Packed4Model.initStates ctx).toList
  step_ok : ∀ s s', sys.next th s s' →
    encode s' ∈ (Packed4Model.expand (fun acc a b c d => acc.push ⟨a, b, c, d⟩) ctx
      (encode s).w0 (encode s).w1 (encode s).w2 (encode s).w3 #[]).toList
  inv_ok  : ∀ s, Packed4Model.checkInv ctx (encode s).w0 (encode s).w1 (encode s).w2 (encode s).w3 = true → inv s

/-- Every reachable abstract state encodes to a reachable packed 4-word state. -/
theorem Packed4Refinement.reachable_sound {ρ σ l Ctx : Type} [Packed4Model Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : Packed4Refinement sys th ctx inv) :
    ∀ s, sys.reachable th s → Packed4.reachable ctx (ref.encode s) := by
  intro s hreach
  induction hreach with
  | init s _ hinit => exact Packed4.reachable.init (ref.init_ok s hinit)
  | step s s' _ hnext ih => exact Packed4.reachable.step ih (ref.step_ok s s' hnext)

/-- Safety transfer for 4-word packed models. -/
theorem Packed4Refinement.safety_of_packed {ρ σ l Ctx : Type} [Packed4Model Ctx]
    {sys : Veil.RelationalTransitionSystem ρ σ l} {th : ρ} {ctx : Ctx} {inv : σ → Prop}
    (ref : Packed4Refinement sys th ctx inv)
    (hpacked : ∀ w, Packed4.reachable ctx w → Packed4Model.checkInv ctx w.w0 w.w1 w.w2 w.w3 = true) :
    ∀ s, sys.reachable th s → inv s := by
  intro s hreach
  exact ref.inv_ok s (hpacked (ref.encode s) (ref.reachable_sound s hreach))

end Veil.ModelChecker.Packed

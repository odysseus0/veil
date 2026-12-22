module

public import Veil.Frontend.DSL.State.Interface
public meta import Veil.Frontend.DSL.Infra.Simp

/-!
# Whole-State Access Abstraction (`StateAccess` & `LawfulStateAccess`)

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms.
Lifts Veil's per-field `FieldRepresentation` / `LawfulFieldRepresentation` abstraction
to a whole-state typeclass so that the same Veil action/invariant definition can be
instantiated both on Veil's standard `structure State (χ)` (definitionally equal to
`FieldRepresentation.get` / `setSingle`, preserving all existing WP/VC proofs) and on
unboxed packed state representations (`Packed1 = UInt64`, `PackedK` for arbitrary `K ≥ 2`)
with zero `MetaM` expression rewriting and a single parametric refinement theorem
proved once for all models and actions.
-/

@[expose] public section

namespace Veil

/-- Whole-state read/write interface indexed by a module's `State.Label`. -/
class StateAccess {Label : Type} (Dom : Label → List Type) (Cod : Label → Type) (σ : Type) where
  /-- Read the logical value of field `f` from state `s`. -/
  getField : (f : Label) → σ → CanonicalField (Dom f) (Cod f)
  /-- Update field `f` in state `s` at every entry matching `fa`. -/
  setField : (f : Label) → FieldUpdatePat (Dom f) → CanonicalField (Dom f) (Cod f) → σ → σ

attribute [wpSimp, actSimp, nextSimp, invSimp] StateAccess.getField StateAccess.setField

/-- Functional correctness laws for a whole-state representation `σ`, matching
    `LawfulFieldRepresentation.get_setSingle` verbatim. -/
class LawfulStateAccess {Label : Type} [DecidableEq Label]
    (Dom : Label → List Type) (Cod : Label → Type) (σ : Type)
    [inst : StateAccess Dom Cod σ] where
  getField_setField_same :
    ∀ (f : Label) (dec : IteratedProd ((Dom f).map DecidableEq))
      (fa : FieldUpdatePat (Dom f)) (v : CanonicalField (Dom f) (Cod f)) (s : σ),
      inst.getField f (inst.setField f fa v s) = (inst.getField f s).set dec fa v
  getField_setField_other :
    ∀ (f g : Label), f ≠ g →
      ∀ (fa : FieldUpdatePat (Dom f)) (v : CanonicalField (Dom f) (Cod f)) (s : σ),
      inst.getField g (inst.setField f fa v s) = inst.getField g s

namespace StateAccess

/-- CoqEAL-style observational equivalence relation between any two state representations
    `σ₁` and `σ₂` (e.g., Veil's `State FieldConcreteType` and unboxed `Packed1`/`PackedK`). -/
def Rel {Label : Type} (Dom : Label → List Type) (Cod : Label → Type) {σ₁ σ₂ : Type}
    [i₁ : StateAccess Dom Cod σ₁] [i₂ : StateAccess Dom Cod σ₂]
    (s₁ : σ₁) (s₂ : σ₂) : Prop :=
  ∀ f : Label, i₁.getField f s₁ = i₂.getField f s₂

/-- Any `setField` update preserves observational equivalence `Rel` between ANY two
    lawful whole-state representations — proved once for all Veil models and actions. -/
theorem setField_preserves_rel {Label : Type} [DecidableEq Label]
    {Dom : Label → List Type} {Cod : Label → Type} {σ₁ σ₂ : Type}
    [i₁ : StateAccess Dom Cod σ₁] [LawfulStateAccess Dom Cod σ₁]
    [i₂ : StateAccess Dom Cod σ₂] [LawfulStateAccess Dom Cod σ₂]
    {s₁ : σ₁} {s₂ : σ₂} (hrel : Rel Dom Cod s₁ s₂)
    (f : Label) (dec : IteratedProd ((Dom f).map DecidableEq))
    (fa : FieldUpdatePat (Dom f)) (v : CanonicalField (Dom f) (Cod f)) :
    Rel Dom Cod (i₁.setField f fa v s₁) (i₂.setField f fa v s₂) := by
  intro g
  by_cases hfg : f = g
  · subst hfg
    rw [LawfulStateAccess.getField_setField_same f dec,
        LawfulStateAccess.getField_setField_same f dec, hrel f]
  · rw [LawfulStateAccess.getField_setField_other f g hfg,
        LawfulStateAccess.getField_setField_other f g hfg, hrel g]

end StateAccess

end Veil

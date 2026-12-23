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
unboxed packed state representations (`PackedK`, arbitrary `K ≥ 1`)
with per-model kernel-checked `LawfulStateAccess` instances.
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
class LawfulStateAccess {Label : Type}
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

end Veil

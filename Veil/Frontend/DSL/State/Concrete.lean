module

public import Std
public meta import Veil.Util.Tactics
public import Veil.Frontend.DSL.State.Interface
public import Veil.Frontend.DSL.State.BitVecAsFinset
public meta import Veil.Frontend.DSL.Module.Names

@[expose] public section

namespace Veil

open scoped Veil.TermReduce

/-! ## Utilities -/

abbrev Nat.bitLength (n : Nat) : Nat := Nat.log2 (n - 1) + 1

theorem Nat.bitLength_range {n : Nat} : n ≤ 2 ^ (Nat.bitLength n) :=
  if h : n = 0
  then (by subst n ; decide)
  else if h' : n = 1
    then (by subst n ; decide)
    else (by
      unfold Nat.bitLength
      rw [← Nat.log2_two_mul]
      on_goal 2=> omega
      set k := (2 * (n - 1)).log2
      have hh := @Nat.log2_eq_iff (2 * (n - 1)) k (by omega) |>.mp rfl |>.right
      simp [Nat.pow_succ] at hh ; rw [Nat.mul_comm, Nat.mul_lt_mul_right] at hh
      on_goal 2=> decide
      omega
    )

abbrev Fin.minCast (m : Nat) (h : m ≠ 0) (i : Fin n) : Fin m :=
  ⟨Nat.min i.val (m - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_one_lt h)⟩

theorem BitVec.shiftLeft_then_ushiftRight_eq (n : BitVec w) (m : Nat) :
  w + m ≤ w' →
  ((BitVec.setWidth w' n) <<< m) >>> m = BitVec.setWidth w' n := by
  intro h ; ext ; simp ; grind

theorem BitVec.xor_getself_iff {x y : BitVec w} :
  x ^^^ y = x ↔ y = BitVec.zero w := by
  constructor
  · intro h ; rewrite (occs := .neg [1]) [← @BitVec.xor_zero _ x] at h
    rw [BitVec.xor_right_inj] at h ; exact h
  · intro h ; subst y ; simp

/-! ## Total Maps -/

section FinmapLike

class FinmapLike (α : outParam (Type u)) (β : outParam (Type v)) (γ : Type w) where
  get : γ → α → β
  insert : α → β → γ → γ

class LawfulFinmapLike /- (α : outParam (Type u)) (β : outParam (Type v)) -/ (γ : Type w)
  [inst : FinmapLike α β γ] [DecidableEq α] where
  insert_get : ∀ (a a' : α) (b : β) (mp : γ),
    inst.get (inst.insert a b mp) a' = if a = a' then b else inst.get mp a'

def ArrayAsFinmap (α : Type u) [inst : FinEncodable α] (β : Type v) : Type v :=
  { arr : Array β // inst.card = arr.size }

def ArrayAsFinset (α : Type u) [inst : FinEncodable α] : Type :=
  { arr : Array Bool // inst.card = arr.size }

veil_derive_wrapper_instances ArrayAsFinmap
veil_derive_wrapper_instances ArrayAsFinset

@[ext] theorem ArrayAsFinmap.ext [FinEncodable α] {a b : ArrayAsFinmap α β} (h : a.val = b.val) :
    a = b := Subtype.ext h

@[ext] theorem ArrayAsFinset.ext [FinEncodable α] {a b : ArrayAsFinset α} (h : a.val = b.val) :
    a = b := Subtype.ext h

instance [inst : FinEncodable α] [Inhabited β] : Inhabited (ArrayAsFinmap α β) :=
  ⟨⟨Array.replicate inst.card default, Eq.symm Array.size_replicate⟩⟩

instance [inst : FinEncodable α] : Inhabited (ArrayAsFinset α) :=
  ⟨⟨Array.replicate inst.card false, Eq.symm Array.size_replicate⟩⟩

instance [inst : FinEncodable α] : Membership α (ArrayAsFinset α) where
  mem b a := b.val[(inst.equiv a).val]'(b.property ▸ (inst.equiv a).isLt)

end FinmapLike

section ConcreteUpdates

/-- A wrapper around `CanonicalField` to indicate that this field is used
as part of a hybrid finset-like representation. It might have special
`BEq` and `Hashable` instances. -/
structure CanonicalFieldWrapper (FieldDomain : List Type) (FieldCodomain : Type) where
  inner : CanonicalField FieldDomain FieldCodomain

inductive HybridFieldType (α : Type u) (FieldDomain : List Type) (FieldCodomain : Type) where
  | canonical (cf : CanonicalFieldWrapper FieldDomain FieldCodomain)
  | concrete (fc : α)

-- TODO make these into deriving handlers
instance [BEq (CanonicalFieldWrapper FieldDomain FieldCodomain)] [BEq α] :
  BEq (HybridFieldType α FieldDomain FieldCodomain) where
  beq
    | HybridFieldType.canonical cf1, HybridFieldType.canonical cf2 =>
      cf1 == cf2
    | HybridFieldType.concrete fc1, HybridFieldType.concrete fc2 =>
      fc1 == fc2
    | _, _ => false

instance [Hashable (CanonicalFieldWrapper FieldDomain FieldCodomain)] [Hashable α] :
  Hashable (HybridFieldType α FieldDomain FieldCodomain) where
  hash
    | HybridFieldType.canonical cf => mixHash 17 (hash cf)
    | HybridFieldType.concrete fc => mixHash 19 (hash fc)

instance [Lean.ToJson (CanonicalFieldWrapper FieldDomain FieldCodomain)] [Lean.ToJson α] :
  Lean.ToJson (HybridFieldType α FieldDomain FieldCodomain) where
  toJson
    | HybridFieldType.canonical cf => Lean.ToJson.toJson cf
    | HybridFieldType.concrete fc => Lean.ToJson.toJson fc

instance [Veil.Display (CanonicalFieldWrapper FieldDomain FieldCodomain)] [Veil.Display α] :
  Veil.Display (HybridFieldType α FieldDomain FieldCodomain) where
  display
    | HybridFieldType.canonical cf => Veil.Display.display cf
    | HybridFieldType.concrete fc => Veil.Display.display fc

instance [Repr (CanonicalFieldWrapper FieldDomain FieldCodomain)] [Repr α] :
  Repr (HybridFieldType α FieldDomain FieldCodomain) where
  reprPrec
    | HybridFieldType.canonical cf, prec => Repr.reprPrec cf prec
    | HybridFieldType.concrete fc, prec => Repr.reprPrec fc prec

-- For `Inhabited`, only provide for the `concrete` case
instance [Inhabited α] : Inhabited (HybridFieldType α FieldDomain FieldCodomain) :=
  ⟨HybridFieldType.concrete default⟩

section FinmapLikeUpdates

variable {FieldDomain : List Type} {FieldCodomain : Type}
  [instd : DecidableEq α]
  [inst : FinmapLike α FieldCodomain γ]
  [instl : LawfulFinmapLike γ]
  (equiv : IteratedProd FieldDomain ≃ α)
  (instfin : IteratedProd (FieldDomain.map Enumeration))

def FieldRepresentation.FinmapLike.get (fc : γ) : CanonicalField FieldDomain FieldCodomain :=
  IteratedArrow.curry (inst.get fc ∘ equiv)

def FieldRepresentation.FinmapLike.setSingle'Core
  (v : CanonicalField FieldDomain FieldCodomain) (fc : γ)
  (footprint : IteratedProd (FieldDomain.map (fun {ty} => Unit → List ty))) :=
  let vv := v.uncurry
  IteratedProd.foldMap fc (IteratedArrow.curry fun arg fc' =>
    inst.insert (equiv arg) (vv arg) fc') footprint

def FieldRepresentation.FinmapLike.setSingle'
  (fa : FieldUpdatePat FieldDomain)
  (v : CanonicalField FieldDomain FieldCodomain) (fc : γ) :=
  delta% FieldRepresentation.FinmapLike.setSingle'Core equiv v fc (fa.footprintRaw instfin)

@[instance_reducible]
def instFinmapLikeAsFieldRep : FieldRepresentation FieldDomain FieldCodomain γ where
  get := delta% FieldRepresentation.FinmapLike.get equiv
  setSingle := FieldRepresentation.FinmapLike.setSingle' equiv instfin

theorem FieldRepresentation.FinmapLike.get_set_for_validFootprint
  (dec : IteratedProd (List.map DecidableEq FieldDomain)) (fc : γ)
  (fa : FieldUpdatePat FieldDomain) (v : CanonicalField FieldDomain FieldCodomain)
  (footprint : _) (h : fa.validFootprint footprint) :
  get equiv (setSingle'Core equiv v fc footprint) =
    CanonicalField.set dec (get equiv fc) fa v := by classical
  simp +unfoldPartialApp [get, setSingle'Core, CanonicalField.set,
    IteratedProd.foldMap_eq_cartesianProduct, IteratedArrow.uncurry_curry,
    Function.comp]
  simp [← (FieldUpdatePat.footprint_match_iff_when_valid dec h)]
  congr 1 ; ext args
  -- `foldr` is more convenient for induction here
  rw [List.foldl_eq_foldr_reverse]
  conv => enter [2, 1] ; rw [← List.mem_reverse]
  generalize footprint.cartesianProduct.reverse = prods
  generalize (v.uncurry) = vv
  induction prods with
  | nil => simp
  | cons p prods ih => simp [instl.insert_get] ; grind

instance instFinmapLikeLawfulFieldRep : LawfulFieldRepresentation FieldDomain FieldCodomain γ
    -- TODO this is awkward; synthesis fails here
    (instFinmapLikeAsFieldRep equiv instfin) where
  get_setSingle := by
    introv
    apply FieldRepresentation.FinmapLike.get_set_for_validFootprint
    apply FieldUpdatePat.footprintRaw_valid

end FinmapLikeUpdates

namespace NotNecessarilyFinmapLikeUpdates

variable {FieldDomain : List Type} {FieldCodomain : Type}
  [instd : DecidableEq α]
  [inst : FinmapLike α FieldCodomain γ]
  [instl : LawfulFinmapLike γ]
  (equiv : IteratedProd FieldDomain ≃ α)
  (instfin : IteratedProd (FieldDomain.map (OptionalTC ∘ Enumeration)))
  (instdeceq : IteratedProd (FieldDomain.map DecidableEq))

abbrev HybridFinmapLike (γ) (FieldDomain : List Type) (FieldCodomain : Type) :=
  HybridFieldType γ FieldDomain FieldCodomain

def HybridFinmapLike.get : HybridFinmapLike γ FieldDomain FieldCodomain → CanonicalField FieldDomain FieldCodomain
  | .canonical cf => cf.inner
  | .concrete fc => delta% FieldRepresentation.FinmapLike.get equiv fc

def HybridFinmapLike.setSingle
  (fa : FieldUpdatePat FieldDomain)
  (v : CanonicalField FieldDomain FieldCodomain) (fc : HybridFinmapLike γ FieldDomain FieldCodomain)
  : HybridFinmapLike γ FieldDomain FieldCodomain :=
  match fc with
  | .canonical cf => .canonical <| CanonicalFieldWrapper.mk <| CanonicalField.set instdeceq cf.inner fa v
  | .concrete fc' =>
    match fa.footprintRestricted instfin with
    | none => .canonical <| CanonicalFieldWrapper.mk <|
      CanonicalField.set instdeceq (FieldRepresentation.FinmapLike.get equiv fc') fa v
    | some footprint => .concrete <|
      FieldRepresentation.FinmapLike.setSingle'Core equiv v fc' footprint

@[instance_reducible]
def instHybridFinmapLikeAsFieldRep : FieldRepresentation FieldDomain FieldCodomain
  (HybridFinmapLike γ FieldDomain FieldCodomain) where
  get := HybridFinmapLike.get equiv
  setSingle := HybridFinmapLike.setSingle equiv instfin instdeceq

instance instHybridFinmapLikeLawfulFieldRep : LawfulFieldRepresentation FieldDomain FieldCodomain
    (HybridFinmapLike γ FieldDomain FieldCodomain)
    -- TODO this is awkward; synthesis fails here
    (instHybridFinmapLikeAsFieldRep equiv instfin instdeceq) where
  get_setSingle := by open Classical in
    introv
    simp +unfoldPartialApp +instances [instHybridFinmapLikeAsFieldRep,
      FieldRepresentation.setSingle, HybridFinmapLike.setSingle,
      HybridFinmapLike.get]
    rcases fc with cf | fc <;> dsimp only
    · congr ; apply IteratedProd.map_DecidableEq_eq
    · rcases h : FieldUpdatePat.footprintRestricted instfin fa with _ | footprint <;> dsimp only
      · congr ; apply IteratedProd.map_DecidableEq_eq
      · apply FieldRepresentation.FinmapLike.get_set_for_validFootprint
        apply FieldUpdatePat.footprintRestricted_valid
        apply h

end NotNecessarilyFinmapLikeUpdates

end ConcreteUpdates

section ConcreteInstances

-- `BitVecAsFinset` itself is defined in `BitVecAsFinset.lean`.
instance [FinEncodable α] : FinmapLike α Bool (BitVecAsFinset α) where
  get mp a := mp.bits.getLsbInline (FinEncodable.equiv a).val  -- not `mp.bits[_]`, see `getLsbInline`
  insert a b mp := if b then mp.insert a else mp.erase a

instance [BEq α] [Hashable α] : FinmapLike α Bool (Std.HashSet α) where
  get mp a := mp.contains a
  insert a b mp := if b then mp.insert a else mp.erase a

instance {cmp : α → α → Ordering} : FinmapLike α Bool (Std.TreeSet α cmp) where
  get mp a := mp.contains a
  insert a b mp := if b then mp.insert a else mp.erase a

instance {cmp : α → α → Ordering} [Std.TransCmp cmp] : FinmapLike α Bool (Std.ExtTreeSet α cmp) where
  get mp a := mp.contains a
  insert a b mp := if b then mp.insert a else mp.erase a

instance [FinEncodable α] [DecidableEq α] : LawfulFinmapLike (BitVecAsFinset α) where
  insert_get a a' b mp := by
    simp only [FinmapLike.get, FinmapLike.insert, BitVec.getLsbInline_eq_getLsbD]
    have : ((FinEncodable.equiv a).val = (FinEncodable.equiv a').val) = (a = a') :=
      propext (Fin.val_inj.trans ⟨fun h => FinEncodable.equiv.injective h, congrArg _⟩)
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, BitVecAsFinset.getLsbD_insert,
      BitVecAsFinset.getLsbD_erase, this] <;> split_ifs <;> simp_all

instance [DecidableEq α] [Hashable α] [LawfulHashable α] : LawfulFinmapLike (Std.HashSet α) where
  insert_get a a' b mp := by
    dsimp only [FinmapLike.get, FinmapLike.insert]
    split_ifs <;> simp_all

instance {cmp : α → α → Ordering} [Std.LawfulEqCmp cmp] [Std.TransCmp cmp]
  [DecidableEq α]
  : LawfulFinmapLike (Std.TreeSet α cmp) where
  insert_get a a' b mp := by
    dsimp only [FinmapLike.get, FinmapLike.insert]
    split_ifs <;> simp_all

instance {cmp : α → α → Ordering} [Std.LawfulEqCmp cmp] [Std.TransCmp cmp]
  [DecidableEq α] : LawfulFinmapLike (Std.ExtTreeSet α cmp) where
  insert_get a a' b mp := by
    dsimp only [FinmapLike.get, FinmapLike.insert]
    split_ifs <;> simp_all

-- FIXME: This should carry a proof that every value (mapped from a key)
-- should be less than `FinEncodable.card β`; for now just leave it like this
@[ext] structure BitVecAsFinmap (α : Type u) (β : Type v) [FinEncodable α] [FinEncodable β] where
  bits : BitVec ((FinEncodable.card α) * (Nat.bitLength (FinEncodable.card β)))

veil_derive_wrapper_instances BitVecAsFinmap

instance [FinEncodable α] [FinEncodable β] : Inhabited (BitVecAsFinmap α β) := ⟨⟨0⟩⟩

instance [FinEncodable α] [FinEncodable β] : Enumeration (BitVecAsFinmap α β) where
  -- Fuse wrapping with the underlying `Fin` → `BitVec map`; avoid a second traversal.
  allValues := (List.finRange (2 ^ (FinEncodable.card α * Nat.bitLength (FinEncodable.card β)))).map
    (fun i => ⟨BitVec.ofFin i⟩)
  complete s := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨s.bits.toFin, by cases s; rfl⟩

instance [FinEncodable α] [FinEncodable β] : FinEncodable (BitVecAsFinmap α β) :=
  FinEncodable.ofEquiv {
    toFun := BitVecAsFinmap.bits
    invFun := BitVecAsFinmap.mk
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

namespace BitVecAsFinmap

variable [inst : FinEncodable α] [instβ : FinEncodable β]

/-- The number of the value at `a`. The bits are read as a `Nat`: the operations of `BitVec` are calls into the
library, and these are single instructions as long as the map fits in a word. -/
@[inline] def entry (mp : BitVecAsFinmap α β) (a : α) : Nat :=
  let bl := Nat.bitLength instβ.card
  (mp.bits.toNat >>> ((inst.equiv a).val * bl)) &&& (Nat.twoPow bl - 1)

theorem testBit_entry (mp : BitVecAsFinmap α β) (a : α) (r : Nat) : (mp.entry a).testBit r =
    (decide (r < Nat.bitLength instβ.card) && mp.bits.toNat.testBit ((inst.equiv a).val * Nat.bitLength instβ.card + r)) := by
  rw [entry, Nat.twoPow_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem xor_lt (mp : BitVecAsFinmap α β) (a : α) (b : β) : (instβ.equiv b).val ^^^ mp.entry a < 2 ^ Nat.bitLength instβ.card := by
  refine Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le (instβ.equiv b).isLt Nat.bitLength_range) ?_
  rw [entry, Nat.twoPow_eq, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `mp` with the bits flipped in which the value at `a` differs from `b`. -/
@[inline] def put (a : α) (b : β) (mp : BitVecAsFinmap α β) : BitVecAsFinmap α β :=
  ⟨BitVec.ofNatLT (mp.bits.toNat ^^^ (((instβ.equiv b).val ^^^ mp.entry a) * Nat.twoPow ((inst.equiv a).val * Nat.bitLength instβ.card))) (by
    have hw := Nat.mul_le_mul_right (Nat.bitLength instβ.card) (Nat.succ_le_of_lt (inst.equiv a).isLt)
    rw [Nat.succ_mul] at hw
    refine Nat.xor_lt_two_pow mp.bits.isLt (Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hw))
    rw [Nat.twoPow_eq, Nat.pow_add, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left (xor_lt mp a b) (Nat.two_pow_pos _))⟩

theorem entry_put [DecidableEq α] (mp : BitVecAsFinmap α β) (a a' : α) (b : β) :
    (mp.put a b).entry a' = if a = a' then (instβ.equiv b).val else mp.entry a' := by
  have hx := fun r h => Nat.testBit_lt_two_pow (i := r) (Nat.lt_of_lt_of_le (xor_lt mp a b) (Nat.pow_le_pow_right (by decide) h))
  refine Nat.eq_of_testBit_eq fun r => ?_
  rw [testBit_entry, put, BitVec.toNat_ofNatLT, Nat.testBit_xor, Nat.twoPow_eq, Nat.testBit_mul_two_pow]
  split
  · next h =>
    subst h
    by_cases hr : r < Nat.bitLength instβ.card
    · simp only [hr, Nat.testBit_xor, testBit_entry, decide_true, Bool.true_and, Nat.le_add_right, Nat.add_sub_cancel_left]
      rw [Bool.xor_comm, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · simp [hr, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (instβ.equiv b).isLt
        (Nat.le_trans Nat.bitLength_range (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))))]
  · next h =>
    rw [testBit_entry]
    by_cases hr : r < Nat.bitLength instβ.card
    · have hne : (inst.equiv a).val ≠ (inst.equiv a').val := fun e => h (inst.equiv.injective (Fin.ext e))
      rcases Nat.lt_or_gt_of_ne hne with hl | hl <;>
        (have := Nat.mul_le_mul_right (Nat.bitLength instβ.card) (Nat.succ_le_of_lt hl); rw [Nat.succ_mul] at this)
      · rw [hx _ (by omega)]; simp
      · rw [decide_eq_false (p := _ ≤ _) (by omega)]; simp
    · simp [hr]

end BitVecAsFinmap

instance [FinEncodable α] [instβ : FinEncodable β] [Inhabited β] : FinmapLike α β (BitVecAsFinmap α β) where
  -- this special check is kind of annoying, but there seems no better way?
  get mp a := let i := mp.entry a; if h : i < instβ.card then instβ.equiv.symm ⟨i, h⟩ else default
  insert := BitVecAsFinmap.put

instance [inst : FinEncodable α] : FinmapLike α β (ArrayAsFinmap α β) where
  get mp a := mp.val[(inst.equiv a).val]'(mp.property ▸ (inst.equiv a).isLt)
  insert a b mp := ⟨mp.val.set (inst.equiv a) b (mp.property ▸ (inst.equiv a).isLt),
    (Eq.symm (Array.size_set (xs := mp.val) (i := inst.equiv a) (v := b) (mp.property ▸ (inst.equiv a |>.isLt)))) ▸ mp.property⟩

-- NOTE: This has the same content as above, but since now `ArrayAsFinset` and
-- `ArrayAsFinmap` are two different structures, this might be necessary?
-- Same for the `LawfulFinmapLike (ArrayAsFinset α)` below
instance [inst : FinEncodable α] : FinmapLike α Bool (ArrayAsFinset α) where
  get mp a := mp.val[(inst.equiv a).val]'(mp.property ▸ (inst.equiv a).isLt)
  insert a b mp := ⟨mp.val.set (inst.equiv a) b (mp.property ▸ (inst.equiv a).isLt),
    (Eq.symm (Array.size_set (xs := mp.val) (i := inst.equiv a) (v := b) (mp.property ▸ (inst.equiv a |>.isLt)))) ▸ mp.property⟩

instance [BEq α] [Hashable α] [Inhabited β] : FinmapLike α β (Std.HashMap α β) where
  get mp a := mp.getD a default
  insert a b mp := mp.insert a b

instance {cmp : α → α → Ordering} [Inhabited β] : FinmapLike α β (Std.TreeMap α β cmp) where
  get mp a := mp.getD a default
  insert a b mp := mp.insert a b

instance {cmp : α → α → Ordering} [Std.TransCmp cmp] [Inhabited β] : FinmapLike α β (Std.ExtTreeMap α β cmp) where
  get mp a := mp.getD a default
  insert a b mp := mp.insert a b

instance [FinEncodable α] [FinEncodable β] [Inhabited β] [DecidableEq α] : LawfulFinmapLike (BitVecAsFinmap α β) where
  insert_get a a' b mp := by
    simp only [FinmapLike.get, FinmapLike.insert, BitVecAsFinmap.entry_put]
    split <;> simp

instance [DecidableEq α] [inst : FinEncodable α] : LawfulFinmapLike (ArrayAsFinmap α β) where
  insert_get a a' b mp := by
    dsimp [FinmapLike.get, FinmapLike.insert]
    simp [Array.getElem_set, Fin.val_inj]

instance [DecidableEq α] [inst : FinEncodable α] : LawfulFinmapLike (ArrayAsFinset α) where
  insert_get a a' b mp := by
    dsimp [FinmapLike.get, FinmapLike.insert]
    simp [Array.getElem_set, Fin.val_inj]

instance [DecidableEq α] [Hashable α] [Inhabited β] [LawfulHashable α] : LawfulFinmapLike (Std.HashMap α β) where
  insert_get a a' b mp := by
    dsimp [FinmapLike.get, FinmapLike.insert]
    rw [Std.HashMap.getD_insert] ; simp

instance {cmp : α → α → Ordering} [Std.LawfulEqCmp cmp] [Std.TransCmp cmp]
  [Inhabited β] [DecidableEq α]   -- NOTE: this might be derived from `Std.LawfulEqCmp cmp`
  : LawfulFinmapLike (Std.TreeMap α β cmp) where
  insert_get a a' b mp := by
    dsimp [FinmapLike.get, FinmapLike.insert]
    rw [Std.TreeMap.getD_insert] ; simp

instance {cmp : α → α → Ordering} [Std.LawfulEqCmp cmp] [Std.TransCmp cmp]
  [Inhabited β] [DecidableEq α]
  : LawfulFinmapLike (Std.ExtTreeMap α β cmp) where
  insert_get a a' b mp := by
    dsimp [FinmapLike.get, FinmapLike.insert]
    rw [Std.ExtTreeMap.getD_insert] ; simp

end ConcreteInstances

end Veil

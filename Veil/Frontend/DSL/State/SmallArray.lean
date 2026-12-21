module

public import Std

@[expose] public section

namespace Veil

structure SmallArray1 (β : Type v) where
  a0 : β
deriving DecidableEq

structure SmallArray2 (β : Type v) where
  a0 : β
  a1 : β
deriving DecidableEq

structure SmallArray3 (β : Type v) where
  a0 : β
  a1 : β
  a2 : β
deriving DecidableEq

structure SmallArray4 (β : Type v) where
  a0 : β
  a1 : β
  a2 : β
  a3 : β
deriving DecidableEq

structure SmallArray8 (β : Type v) where
  a0 : β
  a1 : β
  a2 : β
  a3 : β
  a4 : β
  a5 : β
  a6 : β
  a7 : β
deriving DecidableEq

/-- Fixed-size backing for `ArrayAsFinmap` indexed by compile-time cardinality `n`.
When `n` is a concrete constant (`0..4` or `8`), the `match n` reduces at compile time
to a single-constructor structure (`SmallArray2`/`SmallArray3`/`SmallArray4`/`SmallArray8`),
eliminating all outer tag switches, `lean_copy_expand_array`, `lean_del_core_other`, and
`Array.foldlMUnsafe` hash loops while keeping field reads borrowed (`lean_ctor_get`).
All other sizes fall back to a sized `Array β`. -/
def SmallArray (n : Nat) (β : Type v) : Type v :=
  match n with
  | 0 => PUnit.{v + 1}
  | 1 => SmallArray1 β
  | 2 => SmallArray2 β
  | 3 => SmallArray3 β
  | 4 => SmallArray4 β
  | 5 => { arr : Array β // arr.size = 5 }
  | 6 => { arr : Array β // arr.size = 6 }
  | 7 => { arr : Array β // arr.size = 7 }
  | 8 => SmallArray8 β
  | k + 9 => { arr : Array β // arr.size = k + 9 }

namespace SmallArray

@[inline] def replicate {β : Type v} (n : Nat) (v : β) : SmallArray n β :=
  match n with
  | 0 => PUnit.unit
  | 1 => ⟨v⟩
  | 2 => ⟨v, v⟩
  | 3 => ⟨v, v, v⟩
  | 4 => ⟨v, v, v, v⟩
  | 5 => ⟨Array.replicate 5 v, Array.size_replicate⟩
  | 6 => ⟨Array.replicate 6 v, Array.size_replicate⟩
  | 7 => ⟨Array.replicate 7 v, Array.size_replicate⟩
  | 8 => ⟨v, v, v, v, v, v, v, v⟩
  | k + 9 => ⟨Array.replicate (k + 9) v, Array.size_replicate⟩

@[inline] def get {n : Nat} {β : Type v} (s : SmallArray n β) (i : Nat) (hi : i < n) : β :=
  match n, s, hi with
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, s, _ => s.a0
  | 2, s, _ =>
    match i with
    | 0 => s.a0
    | _ => s.a1
  | 3, s, _ =>
    match i with
    | 0 => s.a0
    | 1 => s.a1
    | _ => s.a2
  | 4, s, _ =>
    match i with
    | 0 => s.a0
    | 1 => s.a1
    | 2 => s.a2
    | _ => s.a3
  | 5, s, hi => s.val[i]'(s.property.symm ▸ hi)
  | 6, s, hi => s.val[i]'(s.property.symm ▸ hi)
  | 7, s, hi => s.val[i]'(s.property.symm ▸ hi)
  | 8, s, _ =>
    match i with
    | 0 => s.a0
    | 1 => s.a1
    | 2 => s.a2
    | 3 => s.a3
    | 4 => s.a4
    | 5 => s.a5
    | 6 => s.a6
    | _ => s.a7
  | _ + 9, s, hi => s.val[i]'(s.property.symm ▸ hi)

@[inline] def set {n : Nat} {β : Type v} (s : SmallArray n β) (i : Nat) (v : β) (hi : i < n) :
    SmallArray n β :=
  match n, s, hi with
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, _, _ => ⟨v⟩
  | 2, s, _ =>
    match i with
    | 0 => ⟨v, s.a1⟩
    | _ => ⟨s.a0, v⟩
  | 3, s, _ =>
    match i with
    | 0 => ⟨v, s.a1, s.a2⟩
    | 1 => ⟨s.a0, v, s.a2⟩
    | _ => ⟨s.a0, s.a1, v⟩
  | 4, s, _ =>
    match i with
    | 0 => ⟨v, s.a1, s.a2, s.a3⟩
    | 1 => ⟨s.a0, v, s.a2, s.a3⟩
    | 2 => ⟨s.a0, s.a1, v, s.a3⟩
    | _ => ⟨s.a0, s.a1, s.a2, v⟩
  | 5, s, hi => ⟨s.val.set i v (s.property.symm ▸ hi), by rw [Array.size_set, s.property]⟩
  | 6, s, hi => ⟨s.val.set i v (s.property.symm ▸ hi), by rw [Array.size_set, s.property]⟩
  | 7, s, hi => ⟨s.val.set i v (s.property.symm ▸ hi), by rw [Array.size_set, s.property]⟩
  | 8, s, _ =>
    match i with
    | 0 => ⟨v, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7⟩
    | 1 => ⟨s.a0, v, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7⟩
    | 2 => ⟨s.a0, s.a1, v, s.a3, s.a4, s.a5, s.a6, s.a7⟩
    | 3 => ⟨s.a0, s.a1, s.a2, v, s.a4, s.a5, s.a6, s.a7⟩
    | 4 => ⟨s.a0, s.a1, s.a2, s.a3, v, s.a5, s.a6, s.a7⟩
    | 5 => ⟨s.a0, s.a1, s.a2, s.a3, s.a4, v, s.a6, s.a7⟩
    | 6 => ⟨s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, v, s.a7⟩
    | _ => ⟨s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, v⟩
  | _ + 9, s, hi => ⟨s.val.set i v (s.property.symm ▸ hi), by rw [Array.size_set, s.property]⟩

theorem get_set {n : Nat} {β : Type v} (s : SmallArray n β) (i j : Nat) (v : β)
    (hi : i < n) (hj : j < n) :
    (s.set i v hi).get j hj = if i = j then v else s.get j hj := by
  match n, s, hi, hj with
  | 0, _, hi, _ => exact absurd hi (Nat.not_lt_zero _)
  | 1, ⟨a0⟩, hi, hj =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; rfl
  | 2, ⟨a0, a1⟩, hi, hj =>
    match i, hi, j, hj with
    | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl
  | 3, ⟨a0, a1, a2⟩, hi, hj =>
    match i, hi, j, hj with
    | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl
    | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl
    | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl
  | 4, ⟨a0, a1, a2, a3⟩, hi, hj =>
    match i, hi, j, hj with
    | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl | 0, _, 3, _ => rfl
    | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl | 1, _, 3, _ => rfl
    | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl | 2, _, 3, _ => rfl
    | 3, _, 0, _ => rfl | 3, _, 1, _ => rfl | 3, _, 2, _ => rfl | 3, _, 3, _ => rfl
  | 8, ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, hi, hj =>
    match i, hi, j, hj with
    | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl | 0, _, 3, _ => rfl
    | 0, _, 4, _ => rfl | 0, _, 5, _ => rfl | 0, _, 6, _ => rfl | 0, _, 7, _ => rfl
    | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl | 1, _, 3, _ => rfl
    | 1, _, 4, _ => rfl | 1, _, 5, _ => rfl | 1, _, 6, _ => rfl | 1, _, 7, _ => rfl
    | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl | 2, _, 3, _ => rfl
    | 2, _, 4, _ => rfl | 2, _, 5, _ => rfl | 2, _, 6, _ => rfl | 2, _, 7, _ => rfl
    | 3, _, 0, _ => rfl | 3, _, 1, _ => rfl | 3, _, 2, _ => rfl | 3, _, 3, _ => rfl
    | 3, _, 4, _ => rfl | 3, _, 5, _ => rfl | 3, _, 6, _ => rfl | 3, _, 7, _ => rfl
    | 4, _, 0, _ => rfl | 4, _, 1, _ => rfl | 4, _, 2, _ => rfl | 4, _, 3, _ => rfl
    | 4, _, 4, _ => rfl | 4, _, 5, _ => rfl | 4, _, 6, _ => rfl | 4, _, 7, _ => rfl
    | 5, _, 0, _ => rfl | 5, _, 1, _ => rfl | 5, _, 2, _ => rfl | 5, _, 3, _ => rfl
    | 5, _, 4, _ => rfl | 5, _, 5, _ => rfl | 5, _, 6, _ => rfl | 5, _, 7, _ => rfl
    | 6, _, 0, _ => rfl | 6, _, 1, _ => rfl | 6, _, 2, _ => rfl | 6, _, 3, _ => rfl
    | 6, _, 4, _ => rfl | 6, _, 5, _ => rfl | 6, _, 6, _ => rfl | 6, _, 7, _ => rfl
    | 7, _, 0, _ => rfl | 7, _, 1, _ => rfl | 7, _, 2, _ => rfl | 7, _, 3, _ => rfl
    | 7, _, 4, _ => rfl | 7, _, 5, _ => rfl | 7, _, 6, _ => rfl | 7, _, 7, _ => rfl
  | 5, s, hi, hj => exact Array.getElem_set (s.property.symm ▸ hi) (by rw [Array.size_set, s.property]; exact hj)
  | 6, s, hi, hj => exact Array.getElem_set (s.property.symm ▸ hi) (by rw [Array.size_set, s.property]; exact hj)
  | 7, s, hi, hj => exact Array.getElem_set (s.property.symm ▸ hi) (by rw [Array.size_set, s.property]; exact hj)
  | _ + 9, s, hi, hj => exact Array.getElem_set (s.property.symm ▸ hi) (by rw [Array.size_set, s.property]; exact hj)

instance {n : Nat} {β : Type v} [DecidableEq β] : DecidableEq (SmallArray n β) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq PUnit.{v + 1})
  | 1 => inferInstanceAs (DecidableEq (SmallArray1 β))
  | 2 => inferInstanceAs (DecidableEq (SmallArray2 β))
  | 3 => inferInstanceAs (DecidableEq (SmallArray3 β))
  | 4 => inferInstanceAs (DecidableEq (SmallArray4 β))
  | 8 => inferInstanceAs (DecidableEq (SmallArray8 β))
  | 5 => inferInstanceAs (DecidableEq { arr : Array β // arr.size = 5 })
  | 6 => inferInstanceAs (DecidableEq { arr : Array β // arr.size = 6 })
  | 7 => inferInstanceAs (DecidableEq { arr : Array β // arr.size = 7 })
  | k + 9 => inferInstanceAs (DecidableEq { arr : Array β // arr.size = k + 9 })

@[inline] instance {n : Nat} {β : Type v} [BEq β] : BEq (SmallArray n β) where
  beq :=
    match n with
    | 0 => fun _ _ => true
    | 1 => fun a b => a.a0 == b.a0
    | 2 => fun a b => a.a0 == b.a0 && a.a1 == b.a1
    | 3 => fun a b => a.a0 == b.a0 && a.a1 == b.a1 && a.a2 == b.a2
    | 4 => fun a b => a.a0 == b.a0 && a.a1 == b.a1 && a.a2 == b.a2 && a.a3 == b.a3
    | 8 => fun a b =>
      a.a0 == b.a0 && a.a1 == b.a1 && a.a2 == b.a2 && a.a3 == b.a3 &&
      a.a4 == b.a4 && a.a5 == b.a5 && a.a6 == b.a6 && a.a7 == b.a7
    | 5 => fun a b => a.val == b.val
    | 6 => fun a b => a.val == b.val
    | 7 => fun a b => a.val == b.val
    | _ + 9 => fun a b => a.val == b.val

instance {n : Nat} {β : Type v} [BEq β] [ReflBEq β] : ReflBEq (SmallArray n β) where
  rfl {a} := by
    match n, a with
    | 0, _ => rfl
    | 1, ⟨a0⟩ => simp [BEq.beq]
    | 2, ⟨a0, a1⟩ => simp [BEq.beq]
    | 3, ⟨a0, a1, a2⟩ => simp [BEq.beq]
    | 4, ⟨a0, a1, a2, a3⟩ => simp [BEq.beq]
    | 8, ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ => simp [BEq.beq]
    | 5, ⟨a, _⟩ => exact BEq.rfl (a := a)
    | 6, ⟨a, _⟩ => exact BEq.rfl (a := a)
    | 7, ⟨a, _⟩ => exact BEq.rfl (a := a)
    | _ + 9, ⟨a, _⟩ => exact BEq.rfl (a := a)

instance {n : Nat} {β : Type v} [BEq β] [LawfulBEq β] : LawfulBEq (SmallArray n β) where
  eq_of_beq {a b} h := by
    match n, a, b with
    | 0, ⟨⟩, ⟨⟩ => rfl
    | 1, ⟨a0⟩, ⟨b0⟩ => simp_all [BEq.beq]; rfl
    | 2, ⟨a0, a1⟩, ⟨b0, b1⟩ => simp_all [BEq.beq]; rfl
    | 3, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩ => simp_all [BEq.beq]; rfl
    | 4, ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ => simp_all [BEq.beq]; rfl
    | 8, ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ => simp_all [BEq.beq]; rfl
    | 5, ⟨a, _⟩, ⟨b, _⟩ => exact Subtype.ext (eq_of_beq h)
    | 6, ⟨a, _⟩, ⟨b, _⟩ => exact Subtype.ext (eq_of_beq h)
    | 7, ⟨a, _⟩, ⟨b, _⟩ => exact Subtype.ext (eq_of_beq h)
    | _ + 9, ⟨a, _⟩, ⟨b, _⟩ => exact Subtype.ext (eq_of_beq h)

@[inline] instance {n : Nat} {β : Type v} [Hashable β] : Hashable (SmallArray n β) where
  hash :=
    match n with
    | 0 => fun _ => 7
    | 1 => fun a => mixHash 7 (hash a.a0)
    | 2 => fun a => mixHash (mixHash 7 (hash a.a0)) (hash a.a1)
    | 3 => fun a => mixHash (mixHash (mixHash 7 (hash a.a0)) (hash a.a1)) (hash a.a2)
    | 4 => fun a =>
      mixHash (mixHash (mixHash (mixHash 7 (hash a.a0)) (hash a.a1)) (hash a.a2)) (hash a.a3)
    | 8 => fun a =>
      let h := mixHash (mixHash (mixHash (mixHash 7 (hash a.a0)) (hash a.a1)) (hash a.a2)) (hash a.a3)
      mixHash (mixHash (mixHash (mixHash h (hash a.a4)) (hash a.a5)) (hash a.a6)) (hash a.a7)
    | 5 => fun a => hash a.val
    | 6 => fun a => hash a.val
    | 7 => fun a => hash a.val
    | _ + 9 => fun a => hash a.val

instance {n : Nat} {β : Type v} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β] :
    LawfulHashable (SmallArray n β) where
  hash_eq a b h := by rw [eq_of_beq h]

def toArray {n : Nat} {β : Type v} : SmallArray n β → Array β :=
  match n with
  | 0 => fun _ => #[]
  | 1 => fun a => #[a.a0]
  | 2 => fun a => #[a.a0, a.a1]
  | 3 => fun a => #[a.a0, a.a1, a.a2]
  | 4 => fun a => #[a.a0, a.a1, a.a2, a.a3]
  | 8 => fun a => #[a.a0, a.a1, a.a2, a.a3, a.a4, a.a5, a.a6, a.a7]
  | 5 => fun a => a.val
  | 6 => fun a => a.val
  | 7 => fun a => a.val
  | _ + 9 => fun a => a.val

private theorem toArray_inj {n : Nat} {β : Type v} {a b : SmallArray n β}
    (h : a.toArray = b.toArray) : a = b := by
  match n, a, b with
  | 0, ⟨⟩, ⟨⟩ => rfl
  | 1, ⟨a0⟩, ⟨b0⟩ => simp_all [toArray]; rfl
  | 2, ⟨a0, a1⟩, ⟨b0, b1⟩ => simp_all [toArray]; rfl
  | 3, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩ => simp_all [toArray]; rfl
  | 4, ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ => simp_all [toArray]; rfl
  | 8, ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ => simp_all [toArray]; rfl
  | 5, ⟨a, _⟩, ⟨b, _⟩ => exact Subtype.ext h
  | 6, ⟨a, _⟩, ⟨b, _⟩ => exact Subtype.ext h
  | 7, ⟨a, _⟩, ⟨b, _⟩ => exact Subtype.ext h
  | _ + 9, ⟨a, _⟩, ⟨b, _⟩ => exact Subtype.ext h

instance {n : Nat} {β : Type v} [Ord β] : Ord (SmallArray n β) where
  compare a b := compare a.toArray b.toArray

instance {n : Nat} {β : Type v} [Ord β] [Std.ReflOrd β] : Std.ReflOrd (SmallArray n β) where
  compare_self {a} := Std.ReflOrd.compare_self (a := a.toArray)

instance {n : Nat} {β : Type v} [Ord β] [Std.OrientedOrd β] : Std.OrientedOrd (SmallArray n β) where
  eq_swap {a b} := Std.OrientedOrd.eq_swap (a := a.toArray) (b := b.toArray)

instance {n : Nat} {β : Type v} [Ord β] [Std.TransOrd β] : Std.TransOrd (SmallArray n β) where
  isLE_trans {a b c} h1 h2 := Std.TransOrd.isLE_trans (a := a.toArray) (b := b.toArray) (c := c.toArray) h1 h2

instance {n : Nat} {β : Type v} [Ord β] [Std.LawfulEqOrd β] : Std.LawfulEqOrd (SmallArray n β) where
  eq_of_compare h := toArray_inj (Std.LawfulEqOrd.eq_of_compare h)

end SmallArray

end Veil

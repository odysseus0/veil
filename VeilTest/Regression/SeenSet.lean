module

public import Veil

/-!
`#model_check (seenSet := S)` picks the map type of the shards of the parallel search's seen set
(default `TreeMapShard`). Each state below is reachable along several paths, so the seen set has to
recognize it again; the search must explore the same states whichever map it uses, with either
fingerprint type and in compiled mode.
-/

veil module SeenSet

individual a : Bool
individual b : Bool
individual c : Bool
individual d : Bool

#gen_state

after_init {
  a := false
  b := false
  c := false
  d := false
}

action set_a { a := true }
action set_b { b := true }
action set_c { c := true }
action set_d { d := true }

invariant [consistent] a ∨ ¬ a

#gen_spec

-- The default, `TreeMapShard`.
/-- info: ✅ No violation (explored 16 states) -/
#guard_msgs in
#model_check interpreted {} {}

/-- info: ✅ No violation (explored 16 states) -/
#guard_msgs in
#model_check interpreted {} {} (seenSet := HAMTMapShard)

/-- info: ✅ No violation (explored 16 states) -/
#guard_msgs in
#model_check interpreted {} {} (fingerprintType := UInt64) (seenSet := HAMTMapShard)

/-- info: ✅ No violation (explored 16 states) -/
#guard_msgs in
#model_check compiled {} {} (seenSet := HAMTMapShard)

/-! ## The sequential search

It has the option `log` for its seen set, and `queue` for its list of states to visit. A `List` used as a
stack makes the search go depth first. -/

/-- A stack. -/
public instance : SearchQueue α (List α) where
  ofList l := l
  enqueue q x := x :: q
  dequeue? | [] => none | x :: q => some (x, q)
  isEmpty := List.isEmpty
  size := List.length
  mem_ofList := Iff.rfl
  mem_enqueue := by simp [or_comm]
  mem_dequeue? {q _ _ _} h := by cases q <;> simp_all [or_comm]
  isEmpty_of_dequeue? {q} h := by cases q <;> simp_all
  isEmpty_iff := by simp [List.eq_nil_iff_forall_not_mem]

/-- info: ✅ No violation (explored 16 states) -/
#guard_msgs in
#model_check interpreted {} {} (sequential := true)

/-- info: ✅ No violation (explored 16 states) -/
#guard_msgs in
#model_check interpreted {} {} (sequential := true) (log := HAMTMapShard)

/-- info: ✅ No violation (explored 16 states) -/
#guard_msgs in
#model_check interpreted {} {} (sequential := true) (queue := List)

end SeenSet

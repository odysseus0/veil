module

public import Veil.Core.Tools.ModelChecker.Packed.Word

/-!
# Unboxed SoA Open-Addressed Hash Sets (`FlatPacked1Set`, `FlatPacked2Set`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
- `FlatPacked1Set`: 1 flat `Array Nat` (`0` = empty, `w.toNat + 1` = occupied).
- `FlatPacked2Set`: 2 parallel `Array Nat`s in SoA (`slots0` has `0` = empty, `w0.toNat + 1` = occupied;
  `slots1` has `w1.toNat`).

Every element is `< 2^63`, so Lean 4 stores unboxed tagged scalars inline with zero heap
allocation and zero atomic RC traffic. Duplicate hits (~85–90% of BFS probes) take a
zero-allocation read-only fast path (`contains`).
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-! ## `FlatPacked1Set` (≤ 62-bit states) -/

structure FlatPacked1Set where
  slots : Array Nat
  mask  : USize
  count : Nat
  hcap  : slots.size = mask.toNat + 1

namespace FlatPacked1Set

def empty (pow2 : Nat := 16) : FlatPacked1Set :=
  let cap := 1 <<< pow2
  let slots := Array.replicate cap 0
  let mask : USize := (cap - 1).toUSize
  if h : slots.size = mask.toNat + 1 then
    { slots, mask, count := 0, hcap := h }
  else
    { slots := Array.replicate 1 0, mask := 0, count := 0, hcap := by simp }

instance : Inhabited FlatPacked1Set :=
  ⟨{ slots := Array.replicate 1 0, mask := 0, count := 0, hcap := by simp }⟩

@[inline] def containsAux (slots : Array Nat) (mask : USize) (key : Nat)
    (idx : USize) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if hlt : idx.toNat < slots.size then
      let s := slots.uget idx hlt
      if s == 0 then false
      else if s == key then true
      else containsAux slots mask key ((idx + 1) &&& mask) fuel'
    else false

@[inline] def contains (t : FlatPacked1Set) (w : Packed1) : Bool :=
  let key := w.toNat + 1
  let idx : USize := (Packed1.hash w).toUSize &&& t.mask
  containsAux t.slots t.mask key idx t.slots.size

@[inline] def probeInsertAux (slots : Array Nat) (mask : USize)
    (key : Nat) (idx : USize) (fuel : Nat) : Array Nat × Bool :=
  match fuel with
  | 0 => (slots, false)
  | fuel' + 1 =>
    if hlt : idx.toNat < slots.size then
      let s := slots.uget idx hlt
      if s == 0 then
        (slots.uset idx key hlt, true)
      else if s == key then
        (slots, false)
      else
        probeInsertAux slots mask key ((idx + 1) &&& mask) fuel'
    else
      (slots, false)

theorem probeInsertAux_size (slots : Array Nat) (mask : USize)
    (key : Nat) (idx : USize) (fuel : Nat) :
    (probeInsertAux slots mask key idx fuel).1.size = slots.size := by
  induction fuel generalizing idx with
  | zero => rfl
  | succ fuel' ih =>
    unfold probeInsertAux
    split
    · dsimp only
      split
      · simp
      · split
        · rfl
        · exact ih ((idx + 1) &&& mask)
    · rfl

@[noinline] def grow (t : FlatPacked1Set) : FlatPacked1Set :=
  let oldCap := t.slots.size
  let newCap := oldCap * 2
  let newMask : USize := (newCap - 1).toUSize
  let newSlots := Array.replicate newCap 0
  if hnew : newSlots.size = newMask.toNat + 1 then
    let rec rehash (rem i : Nat) (dst : Array Nat) (hdst : dst.size = newMask.toNat + 1) :
        { a : Array Nat // a.size = newMask.toNat + 1 } :=
      match rem with
      | 0 => ⟨dst, hdst⟩
      | rem' + 1 =>
        if hi : i < t.slots.size then
          let key := t.slots[i]
          if key == 0 then
            rehash rem' (i + 1) dst hdst
          else
            let w := (key - 1).toUInt64
            let idx : USize := (Packed1.hash w).toUSize &&& newMask
            let res := probeInsertAux dst newMask key idx newCap
            have h' : res.1.size = newMask.toNat + 1 := by
              rw [probeInsertAux_size, hdst]
            rehash rem' (i + 1) res.1 h'
        else
          ⟨dst, hdst⟩
    let ⟨finalSlots, hfinal⟩ := rehash t.slots.size 0 newSlots hnew
    { slots := finalSlots, mask := newMask, count := t.count, hcap := hfinal }
  else
    t

@[inline] def insert (t : FlatPacked1Set) (w : Packed1) : FlatPacked1Set × Bool :=
  let t := if t.count * 2 >= t.slots.size then t.grow else t
  let ⟨slots, mask, count, hcap⟩ := t
  let key := w.toNat + 1
  let idx : USize := (Packed1.hash w).toUSize &&& mask
  let res := probeInsertAux slots mask key idx slots.size
  have h' : res.1.size = mask.toNat + 1 := by
    rw [probeInsertAux_size, hcap]
  ({ slots := res.1, mask := mask, count := if res.2 then count + 1 else count, hcap := h' }, res.2)

end FlatPacked1Set

/-! ## `FlatPacked2Set` (≤ 124-bit states, SoA 2-lane unboxed `Array Nat`) -/

structure FlatPacked2Set where
  slots0 : Array Nat
  slots1 : Array Nat
  mask   : USize
  count  : Nat
  hcap0  : slots0.size = mask.toNat + 1
  hcap1  : slots1.size = mask.toNat + 1

namespace FlatPacked2Set

def empty (pow2 : Nat := 16) : FlatPacked2Set :=
  let cap := 1 <<< pow2
  let s0 := Array.replicate cap 0
  let s1 := Array.replicate cap 0
  let mask : USize := (cap - 1).toUSize
  if h0 : s0.size = mask.toNat + 1 then
    if h1 : s1.size = mask.toNat + 1 then
      { slots0 := s0, slots1 := s1, mask, count := 0, hcap0 := h0, hcap1 := h1 }
    else
      { slots0 := Array.replicate 1 0, slots1 := Array.replicate 1 0, mask := 0, count := 0,
        hcap0 := by simp, hcap1 := by simp }
  else
    { slots0 := Array.replicate 1 0, slots1 := Array.replicate 1 0, mask := 0, count := 0,
      hcap0 := by simp, hcap1 := by simp }

instance : Inhabited FlatPacked2Set :=
  ⟨{ slots0 := Array.replicate 1 0, slots1 := Array.replicate 1 0, mask := 0, count := 0,
     hcap0 := by simp, hcap1 := by simp }⟩

@[inline] def containsAux (s0 s1 : Array Nat) (mask : USize) (k0 k1 : Nat)
    (idx : USize) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if h0 : idx.toNat < s0.size then
      let v0 := s0.uget idx h0
      if v0 == 0 then false
      else if v0 == k0 then
        if h1 : idx.toNat < s1.size then
          if s1.uget idx h1 == k1 then true
          else containsAux s0 s1 mask k0 k1 ((idx + 1) &&& mask) fuel'
        else false
      else
        containsAux s0 s1 mask k0 k1 ((idx + 1) &&& mask) fuel'
    else false

@[inline] def contains (t : FlatPacked2Set) (w0 w1 : UInt64) : Bool :=
  let k0 := w0.toNat + 1
  let k1 := w1.toNat
  let idx : USize := (mix64 (w0 ^^^ mix64 w1)).toUSize &&& t.mask
  containsAux t.slots0 t.slots1 t.mask k0 k1 idx t.slots0.size

@[inline] def probeInsertAux (s0 s1 : Array Nat) (mask : USize) (k0 k1 : Nat)
    (idx : USize) (fuel : Nat) : Array Nat × Array Nat × Bool :=
  match fuel with
  | 0 => (s0, s1, false)
  | fuel' + 1 =>
    if h0 : idx.toNat < s0.size then
      let v0 := s0.uget idx h0
      if v0 == 0 then
        if h1 : idx.toNat < s1.size then
          (s0.uset idx k0 h0, s1.uset idx k1 h1, true)
        else (s0, s1, false)
      else if v0 == k0 then
        if h1 : idx.toNat < s1.size then
          if s1.uget idx h1 == k1 then
            (s0, s1, false)
          else
            probeInsertAux s0 s1 mask k0 k1 ((idx + 1) &&& mask) fuel'
        else (s0, s1, false)
      else
        probeInsertAux s0 s1 mask k0 k1 ((idx + 1) &&& mask) fuel'
    else (s0, s1, false)

theorem probeInsertAux_sizes (s0 s1 : Array Nat) (mask : USize) (k0 k1 : Nat)
    (idx : USize) (fuel : Nat) :
    let r := probeInsertAux s0 s1 mask k0 k1 idx fuel
    r.1.size = s0.size ∧ r.2.1.size = s1.size := by
  induction fuel generalizing idx with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel' ih =>
    unfold probeInsertAux
    split
    · dsimp only
      split
      · split
        · simp
        · exact ⟨rfl, rfl⟩
      · split
        · split
          · split
            · exact ⟨rfl, rfl⟩
            · exact ih ((idx + 1) &&& mask)
          · exact ⟨rfl, rfl⟩
        · exact ih ((idx + 1) &&& mask)
    · exact ⟨rfl, rfl⟩

@[noinline] def grow (t : FlatPacked2Set) : FlatPacked2Set :=
  let oldCap := t.slots0.size
  let newCap := oldCap * 2
  let newMask : USize := (newCap - 1).toUSize
  let ns0 := Array.replicate newCap 0
  let ns1 := Array.replicate newCap 0
  if hn0 : ns0.size = newMask.toNat + 1 then
    if hn1 : ns1.size = newMask.toNat + 1 then
      let rec rehash (rem i : Nat) (d0 d1 : Array Nat)
          (hd0 : d0.size = newMask.toNat + 1) (hd1 : d1.size = newMask.toNat + 1) :
          { p : Array Nat × Array Nat // p.1.size = newMask.toNat + 1 ∧ p.2.size = newMask.toNat + 1 } :=
        match rem with
        | 0 => ⟨(d0, d1), hd0, hd1⟩
        | rem' + 1 =>
          if hi0 : i < t.slots0.size then
            let k0 := t.slots0[i]
            if k0 == 0 then
              rehash rem' (i + 1) d0 d1 hd0 hd1
            else if hi1 : i < t.slots1.size then
              let k1 := t.slots1[i]
              let w : Packed2 := ⟨(k0 - 1).toUInt64, k1.toUInt64⟩
              let idx : USize := (Packed2.hash w).toUSize &&& newMask
              let res := probeInsertAux d0 d1 newMask k0 k1 idx newCap
              have hs := probeInsertAux_sizes d0 d1 newMask k0 k1 idx newCap
              have h0' : res.1.size = newMask.toNat + 1 := by rw [hs.1, hd0]
              have h1' : res.2.1.size = newMask.toNat + 1 := by rw [hs.2, hd1]
              rehash rem' (i + 1) res.1 res.2.1 h0' h1'
            else ⟨(d0, d1), hd0, hd1⟩
          else ⟨(d0, d1), hd0, hd1⟩
      let ⟨(f0, f1), hf0, hf1⟩ := rehash t.slots0.size 0 ns0 ns1 hn0 hn1
      { slots0 := f0, slots1 := f1, mask := newMask, count := t.count, hcap0 := hf0, hcap1 := hf1 }
    else t
  else t

@[inline] def insert (t : FlatPacked2Set) (w0 w1 : UInt64) : FlatPacked2Set × Bool :=
  let t := if t.count * 2 >= t.slots0.size then t.grow else t
  let ⟨s0, s1, mask, count, hcap0, hcap1⟩ := t
  let k0 := w0.toNat + 1
  let k1 := w1.toNat
  let idx : USize := (mix64 (w0 ^^^ mix64 w1)).toUSize &&& mask
  let res := probeInsertAux s0 s1 mask k0 k1 idx s0.size
  have hs := probeInsertAux_sizes s0 s1 mask k0 k1 idx s0.size
  have h0' : res.1.size = mask.toNat + 1 := by rw [hs.1, hcap0]
  have h1' : res.2.1.size = mask.toNat + 1 := by rw [hs.2, hcap1]
  ({ slots0 := res.1, slots1 := res.2.1, mask,
     count := if res.2.2 then count + 1 else count, hcap0 := h0', hcap1 := h1' }, res.2.2)

end FlatPacked2Set

/-! ## `FlatPacked4Set` (≤ 248-bit states, SoA 4-lane unboxed `Array Nat`) -/

structure FlatPacked4Set where
  slots0 : Array Nat
  slots1 : Array Nat
  slots2 : Array Nat
  slots3 : Array Nat
  mask   : USize
  count  : Nat
  hcap0  : slots0.size = mask.toNat + 1
  hcap1  : slots1.size = mask.toNat + 1
  hcap2  : slots2.size = mask.toNat + 1
  hcap3  : slots3.size = mask.toNat + 1

namespace FlatPacked4Set

def fallbackEmpty : FlatPacked4Set :=
  { slots0 := Array.replicate 1 0, slots1 := Array.replicate 1 0,
    slots2 := Array.replicate 1 0, slots3 := Array.replicate 1 0,
    mask := 0, count := 0,
    hcap0 := by simp, hcap1 := by simp, hcap2 := by simp, hcap3 := by simp }

def empty (pow2 : Nat := 16) : FlatPacked4Set :=
  let cap := 1 <<< pow2
  let s0 := Array.replicate cap 0
  let s1 := Array.replicate cap 0
  let s2 := Array.replicate cap 0
  let s3 := Array.replicate cap 0
  let mask : USize := (cap - 1).toUSize
  if h0 : s0.size = mask.toNat + 1 then
    if h1 : s1.size = mask.toNat + 1 then
      if h2 : s2.size = mask.toNat + 1 then
        if h3 : s3.size = mask.toNat + 1 then
          { slots0 := s0, slots1 := s1, slots2 := s2, slots3 := s3, mask, count := 0,
            hcap0 := h0, hcap1 := h1, hcap2 := h2, hcap3 := h3 }
        else fallbackEmpty
      else fallbackEmpty
    else fallbackEmpty
  else fallbackEmpty

instance : Inhabited FlatPacked4Set := ⟨fallbackEmpty⟩

@[inline] def containsAux (s0 s1 s2 s3 : Array Nat) (mask : USize) (k0 k1 k2 k3 : Nat)
    (idx : USize) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if h0 : idx.toNat < s0.size then
      let v0 := s0.uget idx h0
      if v0 == 0 then false
      else if v0 == k0 then
        if h1 : idx.toNat < s1.size then
          if s1.uget idx h1 == k1 then
            if h2 : idx.toNat < s2.size then
              if s2.uget idx h2 == k2 then
                if h3 : idx.toNat < s3.size then
                  if s3.uget idx h3 == k3 then true
                  else containsAux s0 s1 s2 s3 mask k0 k1 k2 k3 ((idx + 1) &&& mask) fuel'
                else false
              else containsAux s0 s1 s2 s3 mask k0 k1 k2 k3 ((idx + 1) &&& mask) fuel'
            else false
          else containsAux s0 s1 s2 s3 mask k0 k1 k2 k3 ((idx + 1) &&& mask) fuel'
        else false
      else
        containsAux s0 s1 s2 s3 mask k0 k1 k2 k3 ((idx + 1) &&& mask) fuel'
    else false

@[inline] def contains (t : FlatPacked4Set) (w0 w1 w2 w3 : UInt64) : Bool :=
  let k0 := w0.toNat + 1
  let k1 := w1.toNat
  let k2 := w2.toNat
  let k3 := w3.toNat
  let idx : USize := (hash4 w0 w1 w2 w3).toUSize &&& t.mask
  containsAux t.slots0 t.slots1 t.slots2 t.slots3 t.mask k0 k1 k2 k3 idx t.slots0.size

@[inline] def probeInsertAux (s0 s1 s2 s3 : Array Nat) (mask : USize) (k0 k1 k2 k3 : Nat)
    (idx : USize) (fuel : Nat) : Array Nat × Array Nat × Array Nat × Array Nat × Bool :=
  match fuel with
  | 0 => (s0, s1, s2, s3, false)
  | fuel' + 1 =>
    if h0 : idx.toNat < s0.size then
      let v0 := s0.uget idx h0
      if v0 == 0 then
        if h1 : idx.toNat < s1.size then
          if h2 : idx.toNat < s2.size then
            if h3 : idx.toNat < s3.size then
              (s0.uset idx k0 h0, s1.uset idx k1 h1, s2.uset idx k2 h2, s3.uset idx k3 h3, true)
            else (s0, s1, s2, s3, false)
          else (s0, s1, s2, s3, false)
        else (s0, s1, s2, s3, false)
      else if v0 == k0 then
        if h1 : idx.toNat < s1.size then
          if s1.uget idx h1 == k1 then
            if h2 : idx.toNat < s2.size then
              if s2.uget idx h2 == k2 then
                if h3 : idx.toNat < s3.size then
                  if s3.uget idx h3 == k3 then
                    (s0, s1, s2, s3, false)
                  else
                    probeInsertAux s0 s1 s2 s3 mask k0 k1 k2 k3 ((idx + 1) &&& mask) fuel'
                else (s0, s1, s2, s3, false)
              else
                probeInsertAux s0 s1 s2 s3 mask k0 k1 k2 k3 ((idx + 1) &&& mask) fuel'
            else (s0, s1, s2, s3, false)
          else
            probeInsertAux s0 s1 s2 s3 mask k0 k1 k2 k3 ((idx + 1) &&& mask) fuel'
        else (s0, s1, s2, s3, false)
      else
        probeInsertAux s0 s1 s2 s3 mask k0 k1 k2 k3 ((idx + 1) &&& mask) fuel'
    else (s0, s1, s2, s3, false)

theorem probeInsertAux_sizes (s0 s1 s2 s3 : Array Nat) (mask : USize) (k0 k1 k2 k3 : Nat)
    (idx : USize) (fuel : Nat) :
    let r := probeInsertAux s0 s1 s2 s3 mask k0 k1 k2 k3 idx fuel
    r.1.size = s0.size ∧ r.2.1.size = s1.size ∧ r.2.2.1.size = s2.size ∧ r.2.2.2.1.size = s3.size := by
  induction fuel generalizing idx with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ fuel' ih =>
    unfold probeInsertAux
    split
    · dsimp only
      split
      · split
        · split
          · split
            · simp
            · exact ⟨rfl, rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
      · split
        · split
          · split
            · split
              · split
                · split
                  · split
                    · exact ⟨rfl, rfl, rfl, rfl⟩
                    · exact ih ((idx + 1) &&& mask)
                  · exact ⟨rfl, rfl, rfl, rfl⟩
                · exact ih ((idx + 1) &&& mask)
              · exact ⟨rfl, rfl, rfl, rfl⟩
            · exact ih ((idx + 1) &&& mask)
          · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ih ((idx + 1) &&& mask)
    · exact ⟨rfl, rfl, rfl, rfl⟩

@[noinline] def grow (t : FlatPacked4Set) : FlatPacked4Set :=
  let oldCap := t.slots0.size
  let newCap := oldCap * 2
  let newMask : USize := (newCap - 1).toUSize
  let ns0 := Array.replicate newCap 0
  let ns1 := Array.replicate newCap 0
  let ns2 := Array.replicate newCap 0
  let ns3 := Array.replicate newCap 0
  if hn0 : ns0.size = newMask.toNat + 1 then
    if hn1 : ns1.size = newMask.toNat + 1 then
      if hn2 : ns2.size = newMask.toNat + 1 then
        if hn3 : ns3.size = newMask.toNat + 1 then
          let rec rehash (rem i : Nat) (d0 d1 d2 d3 : Array Nat)
              (hd0 : d0.size = newMask.toNat + 1) (hd1 : d1.size = newMask.toNat + 1)
              (hd2 : d2.size = newMask.toNat + 1) (hd3 : d3.size = newMask.toNat + 1) :
              { p : Array Nat × Array Nat × Array Nat × Array Nat //
                p.1.size = newMask.toNat + 1 ∧ p.2.1.size = newMask.toNat + 1 ∧
                p.2.2.1.size = newMask.toNat + 1 ∧ p.2.2.2.size = newMask.toNat + 1 } :=
            match rem with
            | 0 => ⟨(d0, d1, d2, d3), hd0, hd1, hd2, hd3⟩
            | rem' + 1 =>
              if hi0 : i < t.slots0.size then
                let k0 := t.slots0[i]
                if k0 == 0 then
                  rehash rem' (i + 1) d0 d1 d2 d3 hd0 hd1 hd2 hd3
                else if hi1 : i < t.slots1.size then
                  if hi2 : i < t.slots2.size then
                    if hi3 : i < t.slots3.size then
                      let k1 := t.slots1[i]
                      let k2 := t.slots2[i]
                      let k3 := t.slots3[i]
                      let idx : USize := (hash4 (k0 - 1).toUInt64 k1.toUInt64 k2.toUInt64 k3.toUInt64).toUSize &&& newMask
                      let res := probeInsertAux d0 d1 d2 d3 newMask k0 k1 k2 k3 idx newCap
                      have hs := probeInsertAux_sizes d0 d1 d2 d3 newMask k0 k1 k2 k3 idx newCap
                      have h0' : res.1.size = newMask.toNat + 1 := by rw [hs.1, hd0]
                      have h1' : res.2.1.size = newMask.toNat + 1 := by rw [hs.2.1, hd1]
                      have h2' : res.2.2.1.size = newMask.toNat + 1 := by rw [hs.2.2.1, hd2]
                      have h3' : res.2.2.2.1.size = newMask.toNat + 1 := by rw [hs.2.2.2, hd3]
                      rehash rem' (i + 1) res.1 res.2.1 res.2.2.1 res.2.2.2.1 h0' h1' h2' h3'
                    else ⟨(d0, d1, d2, d3), hd0, hd1, hd2, hd3⟩
                  else ⟨(d0, d1, d2, d3), hd0, hd1, hd2, hd3⟩
                else ⟨(d0, d1, d2, d3), hd0, hd1, hd2, hd3⟩
              else ⟨(d0, d1, d2, d3), hd0, hd1, hd2, hd3⟩
          let ⟨(f0, f1, f2, f3), hf0, hf1, hf2, hf3⟩ :=
            rehash t.slots0.size 0 ns0 ns1 ns2 ns3 hn0 hn1 hn2 hn3
          { slots0 := f0, slots1 := f1, slots2 := f2, slots3 := f3,
            mask := newMask, count := t.count,
            hcap0 := hf0, hcap1 := hf1, hcap2 := hf2, hcap3 := hf3 }
        else t
      else t
    else t
  else t

@[inline] def insert (t : FlatPacked4Set) (w0 w1 w2 w3 : UInt64) : FlatPacked4Set × Bool :=
  let t := if t.count * 2 >= t.slots0.size then t.grow else t
  let ⟨s0, s1, s2, s3, mask, count, hcap0, hcap1, hcap2, hcap3⟩ := t
  let k0 := w0.toNat + 1
  let k1 := w1.toNat
  let k2 := w2.toNat
  let k3 := w3.toNat
  let idx : USize := (hash4 w0 w1 w2 w3).toUSize &&& mask
  let res := probeInsertAux s0 s1 s2 s3 mask k0 k1 k2 k3 idx s0.size
  have hs := probeInsertAux_sizes s0 s1 s2 s3 mask k0 k1 k2 k3 idx s0.size
  have h0' : res.1.size = mask.toNat + 1 := by rw [hs.1, hcap0]
  have h1' : res.2.1.size = mask.toNat + 1 := by rw [hs.2.1, hcap1]
  have h2' : res.2.2.1.size = mask.toNat + 1 := by rw [hs.2.2.1, hcap2]
  have h3' : res.2.2.2.1.size = mask.toNat + 1 := by rw [hs.2.2.2, hcap3]
  ({ slots0 := res.1, slots1 := res.2.1, slots2 := res.2.2.1, slots3 := res.2.2.2.1, mask,
     count := if res.2.2.2.2 then count + 1 else count,
     hcap0 := h0', hcap1 := h1', hcap2 := h2', hcap3 := h3' }, res.2.2.2.2)

end FlatPacked4Set

end Veil.ModelChecker.Packed

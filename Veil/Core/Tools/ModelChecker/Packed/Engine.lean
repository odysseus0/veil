module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.FlatSet

/-!
# Typeclass-Specialized 1-Thread and 8-Thread Sharded Packed BFS Engine (`Packed1`, `Packed2`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Using `Packed1Model` / `Packed2Model` typeclasses guarantees Lean's specializer
monomorphizes `expand`, `checkInv`, and `emit` completely to unboxed `uint64_t`
registers — zero `lean_box_uint64`, zero `lean_apply_*`, zero closure allocations.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Result of packed BFS exploration. -/
structure PackedResult where
  states    : Nat
  safe      : Bool
  capped    : Bool
  levels    : Nat
  deriving Repr, Inhabited

/-! ## `Packed1` (≤ 62-bit) Typeclass & Engine -/

class Packed1Model (Ctx : Type) where
  initStates : Ctx → Array UInt64
  checkInv   : Ctx → UInt64 → Bool
  expand     : {α : Type} → (α → UInt64 → α) → Ctx → UInt64 → α → α

structure Seq1State (Ctx : Type) where
  seen      : FlatPacked1Set
  next      : Array Nat
  ctx       : Ctx
  maxStates : Nat
  viol      : Bool
  capped    : Bool

@[inline] def emitSeq1 {Ctx : Type} [Packed1Model Ctx] (st : Seq1State Ctx) (w : UInt64) : Seq1State Ctx :=
  if st.viol || st.capped then st
  else if st.seen.contains w then st
  else
    let ⟨seen, next, ctx, maxStates, _, _⟩ := st
    let (seen', added) := seen.insert w
    if added then
      if !Packed1Model.checkInv ctx w then
        { seen := seen', next, ctx, maxStates, viol := true, capped := false }
      else if maxStates > 0 && seen'.count >= maxStates then
        { seen := seen', next := next.push w.toNat, ctx, maxStates, viol := false, capped := true }
      else
        { seen := seen', next := next.push w.toNat, ctx, maxStates, viol := false, capped := false }
    else
      { seen := seen', next, ctx, maxStates, viol := false, capped := false }

@[specialize] def expandLevelSeq1 {Ctx : Type} [Packed1Model Ctx]
    (cur : Array Nat) (rem i : Nat) (st : Seq1State Ctx) : Seq1State Ctx :=
  match rem with
  | 0 => st
  | rem' + 1 =>
    if hi : i < cur.size then
      if st.viol || st.capped then st
      else
        let w := cur[i].toUInt64
        let st' := Packed1Model.expand emitSeq1 st.ctx w st
        expandLevelSeq1 cur rem' (i + 1) st'
    else st

@[specialize] def runPacked1Seq {Ctx : Type} [Packed1Model Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initPow2 : Nat := 16) : PackedResult :=
  let init := Packed1Model.initStates ctx
  let rec seedInit (rem i : Nat) (st : Seq1State Ctx) : Seq1State Ctx :=
    match rem with
    | 0 => st
    | rem' + 1 =>
      if hi : i < init.size then
        seedInit rem' (i + 1) (emitSeq1 st init[i])
      else st
  let st0 := seedInit init.size 0 {
    seen := FlatPacked1Set.empty initPow2
    next := Array.mkEmpty 1024
    ctx, maxStates, viol := false, capped := false
  }
  if st0.viol then
    { states := st0.seen.count, safe := false, capped := false, levels := 0 }
  else if st0.capped then
    { states := st0.seen.count, safe := true, capped := true, levels := 0 }
  else
    let rec bfs (fuel lvl : Nat) (seen : FlatPacked1Set) (cur next : Array Nat) : PackedResult :=
      match fuel with
      | 0 => { states := seen.count, safe := true, capped := true, levels := lvl }
      | fuel' + 1 =>
        if cur.isEmpty then
          { states := seen.count, safe := true, capped := false, levels := lvl }
        else
          let res := expandLevelSeq1 cur cur.size 0 {
            seen, next := next.shrink 0, ctx, maxStates, viol := false, capped := false
          }
          if res.viol then
            { states := res.seen.count, safe := false, capped := false, levels := lvl + 1 }
          else if res.capped then
            { states := res.seen.count, safe := true, capped := true, levels := lvl + 1 }
          else
            bfs fuel' (lvl + 1) res.seen res.next cur
    bfs 1000000 0 st0.seen st0.next (Array.mkEmpty 1024)

structure Buckets1_8 where
  b0 : Array Nat
  b1 : Array Nat
  b2 : Array Nat
  b3 : Array Nat
  b4 : Array Nat
  b5 : Array Nat
  b6 : Array Nat
  b7 : Array Nat
  deriving Inhabited

namespace Buckets1_8
def empty : Buckets1_8 :=
  { b0 := Array.mkEmpty 256, b1 := Array.mkEmpty 256, b2 := Array.mkEmpty 256, b3 := Array.mkEmpty 256,
    b4 := Array.mkEmpty 256, b5 := Array.mkEmpty 256, b6 := Array.mkEmpty 256, b7 := Array.mkEmpty 256 }

@[inline] def get (b : Buckets1_8) (s : Nat) : Array Nat :=
  match s with
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3
  | 4 => b.b4 | 5 => b.b5 | 6 => b.b6 | _ => b.b7
end Buckets1_8

structure Par1ExpState where
  b0 : Array Nat
  b1 : Array Nat
  b2 : Array Nat
  b3 : Array Nat
  b4 : Array Nat
  b5 : Array Nat
  b6 : Array Nat
  b7 : Array Nat

@[inline] def emitPar1 (acc : Par1ExpState) (w : UInt64) : Par1ExpState :=
  let ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := acc
  let dst := (mix64 w) &&& 7
  let wn := w.toNat
  if dst == 0 then { b0 := b0.push wn, b1, b2, b3, b4, b5, b6, b7 }
  else if dst == 1 then { b0, b1 := b1.push wn, b2, b3, b4, b5, b6, b7 }
  else if dst == 2 then { b0, b1, b2 := b2.push wn, b3, b4, b5, b6, b7 }
  else if dst == 3 then { b0, b1, b2, b3 := b3.push wn, b4, b5, b6, b7 }
  else if dst == 4 then { b0, b1, b2, b3, b4 := b4.push wn, b5, b6, b7 }
  else if dst == 5 then { b0, b1, b2, b3, b4, b5 := b5.push wn, b6, b7 }
  else if dst == 6 then { b0, b1, b2, b3, b4, b5, b6 := b6.push wn, b7 }
  else { b0, b1, b2, b3, b4, b5, b6, b7 := b7.push wn }

@[inline] def expandShardFrontier1 {Ctx : Type} [Packed1Model Ctx]
    (ctx : @& Ctx) (myFrontier : Array Nat) : Buckets1_8 :=
  let rec go (rem i : Nat) (st : Par1ExpState) : Par1ExpState :=
    match rem with
    | 0 => st
    | rem' + 1 =>
      if hi : i < myFrontier.size then
        let w := myFrontier[i].toUInt64
        let st' := Packed1Model.expand emitPar1 ctx w st
        go rem' (i + 1) st'
      else st
  let init : Par1ExpState := {
    b0 := Array.mkEmpty 256, b1 := Array.mkEmpty 256, b2 := Array.mkEmpty 256, b3 := Array.mkEmpty 256,
    b4 := Array.mkEmpty 256, b5 := Array.mkEmpty 256, b6 := Array.mkEmpty 256, b7 := Array.mkEmpty 256
  }
  let res := go myFrontier.size 0 init
  { b0 := res.b0, b1 := res.b1, b2 := res.b2, b3 := res.b3,
    b4 := res.b4, b5 := res.b5, b6 := res.b6, b7 := res.b7 }

@[inline] def dedupShardIncoming1 {Ctx : Type} [Packed1Model Ctx]
    (ctx : @& Ctx) (incoming : Array (Array Nat)) (myShard : FlatPacked1Set) :
    FlatPacked1Set × Array Nat × Bool :=
  let rec goArr (arr : Array Nat) (rem i : Nat) (sh : FlatPacked1Set) (nxt : Array Nat) (viol : Bool) :
      FlatPacked1Set × Array Nat × Bool :=
    match rem with
    | 0 => (sh, nxt, viol)
    | rem' + 1 =>
      if viol then (sh, nxt, true)
      else if hi : i < arr.size then
        let w := arr[i].toUInt64
        if sh.contains w then
          goArr arr rem' (i + 1) sh nxt false
        else
          let (sh', added) := sh.insert w
          if added then
            if !Packed1Model.checkInv ctx w then
              (sh', nxt, true)
            else
              goArr arr rem' (i + 1) sh' (nxt.push w.toNat) false
          else
            goArr arr rem' (i + 1) sh' nxt false
      else (sh, nxt, viol)
  let rec goTid (rem tid : Nat) (sh : FlatPacked1Set) (nxt : Array Nat) (viol : Bool) :
      FlatPacked1Set × Array Nat × Bool :=
    match rem with
    | 0 => (sh, nxt, viol)
    | rem' + 1 =>
      if viol then (sh, nxt, true)
      else if htid : tid < incoming.size then
        let arr := incoming[tid]
        let (sh', nxt', v') := goArr arr arr.size 0 sh nxt false
        goTid rem' (tid + 1) sh' nxt' v'
      else (sh, nxt, viol)
  goTid incoming.size 0 myShard (Array.mkEmpty 1024) false

structure Worker1Refs where
  shard    : IO.Ref FlatPacked1Set
  frontier : IO.Ref (Array Nat)
  buckets  : IO.Ref Buckets1_8
  viol     : IO.Ref Bool

@[inline] def runPacked1Par {Ctx : Type} [Packed1Model Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initShardPow2 : Nat := 14) : IO PackedResult := do
  let numShards := 8
  let mut workers : Array Worker1Refs := Array.mkEmpty numShards
  for _ in [:numShards] do
    workers := workers.push {
      shard    := ← IO.mkRef (FlatPacked1Set.empty initShardPow2)
      frontier := ← IO.mkRef #[]
      buckets  := ← IO.mkRef Buckets1_8.empty
      viol     := ← IO.mkRef false
    }
  let mut violation := false
  for w in Packed1Model.initStates ctx do
    if !Packed1Model.checkInv ctx w then
      violation := true
    let s := ((mix64 w) &&& 7).toNat
    if let some wk := workers[s]? then
      let sh ← wk.shard.swap (FlatPacked1Set.empty 1)
      let (sh', added) := sh.insert w
      wk.shard.set sh'
      if added then
        let fr ← wk.frontier.swap #[]
        wk.frontier.set (fr.push w.toNat)
  if violation then
    let mut tot := 0
    for wk in workers do tot := tot + (← wk.shard.get).count
    return { states := tot, safe := false, capped := false, levels := 0 }
  let mut level := 0
  let mut capped := false
  let allBucketRefs := workers.map (·.buckets)
  for _ in [:1000000] do
    let mut totalFrontier := 0
    let mut totalSeen := 0
    for wk in workers do
      totalFrontier := totalFrontier + (← wk.frontier.get).size
      totalSeen := totalSeen + (← wk.shard.get).count
    if totalFrontier == 0 then break
    if maxStates > 0 && totalSeen >= maxStates then
      capped := true
      break
    let mut expTasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty numShards
    for wk in workers do
      let t ← IO.asTask (prio := .dedicated) do
        let myFrontier ← wk.frontier.swap #[]
        let bs := expandShardFrontier1 ctx myFrontier
        wk.buckets.set bs
      expTasks := expTasks.push t
    for t in expTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    let mut dedupTasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty numShards
    let mut sIdx := 0
    for wk in workers do
      let s := sIdx
      let t ← IO.asTask (prio := .dedicated) do
        let mut incoming : Array (Array Nat) := Array.mkEmpty numShards
        for bRef in allBucketRefs do
          let bs ← bRef.get
          incoming := incoming.push (bs.get s)
        let myShard ← wk.shard.swap (FlatPacked1Set.empty 1)
        let (sh', nf, v) := dedupShardIncoming1 ctx incoming myShard
        wk.shard.set sh'
        wk.frontier.set nf
        wk.viol.set v
      dedupTasks := dedupTasks.push t
      sIdx := sIdx + 1
    for t in dedupTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if ← wk.viol.get then violation := true
    if violation then break
    level := level + 1
  let mut total := 0
  for wk in workers do
    total := total + (← wk.shard.get).count
  return { states := total, safe := !violation, capped, levels := level }

/-! ## `Packed2` (≤ 124-bit, SoA 2-lane) Typeclass & Engine -/

class Packed2Model (Ctx : Type) where
  initStates : Ctx → Array Packed2
  checkInv   : Ctx → UInt64 → UInt64 → Bool
  expand     : {α : Type} → (α → UInt64 → UInt64 → α) → Ctx → UInt64 → UInt64 → α → α

structure Frontier2 where
  f0 : Array Nat
  f1 : Array Nat
  deriving Inhabited

namespace Frontier2
@[inline] def empty (cap : Nat := 1024) : Frontier2 :=
  { f0 := Array.mkEmpty cap, f1 := Array.mkEmpty cap }

@[inline] def push (fr : Frontier2) (w0 w1 : UInt64) : Frontier2 :=
  let ⟨f0, f1⟩ := fr
  { f0 := f0.push w0.toNat, f1 := f1.push w1.toNat }

@[inline] def shrink0 (fr : Frontier2) : Frontier2 :=
  let ⟨f0, f1⟩ := fr
  { f0 := f0.shrink 0, f1 := f1.shrink 0 }

@[inline] def size (fr : Frontier2) : Nat := fr.f0.size
@[inline] def isEmpty (fr : Frontier2) : Bool := fr.f0.isEmpty
end Frontier2

structure Seq2State (Ctx : Type) where
  seen      : FlatPacked2Set
  next      : Frontier2
  ctx       : Ctx
  maxStates : Nat
  viol      : Bool
  capped    : Bool

@[inline] def emitSeq2 {Ctx : Type} [Packed2Model Ctx] (st : Seq2State Ctx) (w0 w1 : UInt64) : Seq2State Ctx :=
  if st.viol || st.capped then st
  else if st.seen.contains w0 w1 then st
  else
    let ⟨seen, next, ctx, maxStates, _, _⟩ := st
    let (seen', added) := seen.insert w0 w1
    if added then
      if !Packed2Model.checkInv ctx w0 w1 then
        { seen := seen', next, ctx, maxStates, viol := true, capped := false }
      else if maxStates > 0 && seen'.count >= maxStates then
        { seen := seen', next := next.push w0 w1, ctx, maxStates, viol := false, capped := true }
      else
        { seen := seen', next := next.push w0 w1, ctx, maxStates, viol := false, capped := false }
    else
      { seen := seen', next, ctx, maxStates, viol := false, capped := false }

@[specialize] def expandLevelSeq2 {Ctx : Type} [Packed2Model Ctx]
    (cur : Frontier2) (rem i : Nat) (st : Seq2State Ctx) : Seq2State Ctx :=
  match rem with
  | 0 => st
  | rem' + 1 =>
    if h0 : i < cur.f0.size then
      if h1 : i < cur.f1.size then
        if st.viol || st.capped then st
        else
          let w0 := cur.f0[i].toUInt64
          let w1 := cur.f1[i].toUInt64
          let st' := Packed2Model.expand emitSeq2 st.ctx w0 w1 st
          expandLevelSeq2 cur rem' (i + 1) st'
      else st
    else st

@[specialize] def runPacked2Seq {Ctx : Type} [Packed2Model Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initPow2 : Nat := 16) : PackedResult :=
  let init := Packed2Model.initStates ctx
  let rec seedInit (rem i : Nat) (st : Seq2State Ctx) : Seq2State Ctx :=
    match rem with
    | 0 => st
    | rem' + 1 =>
      if hi : i < init.size then
        let w := init[i]
        seedInit rem' (i + 1) (emitSeq2 st w.w0 w.w1)
      else st
  let st0 := seedInit init.size 0 {
    seen := FlatPacked2Set.empty initPow2
    next := Frontier2.empty 1024
    ctx, maxStates, viol := false, capped := false
  }
  if st0.viol then
    { states := st0.seen.count, safe := false, capped := false, levels := 0 }
  else if st0.capped then
    { states := st0.seen.count, safe := true, capped := true, levels := 0 }
  else
    let rec bfs (fuel lvl : Nat) (seen : FlatPacked2Set) (cur next : Frontier2) : PackedResult :=
      match fuel with
      | 0 => { states := seen.count, safe := true, capped := true, levels := lvl }
      | fuel' + 1 =>
        if cur.isEmpty then
          { states := seen.count, safe := true, capped := false, levels := lvl }
        else
          let res := expandLevelSeq2 cur cur.size 0 {
            seen, next := next.shrink0, ctx, maxStates, viol := false, capped := false
          }
          if res.viol then
            { states := res.seen.count, safe := false, capped := false, levels := lvl + 1 }
          else if res.capped then
            { states := res.seen.count, safe := true, capped := true, levels := lvl + 1 }
          else
            bfs fuel' (lvl + 1) res.seen res.next cur
    bfs 1000000 0 st0.seen st0.next (Frontier2.empty 1024)

structure Buckets2_8 where
  b0 : Frontier2
  b1 : Frontier2
  b2 : Frontier2
  b3 : Frontier2
  b4 : Frontier2
  b5 : Frontier2
  b6 : Frontier2
  b7 : Frontier2
  deriving Inhabited

namespace Buckets2_8
def empty : Buckets2_8 :=
  { b0 := Frontier2.empty 256, b1 := Frontier2.empty 256, b2 := Frontier2.empty 256, b3 := Frontier2.empty 256,
    b4 := Frontier2.empty 256, b5 := Frontier2.empty 256, b6 := Frontier2.empty 256, b7 := Frontier2.empty 256 }

@[inline] def get (b : Buckets2_8) (s : Nat) : Frontier2 :=
  match s with
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3
  | 4 => b.b4 | 5 => b.b5 | 6 => b.b6 | _ => b.b7
end Buckets2_8

structure Par2ExpState where
  b0 : Frontier2
  b1 : Frontier2
  b2 : Frontier2
  b3 : Frontier2
  b4 : Frontier2
  b5 : Frontier2
  b6 : Frontier2
  b7 : Frontier2

@[inline] def emitPar2 (acc : Par2ExpState) (w0 w1 : UInt64) : Par2ExpState :=
  let ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := acc
  let dst := (mix64 (w0 ^^^ mix64 w1)) &&& 7
  if dst == 0 then { b0 := b0.push w0 w1, b1, b2, b3, b4, b5, b6, b7 }
  else if dst == 1 then { b0, b1 := b1.push w0 w1, b2, b3, b4, b5, b6, b7 }
  else if dst == 2 then { b0, b1, b2 := b2.push w0 w1, b3, b4, b5, b6, b7 }
  else if dst == 3 then { b0, b1, b2, b3 := b3.push w0 w1, b4, b5, b6, b7 }
  else if dst == 4 then { b0, b1, b2, b3, b4 := b4.push w0 w1, b5, b6, b7 }
  else if dst == 5 then { b0, b1, b2, b3, b4, b5 := b5.push w0 w1, b6, b7 }
  else if dst == 6 then { b0, b1, b2, b3, b4, b5, b6 := b6.push w0 w1, b7 }
  else { b0, b1, b2, b3, b4, b5, b6, b7 := b7.push w0 w1 }

@[inline] def expandShardFrontier2 {Ctx : Type} [Packed2Model Ctx]
    (ctx : @& Ctx) (myFrontier : Frontier2) : Buckets2_8 :=
  let rec go (rem i : Nat) (st : Par2ExpState) : Par2ExpState :=
    match rem with
    | 0 => st
    | rem' + 1 =>
      if h0 : i < myFrontier.f0.size then
        if h1 : i < myFrontier.f1.size then
          let w0 := myFrontier.f0[i].toUInt64
          let w1 := myFrontier.f1[i].toUInt64
          let st' := Packed2Model.expand emitPar2 ctx w0 w1 st
          go rem' (i + 1) st'
        else st
      else st
  let init : Par2ExpState := {
    b0 := Frontier2.empty 256, b1 := Frontier2.empty 256, b2 := Frontier2.empty 256, b3 := Frontier2.empty 256,
    b4 := Frontier2.empty 256, b5 := Frontier2.empty 256, b6 := Frontier2.empty 256, b7 := Frontier2.empty 256
  }
  let res := go myFrontier.size 0 init
  { b0 := res.b0, b1 := res.b1, b2 := res.b2, b3 := res.b3,
    b4 := res.b4, b5 := res.b5, b6 := res.b6, b7 := res.b7 }

@[inline] def dedupShardIncoming2 {Ctx : Type} [Packed2Model Ctx]
    (ctx : @& Ctx) (incoming : Array Frontier2) (myShard : FlatPacked2Set) :
    FlatPacked2Set × Frontier2 × Bool :=
  let rec goFr (fr : Frontier2) (rem i : Nat) (sh : FlatPacked2Set) (nxt : Frontier2) (viol : Bool) :
      FlatPacked2Set × Frontier2 × Bool :=
    match rem with
    | 0 => (sh, nxt, viol)
    | rem' + 1 =>
      if viol then (sh, nxt, true)
      else if h0 : i < fr.f0.size then
        if h1 : i < fr.f1.size then
          let w0 := fr.f0[i].toUInt64
          let w1 := fr.f1[i].toUInt64
          if sh.contains w0 w1 then
            goFr fr rem' (i + 1) sh nxt false
          else
            let (sh', added) := sh.insert w0 w1
            if added then
              if !Packed2Model.checkInv ctx w0 w1 then
                (sh', nxt, true)
              else
                goFr fr rem' (i + 1) sh' (nxt.push w0 w1) false
            else
              goFr fr rem' (i + 1) sh' nxt false
        else (sh, nxt, viol)
      else (sh, nxt, viol)
  let rec goTid (rem tid : Nat) (sh : FlatPacked2Set) (nxt : Frontier2) (viol : Bool) :
      FlatPacked2Set × Frontier2 × Bool :=
    match rem with
    | 0 => (sh, nxt, viol)
    | rem' + 1 =>
      if viol then (sh, nxt, true)
      else if htid : tid < incoming.size then
        let fr := incoming[tid]
        let (sh', nxt', v') := goFr fr fr.size 0 sh nxt false
        goTid rem' (tid + 1) sh' nxt' v'
      else (sh, nxt, viol)
  goTid incoming.size 0 myShard (Frontier2.empty 1024) false

structure Worker2Refs where
  shard    : IO.Ref FlatPacked2Set
  frontier : IO.Ref Frontier2
  buckets  : IO.Ref Buckets2_8
  viol     : IO.Ref Bool

@[inline] def runPacked2Par {Ctx : Type} [Packed2Model Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initShardPow2 : Nat := 14) : IO PackedResult := do
  let numShards := 8
  let mut workers : Array Worker2Refs := Array.mkEmpty numShards
  for _ in [:numShards] do
    workers := workers.push {
      shard    := ← IO.mkRef (FlatPacked2Set.empty initShardPow2)
      frontier := ← IO.mkRef (Frontier2.empty 64)
      buckets  := ← IO.mkRef Buckets2_8.empty
      viol     := ← IO.mkRef false
    }
  let mut violation := false
  for w in Packed2Model.initStates ctx do
    if !Packed2Model.checkInv ctx w.w0 w.w1 then
      violation := true
    let s := ((mix64 (w.w0 ^^^ mix64 w.w1)) &&& 7).toNat
    if let some wk := workers[s]? then
      let sh ← wk.shard.swap (FlatPacked2Set.empty 1)
      let (sh', added) := sh.insert w.w0 w.w1
      wk.shard.set sh'
      if added then
        let fr ← wk.frontier.swap (Frontier2.empty 1)
        wk.frontier.set (fr.push w.w0 w.w1)
  if violation then
    let mut tot := 0
    for wk in workers do tot := tot + (← wk.shard.get).count
    return { states := tot, safe := false, capped := false, levels := 0 }
  let mut level := 0
  let mut capped := false
  let allBucketRefs := workers.map (·.buckets)
  for _ in [:1000000] do
    let mut totalFrontier := 0
    let mut totalSeen := 0
    for wk in workers do
      totalFrontier := totalFrontier + (← wk.frontier.get).size
      totalSeen := totalSeen + (← wk.shard.get).count
    if totalFrontier == 0 then break
    if maxStates > 0 && totalSeen >= maxStates then
      capped := true
      break
    let mut expTasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty numShards
    for wk in workers do
      let t ← IO.asTask (prio := .dedicated) do
        let myFrontier ← wk.frontier.swap (Frontier2.empty 1)
        let bs := expandShardFrontier2 ctx myFrontier
        wk.buckets.set bs
      expTasks := expTasks.push t
    for t in expTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    let mut dedupTasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty numShards
    let mut sIdx := 0
    for wk in workers do
      let s := sIdx
      let t ← IO.asTask (prio := .dedicated) do
        let mut incoming : Array Frontier2 := Array.mkEmpty numShards
        for bRef in allBucketRefs do
          let bs ← bRef.get
          incoming := incoming.push (bs.get s)
        let myShard ← wk.shard.swap (FlatPacked2Set.empty 1)
        let (sh', nf, v) := dedupShardIncoming2 ctx incoming myShard
        wk.shard.set sh'
        wk.frontier.set nf
        wk.viol.set v
      dedupTasks := dedupTasks.push t
      sIdx := sIdx + 1
    for t in dedupTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if ← wk.viol.get then violation := true
    if violation then break
    level := level + 1
  let mut total := 0
  for wk in workers do
    total := total + (← wk.shard.get).count
  return { states := total, safe := !violation, capped, levels := level }

end Veil.ModelChecker.Packed

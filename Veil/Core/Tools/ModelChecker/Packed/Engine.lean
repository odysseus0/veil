module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.FlatSet
public import Std.Data.HashMap

/-!
# Typeclass-Specialized 1-Thread and 8-Thread Sharded Packed BFS Engine (`Packed1`, `Packed2`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Using `Packed1Model` / `Packed2Model` typeclasses guarantees Lean's specializer
monomorphizes `expand`, `checkInv`, `checkTerm`, and `emit` completely to unboxed `uint64_t`
registers — zero `lean_box_uint64`, zero `lean_apply_*`, zero closure allocations.

Counterexample shortest-path reconstruction (`reconstructPacked1Path`, `reconstructPacked2Path`)
runs ONLY when a violation is detected, adding zero overhead to the SAFE hot path.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

/-- Kind of violation detected by packed BFS. -/
inductive PackedViolationKind where
  | safety
  | deadlock
  deriving Repr, Inhabited, DecidableEq

/-- Result of packed BFS exploration. -/
structure PackedResult where
  states    : Nat
  safe      : Bool
  capped    : Bool
  levels    : Nat
  cancelled : Bool := false
  violKind  : Option PackedViolationKind := none
  violW0    : UInt64 := 0
  violW1    : UInt64 := 0
  violW2    : UInt64 := 0
  violW3    : UInt64 := 0
  deriving Repr, Inhabited

/-! ## `Packed1` (≤ 62-bit) Typeclass & Engine -/

class Packed1Model (Ctx : Type) where
  initStates : Ctx → Array UInt64
  checkInv   : Ctx → UInt64 → Bool
  checkTerm  : Ctx → UInt64 → Bool := fun _ _ => true
  expand     : {α : Type} → (α → UInt64 → α) → Ctx → UInt64 → α → α

structure Seq1State (Ctx : Type) where
  seen         : FlatPacked1Set
  next         : Array Nat
  ctx          : Ctx
  maxStates    : Nat
  viol         : Bool
  violDeadlock : Bool
  violW        : UInt64
  hadSucc      : Bool
  capped       : Bool

@[inline] def emitSeq1 {Ctx : Type} [Packed1Model Ctx] (st : Seq1State Ctx) (w : UInt64) : Seq1State Ctx :=
  if st.viol || st.capped then st
  else if st.seen.contains w then
    if st.hadSucc then st else { st with hadSucc := true }
  else
    let ⟨seen, next, ctx, maxStates, _, _, _, _, _⟩ := st
    let (seen', added) := seen.insert w
    if added then
      if !Packed1Model.checkInv ctx w then
        { seen := seen', next, ctx, maxStates, viol := true, violDeadlock := false, violW := w, hadSucc := true, capped := false }
      else if maxStates > 0 && seen'.count >= maxStates then
        { seen := seen', next := next.push w.toNat, ctx, maxStates, viol := false, violDeadlock := false, violW := 0, hadSucc := true, capped := true }
      else
        { seen := seen', next := next.push w.toNat, ctx, maxStates, viol := false, violDeadlock := false, violW := 0, hadSucc := true, capped := false }
    else
      { seen := seen', next, ctx, maxStates, viol := false, violDeadlock := false, violW := 0, hadSucc := true, capped := false }

@[specialize] def expandLevelSeq1 {Ctx : Type} [Packed1Model Ctx]
    (cur : Array Nat) (rem i : Nat) (st : Seq1State Ctx) : Seq1State Ctx :=
  match rem with
  | 0 => st
  | rem' + 1 =>
    if hi : i < cur.size then
      if st.viol || st.capped then st
      else
        let w := cur[i].toUInt64
        let isTerm := Packed1Model.checkTerm st.ctx w
        let st0 := if isTerm then st else { st with hadSucc := false }
        let st' := Packed1Model.expand emitSeq1 st0.ctx w st0
        if !isTerm && !st'.viol && !st'.hadSucc then
          { st' with viol := true, violDeadlock := true, violW := w }
        else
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
    ctx, maxStates, viol := false, violDeadlock := false, violW := 0, hadSucc := true, capped := false
  }
  if st0.viol then
    { states := st0.seen.count, safe := false, capped := false, levels := 0,
      violKind := some .safety, violW0 := st0.violW }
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
            seen, next := next.shrink 0, ctx, maxStates,
            viol := false, violDeadlock := false, violW := 0, hadSucc := true, capped := false
          }
          if res.viol then
            if res.violDeadlock then
              { states := res.seen.count, safe := false, capped := false, levels := lvl,
                violKind := some .deadlock, violW0 := res.violW }
            else
              { states := res.seen.count, safe := false, capped := false, levels := lvl + 1,
                violKind := some .safety, violW0 := res.violW }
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

@[inline] def Par1ExpState.totalLen (st : Par1ExpState) : Nat :=
  st.b0.size + st.b1.size + st.b2.size + st.b3.size +
  st.b4.size + st.b5.size + st.b6.size + st.b7.size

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
    (ctx : @& Ctx) (myFrontier : Array Nat) : Buckets1_8 × Bool × UInt64 :=
  let rec go (rem i : Nat) (st : Par1ExpState) : Par1ExpState × Bool × UInt64 :=
    match rem with
    | 0 => (st, false, 0)
    | rem' + 1 =>
      if hi : i < myFrontier.size then
        let w := myFrontier[i].toUInt64
        if Packed1Model.checkTerm ctx w then
          let st' := Packed1Model.expand emitPar1 ctx w st
          go rem' (i + 1) st'
        else
          let prevLen := st.totalLen
          let st' := Packed1Model.expand emitPar1 ctx w st
          if st'.totalLen == prevLen then
            (st', true, w)
          else
            go rem' (i + 1) st'
      else (st, false, 0)
  let init : Par1ExpState := {
    b0 := Array.mkEmpty 256, b1 := Array.mkEmpty 256, b2 := Array.mkEmpty 256, b3 := Array.mkEmpty 256,
    b4 := Array.mkEmpty 256, b5 := Array.mkEmpty 256, b6 := Array.mkEmpty 256, b7 := Array.mkEmpty 256
  }
  let (res, dl, dlW) := go myFrontier.size 0 init
  ({ b0 := res.b0, b1 := res.b1, b2 := res.b2, b3 := res.b3,
     b4 := res.b4, b5 := res.b5, b6 := res.b6, b7 := res.b7 }, dl, dlW)

@[inline] def dedupShardIncoming1 {Ctx : Type} [Packed1Model Ctx]
    (ctx : @& Ctx) (incoming : Array (Array Nat)) (myShard : FlatPacked1Set) :
    FlatPacked1Set × Array Nat × Bool × UInt64 :=
  let rec goArr (arr : Array Nat) (rem i : Nat) (sh : FlatPacked1Set) (nxt : Array Nat)
      (viol : Bool) (violW : UInt64) : FlatPacked1Set × Array Nat × Bool × UInt64 :=
    match rem with
    | 0 => (sh, nxt, viol, violW)
    | rem' + 1 =>
      if viol then (sh, nxt, true, violW)
      else if hi : i < arr.size then
        let w := arr[i].toUInt64
        if sh.contains w then
          goArr arr rem' (i + 1) sh nxt false 0
        else
          let (sh', added) := sh.insert w
          if added then
            if !Packed1Model.checkInv ctx w then
              (sh', nxt, true, w)
            else
              goArr arr rem' (i + 1) sh' (nxt.push w.toNat) false 0
          else
            goArr arr rem' (i + 1) sh' nxt false 0
      else (sh, nxt, viol, violW)
  let rec goTid (rem tid : Nat) (sh : FlatPacked1Set) (nxt : Array Nat)
      (viol : Bool) (violW : UInt64) : FlatPacked1Set × Array Nat × Bool × UInt64 :=
    match rem with
    | 0 => (sh, nxt, viol, violW)
    | rem' + 1 =>
      if viol then (sh, nxt, true, violW)
      else if htid : tid < incoming.size then
        let arr := incoming[tid]
        let (sh', nxt', v', vw') := goArr arr arr.size 0 sh nxt false 0
        goTid rem' (tid + 1) sh' nxt' v' vw'
      else (sh, nxt, viol, violW)
  goTid incoming.size 0 myShard (Array.mkEmpty 1024) false 0

structure Worker1Refs where
  shard    : IO.Ref FlatPacked1Set
  frontier : IO.Ref (Array Nat)
  buckets  : IO.Ref Buckets1_8
  viol     : IO.Ref Bool
  violW    : IO.Ref UInt64

@[inline] def runPacked1Par {Ctx : Type} [Packed1Model Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initShardPow2 : Nat := 14)
    (cancelToken? : Option IO.CancelToken := none) : IO PackedResult := do
  let numShards := 8
  let mut workers : Array Worker1Refs := Array.mkEmpty numShards
  for _ in [:numShards] do
    workers := workers.push {
      shard    := ← IO.mkRef (FlatPacked1Set.empty initShardPow2)
      frontier := ← IO.mkRef #[]
      buckets  := ← IO.mkRef Buckets1_8.empty
      viol     := ← IO.mkRef false
      violW    := ← IO.mkRef 0
    }
  let mut violation := false
  let mut violKind? : Option PackedViolationKind := none
  let mut violW : UInt64 := 0
  for w in Packed1Model.initStates ctx do
    if !violation && !Packed1Model.checkInv ctx w then
      violation := true
      violKind? := some .safety
      violW := w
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
    return { states := tot, safe := false, capped := false, levels := 0,
             violKind := violKind?, violW0 := violW }
  let mut level := 0
  let mut capped := false
  let mut cancelled := false
  let allBucketRefs := workers.map (·.buckets)
  for _ in [:1000000] do
    if let some tk := cancelToken? then
      if ← tk.isSet then
        cancelled := true
        break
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
        let (bs, dl, dlW) := expandShardFrontier1 ctx myFrontier
        wk.buckets.set bs
        wk.viol.set dl
        wk.violW.set dlW
      expTasks := expTasks.push t
    for t in expTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true
        violKind? := some .deadlock
        violW := ← wk.violW.get
    if violation then break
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
        let (sh', nf, v, vw) := dedupShardIncoming1 ctx incoming myShard
        wk.shard.set sh'
        wk.frontier.set nf
        wk.viol.set v
        wk.violW.set vw
      dedupTasks := dedupTasks.push t
      sIdx := sIdx + 1
    for t in dedupTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true
        violKind? := some .safety
        violW := ← wk.violW.get
    if violation then
      level := level + 1
      break
    level := level + 1
  let mut total := 0
  for wk in workers do
    total := total + (← wk.shard.get).count
  return { states := total, safe := !violation, capped, levels := level, cancelled,
           violKind := violKind?, violW0 := violW }

/-! ## Violation-Only Shortest-Path Reconstruction for `Packed1` (Zero Cost on SAFE Path) -/

structure Trace1Acc where
  parent : Std.HashMap UInt64 (Option UInt64)
  next   : Array UInt64
  src    : UInt64
  target : UInt64
  found  : Bool

@[inline] def emitTrace1 (acc : Trace1Acc) (w : UInt64) : Trace1Acc :=
  if acc.found then acc
  else if acc.parent.contains w then acc
  else
    let ⟨parent, next, src, target, _⟩ := acc
    let parent' := parent.insert w (some src)
    if w == target then
      { parent := parent', next, src, target, found := true }
    else
      { parent := parent', next := next.push w, src, target, found := false }

/-- Reconstruct a shortest packed-state path `#[w_0, w_1, ..., target]` from an initial state
    to `target` (within `maxDepth` transitions). Called ONLY after a violation is detected. -/
@[specialize] def reconstructPacked1Path {Ctx : Type} [Packed1Model Ctx]
    (ctx : Ctx) (target : UInt64) (maxDepth : Nat) : Option (Array UInt64) :=
  let init := Packed1Model.initStates ctx
  let rec seedInit (rem i : Nat) (parent : Std.HashMap UInt64 (Option UInt64))
      (cur : Array UInt64) (found : Bool) : Std.HashMap UInt64 (Option UInt64) × Array UInt64 × Bool :=
    match rem with
    | 0 => (parent, cur, found)
    | rem' + 1 =>
      if hi : i < init.size then
        let w := init[i]
        if parent.contains w then
          seedInit rem' (i + 1) parent cur found
        else
          let parent' := parent.insert w none
          if w == target then
            (parent', cur, true)
          else
            seedInit rem' (i + 1) parent' (cur.push w) found
      else (parent, cur, found)
  let (parent0, cur0, found0) := seedInit init.size 0 {} (Array.mkEmpty init.size) false
  let backtrack (parent : Std.HashMap UInt64 (Option UInt64)) : Array UInt64 :=
    let rec go (fuel : Nat) (cur : UInt64) (rev : Array UInt64) : Array UInt64 :=
      match fuel with
      | 0 => rev.reverse
      | fuel' + 1 =>
        match parent.get? cur with
        | some (some p) => go fuel' p (rev.push p)
        | _ => rev.reverse
    go (maxDepth + 1) target #[target]
  if found0 then
    some #[target]
  else
    let rec expandCur (cur : Array UInt64) (rem i : Nat) (acc : Trace1Acc) : Trace1Acc :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        if acc.found then acc
        else if hi : i < cur.size then
          let w := cur[i]
          let acc' := Packed1Model.expand emitTrace1 ctx w { acc with src := w }
          expandCur cur rem' (i + 1) acc'
        else acc
    let rec bfs (fuel : Nat) (parent : Std.HashMap UInt64 (Option UInt64)) (cur : Array UInt64) : Option (Array UInt64) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if cur.isEmpty then none
        else
          let res := expandCur cur cur.size 0 { parent, next := Array.mkEmpty 256, src := 0, target, found := false }
          if res.found then
            some (backtrack res.parent)
          else
            bfs fuel' res.parent res.next
    bfs maxDepth parent0 cur0

/-! ## `Packed2` (≤ 124-bit, SoA 2-lane) Typeclass & Engine -/

class Packed2Model (Ctx : Type) where
  initStates : Ctx → Array Packed2
  checkInv   : Ctx → UInt64 → UInt64 → Bool
  checkTerm  : Ctx → UInt64 → UInt64 → Bool := fun _ _ _ => true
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
  seen         : FlatPacked2Set
  next         : Frontier2
  ctx          : Ctx
  maxStates    : Nat
  viol         : Bool
  violDeadlock : Bool
  violW0       : UInt64
  violW1       : UInt64
  hadSucc      : Bool
  capped       : Bool

@[inline] def emitSeq2 {Ctx : Type} [Packed2Model Ctx] (st : Seq2State Ctx) (w0 w1 : UInt64) : Seq2State Ctx :=
  if st.viol || st.capped then st
  else if st.seen.contains w0 w1 then
    if st.hadSucc then st else { st with hadSucc := true }
  else
    let ⟨seen, next, ctx, maxStates, _, _, _, _, _, _⟩ := st
    let (seen', added) := seen.insert w0 w1
    if added then
      if !Packed2Model.checkInv ctx w0 w1 then
        { seen := seen', next, ctx, maxStates, viol := true, violDeadlock := false, violW0 := w0, violW1 := w1, hadSucc := true, capped := false }
      else if maxStates > 0 && seen'.count >= maxStates then
        { seen := seen', next := next.push w0 w1, ctx, maxStates, viol := false, violDeadlock := false, violW0 := 0, violW1 := 0, hadSucc := true, capped := true }
      else
        { seen := seen', next := next.push w0 w1, ctx, maxStates, viol := false, violDeadlock := false, violW0 := 0, violW1 := 0, hadSucc := true, capped := false }
    else
      { seen := seen', next, ctx, maxStates, viol := false, violDeadlock := false, violW0 := 0, violW1 := 0, hadSucc := true, capped := false }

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
          let isTerm := Packed2Model.checkTerm st.ctx w0 w1
          let st0 := if isTerm then st else { st with hadSucc := false }
          let st' := Packed2Model.expand emitSeq2 st0.ctx w0 w1 st0
          if !isTerm && !st'.viol && !st'.hadSucc then
            { st' with viol := true, violDeadlock := true, violW0 := w0, violW1 := w1 }
          else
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
    ctx, maxStates, viol := false, violDeadlock := false, violW0 := 0, violW1 := 0, hadSucc := true, capped := false
  }
  if st0.viol then
    { states := st0.seen.count, safe := false, capped := false, levels := 0,
      violKind := some .safety, violW0 := st0.violW0, violW1 := st0.violW1 }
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
            seen, next := next.shrink0, ctx, maxStates,
            viol := false, violDeadlock := false, violW0 := 0, violW1 := 0, hadSucc := true, capped := false
          }
          if res.viol then
            if res.violDeadlock then
              { states := res.seen.count, safe := false, capped := false, levels := lvl,
                violKind := some .deadlock, violW0 := res.violW0, violW1 := res.violW1 }
            else
              { states := res.seen.count, safe := false, capped := false, levels := lvl + 1,
                violKind := some .safety, violW0 := res.violW0, violW1 := res.violW1 }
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

@[inline] def Par2ExpState.totalLen (st : Par2ExpState) : Nat :=
  st.b0.size + st.b1.size + st.b2.size + st.b3.size +
  st.b4.size + st.b5.size + st.b6.size + st.b7.size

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
    (ctx : @& Ctx) (myFrontier : Frontier2) : Buckets2_8 × Bool × UInt64 × UInt64 :=
  let rec go (rem i : Nat) (st : Par2ExpState) : Par2ExpState × Bool × UInt64 × UInt64 :=
    match rem with
    | 0 => (st, false, 0, 0)
    | rem' + 1 =>
      if h0 : i < myFrontier.f0.size then
        if h1 : i < myFrontier.f1.size then
          let w0 := myFrontier.f0[i].toUInt64
          let w1 := myFrontier.f1[i].toUInt64
          if Packed2Model.checkTerm ctx w0 w1 then
            let st' := Packed2Model.expand emitPar2 ctx w0 w1 st
            go rem' (i + 1) st'
          else
            let prevLen := st.totalLen
            let st' := Packed2Model.expand emitPar2 ctx w0 w1 st
            if st'.totalLen == prevLen then
              (st', true, w0, w1)
            else
              go rem' (i + 1) st'
        else (st, false, 0, 0)
      else (st, false, 0, 0)
  let init : Par2ExpState := {
    b0 := Frontier2.empty 256, b1 := Frontier2.empty 256, b2 := Frontier2.empty 256, b3 := Frontier2.empty 256,
    b4 := Frontier2.empty 256, b5 := Frontier2.empty 256, b6 := Frontier2.empty 256, b7 := Frontier2.empty 256
  }
  let (res, dl, dl0, dl1) := go myFrontier.size 0 init
  ({ b0 := res.b0, b1 := res.b1, b2 := res.b2, b3 := res.b3,
     b4 := res.b4, b5 := res.b5, b6 := res.b6, b7 := res.b7 }, dl, dl0, dl1)

@[inline] def dedupShardIncoming2 {Ctx : Type} [Packed2Model Ctx]
    (ctx : @& Ctx) (incoming : Array Frontier2) (myShard : FlatPacked2Set) :
    FlatPacked2Set × Frontier2 × Bool × UInt64 × UInt64 :=
  let rec goFr (fr : Frontier2) (rem i : Nat) (sh : FlatPacked2Set) (nxt : Frontier2)
      (viol : Bool) (v0 v1 : UInt64) : FlatPacked2Set × Frontier2 × Bool × UInt64 × UInt64 :=
    match rem with
    | 0 => (sh, nxt, viol, v0, v1)
    | rem' + 1 =>
      if viol then (sh, nxt, true, v0, v1)
      else if h0 : i < fr.f0.size then
        if h1 : i < fr.f1.size then
          let w0 := fr.f0[i].toUInt64
          let w1 := fr.f1[i].toUInt64
          if sh.contains w0 w1 then
            goFr fr rem' (i + 1) sh nxt false 0 0
          else
            let (sh', added) := sh.insert w0 w1
            if added then
              if !Packed2Model.checkInv ctx w0 w1 then
                (sh', nxt, true, w0, w1)
              else
                goFr fr rem' (i + 1) sh' (nxt.push w0 w1) false 0 0
            else
              goFr fr rem' (i + 1) sh' nxt false 0 0
        else (sh, nxt, viol, v0, v1)
      else (sh, nxt, viol, v0, v1)
  let rec goTid (rem tid : Nat) (sh : FlatPacked2Set) (nxt : Frontier2)
      (viol : Bool) (v0 v1 : UInt64) : FlatPacked2Set × Frontier2 × Bool × UInt64 × UInt64 :=
    match rem with
    | 0 => (sh, nxt, viol, v0, v1)
    | rem' + 1 =>
      if viol then (sh, nxt, true, v0, v1)
      else if htid : tid < incoming.size then
        let fr := incoming[tid]
        let (sh', nxt', v', w0', w1') := goFr fr fr.size 0 sh nxt false 0 0
        goTid rem' (tid + 1) sh' nxt' v' w0' w1'
      else (sh, nxt, viol, v0, v1)
  goTid incoming.size 0 myShard (Frontier2.empty 1024) false 0 0

structure Worker2Refs where
  shard    : IO.Ref FlatPacked2Set
  frontier : IO.Ref Frontier2
  buckets  : IO.Ref Buckets2_8
  viol     : IO.Ref Bool
  violW0   : IO.Ref UInt64
  violW1   : IO.Ref UInt64

@[inline] def runPacked2Par {Ctx : Type} [Packed2Model Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initShardPow2 : Nat := 14)
    (cancelToken? : Option IO.CancelToken := none) : IO PackedResult := do
  let numShards := 8
  let mut workers : Array Worker2Refs := Array.mkEmpty numShards
  for _ in [:numShards] do
    workers := workers.push {
      shard    := ← IO.mkRef (FlatPacked2Set.empty initShardPow2)
      frontier := ← IO.mkRef (Frontier2.empty 64)
      buckets  := ← IO.mkRef Buckets2_8.empty
      viol     := ← IO.mkRef false
      violW0   := ← IO.mkRef 0
      violW1   := ← IO.mkRef 0
    }
  let mut violation := false
  let mut violKind? : Option PackedViolationKind := none
  let mut violW0 : UInt64 := 0
  let mut violW1 : UInt64 := 0
  for w in Packed2Model.initStates ctx do
    if !violation && !Packed2Model.checkInv ctx w.w0 w.w1 then
      violation := true
      violKind? := some .safety
      violW0 := w.w0
      violW1 := w.w1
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
    return { states := tot, safe := false, capped := false, levels := 0,
             violKind := violKind?, violW0, violW1 }
  let mut level := 0
  let mut capped := false
  let mut cancelled := false
  let allBucketRefs := workers.map (·.buckets)
  for _ in [:1000000] do
    if let some tk := cancelToken? then
      if ← tk.isSet then
        cancelled := true
        break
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
        let (bs, dl, dl0, dl1) := expandShardFrontier2 ctx myFrontier
        wk.buckets.set bs
        wk.viol.set dl
        wk.violW0.set dl0
        wk.violW1.set dl1
      expTasks := expTasks.push t
    for t in expTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true
        violKind? := some .deadlock
        violW0 := ← wk.violW0.get
        violW1 := ← wk.violW1.get
    if violation then break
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
        let (sh', nf, v, v0, v1) := dedupShardIncoming2 ctx incoming myShard
        wk.shard.set sh'
        wk.frontier.set nf
        wk.viol.set v
        wk.violW0.set v0
        wk.violW1.set v1
      dedupTasks := dedupTasks.push t
      sIdx := sIdx + 1
    for t in dedupTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true
        violKind? := some .safety
        violW0 := ← wk.violW0.get
        violW1 := ← wk.violW1.get
    if violation then
      level := level + 1
      break
    level := level + 1
  let mut total := 0
  for wk in workers do
    total := total + (← wk.shard.get).count
  return { states := total, safe := !violation, capped, levels := level, cancelled,
           violKind := violKind?, violW0, violW1 }

/-! ## Violation-Only Shortest-Path Reconstruction for `Packed2` (Zero Cost on SAFE Path) -/

structure Trace2Acc where
  parent : Std.HashMap Packed2 (Option Packed2)
  next   : Array Packed2
  src    : Packed2
  target : Packed2
  found  : Bool

@[inline] def emitTrace2 (acc : Trace2Acc) (w0 w1 : UInt64) : Trace2Acc :=
  if acc.found then acc
  else
    let w : Packed2 := ⟨w0, w1⟩
    if acc.parent.contains w then acc
    else
      let ⟨parent, next, src, target, _⟩ := acc
      let parent' := parent.insert w (some src)
      if w == target then
        { parent := parent', next, src, target, found := true }
      else
        { parent := parent', next := next.push w, src, target, found := false }

/-- Reconstruct a shortest packed-state path `#[w_0, w_1, ..., target]` from an initial state
    to `target` (within `maxDepth` transitions). Called ONLY after a violation is detected. -/
@[specialize] def reconstructPacked2Path {Ctx : Type} [Packed2Model Ctx]
    (ctx : Ctx) (target : Packed2) (maxDepth : Nat) : Option (Array Packed2) :=
  let init := Packed2Model.initStates ctx
  let rec seedInit (rem i : Nat) (parent : Std.HashMap Packed2 (Option Packed2))
      (cur : Array Packed2) (found : Bool) : Std.HashMap Packed2 (Option Packed2) × Array Packed2 × Bool :=
    match rem with
    | 0 => (parent, cur, found)
    | rem' + 1 =>
      if hi : i < init.size then
        let w := init[i]
        if parent.contains w then
          seedInit rem' (i + 1) parent cur found
        else
          let parent' := parent.insert w none
          if w == target then
            (parent', cur, true)
          else
            seedInit rem' (i + 1) parent' (cur.push w) found
      else (parent, cur, found)
  let (parent0, cur0, found0) := seedInit init.size 0 {} (Array.mkEmpty init.size) false
  let backtrack (parent : Std.HashMap Packed2 (Option Packed2)) : Array Packed2 :=
    let rec go (fuel : Nat) (cur : Packed2) (rev : Array Packed2) : Array Packed2 :=
      match fuel with
      | 0 => rev.reverse
      | fuel' + 1 =>
        match parent.get? cur with
        | some (some p) => go fuel' p (rev.push p)
        | _ => rev.reverse
    go (maxDepth + 1) target #[target]
  if found0 then
    some #[target]
  else
    let rec expandCur (cur : Array Packed2) (rem i : Nat) (acc : Trace2Acc) : Trace2Acc :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        if acc.found then acc
        else if hi : i < cur.size then
          let w := cur[i]
          let acc' := Packed2Model.expand emitTrace2 ctx w.w0 w.w1 { acc with src := w }
          expandCur cur rem' (i + 1) acc'
        else acc
    let rec bfs (fuel : Nat) (parent : Std.HashMap Packed2 (Option Packed2)) (cur : Array Packed2) : Option (Array Packed2) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if cur.isEmpty then none
        else
          let res := expandCur cur cur.size 0 { parent, next := Array.mkEmpty 256, src := ⟨0, 0⟩, target, found := false }
          if res.found then
            some (backtrack res.parent)
          else
            bfs fuel' res.parent res.next
    bfs maxDepth parent0 cur0

/-! ## `Packed4` (≤ 248-bit, SoA 4-lane) Typeclass & Engine -/

class Packed4Model (Ctx : Type) where
  initStates : Ctx → Array Packed4
  checkInv   : Ctx → UInt64 → UInt64 → UInt64 → UInt64 → Bool
  checkTerm  : Ctx → UInt64 → UInt64 → UInt64 → UInt64 → Bool := fun _ _ _ _ _ => true
  expand     : {α : Type} → (α → UInt64 → UInt64 → UInt64 → UInt64 → α) →
    Ctx → UInt64 → UInt64 → UInt64 → UInt64 → α → α

structure Frontier4 where
  f0 : Array Nat
  f1 : Array Nat
  f2 : Array Nat
  f3 : Array Nat
  deriving Inhabited

namespace Frontier4
@[inline] def empty (cap : Nat := 1024) : Frontier4 :=
  { f0 := Array.mkEmpty cap, f1 := Array.mkEmpty cap,
    f2 := Array.mkEmpty cap, f3 := Array.mkEmpty cap }

@[inline] def push (fr : Frontier4) (w0 w1 w2 w3 : UInt64) : Frontier4 :=
  let ⟨f0, f1, f2, f3⟩ := fr
  { f0 := f0.push w0.toNat, f1 := f1.push w1.toNat,
    f2 := f2.push w2.toNat, f3 := f3.push w3.toNat }

@[inline] def shrink0 (fr : Frontier4) : Frontier4 :=
  let ⟨f0, f1, f2, f3⟩ := fr
  { f0 := f0.shrink 0, f1 := f1.shrink 0,
    f2 := f2.shrink 0, f3 := f3.shrink 0 }

@[inline] def size (fr : Frontier4) : Nat := fr.f0.size
@[inline] def isEmpty (fr : Frontier4) : Bool := fr.f0.isEmpty
end Frontier4

structure Seq4State (Ctx : Type) where
  seen         : FlatPacked4Set
  next         : Frontier4
  ctx          : Ctx
  maxStates    : Nat
  viol         : Bool
  violDeadlock : Bool
  violW0       : UInt64
  violW1       : UInt64
  violW2       : UInt64
  violW3       : UInt64
  hadSucc      : Bool
  capped       : Bool

@[inline] def emitSeq4 {Ctx : Type} [Packed4Model Ctx]
    (st : Seq4State Ctx) (w0 w1 w2 w3 : UInt64) : Seq4State Ctx :=
  if st.viol || st.capped then st
  else if st.seen.contains w0 w1 w2 w3 then
    if st.hadSucc then st else { st with hadSucc := true }
  else
    let ⟨seen, next, ctx, maxStates, _, _, _, _, _, _, _, _⟩ := st
    let (seen', added) := seen.insert w0 w1 w2 w3
    if added then
      if !Packed4Model.checkInv ctx w0 w1 w2 w3 then
        { seen := seen', next, ctx, maxStates, viol := true, violDeadlock := false,
          violW0 := w0, violW1 := w1, violW2 := w2, violW3 := w3, hadSucc := true, capped := false }
      else if maxStates > 0 && seen'.count >= maxStates then
        { seen := seen', next := next.push w0 w1 w2 w3, ctx, maxStates, viol := false, violDeadlock := false,
          violW0 := 0, violW1 := 0, violW2 := 0, violW3 := 0, hadSucc := true, capped := true }
      else
        { seen := seen', next := next.push w0 w1 w2 w3, ctx, maxStates, viol := false, violDeadlock := false,
          violW0 := 0, violW1 := 0, violW2 := 0, violW3 := 0, hadSucc := true, capped := false }
    else
      { seen := seen', next, ctx, maxStates, viol := false, violDeadlock := false,
        violW0 := 0, violW1 := 0, violW2 := 0, violW3 := 0, hadSucc := true, capped := false }

@[specialize] def expandLevelSeq4 {Ctx : Type} [Packed4Model Ctx]
    (cur : Frontier4) (rem i : Nat) (st : Seq4State Ctx) : Seq4State Ctx :=
  match rem with
  | 0 => st
  | rem' + 1 =>
    if h0 : i < cur.f0.size then
      if h1 : i < cur.f1.size then
        if h2 : i < cur.f2.size then
          if h3 : i < cur.f3.size then
            if st.viol || st.capped then st
            else
              let w0 := cur.f0[i].toUInt64
              let w1 := cur.f1[i].toUInt64
              let w2 := cur.f2[i].toUInt64
              let w3 := cur.f3[i].toUInt64
              let isTerm := Packed4Model.checkTerm st.ctx w0 w1 w2 w3
              let st0 := if isTerm then st else { st with hadSucc := false }
              let st' := Packed4Model.expand emitSeq4 st0.ctx w0 w1 w2 w3 st0
              if !isTerm && !st'.viol && !st'.hadSucc then
                { st' with viol := true, violDeadlock := true, violW0 := w0, violW1 := w1, violW2 := w2, violW3 := w3 }
              else
                expandLevelSeq4 cur rem' (i + 1) st'
          else st
        else st
      else st
    else st

@[specialize] def runPacked4Seq {Ctx : Type} [Packed4Model Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initPow2 : Nat := 16) : PackedResult :=
  let init := Packed4Model.initStates ctx
  let rec seedInit (rem i : Nat) (st : Seq4State Ctx) : Seq4State Ctx :=
    match rem with
    | 0 => st
    | rem' + 1 =>
      if hi : i < init.size then
        let w := init[i]
        seedInit rem' (i + 1) (emitSeq4 st w.w0 w.w1 w.w2 w.w3)
      else st
  let st0 := seedInit init.size 0 {
    seen := FlatPacked4Set.empty initPow2
    next := Frontier4.empty 1024
    ctx, maxStates, viol := false, violDeadlock := false,
    violW0 := 0, violW1 := 0, violW2 := 0, violW3 := 0, hadSucc := true, capped := false
  }
  if st0.viol then
    { states := st0.seen.count, safe := false, capped := false, levels := 0,
      violKind := some .safety, violW0 := st0.violW0, violW1 := st0.violW1,
      violW2 := st0.violW2, violW3 := st0.violW3 }
  else if st0.capped then
    { states := st0.seen.count, safe := true, capped := true, levels := 0 }
  else
    let rec bfs (fuel lvl : Nat) (seen : FlatPacked4Set) (cur next : Frontier4) : PackedResult :=
      match fuel with
      | 0 => { states := seen.count, safe := true, capped := true, levels := lvl }
      | fuel' + 1 =>
        if cur.isEmpty then
          { states := seen.count, safe := true, capped := false, levels := lvl }
        else
          let res := expandLevelSeq4 cur cur.size 0 {
            seen, next := next.shrink0, ctx, maxStates,
            viol := false, violDeadlock := false,
            violW0 := 0, violW1 := 0, violW2 := 0, violW3 := 0, hadSucc := true, capped := false
          }
          if res.viol then
            if res.violDeadlock then
              { states := res.seen.count, safe := false, capped := false, levels := lvl,
                violKind := some .deadlock, violW0 := res.violW0, violW1 := res.violW1,
                violW2 := res.violW2, violW3 := res.violW3 }
            else
              { states := res.seen.count, safe := false, capped := false, levels := lvl + 1,
                violKind := some .safety, violW0 := res.violW0, violW1 := res.violW1,
                violW2 := res.violW2, violW3 := res.violW3 }
          else if res.capped then
            { states := res.seen.count, safe := true, capped := true, levels := lvl + 1 }
          else
            bfs fuel' (lvl + 1) res.seen res.next cur
    bfs 1000000 0 st0.seen st0.next (Frontier4.empty 1024)

structure Buckets4_8 where
  b0 : Frontier4
  b1 : Frontier4
  b2 : Frontier4
  b3 : Frontier4
  b4 : Frontier4
  b5 : Frontier4
  b6 : Frontier4
  b7 : Frontier4
  deriving Inhabited

namespace Buckets4_8
def empty : Buckets4_8 :=
  { b0 := Frontier4.empty 256, b1 := Frontier4.empty 256, b2 := Frontier4.empty 256, b3 := Frontier4.empty 256,
    b4 := Frontier4.empty 256, b5 := Frontier4.empty 256, b6 := Frontier4.empty 256, b7 := Frontier4.empty 256 }

@[inline] def get (b : Buckets4_8) (s : Nat) : Frontier4 :=
  match s with
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3
  | 4 => b.b4 | 5 => b.b5 | 6 => b.b6 | _ => b.b7
end Buckets4_8

structure Par4ExpState where
  b0 : Frontier4
  b1 : Frontier4
  b2 : Frontier4
  b3 : Frontier4
  b4 : Frontier4
  b5 : Frontier4
  b6 : Frontier4
  b7 : Frontier4

@[inline] def Par4ExpState.totalLen (st : Par4ExpState) : Nat :=
  st.b0.size + st.b1.size + st.b2.size + st.b3.size +
  st.b4.size + st.b5.size + st.b6.size + st.b7.size

@[inline] def emitPar4 (acc : Par4ExpState) (w0 w1 w2 w3 : UInt64) : Par4ExpState :=
  let ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := acc
  let dst := (hash4 w0 w1 w2 w3) &&& 7
  if dst == 0 then { b0 := b0.push w0 w1 w2 w3, b1, b2, b3, b4, b5, b6, b7 }
  else if dst == 1 then { b0, b1 := b1.push w0 w1 w2 w3, b2, b3, b4, b5, b6, b7 }
  else if dst == 2 then { b0, b1, b2 := b2.push w0 w1 w2 w3, b3, b4, b5, b6, b7 }
  else if dst == 3 then { b0, b1, b2, b3 := b3.push w0 w1 w2 w3, b4, b5, b6, b7 }
  else if dst == 4 then { b0, b1, b2, b3, b4 := b4.push w0 w1 w2 w3, b5, b6, b7 }
  else if dst == 5 then { b0, b1, b2, b3, b4, b5 := b5.push w0 w1 w2 w3, b6, b7 }
  else if dst == 6 then { b0, b1, b2, b3, b4, b5, b6 := b6.push w0 w1 w2 w3, b7 }
  else { b0, b1, b2, b3, b4, b5, b6, b7 := b7.push w0 w1 w2 w3 }

@[inline] def expandShardFrontier4 {Ctx : Type} [Packed4Model Ctx]
    (ctx : @& Ctx) (myFrontier : Frontier4) : Buckets4_8 × Bool × UInt64 × UInt64 × UInt64 × UInt64 :=
  let rec go (rem i : Nat) (st : Par4ExpState) : Par4ExpState × Bool × UInt64 × UInt64 × UInt64 × UInt64 :=
    match rem with
    | 0 => (st, false, 0, 0, 0, 0)
    | rem' + 1 =>
      if h0 : i < myFrontier.f0.size then
        if h1 : i < myFrontier.f1.size then
          if h2 : i < myFrontier.f2.size then
            if h3 : i < myFrontier.f3.size then
              let w0 := myFrontier.f0[i].toUInt64
              let w1 := myFrontier.f1[i].toUInt64
              let w2 := myFrontier.f2[i].toUInt64
              let w3 := myFrontier.f3[i].toUInt64
              if Packed4Model.checkTerm ctx w0 w1 w2 w3 then
                let st' := Packed4Model.expand emitPar4 ctx w0 w1 w2 w3 st
                go rem' (i + 1) st'
              else
                let prevLen := st.totalLen
                let st' := Packed4Model.expand emitPar4 ctx w0 w1 w2 w3 st
                if st'.totalLen == prevLen then
                  (st', true, w0, w1, w2, w3)
                else
                  go rem' (i + 1) st'
            else (st, false, 0, 0, 0, 0)
          else (st, false, 0, 0, 0, 0)
        else (st, false, 0, 0, 0, 0)
      else (st, false, 0, 0, 0, 0)
  let init : Par4ExpState := {
    b0 := Frontier4.empty 256, b1 := Frontier4.empty 256, b2 := Frontier4.empty 256, b3 := Frontier4.empty 256,
    b4 := Frontier4.empty 256, b5 := Frontier4.empty 256, b6 := Frontier4.empty 256, b7 := Frontier4.empty 256
  }
  let (res, dl, dl0, dl1, dl2, dl3) := go myFrontier.size 0 init
  ({ b0 := res.b0, b1 := res.b1, b2 := res.b2, b3 := res.b3,
     b4 := res.b4, b5 := res.b5, b6 := res.b6, b7 := res.b7 }, dl, dl0, dl1, dl2, dl3)

@[inline] def dedupShardIncoming4 {Ctx : Type} [Packed4Model Ctx]
    (ctx : @& Ctx) (incoming : Array Frontier4) (myShard : FlatPacked4Set) :
    FlatPacked4Set × Frontier4 × Bool × UInt64 × UInt64 × UInt64 × UInt64 :=
  let rec goFr (fr : Frontier4) (rem i : Nat) (sh : FlatPacked4Set) (nxt : Frontier4)
      (viol : Bool) (v0 v1 v2 v3 : UInt64) :
      FlatPacked4Set × Frontier4 × Bool × UInt64 × UInt64 × UInt64 × UInt64 :=
    match rem with
    | 0 => (sh, nxt, viol, v0, v1, v2, v3)
    | rem' + 1 =>
      if viol then (sh, nxt, true, v0, v1, v2, v3)
      else if h0 : i < fr.f0.size then
        if h1 : i < fr.f1.size then
          if h2 : i < fr.f2.size then
            if h3 : i < fr.f3.size then
              let w0 := fr.f0[i].toUInt64
              let w1 := fr.f1[i].toUInt64
              let w2 := fr.f2[i].toUInt64
              let w3 := fr.f3[i].toUInt64
              if sh.contains w0 w1 w2 w3 then
                goFr fr rem' (i + 1) sh nxt false 0 0 0 0
              else
                let (sh', added) := sh.insert w0 w1 w2 w3
                if added then
                  if !Packed4Model.checkInv ctx w0 w1 w2 w3 then
                    (sh', nxt, true, w0, w1, w2, w3)
                  else
                    goFr fr rem' (i + 1) sh' (nxt.push w0 w1 w2 w3) false 0 0 0 0
                else
                  goFr fr rem' (i + 1) sh' nxt false 0 0 0 0
            else (sh, nxt, viol, v0, v1, v2, v3)
          else (sh, nxt, viol, v0, v1, v2, v3)
        else (sh, nxt, viol, v0, v1, v2, v3)
      else (sh, nxt, viol, v0, v1, v2, v3)
  let rec goTid (rem tid : Nat) (sh : FlatPacked4Set) (nxt : Frontier4)
      (viol : Bool) (v0 v1 v2 v3 : UInt64) :
      FlatPacked4Set × Frontier4 × Bool × UInt64 × UInt64 × UInt64 × UInt64 :=
    match rem with
    | 0 => (sh, nxt, viol, v0, v1, v2, v3)
    | rem' + 1 =>
      if viol then (sh, nxt, true, v0, v1, v2, v3)
      else if htid : tid < incoming.size then
        let fr := incoming[tid]
        let (sh', nxt', v', w0', w1', w2', w3') := goFr fr fr.size 0 sh nxt false 0 0 0 0
        goTid rem' (tid + 1) sh' nxt' v' w0' w1' w2' w3'
      else (sh, nxt, viol, v0, v1, v2, v3)
  goTid incoming.size 0 myShard (Frontier4.empty 1024) false 0 0 0 0

structure Worker4Refs where
  shard    : IO.Ref FlatPacked4Set
  frontier : IO.Ref Frontier4
  buckets  : IO.Ref Buckets4_8
  viol     : IO.Ref Bool
  violW0   : IO.Ref UInt64
  violW1   : IO.Ref UInt64
  violW2   : IO.Ref UInt64
  violW3   : IO.Ref UInt64

@[inline] def runPacked4Par {Ctx : Type} [Packed4Model Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initShardPow2 : Nat := 14)
    (cancelToken? : Option IO.CancelToken := none) : IO PackedResult := do
  let numShards := 8
  let mut workers : Array Worker4Refs := Array.mkEmpty numShards
  for _ in [:numShards] do
    workers := workers.push {
      shard    := ← IO.mkRef (FlatPacked4Set.empty initShardPow2)
      frontier := ← IO.mkRef (Frontier4.empty 64)
      buckets  := ← IO.mkRef Buckets4_8.empty
      viol     := ← IO.mkRef false
      violW0   := ← IO.mkRef 0
      violW1   := ← IO.mkRef 0
      violW2   := ← IO.mkRef 0
      violW3   := ← IO.mkRef 0
    }
  let mut violation := false
  let mut violKind? : Option PackedViolationKind := none
  let mut violW0 : UInt64 := 0
  let mut violW1 : UInt64 := 0
  let mut violW2 : UInt64 := 0
  let mut violW3 : UInt64 := 0
  for w in Packed4Model.initStates ctx do
    if !violation && !Packed4Model.checkInv ctx w.w0 w.w1 w.w2 w.w3 then
      violation := true
      violKind? := some .safety
      violW0 := w.w0
      violW1 := w.w1
      violW2 := w.w2
      violW3 := w.w3
    let s := ((hash4 w.w0 w.w1 w.w2 w.w3) &&& 7).toNat
    if let some wk := workers[s]? then
      let sh ← wk.shard.swap (FlatPacked4Set.empty 1)
      let (sh', added) := sh.insert w.w0 w.w1 w.w2 w.w3
      wk.shard.set sh'
      if added then
        let fr ← wk.frontier.swap (Frontier4.empty 1)
        wk.frontier.set (fr.push w.w0 w.w1 w.w2 w.w3)
  if violation then
    let mut tot := 0
    for wk in workers do tot := tot + (← wk.shard.get).count
    return { states := tot, safe := false, capped := false, levels := 0,
             violKind := violKind?, violW0, violW1, violW2, violW3 }
  let mut level := 0
  let mut capped := false
  let mut cancelled := false
  let allBucketRefs := workers.map (·.buckets)
  for _ in [:1000000] do
    if let some tk := cancelToken? then
      if ← tk.isSet then
        cancelled := true
        break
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
        let myFrontier ← wk.frontier.swap (Frontier4.empty 1)
        let (bs, dl, dl0, dl1, dl2, dl3) := expandShardFrontier4 ctx myFrontier
        wk.buckets.set bs
        wk.viol.set dl
        wk.violW0.set dl0
        wk.violW1.set dl1
        wk.violW2.set dl2
        wk.violW3.set dl3
      expTasks := expTasks.push t
    for t in expTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true
        violKind? := some .deadlock
        violW0 := ← wk.violW0.get
        violW1 := ← wk.violW1.get
        violW2 := ← wk.violW2.get
        violW3 := ← wk.violW3.get
    if violation then break
    let mut dedupTasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty numShards
    let mut sIdx := 0
    for wk in workers do
      let s := sIdx
      let t ← IO.asTask (prio := .dedicated) do
        let mut incoming : Array Frontier4 := Array.mkEmpty numShards
        for bRef in allBucketRefs do
          let bs ← bRef.get
          incoming := incoming.push (bs.get s)
        let myShard ← wk.shard.swap (FlatPacked4Set.empty 1)
        let (sh', nf, v, v0, v1, v2, v3) := dedupShardIncoming4 ctx incoming myShard
        wk.shard.set sh'
        wk.frontier.set nf
        wk.viol.set v
        wk.violW0.set v0
        wk.violW1.set v1
        wk.violW2.set v2
        wk.violW3.set v3
      dedupTasks := dedupTasks.push t
      sIdx := sIdx + 1
    for t in dedupTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true
        violKind? := some .safety
        violW0 := ← wk.violW0.get
        violW1 := ← wk.violW1.get
        violW2 := ← wk.violW2.get
        violW3 := ← wk.violW3.get
    if violation then
      level := level + 1
      break
    level := level + 1
  let mut total := 0
  for wk in workers do
    total := total + (← wk.shard.get).count
  return { states := total, safe := !violation, capped, levels := level, cancelled,
           violKind := violKind?, violW0, violW1, violW2, violW3 }

/-! ## Violation-Only Shortest-Path Reconstruction for `Packed4` (Zero Cost on SAFE Path) -/

structure Trace4Acc where
  parent : Std.HashMap Packed4 (Option Packed4)
  next   : Array Packed4
  src    : Packed4
  target : Packed4
  found  : Bool

@[inline] def emitTrace4 (acc : Trace4Acc) (w0 w1 w2 w3 : UInt64) : Trace4Acc :=
  if acc.found then acc
  else
    let w : Packed4 := ⟨w0, w1, w2, w3⟩
    if acc.parent.contains w then acc
    else
      let ⟨parent, next, src, target, _⟩ := acc
      let parent' := parent.insert w (some src)
      if w == target then
        { parent := parent', next, src, target, found := true }
      else
        { parent := parent', next := next.push w, src, target, found := false }

/-- Reconstruct a shortest packed-state path `#[w_0, w_1, ..., target]` from an initial state
    to `target` (within `maxDepth` transitions). Called ONLY after a violation is detected. -/
@[specialize] def reconstructPacked4Path {Ctx : Type} [Packed4Model Ctx]
    (ctx : Ctx) (target : Packed4) (maxDepth : Nat) : Option (Array Packed4) :=
  let init := Packed4Model.initStates ctx
  let rec seedInit (rem i : Nat) (parent : Std.HashMap Packed4 (Option Packed4))
      (cur : Array Packed4) (found : Bool) : Std.HashMap Packed4 (Option Packed4) × Array Packed4 × Bool :=
    match rem with
    | 0 => (parent, cur, found)
    | rem' + 1 =>
      if hi : i < init.size then
        let w := init[i]
        if parent.contains w then
          seedInit rem' (i + 1) parent cur found
        else
          let parent' := parent.insert w none
          if w == target then
            (parent', cur, true)
          else
            seedInit rem' (i + 1) parent' (cur.push w) found
      else (parent, cur, found)
  let (parent0, cur0, found0) := seedInit init.size 0 {} (Array.mkEmpty init.size) false
  let backtrack (parent : Std.HashMap Packed4 (Option Packed4)) : Array Packed4 :=
    let rec go (fuel : Nat) (cur : Packed4) (rev : Array Packed4) : Array Packed4 :=
      match fuel with
      | 0 => rev.reverse
      | fuel' + 1 =>
        match parent.get? cur with
        | some (some p) => go fuel' p (rev.push p)
        | _ => rev.reverse
    go (maxDepth + 1) target #[target]
  if found0 then
    some #[target]
  else
    let rec expandCur (cur : Array Packed4) (rem i : Nat) (acc : Trace4Acc) : Trace4Acc :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        if acc.found then acc
        else if hi : i < cur.size then
          let w := cur[i]
          let acc' := Packed4Model.expand emitTrace4 ctx w.w0 w.w1 w.w2 w.w3 { acc with src := w }
          expandCur cur rem' (i + 1) acc'
        else acc
    let rec bfs (fuel : Nat) (parent : Std.HashMap Packed4 (Option Packed4)) (cur : Array Packed4) : Option (Array Packed4) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if cur.isEmpty then none
        else
          let res := expandCur cur cur.size 0 { parent, next := Array.mkEmpty 256, src := ⟨0, 0, 0, 0⟩, target, found := false }
          if res.found then
            some (backtrack res.parent)
          else
            bfs fuel' res.parent res.next
    bfs maxDepth parent0 cur0

end Veil.ModelChecker.Packed

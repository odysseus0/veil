module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.FlatSet
public import Std.Data.HashMap

/-!
# Typeclass-Specialized 1-Thread and 8-Thread Sharded Packed BFS Engine (`Packed1`, `PackedK`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
- `Packed1Model`: `K = 1` (`≤ 62` bits) specialized directly to a single unboxed `uint64_t`.
- `PackedKModel`: universal engine for all `K ≥ 2` using flat stride-`K` `Array Nat`
  frontiers, buckets, and `FlatPackedKSet` visited shards plus one reusable RC=1 scratch
  buffer per worker so failing guards, `checkTerm`, `checkInv`, and hash-table probes/inserts
  perform zero heap allocations.

Counterexample shortest-path reconstruction (`reconstructPacked1Path`, `reconstructPackedKPath`)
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
  violWords : Array Nat := #[]
  deriving Repr, Inhabited

/-- 8 shard buckets backed by flat `Array Nat`s (stride `1` for `Packed1`, stride `K` for `PackedK`). -/
structure Buckets8 where
  b0 : Array Nat
  b1 : Array Nat
  b2 : Array Nat
  b3 : Array Nat
  b4 : Array Nat
  b5 : Array Nat
  b6 : Array Nat
  b7 : Array Nat
  deriving Inhabited

namespace Buckets8
def empty (cap : Nat := 256) : Buckets8 :=
  { b0 := Array.mkEmpty cap, b1 := Array.mkEmpty cap, b2 := Array.mkEmpty cap, b3 := Array.mkEmpty cap,
    b4 := Array.mkEmpty cap, b5 := Array.mkEmpty cap, b6 := Array.mkEmpty cap, b7 := Array.mkEmpty cap }

@[inline] def get (b : @& Buckets8) (s : Nat) : Array Nat :=
  match s with
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3
  | 4 => b.b4 | 5 => b.b5 | 6 => b.b6 | _ => b.b7
end Buckets8

/-! ## `Packed1` (`≤ 62`-bit) Typeclass & Engine -/

class Packed1Model (Ctx : Type) where
  initStates : Ctx → Array UInt64
  checkInv   : @& Ctx → UInt64 → Bool
  checkTerm  : @& Ctx → UInt64 → Bool := fun _ _ => true
  expand     : {α : Type} → (α → UInt64 → α) → @& Ctx → UInt64 → α → α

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
    (cur : @& Array Nat) (rem i : Nat) (st : Seq1State Ctx) : Seq1State Ctx :=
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

@[inline] def Buckets8.totalLen (st : @& Buckets8) : Nat :=
  st.b0.size + st.b1.size + st.b2.size + st.b3.size +
  st.b4.size + st.b5.size + st.b6.size + st.b7.size

@[inline] def emitPar1 (acc : Buckets8) (w : UInt64) : Buckets8 :=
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
    (ctx : @& Ctx) (myFrontier : @& Array Nat) : Buckets8 × Bool × UInt64 :=
  let rec go (rem i : Nat) (st : Buckets8) : Buckets8 × Bool × UInt64 :=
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
  go myFrontier.size 0 (Buckets8.empty 256)

@[inline] def dedupShardIncoming1 {Ctx : Type} [Packed1Model Ctx]
    (ctx : @& Ctx) (incoming : @& Array (Array Nat)) (myShard : FlatPacked1Set) :
    FlatPacked1Set × Array Nat × Bool × UInt64 :=
  let rec goArr (arr : @& Array Nat) (rem i : Nat) (sh : FlatPacked1Set) (nxt : Array Nat) :
      FlatPacked1Set × Array Nat × Bool × UInt64 :=
    match rem with
    | 0 => (sh, nxt, false, 0)
    | rem' + 1 =>
      if hi : i < arr.size then
        let w := arr[i].toUInt64
        if sh.contains w then
          goArr arr rem' (i + 1) sh nxt
        else
          let (sh', added) := sh.insert w
          if added then
            if !Packed1Model.checkInv ctx w then
              (sh', nxt, true, w)
            else
              goArr arr rem' (i + 1) sh' (nxt.push w.toNat)
          else
            goArr arr rem' (i + 1) sh' nxt
      else (sh, nxt, false, 0)
  let rec goTid (rem tid : Nat) (sh : FlatPacked1Set) (nxt : Array Nat) :
      FlatPacked1Set × Array Nat × Bool × UInt64 :=
    match rem with
    | 0 => (sh, nxt, false, 0)
    | rem' + 1 =>
      if htid : tid < incoming.size then
        let arr := incoming[tid]
        let (sh', nxt', v', vw') := goArr arr arr.size 0 sh nxt
        if v' then (sh', nxt', true, vw')
        else goTid rem' (tid + 1) sh' nxt'
      else (sh, nxt, false, 0)
  goTid incoming.size 0 myShard (Array.mkEmpty 1024)

structure Worker1Refs where
  shard    : IO.Ref FlatPacked1Set
  frontier : IO.Ref (Array Nat)
  buckets  : IO.Ref Buckets8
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
      buckets  := ← IO.mkRef Buckets8.empty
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

/-! ## Shared Violation-Only Shortest-Path Reconstruction (Zero Cost on SAFE Path) -/

structure TraceAcc (P : Type) [BEq P] [Hashable P] where
  parent : Std.HashMap P (Option P)
  next   : Array P
  src    : P
  target : P
  found  : Bool

@[inline] def emitTrace {P : Type} [BEq P] [Hashable P] (acc : TraceAcc P) (w : @& P) : TraceAcc P :=
  if acc.found then acc
  else if acc.parent.contains w then acc
  else
    let ⟨parent, next, src, target, _⟩ := acc
    let parent' := parent.insert w (some src)
    if w == target then
      { parent := parent', next, src, target, found := true }
    else
      { parent := parent', next := next.push w, src, target, found := false }

/-- Generic bounded BFS shortest-path reconstruction from `init` to `target`.
    Called ONLY after a violation is detected (zero cost on SAFE runs). -/
@[specialize] def reconstructPathCore {P : Type} [BEq P] [Hashable P]
    (init : Array P) (zeroP : P)
    (expandStep : (TraceAcc P → @& P → TraceAcc P) → @& P → TraceAcc P → TraceAcc P)
    (target : P) (maxDepth : Nat) : Option (Array P) :=
  let rec seedInit (rem i : Nat) (parent : Std.HashMap P (Option P))
      (cur : Array P) (found : Bool) : Std.HashMap P (Option P) × Array P × Bool :=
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
  let backtrack (parent : Std.HashMap P (Option P)) : Array P :=
    let rec go (fuel : Nat) (cur : P) (rev : Array P) : Array P :=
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
    let rec expandCur (cur : Array P) (rem i : Nat) (acc : TraceAcc P) : TraceAcc P :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        if acc.found then acc
        else if hi : i < cur.size then
          let w := cur[i]
          let acc' := expandStep emitTrace w { acc with src := w }
          expandCur cur rem' (i + 1) acc'
        else acc
    let rec bfs (fuel : Nat) (parent : Std.HashMap P (Option P)) (cur : Array P) : Option (Array P) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if cur.isEmpty then none
        else
          let res := expandCur cur cur.size 0 { parent, next := Array.mkEmpty 256, src := zeroP, target, found := false }
          if res.found then
            some (backtrack res.parent)
          else
            bfs fuel' res.parent res.next
    bfs maxDepth parent0 cur0

/-- Reconstruct a shortest `Packed1` path `#[w_0, w_1, ..., target]` (violation path only). -/
@[specialize] def reconstructPacked1Path {Ctx : Type} [Packed1Model Ctx]
    (ctx : Ctx) (target : UInt64) (maxDepth : Nat) : Option (Array UInt64) :=
  reconstructPathCore (Packed1Model.initStates ctx) 0
    (fun emit w acc => Packed1Model.expand (fun a x => emit a x) ctx w acc)
    target maxDepth

/-! ## `PackedK` (Universal Arbitrary-`K ≥ 2` Multi-Word) Typeclass & Engine -/

class PackedKModel (Ctx : Type) where
  numWords   : Nat
  initStates : Ctx → Array PackedK
  checkInv   : @& Ctx → @& PackedK → Bool
  checkTerm  : @& Ctx → @& PackedK → Bool := fun _ _ => true
  expand     : {α : Type} → (α → @& PackedK → α) → @& Ctx → @& PackedK → α → α

structure SeqKState (Ctx : Type) where
  seen         : FlatPackedKSet
  next         : Array Nat
  ctx          : Ctx
  kUS          : USize
  maxStates    : Nat
  viol         : Bool
  violDeadlock : Bool
  violWords    : Array Nat
  hadSucc      : Bool
  capped       : Bool

@[inline] def emitSeqK {Ctx : Type} [PackedKModel Ctx]
    (st : SeqKState Ctx) (p : @& PackedK) : SeqKState Ctx :=
  if st.viol || st.capped then st
  else
    let h := hashSlice p.words 0 st.kUS
    if st.seen.containsSliceH p.words 0 h then
      if st.hadSucc then st else { st with hadSucc := true }
    else
      let ⟨seen, next, ctx, kUS, maxStates, _, _, _, _, _⟩ := st
      let (seen', added) := seen.insertSliceH p.words 0 h
      if added then
        if !PackedKModel.checkInv ctx p then
          { seen := seen', next, ctx, kUS, maxStates, viol := true, violDeadlock := false,
            violWords := copySlice (Array.replicate kUS.toNat 0) p.words 0 kUS,
            hadSucc := true, capped := false }
        else if maxStates > 0 && seen'.count >= maxStates then
          { seen := seen', next := pushSlice next p.words 0 kUS, ctx, kUS, maxStates,
            viol := false, violDeadlock := false, violWords := #[], hadSucc := true, capped := true }
        else
          { seen := seen', next := pushSlice next p.words 0 kUS, ctx, kUS, maxStates,
            viol := false, violDeadlock := false, violWords := #[], hadSucc := true, capped := false }
      else
        { seen := seen', next, ctx, kUS, maxStates,
          viol := false, violDeadlock := false, violWords := #[], hadSucc := true, capped := false }

@[specialize] def expandLevelSeqK {Ctx : Type} [PackedKModel Ctx]
    (cur : @& Array Nat) (k : Nat) (kUS : USize) (rem : Nat) (base : USize)
    (curBuf : Array Nat) (st : SeqKState Ctx) : SeqKState Ctx × Array Nat :=
  match rem with
  | 0 => (st, curBuf)
  | rem' + 1 =>
    if st.viol || st.capped then (st, curBuf)
    else
      let buf := copySlice curBuf cur base kUS
      let isTerm := PackedKModel.checkTerm st.ctx ⟨buf⟩
      let st0 := if isTerm then st else { st with hadSucc := false }
      let st' := PackedKModel.expand emitSeqK st0.ctx ⟨buf⟩ st0
      if !isTerm && !st'.viol && !st'.hadSucc then
        ({ st' with viol := true, violDeadlock := true,
                    violWords := copySlice (Array.replicate k 0) cur base kUS }, buf)
      else
        expandLevelSeqK cur k kUS rem' (base + kUS) buf st'

@[specialize] def runPackedKSeq {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initPow2 : Nat := 16) : PackedResult :=
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  let kUS := k.toUSize
  let init := PackedKModel.initStates ctx
  let rec seedInit (rem i : Nat) (st : SeqKState Ctx) : SeqKState Ctx :=
    match rem with
    | 0 => st
    | rem' + 1 =>
      if hi : i < init.size then
        seedInit rem' (i + 1) (emitSeqK st init[i])
      else st
  let st0 := seedInit init.size 0 {
    seen := FlatPackedKSet.empty k initPow2
    next := Array.mkEmpty (1024 * k)
    ctx, kUS, maxStates, viol := false, violDeadlock := false, violWords := #[],
    hadSucc := true, capped := false
  }
  if st0.viol then
    { states := st0.seen.count, safe := false, capped := false, levels := 0,
      violKind := some .safety, violWords := st0.violWords }
  else if st0.capped then
    { states := st0.seen.count, safe := true, capped := true, levels := 0 }
  else
    let rec bfs (fuel lvl : Nat) (seen : FlatPackedKSet) (cur next curBuf : Array Nat) : PackedResult :=
      match fuel with
      | 0 => { states := seen.count, safe := true, capped := true, levels := lvl }
      | fuel' + 1 =>
        let nStates := cur.size / k
        if nStates == 0 then
          { states := seen.count, safe := true, capped := false, levels := lvl }
        else
          let (res, curBuf') := expandLevelSeqK cur k kUS nStates 0 curBuf {
            seen, next := next.shrink 0, ctx, kUS, maxStates,
            viol := false, violDeadlock := false, violWords := #[], hadSucc := true, capped := false
          }
          if res.viol then
            if res.violDeadlock then
              { states := res.seen.count, safe := false, capped := false, levels := lvl,
                violKind := some .deadlock, violWords := res.violWords }
            else
              { states := res.seen.count, safe := false, capped := false, levels := lvl + 1,
                violKind := some .safety, violWords := res.violWords }
          else if res.capped then
            { states := res.seen.count, safe := true, capped := true, levels := lvl + 1 }
          else
            bfs fuel' (lvl + 1) res.seen res.next cur curBuf'
    bfs 1000000 0 st0.seen st0.next (Array.mkEmpty (1024 * k)) (Array.replicate k 0)

structure ParKExpState where
  b0  : Array Nat
  b1  : Array Nat
  b2  : Array Nat
  b3  : Array Nat
  b4  : Array Nat
  b5  : Array Nat
  b6  : Array Nat
  b7  : Array Nat
  kUS : USize

@[inline] def ParKExpState.totalLen (st : @& ParKExpState) : Nat :=
  st.b0.size + st.b1.size + st.b2.size + st.b3.size +
  st.b4.size + st.b5.size + st.b6.size + st.b7.size

@[inline] def emitParK (acc : ParKExpState) (p : @& PackedK) : ParKExpState :=
  let ⟨b0, b1, b2, b3, b4, b5, b6, b7, kUS⟩ := acc
  let dst := (hashSlice p.words 0 kUS) &&& 7
  if dst == 0 then { b0 := pushSlice b0 p.words 0 kUS, b1, b2, b3, b4, b5, b6, b7, kUS }
  else if dst == 1 then { b0, b1 := pushSlice b1 p.words 0 kUS, b2, b3, b4, b5, b6, b7, kUS }
  else if dst == 2 then { b0, b1, b2 := pushSlice b2 p.words 0 kUS, b3, b4, b5, b6, b7, kUS }
  else if dst == 3 then { b0, b1, b2, b3 := pushSlice b3 p.words 0 kUS, b4, b5, b6, b7, kUS }
  else if dst == 4 then { b0, b1, b2, b3, b4 := pushSlice b4 p.words 0 kUS, b5, b6, b7, kUS }
  else if dst == 5 then { b0, b1, b2, b3, b4, b5 := pushSlice b5 p.words 0 kUS, b6, b7, kUS }
  else if dst == 6 then { b0, b1, b2, b3, b4, b5, b6 := pushSlice b6 p.words 0 kUS, b7, kUS }
  else { b0, b1, b2, b3, b4, b5, b6, b7 := pushSlice b7 p.words 0 kUS, kUS }

@[inline] def expandShardFrontierK {Ctx : Type} [PackedKModel Ctx]
    (ctx : @& Ctx) (myFrontier : @& Array Nat) (curBuf : Array Nat) :
    Buckets8 × Array Nat × Bool × Array Nat :=
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  let kUS := k.toUSize
  let nStates := myFrontier.size / k
  let rec go (rem : Nat) (base : USize) (buf : Array Nat) (st : ParKExpState) :
      ParKExpState × Array Nat × Bool × Array Nat :=
    match rem with
    | 0 => (st, buf, false, #[])
    | rem' + 1 =>
      let buf := copySlice buf myFrontier base kUS
      if PackedKModel.checkTerm ctx ⟨buf⟩ then
        let st' := PackedKModel.expand emitParK ctx ⟨buf⟩ st
        go rem' (base + kUS) buf st'
      else
        let prevLen := st.totalLen
        let st' := PackedKModel.expand emitParK ctx ⟨buf⟩ st
        if st'.totalLen == prevLen then
          (st', buf, true, copySlice (Array.replicate k 0) myFrontier base kUS)
        else
          go rem' (base + kUS) buf st'
  let cap := 256 * k
  let init : ParKExpState := {
    b0 := Array.mkEmpty cap, b1 := Array.mkEmpty cap, b2 := Array.mkEmpty cap, b3 := Array.mkEmpty cap,
    b4 := Array.mkEmpty cap, b5 := Array.mkEmpty cap, b6 := Array.mkEmpty cap, b7 := Array.mkEmpty cap,
    kUS
  }
  let (res, buf', dl, dlW) := go nStates 0 curBuf init
  ({ b0 := res.b0, b1 := res.b1, b2 := res.b2, b3 := res.b3,
     b4 := res.b4, b5 := res.b5, b6 := res.b6, b7 := res.b7 }, buf', dl, dlW)

@[inline] def dedupShardIncomingK {Ctx : Type} [PackedKModel Ctx]
    (ctx : @& Ctx) (incoming : @& Array (Array Nat)) (myShard : FlatPackedKSet)
    (scratch : Array Nat) :
    FlatPackedKSet × Array Nat × Array Nat × Bool × Array Nat :=
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  let kUS := k.toUSize
  let rec goArr (arr : @& Array Nat) (rem : Nat) (base : USize)
      (sh : FlatPackedKSet) (nxt scr : Array Nat) :
      FlatPackedKSet × Array Nat × Array Nat × Bool × Array Nat :=
    match rem with
    | 0 => (sh, nxt, scr, false, #[])
    | rem' + 1 =>
      let h := hashSlice arr base kUS
      if sh.containsSliceH arr base h then
        goArr arr rem' (base + kUS) sh nxt scr
      else
        let (sh', added) := sh.insertSliceH arr base h
        if added then
          let scr' := copySlice scr arr base kUS
          if !PackedKModel.checkInv ctx ⟨scr'⟩ then
            (sh', nxt, scr', true, copySlice (Array.replicate k 0) arr base kUS)
          else
            goArr arr rem' (base + kUS) sh' (pushSlice nxt arr base kUS) scr'
        else
          goArr arr rem' (base + kUS) sh' nxt scr
  let rec goTid (rem tid : Nat) (sh : FlatPackedKSet) (nxt scr : Array Nat) :
      FlatPackedKSet × Array Nat × Array Nat × Bool × Array Nat :=
    match rem with
    | 0 => (sh, nxt, scr, false, #[])
    | rem' + 1 =>
      if htid : tid < incoming.size then
        let arr := incoming[tid]
        let (sh', nxt', scr', v', vw') := goArr arr (arr.size / k) 0 sh nxt scr
        if v' then (sh', nxt', scr', true, vw')
        else goTid rem' (tid + 1) sh' nxt' scr'
      else (sh, nxt, scr, false, #[])
  goTid incoming.size 0 myShard (Array.mkEmpty (1024 * k)) scratch

structure WorkerKRefs where
  shard     : IO.Ref FlatPackedKSet
  frontier  : IO.Ref (Array Nat)
  buckets   : IO.Ref Buckets8
  scratch   : IO.Ref (Array Nat)
  viol      : IO.Ref Bool
  violWords : IO.Ref (Array Nat)

@[inline] def runPackedKPar {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initShardPow2 : Nat := 14)
    (cancelToken? : Option IO.CancelToken := none) : IO PackedResult := do
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  let kUS := k.toUSize
  let numShards := 8
  let mut workers : Array WorkerKRefs := Array.mkEmpty numShards
  for _ in [:numShards] do
    workers := workers.push {
      shard     := ← IO.mkRef (FlatPackedKSet.empty k initShardPow2)
      frontier  := ← IO.mkRef #[]
      buckets   := ← IO.mkRef (Buckets8.empty (64 * k))
      scratch   := ← IO.mkRef (Array.replicate k 0)
      viol      := ← IO.mkRef false
      violWords := ← IO.mkRef #[]
    }
  let mut violation := false
  let mut violKind? : Option PackedViolationKind := none
  let mut violWords : Array Nat := #[]
  for p in PackedKModel.initStates ctx do
    if !violation && !PackedKModel.checkInv ctx p then
      violation := true
      violKind? := some .safety
      violWords := p.words
    let s := ((hashSlice p.words 0 kUS) &&& 7).toNat
    if let some wk := workers[s]? then
      let sh ← wk.shard.swap (FlatPackedKSet.empty k 1)
      let (sh', added) := sh.insert p
      wk.shard.set sh'
      if added then
        let fr ← wk.frontier.swap #[]
        wk.frontier.set (pushSlice fr p.words 0 kUS)
  if violation then
    let mut tot := 0
    for wk in workers do tot := tot + (← wk.shard.get).count
    return { states := tot, safe := false, capped := false, levels := 0,
             violKind := violKind?, violWords }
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
        let curBuf ← wk.scratch.swap #[]
        let (bs, curBuf', dl, dlW) := expandShardFrontierK ctx myFrontier curBuf
        wk.scratch.set curBuf'
        wk.buckets.set bs
        wk.viol.set dl
        wk.violWords.set dlW
      expTasks := expTasks.push t
    for t in expTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true
        violKind? := some .deadlock
        violWords := ← wk.violWords.get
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
        let myShard ← wk.shard.swap (FlatPackedKSet.empty k 1)
        let scr ← wk.scratch.swap #[]
        let (sh', nf, scr', v, vw) := dedupShardIncomingK ctx incoming myShard scr
        wk.shard.set sh'
        wk.frontier.set nf
        wk.scratch.set scr'
        wk.viol.set v
        wk.violWords.set vw
      dedupTasks := dedupTasks.push t
      sIdx := sIdx + 1
    for t in dedupTasks do
      let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true
        violKind? := some .safety
        violWords := ← wk.violWords.get
    if violation then
      level := level + 1
      break
    level := level + 1
  let mut total := 0
  for wk in workers do
    total := total + (← wk.shard.get).count
  return { states := total, safe := !violation, capped, levels := level, cancelled,
           violKind := violKind?, violWords }

/-- Reconstruct a shortest `PackedK` path `#[p_0, p_1, ..., target]` (violation path only). -/
@[specialize] def reconstructPackedKPath {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (target : PackedK) (maxDepth : Nat) : Option (Array PackedK) :=
  reconstructPathCore (PackedKModel.initStates ctx) (PackedK.zero (PackedKModel.numWords (Ctx := Ctx)))
    (fun emit p acc => PackedKModel.expand emit ctx p acc)
    target maxDepth

end Veil.ModelChecker.Packed

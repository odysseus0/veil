module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.FlatSet
public import Std.Data.HashMap

/-!
# Universal 1-Thread and 8-Thread Sharded Packed BFS Engine (`PackedK`, all `K ≥ 1`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Uses flat stride-`K` `Array Nat` frontiers, `Buckets8`, and `FlatPackedKSet` visited shards plus
one reusable RC=1 scratch buffer per worker so failing guards, `checkTerm`, `checkInv`, and
hash-table probes/inserts perform zero heap allocations. Counterexample shortest-path
reconstruction (`reconstructPackedKPath`) runs ONLY when a violation is detected.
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
  violWords : Array Nat := #[]
  deriving Repr, Inhabited

/-- 8 distinct empty shard buckets (each RC=1, backed by flat stride-`K` `Array Nat`s). -/
@[inline] def mkBuckets8 (cap : Nat := 256) : Array (Array Nat) :=
  #[Array.mkEmpty cap, Array.mkEmpty cap, Array.mkEmpty cap, Array.mkEmpty cap,
    Array.mkEmpty cap, Array.mkEmpty cap, Array.mkEmpty cap, Array.mkEmpty cap]

/-- Universal packed transition-system interface for all `K ≥ 1`. -/
class PackedKModel (Ctx : Type) where
  numWords   : Nat
  initStates : Ctx → Array PackedK
  checkInv   : @& Ctx → @& PackedK → Bool
  checkTerm  : @& Ctx → @& PackedK → Bool := fun _ _ => true
  expand     : {α : Type} → (α → @& PackedK → α) → @& Ctx → @& PackedK → α → α

/-! ## Sequential Packed BFS (`runPackedKSeq`) -/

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
        else
          { seen := seen', next := pushSlice next p.words 0 kUS, ctx, kUS, maxStates,
            viol := false, violDeadlock := false, violWords := #[], hadSucc := true,
            capped := maxStates > 0 && seen'.count >= maxStates }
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
  let st0 := init.foldl emitSeqK {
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
            { states := res.seen.count, safe := false, capped := false,
              levels := if res.violDeadlock then lvl else lvl + 1,
              violKind := some (if res.violDeadlock then .deadlock else .safety),
              violWords := res.violWords }
          else if res.capped then
            { states := res.seen.count, safe := true, capped := true, levels := lvl + 1 }
          else
            bfs fuel' (lvl + 1) res.seen res.next cur curBuf'
    bfs 1000000 0 st0.seen st0.next (Array.mkEmpty (1024 * k)) (Array.replicate k 0)

/-! ## 8-Shard Parallel Packed BFS (`runPackedKPar`) -/

@[inline] def emitParK {Ctx : Type} [PackedKModel Ctx] (acc : Array (Array Nat)) (p : @& PackedK) :
    Array (Array Nat) :=
  let kUS := (max (PackedKModel.numWords (Ctx := Ctx)) 1).toUSize
  let dst := ((hashSlice p.words 0 kUS) &&& 7).toUSize
  if h : dst.toNat < acc.size then
    let b := acc.uget dst h
    let acc1 := acc.uset dst #[] h
    let b' := pushSlice b p.words 0 kUS
    acc1.uset dst b' (by simpa [acc1] using h)
  else acc

@[inline] def expandShardFrontierK {Ctx : Type} [PackedKModel Ctx]
    (ctx : @& Ctx) (myFrontier : @& Array Nat) (curBuf : Array Nat) :
    Array (Array Nat) × Array Nat × Bool × Array Nat :=
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  let kUS := k.toUSize
  let totalLen (bs : @& Array (Array Nat)) : Nat := bs.foldl (fun s b => s + b.size) 0
  let rec go (rem : Nat) (base : USize) (buf : Array Nat) (st : Array (Array Nat)) :
      Array (Array Nat) × Array Nat × Bool × Array Nat :=
    match rem with
    | 0 => (st, buf, false, #[])
    | rem' + 1 =>
      let buf := copySlice buf myFrontier base kUS
      if PackedKModel.checkTerm ctx ⟨buf⟩ then
        let st' := PackedKModel.expand (emitParK (Ctx := Ctx)) ctx ⟨buf⟩ st
        go rem' (base + kUS) buf st'
      else
        let prevLen := totalLen st
        let st' := PackedKModel.expand (emitParK (Ctx := Ctx)) ctx ⟨buf⟩ st
        if totalLen st' == prevLen then
          (st', buf, true, copySlice (Array.replicate k 0) myFrontier base kUS)
        else
          go rem' (base + kUS) buf st'
  go (myFrontier.size / k) 0 curBuf (mkBuckets8 (256 * k))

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
  buckets   : IO.Ref (Array (Array Nat))
  scratch   : IO.Ref (Array Nat)
  viol      : IO.Ref Bool
  violWords : IO.Ref (Array Nat)

@[inline] def runPackedKPar {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (maxStates : Nat := 0) (initShardPow2 : Nat := 14)
    (cancelToken? : Option IO.CancelToken := none) : IO PackedResult := do
  let k := max (PackedKModel.numWords (Ctx := Ctx)) 1
  let kUS := k.toUSize
  let numShards := 8
  let workers ← (Array.range numShards).mapM fun _ => do
    pure {
      shard     := ← IO.mkRef (FlatPackedKSet.empty k initShardPow2)
      frontier  := ← IO.mkRef #[]
      buckets   := ← IO.mkRef #[]
      scratch   := ← IO.mkRef (Array.replicate k 0)
      viol      := ← IO.mkRef false
      violWords := ← IO.mkRef #[] : WorkerKRefs
    }
  let mut violation := false
  let mut violKind? : Option PackedViolationKind := none
  let mut violWords : Array Nat := #[]
  for p in PackedKModel.initStates ctx do
    if !violation && !PackedKModel.checkInv ctx p then
      violation := true; violKind? := some .safety; violWords := p.words
    let s := ((hashSlice p.words 0 kUS) &&& 7).toNat
    if let some wk := workers[s]? then
      let sh ← wk.shard.swap (FlatPackedKSet.empty k 1)
      let (sh', added) := sh.insert p
      wk.shard.set sh'
      if added then
        let fr ← wk.frontier.swap #[]
        wk.frontier.set (pushSlice fr p.words 0 kUS)
  let sumSeen : IO Nat := do
    let mut tot := 0
    for wk in workers do tot := tot + (← wk.shard.get).count
    return tot
  if violation then
    return { states := ← sumSeen, safe := false, capped := false, levels := 0,
             violKind := violKind?, violWords }
  let mut level := 0
  let mut capped := false
  let mut cancelled := false
  let allBucketRefs := workers.map (·.buckets)
  for _ in [:1000000] do
    if let some tk := cancelToken? then
      if ← tk.isSet then cancelled := true; break
    let mut totalFrontier := 0
    let mut totalSeen := 0
    for wk in workers do
      totalFrontier := totalFrontier + (← wk.frontier.get).size
      totalSeen := totalSeen + (← wk.shard.get).count
    if totalFrontier == 0 then break
    if maxStates > 0 && totalSeen >= maxStates then capped := true; break
    let expTasks ← workers.mapM fun wk =>
      IO.asTask (prio := .dedicated) do
        let myFrontier ← wk.frontier.swap #[]
        let curBuf ← wk.scratch.swap #[]
        let (bs, curBuf', dl, dlW) := expandShardFrontierK ctx myFrontier curBuf
        wk.scratch.set curBuf'; wk.buckets.set bs; wk.viol.set dl; wk.violWords.set dlW
    for t in expTasks do let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true; violKind? := some .deadlock; violWords := ← wk.violWords.get
    if violation then break
    let dedupTasks ← workers.zipIdx.mapM fun (wk, s) =>
      IO.asTask (prio := .dedicated) do
        let incoming ← allBucketRefs.mapM fun bRef => return (← bRef.get).getD s #[]
        let myShard ← wk.shard.swap (FlatPackedKSet.empty k 1)
        let scr ← wk.scratch.swap #[]
        let (sh', nf, scr', v, vw) := dedupShardIncomingK ctx incoming myShard scr
        wk.shard.set sh'; wk.frontier.set nf; wk.scratch.set scr'; wk.viol.set v; wk.violWords.set vw
    for t in dedupTasks do let _ ← IO.ofExcept (← IO.wait t)
    for wk in workers do
      if !violation && (← wk.viol.get) then
        violation := true; violKind? := some .safety; violWords := ← wk.violWords.get
    level := level + 1
    if violation then break
  return { states := ← sumSeen, safe := !violation, capped, levels := level, cancelled,
           violKind := violKind?, violWords }

/-! ## Violation-Only Shortest-Path Reconstruction (Zero Cost on SAFE Path) -/

structure TraceAcc where
  parent : Std.HashMap PackedK (Option PackedK)
  next   : Array PackedK
  src    : PackedK
  target : PackedK
  found  : Bool

@[inline] def emitTrace (acc : TraceAcc) (p : @& PackedK) : TraceAcc :=
  if acc.found || acc.parent.contains p then acc
  else
    let ⟨parent, next, src, target, _⟩ := acc
    let parent' := parent.insert p (some src)
    if p == target then
      { parent := parent', next, src, target, found := true }
    else
      { parent := parent', next := next.push p, src, target, found := false }

/-- Bounded BFS shortest-path reconstruction `#[p_0, ..., target]`. Called ONLY after a violation. -/
@[specialize] def reconstructPackedKPath {Ctx : Type} [PackedKModel Ctx]
    (ctx : Ctx) (target : PackedK) (maxDepth : Nat) : Option (Array PackedK) :=
  let zeroP := PackedK.zero (PackedKModel.numWords (Ctx := Ctx))
  let init := PackedKModel.initStates ctx
  let (parent0, cur0, found0) := init.foldl
    (fun (parent, cur, found) w =>
      if found || parent.contains w then (parent, cur, found)
      else if w == target then (parent.insert w none, cur, true)
      else (parent.insert w none, cur.push w, false))
    (({} : Std.HashMap PackedK (Option PackedK)), Array.mkEmpty init.size, false)
  let backtrack (parent : Std.HashMap PackedK (Option PackedK)) : Array PackedK :=
    let rec go (fuel : Nat) (cur : PackedK) (rev : Array PackedK) : Array PackedK :=
      match fuel with
      | 0 => rev.reverse
      | fuel' + 1 =>
        match parent.get? cur with
        | some (some p) => go fuel' p (rev.push p)
        | _ => rev.reverse
    go (maxDepth + 1) target #[target]
  if found0 then some #[target]
  else
    let rec bfs (fuel : Nat) (parent : Std.HashMap PackedK (Option PackedK)) (cur : Array PackedK) :
        Option (Array PackedK) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if cur.isEmpty then none
        else
          let res := cur.foldl
            (fun acc w => if acc.found then acc else PackedKModel.expand emitTrace ctx w { acc with src := w })
            { parent, next := Array.mkEmpty 256, src := zeroP, target, found := false }
          if res.found then some (backtrack res.parent)
          else bfs fuel' res.parent res.next
    bfs maxDepth parent0 cur0

end Veil.ModelChecker.Packed

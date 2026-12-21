import Veil.Core.Tools.ModelChecker.Packed.Word
import Veil.Core.Tools.ModelChecker.Packed.FlatSet
import Veil.Core.Tools.ModelChecker.Packed.Engine

/-!
# Packed `Packed2` (73-bit > 64b) Spike for `GermanCacheCoherence`

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Validates `Packed2` (2-word SoA unboxed BFS) on `german22` (exact oracle = 23,106 SAFE)
and benchmarks `german33` 1M states on 1t and 8t.
-/

namespace Benchmarks.PackedGermanSpike

open Veil.ModelChecker.Packed

structure GermanCtx where
  N : Nat
  D : Nat
  n64 : UInt64
  shrMask : UInt64

@[inline] def mkGermanCtx (N D : Nat) : GermanCtx :=
  let n64 := N.toUInt64
  { N, D, n64, shrMask := (1 <<< n64) - 1 }

/-- Check both `ctrlProp` and `DataProp` directly on unboxed `(w0, w1 : UInt64)`. -/
@[inline] def checkGermanInv (ctx : GermanCtx) (w0 w1 : UInt64) : Bool :=
  let n64 := ctx.n64
  let twoN := n64 * 2
  let exGntd := getBit w1 twoN
  let memData := getSlice w1 (twoN + 6) 3
  let auxData := getSlice w1 (twoN + 8) 3
  if !exGntd && memData != auxData then false
  else
    let rec go (rem : Nat) (i64 : UInt64) (cntE cntS : Nat) : Bool :=
      match rem with
      | 0 =>
        if cntE > 1 then false
        else if cntE == 1 && cntS > 0 then false
        else true
      | rem' + 1 =>
        let off := i64 * 4
        let st := getSlice w0 off 3
        if st == 0 then
          go rem' (i64 + 1) cntE cntS
        else
          let dat := getSlice w0 (off + 2) 3
          if dat != auxData then false
          else if st == 2 then
            go rem' (i64 + 1) (cntE + 1) cntS
          else
            go rem' (i64 + 1) cntE (cntS + 1)
    go ctx.N 0 0 0

@[specialize emit] def expandStoreLoop {α : Type} (emit : α → UInt64 → UInt64 → α)
    (w0 w1 : UInt64) (cDatOff auxOff : UInt64) (rem : Nat) (d64 : UInt64) (acc : α) : α :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let w0' := setSlice w0 cDatOff 3 d64
    let w1' := setSlice w1 auxOff 3 d64
    expandStoreLoop emit w0 w1 cDatOff auxOff rem' (d64 + 1) (emit acc w0' w1')

@[specialize emit] def expandGermanLoop {α : Type} (emit : α → UInt64 → UInt64 → α)
    (ctx : GermanCtx) (w0 w1 : UInt64)
    (fourN nineN fourteenN twoN : UInt64)
    (shrBits curCmd curPtr memData : UInt64) (exGntd : Bool)
    (rem : Nat) (i64 : UInt64) (acc : α) : α :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let cOff := i64 * 4
    let c1Off := fourN + i64 * 5
    let c2Off := nineN + i64 * 5
    let c3Off := fourteenN + i64 * 5
    let cSt := getSlice w0 cOff 3
    let cDat := getSlice w0 (cOff + 2) 3
    let c1Cmd := getSlice w0 c1Off 7
    let c2Cmd := getSlice w0 c2Off 7
    let c3Cmd := getSlice w0 c3Off 7
    -- 1. SendReqS(i)
    let acc :=
      if c1Cmd == 0 && cSt == 0 then
        emit acc (setSlice w0 c1Off 7 1) w1
      else acc
    -- 2. SendReqE(i)
    let acc :=
      if c1Cmd == 0 && (cSt == 0 || cSt == 1) then
        emit acc (setSlice w0 c1Off 7 2) w1
      else acc
    -- 3. RecvReqS(i)
    let acc :=
      if curCmd == 0 && c1Cmd == 1 then
        let w0' := setSlice w0 c1Off 7 0
        let w1' := setSlice (setSlice (setSlice w1 (twoN + 1) 7 1) (twoN + 4) 3 i64) 0 ctx.shrMask shrBits
        emit acc w0' w1'
      else acc
    -- 4. RecvReqE(i)
    let acc :=
      if curCmd == 0 && c1Cmd == 2 then
        let w0' := setSlice w0 c1Off 7 0
        let w1' := setSlice (setSlice (setSlice w1 (twoN + 1) 7 2) (twoN + 4) 3 i64) 0 ctx.shrMask shrBits
        emit acc w0' w1'
      else acc
    -- 5. SendInv(i)
    let acc :=
      if c2Cmd == 0 && getBit w1 i64 && (curCmd == 2 || (curCmd == 1 && exGntd)) then
        let w0' := setSlice w0 c2Off 7 3
        let w1' := setBit w1 i64 false
        emit acc w0' w1'
      else acc
    -- 6. SendInvAck(i)
    let acc :=
      if c2Cmd == 3 && c3Cmd == 0 then
        let c3Dat := if cSt == 2 then cDat else getSlice w0 (c3Off + 3) 3
        let w0' := setSlice (setSlice (setSlice (setSlice w0 c2Off 7 0) c3Off 7 4) (c3Off + 3) 3 c3Dat) cOff 3 0
        emit acc w0' w1
      else acc
    -- 7. RecvInvAck(i)
    let acc :=
      if c3Cmd == 4 && curCmd != 0 then
        let w0' := setSlice w0 c3Off 7 0
        let w1' := setBit w1 (ctx.n64 + i64) false
        let w1' :=
          if exGntd then
            let c3Dat := getSlice w0 (c3Off + 3) 3
            setSlice (setBit w1' twoN false) (twoN + 6) 3 c3Dat
          else w1'
        emit acc w0' w1'
      else acc
    -- 8. SendGntS(i)
    let acc :=
      if curCmd == 1 && curPtr == i64 && c2Cmd == 0 && !exGntd then
        let w0' := setSlice (setSlice w0 c2Off 7 5) (c2Off + 3) 3 memData
        let w1' := setSlice (setBit w1 (ctx.n64 + i64) true) (twoN + 1) 7 0
        emit acc w0' w1'
      else acc
    -- 9. SendGntE(i)
    let acc :=
      if curCmd == 2 && curPtr == i64 && c2Cmd == 0 && !exGntd && shrBits == 0 then
        let w0' := setSlice (setSlice w0 c2Off 7 6) (c2Off + 3) 3 memData
        let w1' := setSlice (setBit (setBit w1 (ctx.n64 + i64) true) twoN true) (twoN + 1) 7 0
        emit acc w0' w1'
      else acc
    -- 10. RecvGntS(i)
    let acc :=
      if c2Cmd == 5 then
        let c2Dat := getSlice w0 (c2Off + 3) 3
        let w0' := setSlice (setSlice (setSlice w0 cOff 3 1) (cOff + 2) 3 c2Dat) c2Off 7 0
        emit acc w0' w1
      else acc
    -- 11. RecvGntE(i)
    let acc :=
      if c2Cmd == 6 then
        let c2Dat := getSlice w0 (c2Off + 3) 3
        let w0' := setSlice (setSlice (setSlice w0 cOff 3 2) (cOff + 2) 3 c2Dat) c2Off 7 0
        emit acc w0' w1
      else acc
    -- 12. Store(i, d)
    let acc :=
      if cSt == 2 then
        expandStoreLoop emit w0 w1 (cOff + 2) (twoN + 8) ctx.D 0 acc
      else acc
    expandGermanLoop emit ctx w0 w1 fourN nineN fourteenN twoN shrBits curCmd curPtr memData exGntd rem' (i64 + 1) acc

@[specialize emit] def expandGerman {α : Type} (emit : α → UInt64 → UInt64 → α)
    (ctx : GermanCtx) (w0 w1 : UInt64) (acc : α) : α :=
  let n64 := ctx.n64
  let twoN := n64 * 2
  let fourN := n64 * 4
  let nineN := n64 * 9
  let fourteenN := n64 * 14
  let shrBits := getSlice w1 n64 ctx.shrMask
  let exGntd := getBit w1 twoN
  let curCmd := getSlice w1 (twoN + 1) 7
  let curPtr := getSlice w1 (twoN + 4) 3
  let memData := getSlice w1 (twoN + 6) 3
  expandGermanLoop emit ctx w0 w1 fourN nineN fourteenN twoN shrBits curCmd curPtr memData exGntd ctx.N 0 acc

def germanInitStates (N : Nat) : Array Packed2 :=
  let twoN := (N * 2).toUInt64
  let rec go (rem : Nat) (i : UInt64) (acc : Array Packed2) : Array Packed2 :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let w1 := setSlice 0 (twoN + 4) 3 i
      go rem' (i + 1) (acc.push ⟨0, w1⟩)
  go N 0 (Array.mkEmpty N)

@[noinline] def timeIO {α : Type} (act : Unit → IO α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← act ()
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e6)

def medianOf (xs : Array Float) : Float :=
  let sorted := xs.qsort (· < ·)
  if sorted.size == 0 then 0.0 else sorted[sorted.size / 2]!

def benchIO {α : Type} (runs : Nat) (act : Unit → IO α) : IO (α × Float) := do
  let mut times : Array Float := #[]
  let (first, t0) ← timeIO act
  times := times.push t0
  for _ in [:runs - 1] do
    let (_, ti) ← timeIO act
    times := times.push ti
  return (first, medianOf times)

instance : Packed2Model GermanCtx where
  initStates ctx := germanInitStates ctx.N
  checkInv := checkGermanInv
  expand emit ctx w0 w1 acc := expandGerman emit ctx w0 w1 acc

end Benchmarks.PackedGermanSpike

open Benchmarks.PackedGermanSpike Veil.ModelChecker.Packed in
def main : IO Unit := do
  let n2 := (← IO.getEnv "G_N2").bind String.toNat? |>.getD 2
  let n3 := (← IO.getEnv "G_N3").bind String.toNat? |>.getD 3
  -- Oracle: german22 must be exactly 23,106 SAFE
  let ctx22 := mkGermanCtx n2 n2
  let r22 := runPacked2Seq ctx22 0 15
  IO.println s!"ORACLE german22 1t: states={r22.states} (expect 23106) safe={r22.safe} capped={r22.capped}"
  let r22p ← runPacked2Par ctx22 0 12
  IO.println s!"ORACLE german22 8t: states={r22p.states} (expect 23106) safe={r22p.safe} capped={r22p.capped}"
  if r22.states != 23106 || !r22.safe || r22p.states != 23106 || !r22p.safe then
    throw <| IO.userError s!"GERMAN22 ORACLE MISMATCH! seq={r22.states} par={r22p.states}"

  -- Benchmark german33 1M states (1t and 8t, 3-run median)
  let ctx33 := mkGermanCtx n3 n3
  let (r33s, ms33s) ← benchIO 3 fun _ => pure (runPacked2Seq ctx33 1000000 18)
  let ns33s := ms33s * 1e6 / r33s.states.toFloat
  IO.println s!"german33 1M 1t: states={r33s.states} safe={r33s.safe} time={ms33s} ms ({ns33s} ns/st)"

  let (r33p, ms33p) ← benchIO 3 fun _ => runPacked2Par ctx33 1000000 15
  let ns33p := ms33p * 1e6 / r33p.states.toFloat
  IO.println s!"german33 1M 8t: states={r33p.states} safe={r33p.safe} time={ms33p} ms ({ns33p} ns/st)"

  IO.println "ALL PACKED GERMAN2 ORACLES PASS!"

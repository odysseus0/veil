import Veil.Core.Tools.ModelChecker.Packed.Word
import Veil.Core.Tools.ModelChecker.Packed.FlatSet
import Veil.Core.Tools.ModelChecker.Packed.Engine

/-!
# Packed `Packed1` (36-bit) Benchmark on Shared `Veil.ModelChecker.Packed.Engine`

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Uses `Packed1Model` typeclass specialization on `Veil.ModelChecker.Packed.Engine`.
-/

namespace Benchmarks.PackedTpcSpike

open Veil.ModelChecker.Packed

structure TpcCtx where
  N       : Nat
  lowMask : UInt64

@[inline] def mkLowMask (N : Nat) : UInt64 :=
  let rec go (rem : Nat) (r : UInt64) (m : UInt64) : UInt64 :=
    match rem with
    | 0 => m
    | rem' + 1 => go rem' (r + 1) (m ||| (1 <<< (2 * r)))
  go N 0 0

@[inline] def mkTpcCtx (N : Nat) : TpcCtx :=
  { N, lowMask := mkLowMask N }

@[inline] def checkTCConsistency (ctx : TpcCtx) (w : UInt64) : Bool :=
  let hi := w >>> 1
  let hasCommitted := ((hi &&& (~~~w)) &&& ctx.lowMask) != 0
  let hasAborted   := ((hi &&& w) &&& ctx.lowMask) != 0
  !(hasCommitted && hasAborted)

@[specialize emit] def expandTpcLoop {α : Type} (emit : α → UInt64 → α)
    (w twoN threeN : UInt64) (tmInit msgCommit msgAbort : Bool)
    (rem : Nat) (r64 : UInt64) (acc : α) : α :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let twoR : UInt64 := r64 * 2
    let rmSt : UInt64 := (w >>> twoR) &&& 3
    let acc :=
      if tmInit && (((w >>> (threeN + r64)) &&& 1) != 0) then
        emit acc (w ||| (1 <<< (twoN + r64)))
      else acc
    let acc :=
      if rmSt == 0 then
        let wPrep := w ||| (1 <<< twoR) ||| (1 <<< (threeN + r64))
        let acc := emit acc wPrep
        let wAbrt := w ||| (3 <<< twoR)
        emit acc wAbrt
      else acc
    let acc :=
      if msgCommit then
        let wC := (w &&& (~~~(3 <<< twoR))) ||| (2 <<< twoR)
        emit acc wC
      else acc
    let acc :=
      if msgAbort then
        emit acc (w ||| (3 <<< twoR))
      else acc
    expandTpcLoop emit w twoN threeN tmInit msgCommit msgAbort rem' (r64 + 1) acc

@[specialize emit] def expandTpc {α : Type} (emit : α → UInt64 → α)
    (ctx : TpcCtx) (w : UInt64) (acc : α) : α :=
  let n64 : UInt64 := ctx.N.toUInt64
  let twoN : UInt64 := n64 * 2
  let threeN : UInt64 := n64 * 3
  let fourN : UInt64 := n64 * 4
  let allPreparedMask : UInt64 := (1 <<< n64) - 1
  let tmInit : Bool := ((w >>> fourN) &&& 3) == 0
  let msgCommit : Bool := ((w >>> (fourN + 2)) &&& 1) != 0
  let msgAbort  : Bool := ((w >>> (fourN + 3)) &&& 1) != 0
  let acc :=
    if tmInit then
      let wAbort := w ||| (2 <<< fourN) ||| (1 <<< (fourN + 3))
      let acc := emit acc wAbort
      if ((w >>> twoN) &&& allPreparedMask) == allPreparedMask then
        let wCommit := w ||| (1 <<< fourN) ||| (1 <<< (fourN + 2))
        emit acc wCommit
      else acc
    else acc
  expandTpcLoop emit w twoN threeN tmInit msgCommit msgAbort ctx.N 0 acc

instance : Packed1Model TpcCtx where
  initStates _ := #[0]
  checkInv := checkTCConsistency
  expand emit ctx w acc := expandTpc emit ctx w acc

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

end Benchmarks.PackedTpcSpike

open Benchmarks.PackedTpcSpike Veil.ModelChecker.Packed in
def main : IO Unit := do
  let n8 := (← IO.getEnv "TPC_N").bind String.toNat? |>.getD 8
  let r3 := runPacked1Seq (mkTpcCtx 3) 0 10
  let r5 := runPacked1Seq (mkTpcCtx 5) 0 14
  IO.println s!"ORACLE tpc3: states={r3.states} (expect 288) safe={r3.safe}"
  IO.println s!"ORACLE tpc5: states={r5.states} (expect 8832) safe={r5.safe}"
  if r3.states != 288 || !r3.safe || r5.states != 8832 || !r5.safe then
    throw <| IO.userError "ORACLE MISMATCH!"

  let ctx8 := mkTpcCtx n8
  let (r8s, ms8s) ← benchIO 3 fun _ => pure (runPacked1Seq ctx8 0 16)
  let ns8s := ms8s * 1e6 / r8s.states.toFloat
  IO.println s!"tpc8 1t (Packed1Engine): states={r8s.states} safe={r8s.safe} time={ms8s} ms ({ns8s} ns/st)"

  let (r8p, ms8p) ← benchIO 3 fun _ => runPacked1Par ctx8 0 13
  let ns8p := ms8p * 1e6 / r8p.states.toFloat
  IO.println s!"tpc8 8t (Packed1Engine): states={r8p.states} safe={r8p.safe} time={ms8p} ms ({ns8p} ns/st)"

  if r8s.states != 1745408 || !r8s.safe || r8p.states != 1745408 || !r8p.safe then
    throw <| IO.userError s!"TPC8 STATE COUNT MISMATCH! seq={r8s.states} par={r8p.states}"
  IO.println "ALL PACKED1 ENGINE ORACLES PASS!"

module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Engine
public import Veil.Core.Tools.ModelChecker.Interface
public import Veil.Core.Tools.ModelChecker.Concrete.Progress

/-!
# `#model_check` Adapter & Trace Decoder for `Packed1` / `PackedK`

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Bridges `Packed1Model` (`K = 1`) and `PackedKModel` (arbitrary `K ≥ 2`) directly into Veil's
standard `ModelCheckingResult` and `Trace` representation so `#model_check` (interpreted,
compiled, and handoff) can dispatch transparently to the unboxed engine with zero overhead
on SAFE runs and full decoded counterexample traces (including `TracePicks`) on violations.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

open Veil.ModelChecker

/-! ## Shared Pure Violation-Path Decoding Helpers -/

def decodePathToTrace {ρ σ κ P Ctx : Type}
    (th : ρ) (ctx : Ctx)
    (decode : P → σ)
    (findStepLabel : Ctx → P → P → Option κ)
    (path? : Option (Array P)) : Option (Trace ρ σ κ) :=
  match path? with
  | none => none
  | some path =>
    if h0 : 0 < path.size then
      let w0 := path[0]
      let s0 := decode w0
      let rec buildSteps (i : Nat) (curW : P) (steps : Steps σ κ) : Option (Steps σ κ) :=
        if hi : i < path.size then
          let nextW := path[i]
          match findStepLabel ctx curW nextW with
          | some lbl =>
            buildSteps (i + 1) nextW (steps.push { transitionLabel := lbl, nextState := decode nextW })
          | none => none
        else some steps
      termination_by path.size - i
      match buildSteps 1 w0 (Array.mkEmpty (path.size - 1)) with
      | some steps => some { theory := th, initialState := s0, steps }
      | none => none
    else none

def decodePathWithPicks {ρ σ κ P Ctx : Type} [BEq P]
    (th : ρ) (ctx : Ctx)
    (decode : P → σ)
    (encode : σ → P)
    (findStepLabel : Ctx → P → P → Option κ)
    (pickSource : Unit → PickSource σ κ)
    (path? : Option (Array P)) : Option (Trace ρ σ κ) × TracePicks :=
  match path? with
  | none => (none, {})
  | some path =>
    if h0 : 0 < path.size then
      let w0 := path[0]
      let psrc := pickSource ()
      let (s0, initPicks) :=
        match psrc.initStates.find? fun (st, _) => encode st == w0 with
        | some (st0, ch) => (st0, some ch)
        | none => (decode w0, none)
      let rec buildSteps (i : Nat) (curW : P) (curS : σ)
          (steps : Steps σ κ) (stepPicks : Array (Option (List Choice))) :
          Steps σ κ × Array (Option (List Choice)) :=
        if hi : i < path.size then
          let nextW := path[i]
          let trP := (psrc.tr curS).successes
          match trP.find? fun (_, st') => encode st' == nextW with
          | some (lwp, st') =>
            buildSteps (i + 1) nextW st'
              (steps.push { transitionLabel := lwp.label, nextState := st' })
              (stepPicks.push (some lwp.picks))
          | none =>
            let nextS := decode nextW
            match findStepLabel ctx curW nextW with
            | some lbl =>
              buildSteps (i + 1) nextW nextS
                (steps.push { transitionLabel := lbl, nextState := nextS })
                (stepPicks.push none)
            | none => (steps, stepPicks)
        else (steps, stepPicks)
      termination_by path.size - i
      let (steps, stepPicks) :=
        buildSteps 1 w0 s0 (Array.mkEmpty (path.size - 1)) (Array.mkEmpty (path.size - 1))
      (some { theory := th, initialState := s0, steps },
       { initialState := initPicks, steps := stepPicks })
    else (none, {})

/-! ## Standalone Pure Counterexample Trace Decoding -/

/-- Reconstruct and decode a concrete Veil `Trace` from a violating `Packed1` result.
    Zero cost on SAFE runs (returns `none` if `res.safe`). -/
@[specialize] def reconstructPacked1Trace {ρ σ κ Ctx : Type} [Packed1Model Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : UInt64 → σ)
    (findStepLabel : Ctx → UInt64 → UInt64 → Option κ)
    (res : PackedResult) : Option (Trace ρ σ κ) :=
  if res.safe then none
  else decodePathToTrace th ctx decode findStepLabel (reconstructPacked1Path ctx res.violW0 res.levels)

/-- Reconstruct and decode a concrete Veil `Trace` from a violating `PackedK` result.
    Zero cost on SAFE runs (returns `none` if `res.safe`). -/
@[specialize] def reconstructPackedKTrace {ρ σ κ Ctx : Type} [PackedKModel Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : PackedK → σ)
    (findStepLabel : Ctx → PackedK → PackedK → Option κ)
    (res : PackedResult) : Option (Trace ρ σ κ) :=
  if res.safe then none
  else decodePathToTrace th ctx decode findStepLabel (reconstructPackedKPath ctx ⟨res.violWords⟩ res.levels)

/-! ## `#model_check` Continuation-Style Runners (`ModelCheckingResult ρ σ κ Nat`) -/

@[inline] def runPackedForModelCheckCore
    {ρ σ κ P Ctx α : Type} [BEq P]
    (th : ρ) (ctx : Ctx)
    (decode : P → σ)
    (encode : σ → P)
    (findStepLabel : Ctx → P → P → Option κ)
    (pickSource : Unit → PickSource σ κ)
    (params : SearchParameters ρ σ)
    (progressInstanceId : Nat)
    (cancelToken : IO.CancelToken)
    (runSearch : IO PackedResult)
    (violState : PackedResult → P)
    (violFp : P → Nat)
    (reconstructPath : Ctx → P → Nat → Option (Array P))
    (finish : ModelCheckingResult ρ σ κ Nat → IO α) : IO α := do
  let assumptionViolations := params.violatedAssumptions th
  unless assumptionViolations.isEmpty do
    Concrete.setViolationFound progressInstanceId
    return ← finish (.foundViolation 0 (.assumptionFailure assumptionViolations) none {})
  if ← cancelToken.isSet then
    return ← finish .cancelled
  let res ← runSearch
  if res.cancelled then
    return ← finish .cancelled
  if res.safe then
    return ← finish (.noViolationFound res.states .exploredAllReachableStates)
  else
    Concrete.setViolationFound progressInstanceId
    let violP := violState res
    let lastState := decode violP
    let kind : ViolationKind := match res.violKind with
      | some .deadlock => .deadlock
      | _ => .safetyFailure (violatedInvariantNames params th lastState)
    let (trace?, picks) :=
      decodePathWithPicks th ctx decode encode findStepLabel pickSource
        (reconstructPath ctx violP res.levels)
    return ← finish (.foundViolation (violFp violP) kind trace? picks)

/-- Run a `Packed1Model` inside Veil's `#model_check` execution workflow, matching
    `Veil.ModelChecker.Concrete.findReachableThen`'s continuation signature verbatim. -/
@[inline] def runPacked1ForModelCheck
    {ρ σ κ Ctx α : Type} [Packed1Model Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : UInt64 → σ)
    (encode : σ → UInt64)
    (findStepLabel : Ctx → UInt64 → UInt64 → Option κ)
    (pickSource : Unit → PickSource σ κ)
    (params : SearchParameters ρ σ)
    (parallelCfg : Option ParallelConfig)
    (progressInstanceId : Nat)
    (cancelToken : IO.CancelToken)
    (finish : ModelCheckingResult ρ σ κ Nat → IO α) : IO α :=
  let runSearch : IO PackedResult := match parallelCfg with
    | some pcfg =>
      if pcfg.numSubTasks > 1 then runPacked1Par ctx 0 11 (some cancelToken)
      else pure (runPacked1Seq ctx 0 10)
    | none => pure (runPacked1Seq ctx 0 10)
  runPackedForModelCheckCore th ctx decode encode findStepLabel pickSource params
    progressInstanceId cancelToken runSearch (·.violW0) UInt64.toNat reconstructPacked1Path finish

/-- Run a `PackedKModel` (arbitrary `K ≥ 2`) inside Veil's `#model_check` execution workflow,
    matching `Veil.ModelChecker.Concrete.findReachableThen`'s continuation signature verbatim. -/
@[inline] def runPackedKForModelCheck
    {ρ σ κ Ctx α : Type} [PackedKModel Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : PackedK → σ)
    (encode : σ → PackedK)
    (findStepLabel : Ctx → PackedK → PackedK → Option κ)
    (pickSource : Unit → PickSource σ κ)
    (params : SearchParameters ρ σ)
    (parallelCfg : Option ParallelConfig)
    (progressInstanceId : Nat)
    (cancelToken : IO.CancelToken)
    (finish : ModelCheckingResult ρ σ κ Nat → IO α) : IO α :=
  let runSearch : IO PackedResult := match parallelCfg with
    | some pcfg =>
      if pcfg.numSubTasks > 1 then runPackedKPar ctx 0 11 (some cancelToken)
      else pure (runPackedKSeq ctx 0 10)
    | none => pure (runPackedKSeq ctx 0 10)
  runPackedForModelCheckCore th ctx decode encode findStepLabel pickSource params
    progressInstanceId cancelToken runSearch (fun r => ⟨r.violWords⟩) PackedK.toFpNat
    reconstructPackedKPath finish

end Veil.ModelChecker.Packed

module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Engine
public import Veil.Core.Tools.ModelChecker.Interface
public import Veil.Core.Tools.ModelChecker.Concrete.Progress

/-!
# `#model_check` Adapter & Trace Decoder for Universal `PackedK` (`K ≥ 1`)

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Bridges `PackedKModel` directly into Veil's `ModelCheckingResult` and `Trace` representation
with zero overhead on SAFE runs and full decoded counterexample traces (including `TracePicks`)
on violations.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

open Veil.ModelChecker

def decodePathToTrace {ρ σ κ Ctx : Type}
    (th : ρ) (ctx : Ctx)
    (decode : PackedK → σ)
    (findStepLabel : Ctx → PackedK → PackedK → Option κ)
    (path? : Option (Array PackedK)) : Option (Trace ρ σ κ) :=
  match path? with
  | none => none
  | some path =>
    if h0 : 0 < path.size then
      let w0 := path[0]
      let rec buildSteps (i : Nat) (curW : PackedK) (steps : Steps σ κ) : Option (Steps σ κ) :=
        if hi : i < path.size then
          let nextW := path[i]
          match findStepLabel ctx curW nextW with
          | some lbl =>
            buildSteps (i + 1) nextW (steps.push { transitionLabel := lbl, nextState := decode nextW })
          | none => none
        else some steps
      termination_by path.size - i
      (buildSteps 1 w0 (Array.mkEmpty (path.size - 1))).map fun steps =>
        { theory := th, initialState := decode w0, steps }
    else none

def decodePathWithPicks {ρ σ κ Ctx : Type}
    (th : ρ) (ctx : Ctx)
    (decode : PackedK → σ)
    (encode : σ → PackedK)
    (findStepLabel : Ctx → PackedK → PackedK → Option κ)
    (pickSource : Unit → PickSource σ κ)
    (path? : Option (Array PackedK)) : Option (Trace ρ σ κ) × TracePicks :=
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
      let rec buildSteps (i : Nat) (curW : PackedK) (curS : σ)
          (steps : Steps σ κ) (stepPicks : Array (Option (List Choice))) :
          Steps σ κ × Array (Option (List Choice)) :=
        if hi : i < path.size then
          let nextW := path[i]
          match (psrc.tr curS).successes.find? fun (_, st') => encode st' == nextW with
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

/-- Reconstruct and decode a concrete Veil `Trace` from a violating `PackedK` result
    (zero cost on SAFE runs). -/
@[specialize] def reconstructPackedKTrace {ρ σ κ Ctx : Type} [PackedKModel Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : PackedK → σ)
    (findStepLabel : Ctx → PackedK → PackedK → Option κ)
    (res : PackedResult) : Option (Trace ρ σ κ) :=
  if res.safe then none
  else decodePathToTrace th ctx decode findStepLabel (reconstructPackedKPath ctx ⟨res.violWords⟩ res.levels)

/-- Run a `PackedKModel` (any `K ≥ 1`) inside Veil's `#model_check` execution workflow,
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
    (finish : ModelCheckingResult ρ σ κ Nat → IO α) : IO α := do
  let assumptionViolations := params.violatedAssumptions th
  unless assumptionViolations.isEmpty do
    Concrete.setViolationFound progressInstanceId
    return ← finish (.foundViolation 0 (.assumptionFailure assumptionViolations) none {})
  if ← cancelToken.isSet then
    return ← finish .cancelled
  let res ← match parallelCfg with
    | some pcfg =>
      if pcfg.numSubTasks > 1 then runPackedKPar ctx 0 11 (some cancelToken)
      else pure (runPackedKSeq ctx 0 10)
    | none => pure (runPackedKSeq ctx 0 10)
  if res.cancelled then
    return ← finish .cancelled
  if res.safe then
    return ← finish (.noViolationFound res.states .exploredAllReachableStates)
  else
    Concrete.setViolationFound progressInstanceId
    let violP : PackedK := ⟨res.violWords⟩
    let kind : ViolationKind := match res.violKind with
      | some .deadlock => .deadlock
      | _ => .safetyFailure (violatedInvariantNames params th (decode violP))
    let (trace?, picks) :=
      decodePathWithPicks th ctx decode encode findStepLabel pickSource
        (reconstructPackedKPath ctx violP res.levels)
    return ← finish (.foundViolation violP.toFpNat kind trace? picks)

end Veil.ModelChecker.Packed

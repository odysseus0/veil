module

public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Engine
public import Veil.Core.Tools.ModelChecker.Interface
public import Veil.Core.Tools.ModelChecker.Concrete.Progress

/-!
# `#model_check` Adapter & Trace Decoder for `Packed1` / `Packed2`

Pure Lean 4, zero `unsafe`, zero `@[implemented_by]`, strictly 3 axioms.
Bridges `Packed1Model` / `Packed2Model` directly into Veil's standard `ModelCheckingResult`
and `Trace` representation so `#model_check` (interpreted, compiled, and handoff) can
dispatch transparently to the unboxed `uint64_t` engine with zero overhead on SAFE runs
and full decoded counterexample traces (including `TracePicks`) on violations.
-/

@[expose] public section

namespace Veil.ModelChecker.Packed

open Veil.ModelChecker

/-! ## Standalone Pure Counterexample Trace Decoding -/

/-- Reconstruct and decode a concrete Veil `Trace` from a violating `Packed1` result.
    Zero cost on SAFE runs (returns `none` if `res.safe`). -/
@[specialize] def reconstructPacked1Trace {ρ σ κ Ctx : Type} [Packed1Model Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : UInt64 → σ)
    (findStepLabel : Ctx → UInt64 → UInt64 → Option κ)
    (res : PackedResult) : Option (Trace ρ σ κ) :=
  if res.safe then none
  else
    match reconstructPacked1Path ctx res.violW0 res.levels with
    | none => none
    | some path =>
      if h0 : 0 < path.size then
        let w0 := path[0]
        let s0 := decode w0
        let rec buildSteps (i : Nat) (curW : UInt64) (steps : Steps σ κ) : Option (Steps σ κ) :=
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

/-- Reconstruct and decode a concrete Veil `Trace` from a violating `Packed2` result.
    Zero cost on SAFE runs (returns `none` if `res.safe`). -/
@[specialize] def reconstructPacked2Trace {ρ σ κ Ctx : Type} [Packed2Model Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : Packed2 → σ)
    (findStepLabel : Ctx → Packed2 → Packed2 → Option κ)
    (res : PackedResult) : Option (Trace ρ σ κ) :=
  if res.safe then none
  else
    match reconstructPacked2Path ctx ⟨res.violW0, res.violW1⟩ res.levels with
    | none => none
    | some path =>
      if h0 : 0 < path.size then
        let w0 := path[0]
        let s0 := decode w0
        let rec buildSteps (i : Nat) (curW : Packed2) (steps : Steps σ κ) : Option (Steps σ κ) :=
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

/-- Reconstruct and decode a concrete Veil `Trace` from a violating `Packed4` result.
    Zero cost on SAFE runs (returns `none` if `res.safe`). -/
@[specialize] def reconstructPacked4Trace {ρ σ κ Ctx : Type} [Packed4Model Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : Packed4 → σ)
    (findStepLabel : Ctx → Packed4 → Packed4 → Option κ)
    (res : PackedResult) : Option (Trace ρ σ κ) :=
  if res.safe then none
  else
    match reconstructPacked4Path ctx ⟨res.violW0, res.violW1, res.violW2, res.violW3⟩ res.levels with
    | none => none
    | some path =>
      if h0 : 0 < path.size then
        let w0 := path[0]
        let s0 := decode w0
        let rec buildSteps (i : Nat) (curW : Packed4) (steps : Steps σ κ) : Option (Steps σ κ) :=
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

/-! ## `#model_check` Continuation-Style Runners (`ModelCheckingResult ρ σ κ Nat`) -/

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
    (finish : ModelCheckingResult ρ σ κ Nat → IO α) : IO α := do
  let assumptionViolations := params.violatedAssumptions th
  unless assumptionViolations.isEmpty do
    Concrete.setViolationFound progressInstanceId
    return ← finish (.foundViolation 0 (.assumptionFailure assumptionViolations) none {})
  if ← cancelToken.isSet then
    return ← finish .cancelled
  let res ← match parallelCfg with
    | some pcfg =>
      if pcfg.numSubTasks > 1 then
        runPacked1Par ctx 0 11 (some cancelToken)
      else
        pure (runPacked1Seq ctx 0 10)
    | none =>
      pure (runPacked1Seq ctx 0 10)
  if res.cancelled then
    return ← finish .cancelled
  if res.safe then
    return ← finish (.noViolationFound res.states .exploredAllReachableStates)
  else
    Concrete.setViolationFound progressInstanceId
    let violW := res.violW0
    let lastState := decode violW
    let kind : ViolationKind := match res.violKind with
      | some .deadlock => .deadlock
      | _ => .safetyFailure (violatedInvariantNames params th lastState)
    let (trace?, picks) :=
      match reconstructPacked1Path ctx violW res.levels with
      | none => (none, {})
      | some path =>
        if h0 : 0 < path.size then
          let w0 := path[0]
          let psrc := pickSource ()
          let (s0, initPicks) :=
            match psrc.initStates.find? fun (st, _) => encode st == w0 with
            | some (st0, ch) => (st0, some ch)
            | none => (decode w0, none)
          let rec buildSteps (i : Nat) (curW : UInt64) (curS : σ)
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
    return ← finish (.foundViolation violW.toNat kind trace? picks)

/-- Run a `Packed2Model` inside Veil's `#model_check` execution workflow, matching
    `Veil.ModelChecker.Concrete.findReachableThen`'s continuation signature verbatim. -/
@[inline] def runPacked2ForModelCheck
    {ρ σ κ Ctx α : Type} [Packed2Model Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : Packed2 → σ)
    (encode : σ → Packed2)
    (findStepLabel : Ctx → Packed2 → Packed2 → Option κ)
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
      if pcfg.numSubTasks > 1 then
        runPacked2Par ctx 0 11 (some cancelToken)
      else
        pure (runPacked2Seq ctx 0 10)
    | none =>
      pure (runPacked2Seq ctx 0 10)
  if res.cancelled then
    return ← finish .cancelled
  if res.safe then
    return ← finish (.noViolationFound res.states .exploredAllReachableStates)
  else
    Concrete.setViolationFound progressInstanceId
    let violW : Packed2 := ⟨res.violW0, res.violW1⟩
    let lastState := decode violW
    let kind : ViolationKind := match res.violKind with
      | some .deadlock => .deadlock
      | _ => .safetyFailure (violatedInvariantNames params th lastState)
    let (trace?, picks) :=
      match reconstructPacked2Path ctx violW res.levels with
      | none => (none, {})
      | some path =>
        if h0 : 0 < path.size then
          let w0 := path[0]
          let psrc := pickSource ()
          let (s0, initPicks) :=
            match psrc.initStates.find? fun (st, _) => encode st == w0 with
            | some (st0, ch) => (st0, some ch)
            | none => (decode w0, none)
          let rec buildSteps (i : Nat) (curW : Packed2) (curS : σ)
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
    let fpNat := violW.w0.toNat + violW.w1.toNat * (2 ^ 64)
    return ← finish (.foundViolation fpNat kind trace? picks)

/-- Run a `Packed4Model` inside Veil's `#model_check` execution workflow, matching
    `Veil.ModelChecker.Concrete.findReachableThen`'s continuation signature verbatim. -/
@[inline] def runPacked4ForModelCheck
    {ρ σ κ Ctx α : Type} [Packed4Model Ctx]
    (th : ρ) (ctx : Ctx)
    (decode : Packed4 → σ)
    (encode : σ → Packed4)
    (findStepLabel : Ctx → Packed4 → Packed4 → Option κ)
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
      if pcfg.numSubTasks > 1 then
        runPacked4Par ctx 0 11 (some cancelToken)
      else
        pure (runPacked4Seq ctx 0 10)
    | none =>
      pure (runPacked4Seq ctx 0 10)
  if res.cancelled then
    return ← finish .cancelled
  if res.safe then
    return ← finish (.noViolationFound res.states .exploredAllReachableStates)
  else
    Concrete.setViolationFound progressInstanceId
    let violW : Packed4 := ⟨res.violW0, res.violW1, res.violW2, res.violW3⟩
    let lastState := decode violW
    let kind : ViolationKind := match res.violKind with
      | some .deadlock => .deadlock
      | _ => .safetyFailure (violatedInvariantNames params th lastState)
    let (trace?, picks) :=
      match reconstructPacked4Path ctx violW res.levels with
      | none => (none, {})
      | some path =>
        if h0 : 0 < path.size then
          let w0 := path[0]
          let psrc := pickSource ()
          let (s0, initPicks) :=
            match psrc.initStates.find? fun (st, _) => encode st == w0 with
            | some (st0, ch) => (st0, some ch)
            | none => (decode w0, none)
          let rec buildSteps (i : Nat) (curW : Packed4) (curS : σ)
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
    let fpNat := violW.w0.toNat + (violW.w1.toNat <<< 64) + (violW.w2.toNat <<< 128) + (violW.w3.toNat <<< 192)
    return ← finish (.foundViolation fpNat kind trace? picks)

end Veil.ModelChecker.Packed

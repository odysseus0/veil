import Veil
import Veil.Core.Tools.ModelChecker.Packed.Layout
import Examples.TLA.TwoPhaseCommit
import Examples.TLA.German
import Examples.LivenessMC.TLAPlus.DiningPhilosophers
import Examples.TLA.Paxos
import Examples.TLA.Bakery
import Examples.TLA.LeaderlessLog

open Lean Elab Command Meta Veil.ModelChecker.Packed

open scoped Veil TwoPhaseCommit GermanCacheCoherence DiningPhilosophers Paxos

local instance : Veil.LogSwitch := ⟨false⟩

elab "#veil_packed_layout" label:str sysExpr:term : command => do
  liftTermElabM do
    let e ← Term.elabTerm sysExpr none
    let ty ← whnf (← inferType e)
    let args := ty.getAppArgs
    let stateTy := if h : 3 < args.size then args[3] else ty
    let layout? ← computeStateBitLayout stateTy
    match layout? with
    | some l =>
      let fieldStrs := l.fields.toList.map fun f =>
        s!"{f.name}@w{f.wordIdx}[{f.bitOff}..{f.bitOff + f.totalBits - 1}]({f.domCard}x{f.elemBits}b)"
      let tag := if l.numWords == 1 then "Packed1" else s!"PackedK (K={l.numWords})"
      logInfo m!"[PACKED] {label.getString}: {tag} ({l.totalBits} bits) | {String.intercalate ", " fieldStrs}"
    | none =>
      let stateTyW ← whnf stateTy
      let mut diag := s!"type={← ppExpr stateTyW}"
      if let some sn := stateTyW.getAppFn.constName? then
        let env ← getEnv
        if isStructure env sn then
          let dummy ← mkFreshExprMVar stateTyW
          for fn in getStructureFieldsFlattened env sn (includeSubobjectFields := false) do
            let fTy ← whnf (← inferType (← mkProjection dummy fn))
            let ok := (← analyzeFieldType fTy).isSome
            if !ok then diag := diag ++ s!" | {fn}:{← ppExpr fTy}"
      logInfo m!"[FALLBACK] {label.getString}: ({diag})"

#veil_packed_layout "tpc8" (TwoPhaseCommit.enumerableTransitionSystem (Fin 8) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT {})
#veil_packed_layout "tpc31" (TwoPhaseCommit.enumerableTransitionSystem (Fin 31) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT {})
#veil_packed_layout "german33" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3) { initData := 0 })
#veil_packed_layout "german43" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 4) (Fin 3) { initData := 0 })
#veil_packed_layout "german55" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 5) (Fin 5) { initData := 0 })
#veil_packed_layout "german65" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 6) (Fin 5) { initData := 0 })
#veil_packed_layout "dining12" (DiningPhilosophers.enumerableTransitionSystem (Fin 12) DiningPhilosophers.pcLabel_IndT { succ := fun p => p + 1, pred := fun p => p - 1, ph := fun k => ⟨(k - 1) % 12, Nat.mod_lt _ (Nat.zero_lt_succ 11)⟩ })

-- 1. Tricky bin-packing & exact minimum-K solver unit tests (via bundled in-process cvc5 FFI)
#eval show MetaM Unit from do
  -- Naive declaration-order greedy spills `[25, 20, 25, 20, 20]` (110b) into K=3:
  --   w0 = 25+20 (45b), w1 = 25+20 (45b), w2 = 20 (20b).
  -- Optimal solver MUST pack into K=2 (e.g. {25, 25}=50b and {20, 20, 20}=60b).
  let tricky : Array Nat := #[25, 20, 25, 20, 20]
  let t0 ← IO.monoNanosNow
  let some (k, assign) ← solveBitPacking tricky
    | throwError "FAIL: tricky bin-packing instance returned none"
  let t1 ← IO.monoNanosNow
  if k != 2 then
    throwError "FAIL: expected K=2 for {tricky}, got K={k} ({assign})"
  if !validatePacking tricky k assign then
    throwError "FAIL: validatePacking rejected solver assignment {assign}"
  let ms := (t1 - t0).toFloat / 1e6
  logInfo m!"[SOLVER-OK] tricky [25,20,25,20,20] (110b) -> K={k} assign={assign} ({ms} ms)"

  -- K=3 exact bin packing: `[40, 40, 40]` (120b cannot fit in 2 words of 62b)
  let w3 : Array Nat := #[40, 40, 40]
  let some (k3, a3) ← solveBitPacking w3
    | throwError "FAIL: [40,40,40] returned none"
  if k3 != 3 || !validatePacking w3 k3 a3 then
    throwError "FAIL: expected K=3 for [40,40,40], got K={k3} ({a3})"

  -- K=4 exact bin packing: `[36, 36, 36, 30, 25]` (163b, German65 shape: forces K=4)
  let w4 : Array Nat := #[36, 36, 36, 30, 25]
  let some (k4, a4) ← solveBitPacking w4
    | throwError "FAIL: [36,36,36,30,25] returned none"
  if k4 != 4 || !validatePacking w4 k4 a4 then
    throwError "FAIL: expected K=4 for [36,36,36,30,25], got K={k4} ({a4})"

  -- K=5 (> 248 bits!) exact bin packing: `[50, 50, 50, 50, 50, 10]` (260b -> K=5, packing 10 with a 50)
  let w5 : Array Nat := #[50, 50, 50, 50, 50, 10]
  let some (k5, a5) ← solveBitPacking w5
    | throwError "FAIL: [50,50,50,50,50,10] (260b) returned none"
  if k5 != 5 || !validatePacking w5 k5 a5 then
    throwError "FAIL: expected K=5 for [50,50,50,50,50,10], got K={k5} ({a5})"

  -- K=6 (> 248 bits!) exact bin packing: `[50, 50, 50, 50, 50, 50]` (300b -> K=6)
  let w6 : Array Nat := #[50, 50, 50, 50, 50, 50]
  let some (k6, a6) ← solveBitPacking w6
    | throwError "FAIL: [50,50,50,50,50,50] (300b) returned none"
  if k6 != 6 || !validatePacking w6 k6 a6 then
    throwError "FAIL: expected K=6 for [50,50,50,50,50,50], got K={k6} ({a6})"

  -- Respects `maxWords` cap and rejects single fields > 62 bits
  if (← solveBitPacking #[40, 40, 40, 40, 40] (maxWords := 4)).isSome then
    throwError "FAIL: [40,40,40,40,40] should be infeasible with maxWords := 4"
  if (← solveBitPacking #[63]).isSome then
    throwError "FAIL: single 63-bit field should be infeasible"
  logInfo m!"[SOLVER-OK] K=3 ({a3}), K=4 ({a4}), K=5/260b ({a5}), K=6/300b ({a6}), and infeasible fallbacks verified"

-- 2. German33 co-access-guided layout verification:
--    proves `invSet` and `shrSet` are co-located in the SAME word and cross-word cost is
--    strictly lower than naive declaration-order greedy packing.
elab "#veil_check_german33_coaccess" : command => do
  liftTermElabM do
    let stateStx ← `(GermanCacheCoherence.State
      (GermanCacheCoherence.FieldConcreteType GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3)))
    let nextStx ← `(GermanCacheCoherence.NextAct.fold
      (GermanCacheCoherence.Theory GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3))
      (GermanCacheCoherence.State
        (GermanCacheCoherence.FieldConcreteType GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3)))
      GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3))
    let invStx ← `(fun (th : GermanCacheCoherence.Theory GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3))
                       (st : GermanCacheCoherence.State
                         (GermanCacheCoherence.FieldConcreteType GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3))) =>
                     GermanCacheCoherence.ctrlProp th st ∧ GermanCacheCoherence.DataProp th st)
    let stateTy ← Term.elabType stateStx
    let nextExpr ← Term.elabTerm nextStx none
    let invExpr ← Term.elabTerm invStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let stateTy ← instantiateMVars stateTy
    let nextExpr ← instantiateMVars nextExpr
    let invExpr ← instantiateMVars invExpr

    let t0 ← IO.monoNanosNow
    let weights ← extractCoAccessWeights stateTy ``GermanCacheCoherence.State.Label (some nextExpr) (some invExpr)
    let t1 ← IO.monoNanosNow
    let some layout ← computeStateBitLayout stateTy weights
      | throwError "FAIL: German33 computeStateBitLayout returned none"
    let t2 ← IO.monoNanosNow

    if layout.numWords != 2 then
      throwError "FAIL: expected German33 K=2, got K={layout.numWords}"
    let widths := layout.fields.map (·.totalBits)
    let assign := layout.fields.map (·.wordIdx)
    if !validatePacking widths layout.numWords assign then
      throwError "FAIL: German33 layout failed validatePacking"

    let some invSetFl := layout.fields.find? (·.name == `invSet)
      | throwError "FAIL: missing invSet field"
    let some shrSetFl := layout.fields.find? (·.name == `shrSet)
      | throwError "FAIL: missing shrSet field"
    if invSetFl.wordIdx != shrSetFl.wordIdx then
      throwError "FAIL: expected invSet and shrSet in same word, got w{invSetFl.wordIdx} vs w{shrSetFl.wordIdx}"

    -- Compare against old declaration-order greedy assignment:
    -- cache(0), chan1(0), chan2(0), chan3(0), invSet(0), shrSet(1), exGntd(1), curCmd(1), curPtr(1), memData(1), auxData(1)
    let greedyAssign : Array Nat := #[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
    let solverCost := evalCrossWordCost weights assign
    let greedyCost := evalCrossWordCost weights greedyAssign
    if solverCost >= greedyCost then
      throwError "FAIL: expected solver cross-word cost ({solverCost}) < greedy cost ({greedyCost})"

    let fieldStrs := layout.fields.toList.map fun f =>
      s!"{f.name}@w{f.wordIdx}[{f.bitOff}..{f.bitOff + f.totalBits - 1}]"
    let extMs := (t1 - t0).toFloat / 1e6
    let solveMs := (t2 - t1).toFloat / 1e6
    logInfo m!"[GERMAN33-COACCESS-OK] K={layout.numWords} ({layout.totalBits}b) edges={weights.size} cost={solverCost} (vs greedy {greedyCost}) extract={extMs} ms solve={solveMs} ms | {String.intercalate ", " fieldStrs}"

#veil_check_german33_coaccess

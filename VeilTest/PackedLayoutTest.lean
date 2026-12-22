import Veil
import Veil.Core.Tools.ModelChecker.Packed.Layout
import Examples.TLA.TwoPhaseCommit
import Examples.TLA.German
import Examples.LivenessMC.TLAPlus.DiningPhilosophers
import Examples.TLA.Paxos
import Examples.TLA.Bakery
import Examples.TLA.LeaderlessLog
import Examples.Ivy.PaxosFirstOrder
import Examples.StellarConsensus.SCP
import Examples.TLA.BcastByz

open Lean Elab Command Meta Veil.ModelChecker.Packed

open scoped Veil TwoPhaseCommit GermanCacheCoherence DiningPhilosophers Paxos PaxosFirstOrder SCP BcastByz

local instance : Veil.LogSwitch := ⟨false⟩

private def formatFieldLayout (f : FieldBitLayout) : String :=
  if f.isChunked then
    let cStrs := f.chunks.toList.map fun c =>
      s!"w{c.wordIdx}[{c.bitOff}..{c.bitOff + c.chunkBits - 1}]"
    s!"{f.name}@chunks({String.intercalate "+" cStrs})({f.domCard}x{f.elemBits}b,epc={f.elemsPerChunk})"
  else
    s!"{f.name}@w{f.wordIdx}[{f.bitOff}..{f.bitOff + f.totalBits - 1}]({f.domCard}x{f.elemBits}b)"

private def validateStateLayout (l : StateBitLayout) : Bool :=
  if l.numWords == 0 then false
  else
    let allChunks := l.fields.foldl (init := #[]) fun acc f => acc ++ f.chunks
    let widths := allChunks.map (·.chunkBits)
    let assign := allChunks.map (·.wordIdx)
    let okPack := validatePacking widths l.numWords assign
    let okBounds := allChunks.all fun c => c.wordIdx < l.numWords && c.bitOff + c.chunkBits <= 62
    let okElemCoverage := l.fields.all fun f =>
      let covered := f.chunks.foldl (init := 0) fun acc c => acc + c.elemCount
      covered == f.domCard && f.chunks.size >= 1 &&
      (if f.totalBits > 62 then f.isChunked && f.elemsPerChunk == 62 / f.elemBits else !f.isChunked)
    okPack && okBounds && okElemCoverage

elab "#veil_packed_layout" label:str sysExpr:term : command => do
  liftTermElabM do
    let e ← Term.elabTerm sysExpr none
    let ty ← whnf (← inferType e)
    let args := ty.getAppArgs
    let stateTy := if h : 3 < args.size then args[3] else ty
    let layout? ← computeStateBitLayout stateTy
    match layout? with
    | some l =>
      if !validateStateLayout l then
        throwError "FAIL: invalid layout produced for {label.getString}"
      let fieldStrs := l.fields.toList.map formatFieldLayout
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

elab "#veil_state_layout" label:str expectedK:num expectedBits:num stateTyStx:term : command => do
  liftTermElabM do
    let stateTy ← Term.elabType stateTyStx
    Term.synthesizeSyntheticMVarsNoPostponing
    let stateTy ← instantiateMVars stateTy
    let t0 ← IO.monoNanosNow
    let some l ← computeStateBitLayout stateTy
      | throwError "FAIL: computeStateBitLayout returned none for {label.getString}"
    let t1 ← IO.monoNanosNow
    if !validateStateLayout l then
      throwError "FAIL: validateStateLayout failed for {label.getString}"
    if l.numWords != expectedK.getNat then
      throwError "FAIL: {label.getString} expected K={expectedK.getNat}, got K={l.numWords}"
    if l.totalBits != expectedBits.getNat then
      throwError "FAIL: {label.getString} expected {expectedBits.getNat} bits, got {l.totalBits} bits"
    let fieldStrs := l.fields.toList.map formatFieldLayout
    let tag := if l.numWords == 1 then "Packed1" else s!"PackedK (K={l.numWords})"
    let ms := (t1 - t0).toFloat / 1e6
    logInfo m!"[LAYOUT-OK] {label.getString}: {tag} ({l.totalBits} bits, {ms} ms) | {String.intercalate ", " fieldStrs}"

#veil_packed_layout "tpc8" (TwoPhaseCommit.enumerableTransitionSystem (Fin 8) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT {})
#veil_packed_layout "tpc31" (TwoPhaseCommit.enumerableTransitionSystem (Fin 31) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT {})
#veil_packed_layout "german33" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3) { initData := 0 })
#veil_packed_layout "german43" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 4) (Fin 3) { initData := 0 })
#veil_packed_layout "german55" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 5) (Fin 5) { initData := 0 })
#veil_packed_layout "german65" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 6) (Fin 5) { initData := 0 })
#veil_packed_layout "dining12" (DiningPhilosophers.enumerableTransitionSystem (Fin 12) DiningPhilosophers.pcLabel_IndT { succ := fun p => p + 1, pred := fun p => p - 1, ph := fun k => ⟨(k - 1) % 12, Nat.mod_lt _ (Nat.zero_lt_succ 11)⟩ })

-- Wide-field (> 62b chunked), arity-3/4 consensus (PaxosFirstOrder, SCP), and nested Finset (BcastByz) layouts
#veil_state_layout "tpc32" 3 132 (TwoPhaseCommit.State (TwoPhaseCommit.FieldConcreteType (Fin 32) TwoPhaseCommit.RMStateType_IndT TwoPhaseCommit.TMStateType_IndT))
#veil_state_layout "dining20" 3 180 (DiningPhilosophers.State (DiningPhilosophers.FieldConcreteType (Fin 20) DiningPhilosophers.pcLabel_IndT))
#veil_state_layout "paxos_fol_3x2x2" 1 55 (PaxosFirstOrder.State (PaxosFirstOrder.FieldConcreteType (Fin 3) (Fin 2) (Veil.MinQuorum (Fin 3)) (Fin 2)))
#veil_state_layout "paxos_fol_4x3x2_wide" 3 131 (PaxosFirstOrder.State (PaxosFirstOrder.FieldConcreteType (Fin 4) (Fin 2) (Veil.MinQuorum (Fin 4)) (Fin 3)))
#veil_state_layout "scp_3x2x2" 4 234 (SCP.State (SCP.FieldConcreteType (Fin 2) (Fin 3) (Veil.MinQuorum (Fin 3)) (Fin 2)))
#veil_state_layout "scp_4x2x2_wide" 7 376 (SCP.State (SCP.FieldConcreteType (Fin 2) (Fin 4) (Veil.MinQuorum (Fin 4)) (Fin 2)))
#veil_state_layout "bcast_byz_4" 1 36 (BcastByz.State (BcastByz.FieldConcreteType (Fin 4) (OrdList (Fin 4)) BcastByz.PCState_IndT))
#veil_state_layout "bcast_byz_5" 1 50 (BcastByz.State (BcastByz.FieldConcreteType (Fin 5) (OrdList (Fin 5)) BcastByz.PCState_IndT))
#veil_state_layout "bcast_byz_8_wide" 2 104 (BcastByz.State (BcastByz.FieldConcreteType (Fin 8) (OrdList (Fin 8)) BcastByz.PCState_IndT))

-- Finite-set codomain layout checks (`BitVecAsFinset`, `ArrayAsFinset`, `OrdList`, `OrdArray`, and > 62 fallback)
#eval show TermElabM Unit from do
  let checkCod (label : String) (stx : Term) (expectedBits? : Option Nat) : TermElabM Unit := do
    let ty ← instantiateMVars (← Term.elabType stx)
    let res ← analyzeFiniteType ty
    match expectedBits?, res with
    | some eb, some l =>
      if l.bits != eb then
        throwError "FAIL: {label} expected {eb} bits, got {l.bits}"
    | some eb, none =>
      throwError "FAIL: {label} expected {eb} bits, got none"
    | none, some l =>
      throwError "FAIL: {label} expected none (>62b fallback), got {l.bits} bits"
    | none, none => pure ()
  checkCod "BitVecAsFinset (Fin 4)" (← `(Veil.BitVecAsFinset (Fin 4))) (some 4)
  checkCod "ArrayAsFinset (Fin 5)" (← `(Veil.ArrayAsFinset (Fin 5))) (some 5)
  checkCod "OrdList (Fin 6)" (← `(OrdList (Fin 6))) (some 6)
  checkCod "OrdArray (Fin 7)" (← `(OrdArray (Fin 7))) (some 7)
  checkCod "BitVecAsFinset (Fin 63)" (← `(Veil.BitVecAsFinset (Fin 63))) none
  logInfo m!"[FINSET-LAYOUT-OK] BitVecAsFinset, ArrayAsFinset, OrdList, OrdArray, and >62b fallback verified"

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

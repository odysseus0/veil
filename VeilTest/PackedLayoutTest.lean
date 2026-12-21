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
      logInfo m!"[PACKED] {label.getString}: Packed{l.numWords} ({l.totalBits} bits) | {String.intercalate ", " fieldStrs}"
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
#veil_packed_layout "german33" (GermanCacheCoherence.enumerableTransitionSystem GermanCacheCoherence.CacheState_IndT GermanCacheCoherence.MsgCmd_IndT (Fin 3) (Fin 3) { initData := 0 })
#veil_packed_layout "dining12" (DiningPhilosophers.enumerableTransitionSystem (Fin 12) DiningPhilosophers.pcLabel_IndT { succ := fun p => p + 1, pred := fun p => p - 1, ph := fun k => ⟨(k - 1) % 12, Nat.mod_lt _ (Nat.zero_lt_succ 11)⟩ })

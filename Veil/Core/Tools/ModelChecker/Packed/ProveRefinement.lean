module

public meta import Lean
public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Frontend.DSL.State.SubState
public import Veil.Frontend.DSL.Action.Extract
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public meta import Veil.Core.Tools.ModelChecker.Packed.Layout
public import Veil.Core.Tools.ModelChecker.Packed.Simulation

/-!
# Per-Model Kernel-Checked `LawfulPackedKModel` & `PackedKRefinement` Proof Synthesis

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms (`propext`, `Classical.choice`, `Quot.sound`).
Given an unmodified Veil module packed by `BridgeCore.lean`, constructs kernel-checked proof terms for:
1. `encodePacked_validWords`, `encodePacked_words_size`, `getField_encodePacked`, `setField_encodePacked`
2. `LawfulPackedKModel Ctx` (`init_words_size`, `step_words_size`, `expand_eq_foldl`)
3. `PackedKRefinement (M.enumerableTransitionSystem ... th).toRelational th ctx (inv th)`
4. `safety_of_packed` instantiating `PackedKRefinement.safety_of_enumerable`
-/

public meta section

open Lean Meta Elab Command

namespace Veil.ModelChecker.Packed

/-- Constant names of the kernel-checked `encodePacked` algebraic laws emitted per model. -/
structure EncodeLaws where
  validWordsName : Name
  wordsSizeName  : Name
  getFieldName   : Name
  setFieldName   : Name
  saConc         : Expr

private partial def buildDecTuple (domListExpr : Expr) : MetaM Expr := do
  let domListExpr ← whnf domListExpr
  if domListExpr.isAppOfArity ``List.cons 3 then
    let headTy := domListExpr.getAppArgs[1]!
    let tailList := domListExpr.getAppArgs[2]!
    let decHead ← synthInstance (mkApp (mkConst ``DecidableEq [Level.one]) headTy)
    let decTail ← buildDecTuple tailList
    mkAppM ``Prod.mk #[decHead, decTail]
  else
    return mkConst ``PUnit.unit [Level.one]

private def mkLabelNeqProof (f1 f2 : Expr) : MetaM Expr := do
  withLocalDeclD `h (← mkEq f1 f2) fun h => do
    mkLambdaFVars #[h] (← mkNoConfusion (mkConst ``False) h)

/-- Extract the `StateAccess Dom Cod State` instance used inside `encodePacked`. -/
private partial def extractConcSAFromEncode (saPackedName : Name) (e : Expr) : Option Expr :=
  match e with
  | .lam _ _ b _ => extractConcSAFromEncode saPackedName b
  | .mdata _ inner => extractConcSAFromEncode saPackedName inner
  | .app _ _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``Veil.StateAccess.getField && args.size >= 5 then
      if !args[4]!.isConstOf saPackedName then some args[4]! else none
    else
      args.findSome? (extractConcSAFromEncode saPackedName)
  | _ => none

/-- Extract `fieldRepFn : ∀ f, FieldRepresentation (Dom f) (Cod f) (χ f)` from `M.instStateAccessState ...`. -/
private def extractFieldRepFn? (saConc : Expr) : MetaM (Option Expr) := do
  let saConc ← whnfCore saConc
  let args := saConc.getAppArgs
  for i in [:args.size] do
    let arg := args[args.size - 1 - i]!
    let ty ← inferType arg
    if ty.getForallBody.isAppOf ``Veil.FieldRepresentation then
      return some arg
  return none

/-- Synthesize `LawfulFieldRepresentation (Dom f) (Cod f) (χ f) fieldRep` for a single field constructor. -/
private def synthLawfulFieldRep (domF codF fieldTy fieldRep : Expr)
    (stateConstName : Name) (availInsts : Array Expr) (ctorExpr : Expr) : MetaM Expr := do
  let goalTy ← mkAppM ``Veil.LawfulFieldRepresentation #[domF, codF, fieldTy, fieldRep]
  match ← trySynthInstance goalTy with
  | .some inst => return inst
  | _ =>
    -- Try `M.instLawfulFieldRepresentation` directly if scoped module wasn't opened
    let modNs := stateConstName.getPrefix
    let lfrName := modNs ++ `instLawfulFieldRepresentation
    if let some info := (← getEnv).find? lfrName then
      let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
      let mut fn := mkConst lfrName lvls
      let mut ty := info.type.instantiateLevelParams info.levelParams lvls
      let domArgs := domF.getAppArgs
      let mut paramIdx := 0
      while true do
        match ← whnf ty with
        | .forallE _ d body bi =>
          if bi.isInstImplicit then
            let inst? ← match ← trySynthInstance d with
              | .some i => pure (some i)
              | _ =>
                let mut found : Option Expr := none
                for cand in availInsts do
                  if ← isDefEq (← inferType cand) d then found := some cand; break
                pure found
            let some inst := inst? | break
            fn := mkApp fn inst
            ty := body.instantiate1 inst
          else if ← isDefEq d (← inferType ctorExpr) then
            fn := mkApp fn ctorExpr
            ty := body.instantiate1 ctorExpr
          else if paramIdx < domArgs.size then
            fn := mkApp fn domArgs[paramIdx]!
            ty := body.instantiate1 domArgs[paramIdx]!
            paramIdx := paramIdx + 1
          else break
        | _ => break
      if ← isDefEq (← inferType fn) goalTy then
        return ← instantiateMVars fn
    throwError "could not synthesize LawfulFieldRepresentation for `{goalTy}`"

/-- Emit kernel-checked algebraic laws for `encodePacked`:
    `encodePacked_validWords`, `encodePacked_words_size`,
    `getField_encodePacked`, `setField_encodePacked`. -/
def emitEncodeLaws
    (baseName : Name) (k : Nat) (labelConstName stateConstName : Name)
    (labelTy domExpr codExpr stateTy : Expr)
    (saPackedName encodeConstName : Name)
    (fieldNames : Array Name)
    (availInsts : Array Expr)
    (addThm : Name → Expr → Expr → CommandElabM Name) : CommandElabM EncodeLaws := do
  let (validTy, validVal, szTy, szVal, getTy, getVal, setTy, setVal, saConc) ← liftTermElabM <|
    withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 8192 }) do
    let env ← getEnv
    let some encInfo := env.find? encodeConstName
      | throwError "could not find {encodeConstName}"
    let some encBody := encInfo.value?
      | throwError "{encodeConstName} has no body"
    let saConc ← match extractConcSAFromEncode saPackedName encBody with
      | some sa => pure sa
      | none =>
        synthInstance (mkAppN (mkConst ``Veil.StateAccess) #[labelTy, domExpr, codExpr, stateTy])
    let fieldRepFn? ← extractFieldRepFn? saConc
    let packedTy := mkConst ``PackedK
    let saPacked := mkConst saPackedName
    let kExpr := mkNatLit k
    let encFn := mkConst encodeConstName
    let ctors := fieldNames.map fun fn => mkConst (labelConstName ++ fn)
    let m := ctors.size

    let mkAllNone (ctor : Expr) : Expr :=
      mkApp (mkConst ``Veil.ModelChecker.Packed.allNonePat) (mkApp domExpr ctor)
    let mkGetS (ctor s : Expr) : Expr :=
      mkAppN (mkConst ``Veil.StateAccess.getField) #[labelTy, domExpr, codExpr, stateTy, saConc, ctor, s]
    let mkSetS (ctor fa v s : Expr) : Expr :=
      mkAppN (mkConst ``Veil.StateAccess.setField) #[labelTy, domExpr, codExpr, stateTy, saConc, ctor, fa, v, s]
    let mkGetP (ctor w : Expr) : Expr :=
      mkAppN (mkConst ``Veil.StateAccess.getField) #[labelTy, domExpr, codExpr, packedTy, saPacked, ctor, w]
    let mkSetP (ctor fa v w : Expr) : Expr :=
      mkAppN (mkConst ``Veil.StateAccess.setField) #[labelTy, domExpr, codExpr, packedTy, saPacked, ctor, fa, v, w]

    let buildPrefixes (s : Expr) : Array Expr × Array Expr := Id.run do
      let mut pref : Array Expr := #[mkApp (mkConst ``PackedK.zero) kExpr]
      let mut valid : Array Expr := #[mkApp (mkConst ``PackedK.zero_validWords) kExpr]
      for i in [:m] do
        let c := ctors[i]!
        let pat := mkAllNone c
        let v := mkGetS c s
        let prev := pref[i]!
        let next := mkSetP c pat v prev
        let cw := mkApp3 (mkConst (saPackedName ++ `setField_isChunkWriter)) c pat v
        let vNext := mkAppN (mkConst ``IsChunkWriter.preserves_valid)
          #[mkApp (mkConst (saPackedName ++ `_fieldChunks)) c, kExpr, mkApp3 (mkConst ``Veil.StateAccess.setField) labelTy domExpr codExpr |>.app packedTy |>.app saPacked |>.app c |>.app pat |>.app v, cw, prev, valid[i]!]
        pref := pref.push next
        valid := valid.push vNext
      return (pref, valid)

    -- 1. `encodePacked_validWords` and `encodePacked_words_size`
    let (validTy, validVal, szTy, szVal) ← withLocalDeclD `s stateTy fun s => do
      let (_, valid) := buildPrefixes s
      let vEnd := valid[m]!
      let vTy := mkApp2 (mkConst ``PackedK.ValidWords) kExpr (mkApp encFn s)
      let sTy ← mkEq (mkApp2 (mkConst ``Array.size [Level.zero]) (mkConst ``Nat)
        (Expr.proj ``PackedK 0 (mkApp encFn s))) kExpr
      let sVal := Expr.proj ``And 0 vEnd
      pure (← mkForallFVars #[s] vTy, ← mkLambdaFVars #[s] vEnd,
            ← mkForallFVars #[s] sTy, ← mkLambdaFVars #[s] sVal)

    -- Precompute `dec_k` tuples for every field
    let mut decs : Array Expr := #[]
    for i in [:m] do
      let domI := mkApp domExpr ctors[i]!
      decs := decs.push (← buildDecTuple domI)

    -- 2. `getField_encodePacked`
    let (getTy, getVal) ←
      withLocalDeclD `f labelTy fun f =>
      withLocalDeclD `s stateTy fun s => do
        let goalTy ← mkEq (mkGetP f (mkApp encFn s)) (mkGetS f s)
        let motive ← mkLambdaFVars #[f] (← mkForallFVars #[s] goalTy)
        let mut minors : Array Expr := #[]
        for kIdx in [:m] do
          let arm ← withLocalDeclD `s stateTy fun sF => do
            let (pref, _) := buildPrefixes sF
            let fk := ctors[kIdx]!
            -- Peel outer j = m-1 down to kIdx+1
            let mut prf? : Option Expr := none
            for step in [:m - 1 - kIdx] do
              let j := m - 1 - step
              let fj := ctors[j]!
              let hne ← mkLabelNeqProof fj fk
              let stepPrf := mkAppN (mkConst ``Veil.LawfulStateAccess.getField_setField_other)
                #[labelTy, domExpr, codExpr, packedTy, saPacked, mkConst (saPackedName ++ `lawful),
                  fj, fk, hne, mkAllNone fj, mkGetS fj sF, pref[j]!]
              prf? ← match prf? with
                | none => pure (some stepPrf)
                | some p => pure (some (← mkEqTrans p stepPrf))
            -- Hit j = kIdx
            let hitSame := mkAppN (mkConst ``Veil.LawfulStateAccess.getField_setField_same)
              #[labelTy, domExpr, codExpr, packedTy, saPacked, mkConst (saPackedName ++ `lawful),
                fk, decs[kIdx]!, mkAllNone fk, mkGetS fk sF, pref[kIdx]!]
            let hitAllNone := mkAppN (mkConst ``CanonicalField.set_allNonePat)
              #[mkApp domExpr fk, mkApp codExpr fk, decs[kIdx]!, mkGetP fk pref[kIdx]!, mkGetS fk sF]
            let hitPrf ← mkEqTrans hitSame hitAllNone
            let fullPrf ← match prf? with
              | none => pure hitPrf
              | some p => mkEqTrans p hitPrf
            mkLambdaFVars #[sF] fullPrf
          minors := minors.push arm
        let body := mkApp (mkAppN (mkConst (labelConstName ++ `casesOn) [Level.zero]) (#[motive, f] ++ minors)) s
        pure (← mkForallFVars #[f, s] goalTy, ← mkLambdaFVars #[f, s] body)

    -- 3. `setField_encodePacked`
    let (setTy, setVal) ←
      withLocalDeclD `f labelTy fun f =>
      withLocalDeclD `fa (mkApp (mkConst ``Veil.FieldUpdatePat) (mkApp domExpr f)) fun fa =>
      withLocalDeclD `v (mkApp2 (mkConst ``Veil.CanonicalField) (mkApp domExpr f) (mkApp codExpr f)) fun v =>
      withLocalDeclD `s stateTy fun s => do
        let goalTy ← mkEq (mkSetP f fa v (mkApp encFn s)) (mkApp encFn (mkSetS f fa v s))
        let motive ← mkLambdaFVars #[f] (← mkForallFVars #[fa, v, s] goalTy)
        let mut minors : Array Expr := #[]
        for kIdx in [:m] do
          let fk := ctors[kIdx]!
          let domK := mkApp domExpr fk
          let codK := mkApp codExpr fk
          let arm ←
            withLocalDeclD `fa (mkApp (mkConst ``Veil.FieldUpdatePat) domK) fun faF =>
            withLocalDeclD `v (mkApp2 (mkConst ``Veil.CanonicalField) domK codK) fun vF =>
            withLocalDeclD `s stateTy fun sF => do
              let (pref, valid) := buildPrefixes sF
              let v0 := mkGetS fk sF
              let hszK := Expr.proj ``And 0 valid[kIdx]!
              -- Base step at j = kIdx: absorb + LawfulFieldRepresentation.get_setSingle
              let pAbsorb := mkAppN (mkConst (saPackedName ++ `setField_absorb))
                #[fk, decs[kIdx]!, faF, vF, v0, pref[kIdx]!, hszK]
              let fieldProj := Expr.proj stateConstName kIdx sF
              let fieldTy ← inferType fieldProj
              let fieldRep ← match fieldRepFn? with
                | some frFn => pure (mkApp frFn fk)
                | none => synthInstance (mkApp3 (mkConst ``Veil.FieldRepresentation) domK codK fieldTy)
              let lfr ← synthLawfulFieldRep domK codK fieldTy fieldRep stateConstName availInsts fk
              let pLawFwd := mkAppN (mkConst ``Veil.LawfulFieldRepresentation.get_setSingle)
                #[domK, codK, fieldTy, fieldRep, lfr, decs[kIdx]!, faF, vF, fieldProj]
              let pLaw ← mkEqSymm pLawFwd
              let ctxLam ← withLocalDeclD `val (mkApp2 (mkConst ``Veil.CanonicalField) domK codK) fun valF =>
                mkLambdaFVars #[valF] (mkSetP fk (mkAllNone fk) valF pref[kIdx]!)
              let pCong0 ← mkCongrArg ctxLam pLaw
              let mut curPrf ← mkEqTrans pAbsorb pCong0
              -- Inductive steps j = kIdx+1 .. m-1: commute past outer allNonePat writes
              for j in [kIdx + 1 : m] do
                let fj := ctors[j]!
                let hne ← mkLabelNeqProof fk fj
                let pComm := mkAppN (mkConst (saPackedName ++ `setField_comm))
                  #[fk, fj, hne, faF, vF, mkAllNone fj, mkGetS fj sF, pref[j]!, valid[j]!]
                let outerLam ← withLocalDeclD `w packedTy fun wF =>
                  mkLambdaFVars #[wF] (mkSetP fj (mkAllNone fj) (mkGetS fj sF) wF)
                let pCong ← mkCongrArg outerLam curPrf
                curPrf ← mkEqTrans pComm pCong
              mkLambdaFVars #[faF, vF, sF] curPrf
          minors := minors.push arm
        let body := mkAppN (mkAppN (mkConst (labelConstName ++ `casesOn) [Level.zero]) (#[motive, f] ++ minors)) #[fa, v, s]
        pure (← mkForallFVars #[f, fa, v, s] goalTy, ← mkLambdaFVars #[f, fa, v, s] body)

    pure (validTy, validVal, szTy, szVal, getTy, getVal, setTy, setVal, saConc)

  let validWordsName ← addThm (baseName ++ `encodePacked_validWords) validTy validVal
  let wordsSizeName ← addThm (baseName ++ `encodePacked_words_size) szTy szVal
  let getFieldName ← addThm (baseName ++ `getField_encodePacked) getTy getVal
  let setFieldName ← addThm (baseName ++ `setField_encodePacked) setTy setVal
  return { validWordsName, wordsSizeName, getFieldName, setFieldName, saConc }

/-! ### Part 2: `provePackedSize` & `proveAllOkSize` for `LawfulPackedKModel` -/

private structure SizeCtx where
  k               : Nat
  kExpr           : Expr
  saPackedName    : Name
  encodeConstName : Name
  wordsSizeName   : Name
  szMap           : Array (Expr × Expr) := #[]

private def SizeCtx.find? (ctx : SizeCtx) (p : Expr) : Option Expr :=
  ctx.szMap.reverse.findSome? fun (e, prf) => if e == p then some prf else none

private partial def stripReflSubState (e : Expr) : Expr :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``IsSubStateOf.getFrom && args.size == 4 && args[0]! == args[1]! then
    stripReflSubState args[3]!
  else if fn.isConstOf ``IsSubStateOf.setIn && args.size == 5 && args[0]! == args[1]! then
    stripReflSubState args[3]!
  else e

private partial def stripReflSubReader (e : Expr) : Expr :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``IsSubReaderOf.readFrom && args.size == 4 && args[0]! == args[1]! then
    stripReflSubReader args[3]!
  else e

private partial def provePackedSize (ctx : SizeCtx) (p : Expr) : MetaM Expr := do
  let p := stripReflSubState p.headBeta
  if let some prf := ctx.find? p then
    return prf
  if p.isAppOfArity ctx.encodeConstName 1 then
    return mkApp (mkConst ctx.wordsSizeName) p.appArg!
  if p.isAppOfArity ``PackedK.zero 1 then
    return Expr.proj ``And 0 (mkApp (mkConst ``PackedK.zero_validWords) p.appArg!)
  if let .letE n ty val body _ := p then
    let tyW ← whnf ty
    if tyW.isConstOf ``PackedK then
      let hVal ← provePackedSize ctx val
      withLetDecl n ty val (nondep := false) fun fvar => do
        let hBody ← provePackedSize { ctx with szMap := ctx.szMap.push (fvar, hVal) } (body.instantiate1 fvar)
        mkLetFVars #[fvar] hBody
    else
      withLetDecl n ty val (nondep := false) fun fvar => do
        let hBody ← provePackedSize ctx (body.instantiate1 fvar)
        mkLetFVars #[fvar] hBody
  else
    let fn := p.getAppFn
    let args := p.getAppArgs
    if fn.isConstOf ``Veil.StateAccess.setField && args.size == 9 && args[4]!.isConstOf ctx.saPackedName then
      let hInner ← provePackedSize ctx args[8]!
      return mkAppN (mkConst (ctx.saPackedName ++ `setField_words_size)) #[args[5]!, args[6]!, args[7]!, args[8]!, hInner]
    if fn.isConstOf ``ite && args.size == 5 then
      let c := args[1]!; let dec := args[2]!; let t := args[3]!; let e := args[4]!
      let htPrf ← withLocalDeclD `_hc c fun hc => do
        mkLambdaFVars #[hc] (← provePackedSize ctx t)
      let hePrf ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) c) fun hnc => do
        mkLambdaFVars #[hnc] (← provePackedSize ctx e)
      return ← mkAppOptM ``ite_words_size #[some ctx.kExpr, some c, some dec, some t, some e, some htPrf, some hePrf]
    if fn.isConstOf ``dite && args.size == 5 then
      let c := args[1]!; let dec := args[2]!; let t := args[3]!; let e := args[4]!
      let htPrf ← withLocalDeclD `_hc c fun hc => do
        mkLambdaFVars #[hc] (← provePackedSize ctx (t.beta #[hc]))
      let hePrf ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) c) fun hnc => do
        mkLambdaFVars #[hnc] (← provePackedSize ctx (e.beta #[hnc]))
      return ← mkAppOptM ``dite_words_size #[some ctx.kExpr, some c, some dec, some t, some e, some htPrf, some hePrf]
    throwError "provePackedSize: unsupported PackedK expression `{p}`"

/-- Split a `VeilMultiExecM` application `m rd st` if `rs` has `≥ 2` args and `m` has type `VeilMultiExecM ...` (or `ρ → σ → List ...`). -/
private def splitMultiExecApp? (rs : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let rs := rs.consumeMData
  if rs.isAppOfArity ``ite 5 || rs.isAppOfArity ``dite 5 then
    return none
  if let .app (.app m rd) st := rs then
    let mTy ← inferType m
    if mTy.isAppOf ``Veil.VeilMultiExecM then
      return some (m, rd, st)
    let mTyW ← whnf mTy
    if let .forallE _ _ b1 _ := mTyW then
      let b1W ← whnf (b1.instantiate1 rd)
      if let .forallE _ _ b2 _ := b1W then
        let b2W ← whnf (b2.instantiate1 st)
        if b2W.isAppOf ``TsilT || b2W.isAppOf ``List then
          return some (m, rd, st)
  return none

private def isCasesOnApp? (e : Expr) : MetaM (Option (Name × InductiveVal × Array Expr)) := do
  let fn := e.getAppFn
  if let some cName := fn.constName? then
    if cName.isStr && cName.getString! == "casesOn" then
      let indName := cName.getPrefix
      if let some (.inductInfo indInfo) := (← getEnv).find? indName then
        let args := e.getAppArgs
        if indInfo.numIndices == 0 && args.size == indInfo.numParams + 2 + indInfo.numCtors then
          return some (cName, indInfo, args)
  return none

/-- Extract `(κ, ε, α, σ)` from a result list `rs : List (List κ × DivM (Except ε α × σ))`. -/
private def extractResultParams (rs : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let ty ← whnf (← inferType rs)
  -- `List (Prod (List κ) (DivM (Prod (Except ε α) σ)))`
  if ty.isAppOfArity ``List 1 then
    let elem ← whnf ty.appArg!
    if elem.isAppOfArity ``Prod 2 then
      let logTy ← whnf elem.getAppArgs[0]!
      let divTy ← whnf elem.getAppArgs[1]!
      let κ := if logTy.isAppOfArity ``List 1 then logTy.appArg! else mkConst ``Veil.Choice
      if divTy.isAppOfArity ``DivM 1 then
        let pairTy ← whnf divTy.appArg!
        if pairTy.isAppOfArity ``Prod 2 then
          let excTy ← whnf pairTy.getAppArgs[0]!
          let σ := pairTy.getAppArgs[1]!
          if excTy.isAppOfArity ``Except 2 then
            return (κ, excTy.getAppArgs[0]!, excTy.getAppArgs[1]!, σ)
  return (mkConst ``Veil.Choice, mkConst ``Int, mkConst ``Unit, mkConst ``PackedK)

/-- Extract `mode : Veil.Mode` from the `m := VeilExecM mode ρ σ` argument of `MonadFlatMapGo.go`. -/
private def extractExecMode (goApp : Expr) : MetaM Expr := do
  let mTy ← whnf (goApp.getAppArgs[0]!)
  if mTy.isAppOf ``Veil.VeilExecM && mTy.getAppNumArgs >= 1 then
    return mTy.getAppArgs[0]!
  return mkConst ``Veil.Mode.external

/-- Prove `AllOkSize K rs` for a pre-`unfoldPackedSA` `VeilMultiExecM` term `rs`. -/
private partial def proveAllOkSize (ctx : SizeCtx) (rs : Expr) : MetaM Expr := do
  let rs := rs.consumeMData.headBeta.consumeMData
  if let .letE n ty val body _ := rs then
    let tyW ← whnf ty
    if tyW.isConstOf ``PackedK then
      let hVal ← provePackedSize ctx val
      withLetDecl n ty val (nondep := false) fun fvar => do
        let hBody ← proveAllOkSize { ctx with szMap := ctx.szMap.push (fvar, hVal) } (body.instantiate1 fvar)
        mkLetFVars #[fvar] hBody
    else
      withLetDecl n ty val (nondep := false) fun fvar => do
        let hBody ← proveAllOkSize ctx (body.instantiate1 fvar)
        mkLetFVars #[fvar] hBody
  else if rs.isAppOfArity ``List.nil 1 then
    let (κ, ε, α, _) ← extractResultParams rs
    return mkAppN (mkConst ``allOkSize_nil) #[κ, ε, α, ctx.kExpr]
  else if rs.isAppOfArity ``ite 5 then
    let (κ, ε, α, _) ← extractResultParams rs
    let args := rs.getAppArgs
    let ht ← withLocalDeclD `_hc args[1]! fun hc => do mkLambdaFVars #[hc] (← proveAllOkSize ctx args[3]!)
    let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args[1]!) fun hnc => do mkLambdaFVars #[hnc] (← proveAllOkSize ctx args[4]!)
    return mkAppN (mkConst ``allOkSize_ite) #[κ, ε, α, ctx.kExpr, args[1]!, args[2]!, args[3]!, args[4]!, ht, he]
  else if rs.isAppOfArity ``dite 5 then
    let (κ, ε, α, _) ← extractResultParams rs
    let args := rs.getAppArgs
    let ht ← withLocalDeclD `_hc args[1]! fun hc => do mkLambdaFVars #[hc] (← proveAllOkSize ctx (args[3]!.beta #[hc]))
    let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args[1]!) fun hnc => do mkLambdaFVars #[hnc] (← proveAllOkSize ctx (args[4]!.beta #[hnc]))
    return mkAppN (mkConst ``allOkSize_dite) #[κ, ε, α, ctx.kExpr, args[1]!, args[2]!, args[3]!, args[4]!, ht, he]
  else if let some (m, rd, st) ← splitMultiExecApp? rs then
    let m := m.consumeMData.headBeta.consumeMData
    if let .letE n ty val body _ := m then
      let tyW ← whnf ty
      if tyW.isConstOf ``PackedK then
        let hVal ← provePackedSize ctx val
        withLetDecl n ty val (nondep := false) fun fvar => do
          let hBody ← proveAllOkSize { ctx with szMap := ctx.szMap.push (fvar, hVal) } (mkApp2 (body.instantiate1 fvar) rd st)
          mkLetFVars #[fvar] hBody
      else
        withLetDecl n ty val (nondep := false) fun fvar => do
          let hBody ← proveAllOkSize ctx (mkApp2 (body.instantiate1 fvar) rd st)
          mkLetFVars #[fvar] hBody
    else
      let fn := m.getAppFn
      let args := m.getAppArgs
      let (κ, ε, α, _) ← extractResultParams rs
      let ρTy ← inferType rd
      -- Local `let` join point `jp x1 ...`
      if let .fvar fvid := fn then
        if let some ldecl := (← getLCtx).find? fvid then
          if let some val := ldecl.value? then
            return ← proveAllOkSize ctx (mkApp2 (val.beta args) rd st)
      if fn.isConstOf ``Veil.Extract.VeilMultiExecM.getThen && args.size == 8 then
        let kFn := args[7]!
        let stVal := stripReflSubState st
        let hk ← proveAllOkSize ctx (mkApp2 (kFn.beta #[stVal]) rd st)
        if args[6]!.isAppOf ``instIsSubStateOfRefl then
          return mkAppN (mkConst ``allOkSize_getThen_refl) #[κ, ε, ρTy, α, ctx.kExpr, kFn, rd, st, hk]
        return mkAppN (mkConst ``allOkSize_getThen) #[κ, ε, ρTy, args[4]!, α, ctx.kExpr, args[6]!, kFn, rd, st, hk]
      if fn.isConstOf ``Veil.Extract.VeilMultiExecM.readThen && args.size == 8 then
        let kFn := args[7]!
        let rdVal := stripReflSubReader rd
        let hk ← proveAllOkSize ctx (mkApp2 (kFn.beta #[rdVal]) rd st)
        if args[6]!.isAppOf ``instIsSubReaderOfRefl then
          return mkAppN (mkConst ``allOkSize_readThen_refl) #[κ, ε, ρTy, α, ctx.kExpr, kFn, rd, st, hk]
        return mkAppN (mkConst ``allOkSize_readThen) #[κ, ε, ρTy, args[4]!, α, ctx.kExpr, args[6]!, kFn, rd, st, hk]
      if fn.isConstOf ``Veil.Extract.VeilMultiExecM.modifyGetThen && args.size == 10 then
        let fFn := args[8]!; let kFn := args[9]!
        let stVal := stripReflSubState st
        let pair := (fFn.beta #[stVal]).consumeMData
        let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
        let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
        let hNew ← provePackedSize ctx newSt
        let hk ← proveAllOkSize { ctx with szMap := ctx.szMap.push (newSt, hNew) } (mkApp2 (kFn.beta #[aVal]) rd newSt)
        if args[7]!.isAppOf ``instIsSubStateOfRefl then
          return mkAppN (mkConst ``allOkSize_modifyGetThen_refl) #[κ, ε, ρTy, args[5]!, α, ctx.kExpr, fFn, kFn, rd, st, hk]
        return mkAppN (mkConst ``allOkSize_modifyGetThen) #[κ, ε, ρTy, args[4]!, args[5]!, α, ctx.kExpr, args[7]!, fFn, kFn, rd, st, hk]
      if fn.isConstOf ``Pure.pure && args.size == 4 then
        let hsz ← provePackedSize ctx st
        return mkAppN (mkConst ``allOkSize_pure) #[κ, ε, ρTy, α, ctx.kExpr, args[3]!, rd, st, hsz]
      if fn.isConstOf ``liftM && args.size >= 5 && args[4]!.isAppOf ``Veil.Extract.TsilT.empty then
        return mkAppN (mkConst ``allOkSize_empty) #[κ, ε, ρTy, α, ctx.kExpr, rd, st]
      if fn.isConstOf ``MonadFlatMapGo.go && args.size == 5 then
        let mode ← extractExecMode m
        let inner := args[4]!.consumeMData
        if inner.isAppOf ``MonadState.modifyGet && inner.getAppNumArgs == 5 then
          let fFn := inner.getAppArgs[4]!
          let pair := (fFn.beta #[stripReflSubState st]).consumeMData
          let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
          let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
          let hsz ← provePackedSize ctx newSt
          let τ := inner.getAppArgs[0]!
          if τ.isConstOf ``PackedK && pair.isAppOfArity ``Prod.mk 4 then
            let hf ← mkEqRefl pair
            return mkAppN (mkConst ``allOkSize_modifyGet_refl)
              #[κ, ρTy, α, mode, ctx.kExpr, fFn, rd, st, aVal, newSt, hf, hsz]
          let sub ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ (mkConst ``PackedK))
          return mkAppN (mkConst ``allOkSize_modifyGet)
            #[κ, ρTy, α, mode, ctx.kExpr, τ, sub, fFn, rd, st, hsz]
        if inner.isAppOf ``MonadState.get then
          let hsz ← provePackedSize ctx st
          let τ := inner.getAppArgs[0]!
          let sub ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ (mkConst ``PackedK))
          return mkAppN (mkConst ``allOkSize_get) #[κ, ρTy, mode, ctx.kExpr, τ, sub, rd, st, hsz]
        if inner.isAppOf ``MonadReader.read then
          let hsz ← provePackedSize ctx st
          let ρ0 := inner.getAppArgs[0]!
          let subR ← synthInstance (mkApp2 (mkConst ``IsSubReaderOf) ρ0 ρTy)
          return mkAppN (mkConst ``allOkSize_read) #[κ, ρTy, mode, ctx.kExpr, ρ0, subR, rd, st, hsz]
      if fn.isConstOf ``MonadFlatMap'.opMap && args.size == 6 then
        let τ := args[3]!
        let xs := args[4]!; let fFn := args[5]!
        let hf ← withLocalDeclD `x τ fun x => do
          mkLambdaFVars #[x] (← proveAllOkSize ctx (mkApp2 (fFn.beta #[x]) rd st))
        return mkAppN (mkConst ``allOkSize_opMap) #[κ, ε, ρTy, τ, α, ctx.kExpr, xs, fFn, rd, st, hf]
      if fn.isConstOf ``ite && args.size == 5 then
        let ht ← withLocalDeclD `_hc args[1]! fun hc => do mkLambdaFVars #[hc] (← proveAllOkSize ctx (mkApp2 args[3]! rd st))
        let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args[1]!) fun hnc => do mkLambdaFVars #[hnc] (← proveAllOkSize ctx (mkApp2 args[4]! rd st))
        return mkAppN (mkConst ``allOkSize_ite_app) #[κ, ε, ρTy, α, ctx.kExpr, args[1]!, args[2]!, args[3]!, args[4]!, rd, st, ht, he]
      if fn.isConstOf ``dite && args.size == 5 then
        let ht ← withLocalDeclD `_hc args[1]! fun hc => do mkLambdaFVars #[hc] (← proveAllOkSize ctx (mkApp2 (args[3]!.beta #[hc]) rd st))
        let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args[1]!) fun hnc => do mkLambdaFVars #[hnc] (← proveAllOkSize ctx (mkApp2 (args[4]!.beta #[hnc]) rd st))
        return mkAppN (mkConst ``allOkSize_dite_app) #[κ, ε, ρTy, α, ctx.kExpr, args[1]!, args[2]!, args[3]!, args[4]!, rd, st, ht, he]
      if fn.isConstOf ``Bind.bind && args.size == 6 then
        let m1 := args[4]!.consumeMData.headBeta.consumeMData
        let kFn := args[5]!
        let γ := args[2]!
        let m1Fn := m1.getAppFn
        let m1Args := m1.getAppArgs
        if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.getThen && m1Args.size == 8 then
          let b' := mkAppN fn (args.set! 4 (m1Args[7]!.beta #[stripReflSubState st]))
          let hk ← proveAllOkSize ctx (mkApp2 b' rd st)
          if m1Args[6]!.isAppOf ``instIsSubStateOfRefl then
            return mkAppN (mkConst ``allOkSize_getThen_bind_refl) #[κ, ε, ρTy, γ, α, ctx.kExpr, m1Args[7]!, kFn, rd, st, hk]
          return mkAppN (mkConst ``allOkSize_getThen_bind) #[κ, ε, ρTy, m1Args[4]!, γ, α, ctx.kExpr, m1Args[6]!, m1Args[7]!, kFn, rd, st, hk]
        if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.readThen && m1Args.size == 8 then
          let b' := mkAppN fn (args.set! 4 (m1Args[7]!.beta #[stripReflSubReader rd]))
          let hk ← proveAllOkSize ctx (mkApp2 b' rd st)
          if m1Args[6]!.isAppOf ``instIsSubReaderOfRefl then
            return mkAppN (mkConst ``allOkSize_readThen_bind_refl) #[κ, ε, ρTy, γ, α, ctx.kExpr, m1Args[7]!, kFn, rd, st, hk]
          return mkAppN (mkConst ``allOkSize_readThen_bind) #[κ, ε, ρTy, m1Args[4]!, γ, α, ctx.kExpr, m1Args[6]!, m1Args[7]!, kFn, rd, st, hk]
        if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.modifyGetThen && m1Args.size == 10 then
          let pair := (m1Args[8]!.beta #[stripReflSubState st]).consumeMData
          let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
          let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
          let hNew ← provePackedSize ctx newSt
          let b' := mkAppN fn (args.set! 4 (m1Args[9]!.beta #[aVal]))
          let hk ← proveAllOkSize { ctx with szMap := ctx.szMap.push (newSt, hNew) } (mkApp2 b' rd newSt)
          if m1Args[7]!.isAppOf ``instIsSubStateOfRefl then
            return mkAppN (mkConst ``allOkSize_modifyGetThen_bind_refl) #[κ, ε, ρTy, m1Args[5]!, γ, α, ctx.kExpr, m1Args[8]!, m1Args[9]!, kFn, rd, st, hk]
          return mkAppN (mkConst ``allOkSize_modifyGetThen_bind) #[κ, ε, ρTy, m1Args[4]!, m1Args[5]!, γ, α, ctx.kExpr, m1Args[7]!, m1Args[8]!, m1Args[9]!, kFn, rd, st, hk]
        if m1Fn.isConstOf ``MonadPersistentLog.log && m1Args.size == 4 then
          let sw :=
            let iArgs := m1Args[2]!.consumeMData.getAppArgs
            if iArgs.size > 0 then iArgs.back! else mkApp (mkConst ``Veil.LogSwitch.mk) (mkConst ``Bool.false)
          let hk ← proveAllOkSize ctx (mkApp2 (kFn.beta #[mkConst ``PUnit.unit [Level.one]]) rd st)
          return mkAppN (mkConst ``allOkSize_log_bind) #[κ, ε, ρTy, α, sw, ctx.kExpr, m1Args[3]!, kFn, rd, st, hk]
        if m1Fn.isConstOf ``Bind.bind && m1Args.size == 6 then
          let newK ← withLocalDeclD `_x m1Args[2]! fun x => do
            mkLambdaFVars #[x] (mkAppN fn #[args[0]!, args[1]!, m1Args[3]!, α, m1Args[5]!.beta #[x], kFn])
          let assoc := mkAppN fn #[args[0]!, args[1]!, m1Args[2]!, α, m1Args[4]!, newK]
          let h ← proveAllOkSize ctx (mkApp2 assoc rd st)
          return mkAppN (mkConst ``allOkSize_bind_assoc) #[κ, ε, ρTy, m1Args[2]!, m1Args[3]!, α, ctx.kExpr, m1Args[4]!, m1Args[5]!, kFn, rd, st, h]
        if m1Fn.isConstOf ``MonadFlatMap'.opMap && m1Args.size == 6 then
          let τ := m1Args[3]!
          let hf ← withLocalDeclD `x τ fun x => do
            let body := mkAppN fn #[args[0]!, args[1]!, γ, α, m1Args[5]!.beta #[x], kFn]
            mkLambdaFVars #[x] (← proveAllOkSize ctx (mkApp2 body rd st))
          return mkAppN (mkConst ``allOkSize_opMap_bind) #[κ, ε, ρTy, τ, γ, α, ctx.kExpr, m1Args[4]!, m1Args[5]!, kFn, rd, st, hf]
        if m1Fn.isConstOf ``ite && m1Args.size == 5 then
          let ht ← withLocalDeclD `_hc m1Args[1]! fun hc => do
            let body := mkAppN fn #[args[0]!, args[1]!, γ, α, m1Args[3]!, kFn]
            mkLambdaFVars #[hc] (← proveAllOkSize ctx (mkApp2 body rd st))
          let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) m1Args[1]!) fun hnc => do
            let body := mkAppN fn #[args[0]!, args[1]!, γ, α, m1Args[4]!, kFn]
            mkLambdaFVars #[hnc] (← proveAllOkSize ctx (mkApp2 body rd st))
          return mkAppN (mkConst ``allOkSize_ite_bind) #[κ, ε, ρTy, γ, α, ctx.kExpr, m1Args[1]!, m1Args[2]!, m1Args[3]!, m1Args[4]!, kFn, rd, st, ht, he]
        if m1Fn.isConstOf ``dite && m1Args.size == 5 then
          let ht ← withLocalDeclD `_hc m1Args[1]! fun hc => do
            let body := mkAppN fn #[args[0]!, args[1]!, γ, α, m1Args[3]!.beta #[hc], kFn]
            mkLambdaFVars #[hc] (← proveAllOkSize ctx (mkApp2 body rd st))
          let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) m1Args[1]!) fun hnc => do
            let body := mkAppN fn #[args[0]!, args[1]!, γ, α, m1Args[4]!.beta #[hnc], kFn]
            mkLambdaFVars #[hnc] (← proveAllOkSize ctx (mkApp2 body rd st))
          return mkAppN (mkConst ``allOkSize_dite_bind) #[κ, ε, ρTy, γ, α, ctx.kExpr, m1Args[1]!, m1Args[2]!, m1Args[3]!, m1Args[4]!, kFn, rd, st, ht, he]
        if m1Fn.isConstOf ``Pure.pure && m1Args.size == 4 then
          let hk ← proveAllOkSize ctx (mkApp2 (kFn.beta #[m1Args[3]!]) rd st)
          return mkAppN (mkConst ``allOkSize_pure_bind) #[κ, ε, ρTy, γ, α, ctx.kExpr, m1Args[3]!, kFn, rd, st, hk]
        if m1Fn.isConstOf ``liftM && m1Args.size >= 5 && m1Args[4]!.isAppOf ``Veil.Extract.TsilT.empty then
          return mkAppN (mkConst ``allOkSize_empty_bind) #[κ, ε, ρTy, γ, α, ctx.kExpr, kFn, rd, st]
        if m1Fn.isConstOf ``MonadFlatMapGo.go && m1Args.size == 5 then
          let mode ← extractExecMode m1
          let inner := m1Args[4]!.consumeMData
          if inner.isAppOf ``MonadState.get then
            let τ := inner.getAppArgs[0]!
            let sub ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ (mkConst ``PackedK))
            let hk ← proveAllOkSize ctx (mkApp2 (kFn.beta #[stripReflSubState st]) rd st)
            return mkAppN (mkConst ``allOkSize_go_get_bind) #[κ, ρTy, α, mode, ctx.kExpr, τ, sub, kFn, rd, st, hk]
          if inner.isAppOf ``MonadReader.read then
            let ρ0 := inner.getAppArgs[0]!
            let subR ← synthInstance (mkApp2 (mkConst ``IsSubReaderOf) ρ0 ρTy)
            let hk ← proveAllOkSize ctx (mkApp2 (kFn.beta #[stripReflSubReader rd]) rd st)
            return mkAppN (mkConst ``allOkSize_go_read_bind) #[κ, ρTy, α, mode, ctx.kExpr, ρ0, subR, kFn, rd, st, hk]
          if inner.isAppOf ``MonadState.modifyGet && inner.getAppNumArgs == 5 then
            let τ := inner.getAppArgs[0]!
            let fFn := inner.getAppArgs[4]!
            let pair := (fFn.beta #[stripReflSubState st]).consumeMData
            let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
            let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
            let hNew ← provePackedSize ctx newSt
            let hk ← proveAllOkSize { ctx with szMap := ctx.szMap.push (newSt, hNew) } (mkApp2 (kFn.beta #[aVal]) rd newSt)
            if τ.isConstOf ``PackedK && pair.isAppOfArity ``Prod.mk 4 then
              let hf ← mkEqRefl pair
              return mkAppN (mkConst ``allOkSize_go_modifyGet_bind_refl)
                #[κ, ρTy, γ, α, mode, ctx.kExpr, fFn, kFn, rd, st, aVal, newSt, hf, hk]
            let sub ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ (mkConst ``PackedK))
            return mkAppN (mkConst ``allOkSize_go_modifyGet_bind) #[κ, ρTy, γ, α, mode, ctx.kExpr, τ, sub, fFn, kFn, rd, st, hk]
        -- General `bind`
        let hm ← proveAllOkSize ctx (mkApp2 m1 rd st)
        let hk ←
          withLocalDeclD `a γ fun a =>
          withLocalDeclD `p₁ (mkConst ``PackedK) fun p1 => do
            let hp1Ty ← mkEq (mkApp2 (mkConst ``Array.size [Level.zero]) (mkConst ``Nat) (Expr.proj ``PackedK 0 p1)) ctx.kExpr
            withLocalDeclD `hp₁ hp1Ty fun hp1 => do
              let body ← proveAllOkSize { ctx with szMap := ctx.szMap.push (p1, hp1) } (mkApp2 (kFn.beta #[a]) rd p1)
              mkLambdaFVars #[a, p1, hp1] body
        return mkAppN (mkConst ``allOkSize_bind) #[κ, ε, ρTy, γ, α, ctx.kExpr, m1, kFn, rd, st, hm, hk]
      if let some (casesName, indInfo, cArgs) ← isCasesOnApp? m then
        let majorIdx := indInfo.numParams + 1
        let major := cArgs[majorIdx]!
        let majorTy ← inferType major
        let motive ← withLocalDeclD `_scrut majorTy fun x => do
          let m' := mkAppN fn (cArgs.set! majorIdx x)
          mkLambdaFVars #[x] (← mkAppOptM ``AllOkSize #[none, none, none, some ctx.kExpr, some (mkApp2 m' rd st)])
        let mut newMinors : Array Expr := #[]
        for i in [majorIdx + 1 : cArgs.size] do
          let minor := cArgs[i]!
          let arm ← lambdaTelescope minor fun xs armBody => do
            mkLambdaFVars xs (← proveAllOkSize ctx (mkApp2 armBody rd st))
          newMinors := newMinors.push arm
        let lvls := fn.constLevels!
        let newLvls := match lvls with | _ :: rest => Level.zero :: rest | [] => [Level.zero]
        return mkAppN (mkConst casesName newLvls) (cArgs[:indInfo.numParams].toArray ++ #[motive, major] ++ newMinors)
      throwError "proveAllOkSize: unsupported VeilMultiExecM head `{fn}` in `{rs}`"
  else
    throwError "proveAllOkSize: unsupported result list `{rs}`"

/-! ### Part 3: Packed→Concrete Expression Rewriting & Subsingleton Congruence -/

private structure SimCtx where
  stateConstName  : Name
  labelConstName  : Name
  saPackedName    : Name
  encodeConstName : Name
  getFieldEncName : Name
  setFieldEncName : Name
  labelTy         : Expr
  domExpr         : Expr
  codExpr         : Expr
  stateTy         : Expr
  saConc          : Expr
  stMap           : Array (Expr × Expr × Expr) := #[]     -- (pExpr, sExpr, h : pExpr = encodePacked sExpr)
  valMap          : Array (FVarId × Expr × Expr) := #[]   -- (xP, xC, h : xP = xC)

private def SimCtx.findState? (ctx : SimCtx) (p : Expr) : Option (Expr × Expr) :=
  ctx.stMap.reverse.findSome? fun (pe, se, h) => if pe == p then some (se, h) else none

private def SimCtx.findVal? (ctx : SimCtx) (fvid : FVarId) : Option (Expr × Expr) :=
  ctx.valMap.reverse.findSome? fun (id, eC, h) => if id == fvid then some (eC, h) else none

private def SimCtx.needsRewrite (ctx : SimCtx) (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .const n _ => n == ``PackedK || n == ctx.saPackedName || n == ctx.encodeConstName
    | .fvar fvid =>
      ctx.valMap.any (fun (id, _, _) => id == fvid) ||
      ctx.stMap.any (fun (pe, _, _) => pe.isFVarOf fvid)
    | _ => false).isSome

private def mkGetS (ctx : SimCtx) (ctor s : Expr) : Expr :=
  mkAppN (mkConst ``Veil.StateAccess.getField)
    #[ctx.labelTy, ctx.domExpr, ctx.codExpr, ctx.stateTy, ctx.saConc, ctor, s]

private def mkSetS (ctx : SimCtx) (ctor fa v s : Expr) : Expr :=
  mkAppN (mkConst ``Veil.StateAccess.setField)
    #[ctx.labelTy, ctx.domExpr, ctx.codExpr, ctx.stateTy, ctx.saConc, ctor, fa, v, s]

private def transportDecidable (hProp dec : Expr) : MetaM Expr := do
  let hDec ← mkCongrArg (mkConst ``Decidable) hProp
  mkAppM ``Eq.mp #[hDec, dec]

mutual

/-- Given a `PackedK`-typed expression `p`, return `(sConc, h : p = encodePacked sConc)`. -/
private partial def rewritePackedState (ctx : SimCtx) (p : Expr) : MetaM (Expr × Expr) := do
  let p := stripReflSubState p.headBeta
  if let some (se, h) := ctx.findState? p then
    return (se, h)
  if p.isAppOfArity ctx.encodeConstName 1 then
    let s := p.appArg!
    return (s, ← mkEqRefl p)
  if let .letE n ty val body _ := p then
    let tyW ← whnf ty
    if tyW.isConstOf ``PackedK then
      let (valS, hVal) ← rewritePackedState ctx val
      let (bodyS, hBody) ←
        withLetDecl n ty val (nondep := false) fun fP => do
          let (bS, hB) ← rewritePackedState { ctx with stMap := ctx.stMap.push (fP, valS, hVal) } (body.instantiate1 fP)
          pure (bS, ← mkLetFVars #[fP] hB)
      return (bodyS, hBody)
    else
      let (valC, hVal) ← rewritePackedExpr ctx val
      let (bodyS, hBody) ←
        withLetDecl n ty val (nondep := false) fun fP => do
          let (bS, hB) ← rewritePackedState { ctx with valMap := ctx.valMap.push (fP.fvarId!, valC, hVal) } (body.instantiate1 fP)
          pure (bS, ← mkLetFVars #[fP] hB)
      return (bodyS, hBody)
  let fn := p.getAppFn
  let args := p.getAppArgs
  if fn.isConstOf ``Veil.StateAccess.setField && args.size == 9 && args[4]!.isConstOf ctx.saPackedName then
    let fCtor := args[5]!
    let (faC, hFa) ← rewritePackedExpr ctx args[6]!
    let (vC, hV) ← rewritePackedExpr ctx args[7]!
    let (innerS, hInner) ← rewritePackedState ctx args[8]!
    -- Build congruence: `setField_P f faP vP innerP = setField_P f faC vC (encodePacked innerS)`
    let head := mkAppN fn args[:6].toArray
    let h1 ← mkCongrArg head hFa
    let h2 ← mkCongr h1 hV
    let hCong ← mkCongr h2 hInner
    let hSet := mkApp4 (mkConst ctx.setFieldEncName) fCtor faC vC innerS
    return (mkSetS ctx fCtor faC vC innerS, ← mkEqTrans hCong hSet)
  if fn.isConstOf ``ite && args.size == 5 then
    let (cC, hC) ← rewritePackedExpr ctx args[1]!
    let dC ← transportDecidable hC args[2]!
    let (tS, hT) ← withLocalDeclD `_hc args[1]! fun _ => rewritePackedState ctx args[3]!
    let (eS, hE) ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args[1]!) fun _ => rewritePackedState ctx args[4]!
    let hTLam ← withLocalDeclD `_hc args[1]! fun hc => mkLambdaFVars #[hc] hT
    let hELam ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args[1]!) fun hnc => mkLambdaFVars #[hnc] hE
    let encFn := mkConst ctx.encodeConstName
    let hIte ← mkAppOptM ``ite_congr_eq #[some (mkConst ``PackedK), some args[1]!, some cC, some args[2]!, some dC,
      some args[3]!, some (mkApp encFn tS), some args[4]!, some (mkApp encFn eS), some hC, some hTLam, some hELam]
    let hApply ← mkAppOptM ``apply_ite_eq #[some ctx.stateTy, some (mkConst ``PackedK), some encFn, some cC, some dC, some tS, some eS]
    let resS := mkApp5 (mkConst ``ite [Level.one]) ctx.stateTy cC dC tS eS
    return (resS, ← mkEqTrans hIte hApply)
  throwError "rewritePackedState: unsupported PackedK expression `{p}`"

/-- Rewrite any non-`PackedK` expression `eP` to `(eC', h : eP = eC')` eliminating all `PackedK` reads. -/
private partial def rewritePackedExpr (ctx : SimCtx) (eP : Expr) : MetaM (Expr × Expr) := do
  let eP := eP.consumeMData
  if !ctx.needsRewrite eP then
    return (eP, ← mkEqRefl eP)
  match eP with
  | .fvar fvid =>
    if let some (eC, h) := ctx.findVal? fvid then return (eC, h)
    return (eP, ← mkEqRefl eP)
  | .lam n ty body bi =>
    withLocalDecl n bi ty fun x => do
      let (bodyC, hBody) ← rewritePackedExpr ctx (body.instantiate1 x)
      let lamC ← mkLambdaFVars #[x] bodyC
      let hLam ← mkAppM ``funext #[← mkLambdaFVars #[x] hBody]
      return (lamC, hLam)
  | .forallE n ty body bi =>
    if !body.hasLooseBVars && (← isProp ty) && (← isProp body) then
      let (tyC, hTy) ← rewritePackedExpr ctx ty
      let (bodyC, hBody) ← rewritePackedExpr ctx body
      let h ← mkAppM ``imp_congr_eq #[hTy, hBody]
      return (.forallE n tyC bodyC bi, h)
    else
      withLocalDecl n bi ty fun x => do
        let (bodyC, hBody) ← rewritePackedExpr ctx (body.instantiate1 x)
        let faC ← mkForallFVars #[x] bodyC
        let hFa ← mkAppM ``forall_congr_eq #[← mkLambdaFVars #[x] hBody]
        return (faC, hFa)
  | .letE n ty val body _ =>
    let tyW ← whnf ty
    if tyW.isConstOf ``PackedK then
      let (valS, hVal) ← rewritePackedState ctx val
      withLetDecl n ty val (nondep := false) fun fP => do
        let (bC, hB) ← rewritePackedExpr { ctx with stMap := ctx.stMap.push (fP, valS, hVal) } (body.instantiate1 fP)
        return (bC, ← mkLetFVars #[fP] hB)
    else
      let (valC, hVal) ← rewritePackedExpr ctx val
      withLetDecl n ty val (nondep := false) fun fP => do
        let (bC, hB) ← rewritePackedExpr { ctx with valMap := ctx.valMap.push (fP.fvarId!, valC, hVal) } (body.instantiate1 fP)
        return (bC, ← mkLetFVars #[fP] hB)
  | .proj structName idx struct =>
    let (structC, hS) ← rewritePackedExpr ctx struct
    let lam ← withLocalDeclD `_s (← inferType struct) fun s =>
      mkLambdaFVars #[s] (.proj structName idx s)
    return (.proj structName idx structC, ← mkCongrArg lam hS)
  | .app _ _ =>
    let fn := eP.getAppFn
    let args := eP.getAppArgs
    -- `StateAccess.getField_P f p` → `StateAccess.getField_S f s`
    if fn.isConstOf ``Veil.StateAccess.getField && args.size >= 7 && args[4]!.isConstOf ctx.saPackedName then
      let fCtor := args[5]!
      let (sConc, hSt) ← rewritePackedState ctx args[6]!
      let hCong ← mkCongrArg (mkAppN fn args[:6].toArray) hSt
      let hGet := mkApp2 (mkConst ctx.getFieldEncName) fCtor sConc
      let mut curE := mkGetS ctx fCtor sConc
      let mut curH ← mkEqTrans hCong hGet
      for i in [7 : args.size] do
        let (aC, hA) ← rewritePackedExpr ctx args[i]!
        curH ← mkCongr curH hA
        curE := mkApp curE aC
      return (curE, curH)
    -- `decide p d`
    if fn.isConstOf ``decide && args.size == 2 then
      let (pC, hP) ← rewritePackedExpr ctx args[0]!
      let dC ← transportDecidable hP args[1]!
      let hDec ← mkAppOptM ``decide_congr_eq #[some args[0]!, some pC, some args[1]!, some dC, some hP]
      return (mkApp2 fn pC dC, hDec)
    -- `ite c d t e`
    if fn.isConstOf ``ite && args.size == 5 then
      let (cC, hC) ← rewritePackedExpr ctx args[1]!
      let dC ← transportDecidable hC args[2]!
      let (tC, hT) ← rewritePackedExpr ctx args[3]!
      let (eC, hE) ← rewritePackedExpr ctx args[4]!
      let hTLam ← withLocalDeclD `_hc args[1]! fun hc => mkLambdaFVars #[hc] hT
      let hELam ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args[1]!) fun hnc => mkLambdaFVars #[hnc] hE
      let hIte ← mkAppOptM ``ite_congr_eq #[some args[0]!, some args[1]!, some cC, some args[2]!, some dC,
        some args[3]!, some tC, some args[4]!, some eC, some hC, some hTLam, some hELam]
      return (mkAppN fn #[args[0]!, cC, dC, tC, eC], hIte)
    -- `dite c d t e`
    if fn.isConstOf ``dite && args.size == 5 then
      let (cC, hC) ← rewritePackedExpr ctx args[1]!
      let dC ← transportDecidable hC args[2]!
      let tC ← withLocalDeclD `_hc cC fun hc2 => do
        let hc1 ← mkAppM ``Eq.mpr #[hC, hc2]
        let (bodyC, _) ← rewritePackedExpr ctx (args[3]!.beta #[hc1])
        mkLambdaFVars #[hc2] bodyC
      let eC ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) cC) fun hnc2 => do
        let hnc1 ← mkAppM ``Eq.mpr #[← mkCongrArg (mkConst ``Not) hC, hnc2]
        let (bodyC, _) ← rewritePackedExpr ctx (args[4]!.beta #[hnc1])
        mkLambdaFVars #[hnc2] bodyC
      let hT ← withLocalDeclD `_hc args[1]! fun hc1 => do
        let (bodyC, hB) ← rewritePackedExpr ctx (args[3]!.beta #[hc1])
        -- `tC (hC ▸ hc1)` reduces to `bodyC` up to proof irrelevance of `Eq.mpr hC (hC ▸ hc1) = hc1`
        let rhs := tC.beta #[← mkAppM ``Eq.mp #[hC, hc1]]
        let hBridge ← proveDefEqUpToSubsingleton ctx.stateConstName.getPrefix bodyC rhs
        mkLambdaFVars #[hc1] (← mkEqTrans hB hBridge)
      let hE ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args[1]!) fun hnc1 => do
        let (bodyC, hB) ← rewritePackedExpr ctx (args[4]!.beta #[hnc1])
        let rhs := eC.beta #[← mkAppM ``Eq.mp #[← mkCongrArg (mkConst ``Not) hC, hnc1]]
        let hBridge ← proveDefEqUpToSubsingleton ctx.stateConstName.getPrefix bodyC rhs
        mkLambdaFVars #[hnc1] (← mkEqTrans hB hBridge)
      let hDite ← mkAppOptM ``dite_congr_eq #[some args[0]!, some args[1]!, some cC, some args[2]!, some dC,
        some args[3]!, some tC, some args[4]!, some eC, some hC, some hT, some hE]
      return (mkAppN fn #[args[0]!, cC, dC, tC, eC], hDite)
    -- Generic application congruence (handles non-dependent args directly; skips unchanged prefix)
    let (fnC, hFn) ← rewritePackedExpr ctx fn
    let mut curC := fnC
    let mut curH := hFn
    for a in args do
      let (aC, hA) ← rewritePackedExpr ctx a
      let fnTy ← whnf (← inferType curC)
      match fnTy with
      | .forallE _ _ body _ =>
        if body.hasLooseBVars then
          -- Dependent argument: only safe if `a` didn't change (defeq)
          if ← isDefEq a aC then
            curH ← mkCongrFun curH a
            curC := mkApp curC a
          else
            throwError "rewritePackedExpr: dependent argument changed `{a}` -> `{aC}` in `{eP}`"
        else
          curH ← mkCongr curH hA
          curC := mkApp curC aC
      | _ =>
        curH ← mkCongr curH hA
        curC := mkApp curC aC
    return (curC, curH)
  | _ => return (eP, ← mkEqRefl eP)

/-- Prove `e1 = e2` for two concrete expressions of the same type that are definitionally equal
    modulo `Decidable` / `Subsingleton` / `Prop` proof differences and helper unfolding. -/
private partial def proveDefEqUpToSubsingleton (modNs : Name) (e1 e2 : Expr) : MetaM Expr := do
  if e1 == e2 then
    return ← mkEqRefl e1
  if ← isDefEq e1 e2 then
    return ← mkEqRefl e1
  let e1 := e1.consumeMData.headBeta.consumeMData
  let e2 := e2.consumeMData.headBeta.consumeMData
  if ← isDefEq e1 e2 then
    return ← mkEqRefl e1
  let ty ← inferType e1
  if ← isProp ty then
    return ← mkAppM ``proof_irrel #[e1, e2]
  if let .some subInst ← trySynthInstance (← mkAppM ``Subsingleton #[ty]) then
    return ← mkAppOptM ``Subsingleton.elim #[some ty, some subInst, some e1, some e2]
  match e1, e2 with
  | .lam n1 ty1 b1 bi1, .lam _ _ b2 _ =>
    withLocalDecl n1 bi1 ty1 fun x => do
      let h ← proveDefEqUpToSubsingleton modNs (b1.instantiate1 x) (b2.instantiate1 x)
      mkAppM ``funext #[← mkLambdaFVars #[x] h]
  | .forallE n1 ty1 b1 bi1, .forallE _ ty2 b2 _ =>
    if !b1.hasLooseBVars && !b2.hasLooseBVars && (← isProp ty1) && (← isProp b1) then
      let h1 ← proveDefEqUpToSubsingleton modNs ty1 ty2
      let h2 ← proveDefEqUpToSubsingleton modNs b1 b2
      mkAppM ``imp_congr_eq #[h1, h2]
    else if ← isDefEq ty1 ty2 then
      withLocalDecl n1 bi1 ty1 fun x => do
        let h ← proveDefEqUpToSubsingleton modNs (b1.instantiate1 x) (b2.instantiate1 x)
        mkAppM ``forall_congr_eq #[← mkLambdaFVars #[x] h]
    else
      throwError "proveDefEqUpToSubsingleton: mismatched forall domains `{ty1}` vs `{ty2}`"
  | .letE n ty val body _, _ =>
    withLetDecl n ty val (nondep := false) fun f => do
      mkLetFVars #[f] (← proveDefEqUpToSubsingleton modNs (body.instantiate1 f) e2)
  | _, .letE n ty val body _ =>
    withLetDecl n ty val (nondep := false) fun f => do
      mkLetFVars #[f] (← proveDefEqUpToSubsingleton modNs e1 (body.instantiate1 f))
  | _, _ =>
    let fn1 := e1.getAppFn; let args1 := e1.getAppArgs
    let fn2 := e2.getAppFn; let args2 := e2.getAppArgs
    if fn1.isConstOf ``decide && fn2.isConstOf ``decide && args1.size == 2 && args2.size == 2 then
      let hp ← proveDefEqUpToSubsingleton modNs args1[0]! args2[0]!
      return ← mkAppOptM ``decide_congr_eq #[some args1[0]!, some args2[0]!, some args1[1]!, some args2[1]!, some hp]
    if fn1.isConstOf ``ite && fn2.isConstOf ``ite && args1.size == 5 && args2.size == 5 then
      let hc ← proveDefEqUpToSubsingleton modNs args1[1]! args2[1]!
      let ht ← withLocalDeclD `_hc args1[1]! fun h => do mkLambdaFVars #[h] (← proveDefEqUpToSubsingleton modNs args1[3]! args2[3]!)
      let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args1[1]!) fun h => do mkLambdaFVars #[h] (← proveDefEqUpToSubsingleton modNs args1[4]! args2[4]!)
      return ← mkAppOptM ``ite_congr_eq #[some args1[0]!, some args1[1]!, some args2[1]!, some args1[2]!, some args2[2]!,
        some args1[3]!, some args2[3]!, some args1[4]!, some args2[4]!, some hc, some ht, some he]
    if fn1.isConstOf ``dite && fn2.isConstOf ``dite && args1.size == 5 && args2.size == 5 then
      let hc ← proveDefEqUpToSubsingleton modNs args1[1]! args2[1]!
      let ht ← withLocalDeclD `_hc args1[1]! fun h => do
        let h2 ← mkAppM ``Eq.mp #[hc, h]
        mkLambdaFVars #[h] (← proveDefEqUpToSubsingleton modNs (args1[3]!.beta #[h]) (args2[3]!.beta #[h2]))
      let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) args1[1]!) fun h => do
        let h2 ← mkAppM ``Eq.mp #[← mkCongrArg (mkConst ``Not) hc, h]
        mkLambdaFVars #[h] (← proveDefEqUpToSubsingleton modNs (args1[4]!.beta #[h]) (args2[4]!.beta #[h2]))
      return ← mkAppOptM ``dite_congr_eq #[some args1[0]!, some args1[1]!, some args2[1]!, some args1[2]!, some args2[2]!,
        some args1[3]!, some args2[3]!, some args1[4]!, some args2[4]!, some hc, some ht, some he]
    -- Same head application congruence
    if args1.size == args2.size && args1.size > 0 && (← isDefEq fn1 fn2) then
      let mut ok := true
      let mut curH ← mkEqRefl fn1
      let mut curFn := fn1
      for i in [:args1.size] do
        let a1 := args1[i]!; let a2 := args2[i]!
        if ← isDefEq a1 a2 then
          curH ← mkCongrFun curH a1
          curFn := mkApp curFn a1
        else
          let fnTy ← whnf (← inferType curFn)
          match fnTy with
          | .forallE _ _ body _ =>
            if body.hasLooseBVars then ok := false; break
            else
              let ha ← proveDefEqUpToSubsingleton modNs a1 a2
              curH ← mkCongr curH ha
              curFn := mkApp curFn a2
          | _ => ok := false; break
      if ok then return curH
    -- Controlled head unfolding: ONLY structure `casesOn`, module helpers/invariants/ghosts,
    -- and Veil state/reader/field-rep abstractions (never core Nat/List/Array recursors!).
    let canUnfold (c : Name) : Bool :=
      modNs.isPrefixOf c ||
      c == ``Veil.StateAccess.getField || c == ``Veil.StateAccess.setField ||
      c == ``Veil.FieldRepresentation.get || c == ``Veil.FieldRepresentation.setSingle ||
      c == ``IsSubStateOf.getFrom || c == ``IsSubStateOf.setIn || c == ``IsSubReaderOf.readFrom ||
      c == ``id
    let unfoldOne? (e : Expr) : MetaM (Option Expr) := do
      if let some r ← reduceRecMatcher? e then
        return some r.headBeta
      let fn := e.getAppFn
      if let .proj sName idx s := fn then
        let args := e.getAppArgs
        if let some s' ← reduceProj? (.proj sName idx s) then
          return some (s'.beta args)
        if let some c := s.getAppFn.constName? then
          if canUnfold c then
            if let some su ← unfoldDefinition? s then
              let su := su.headBeta
              if let some s' ← reduceProj? (.proj sName idx su) then
                return some (s'.beta args)
              return some (mkAppN (.proj sName idx su) args)
      if let some c := fn.constName? then
        if c.isStr && c.getString! == "casesOn" then
          let sName := c.getPrefix
          if let some sInfo := getStructureInfo? (← getEnv) sName then
            let args := e.getAppArgs
            if args.size >= 3 then
              let scrut := args[args.size - 2]!
              let projs := (Array.range sInfo.fieldNames.size).map fun i => Expr.proj sName i scrut
              return some (args[args.size - 1]!.beta projs)
        if canUnfold c || (c.isStr && c.getString!.startsWith "match_") then
          if let some e' ← unfoldDefinition? e then
            return some e'.headBeta
      return none
    if let some e1' ← unfoldOne? e1 then
      return ← proveDefEqUpToSubsingleton modNs e1' e2
    if let some e2' ← unfoldOne? e2 then
      return ← proveDefEqUpToSubsingleton modNs e1 e2'
    throwError "proveDefEqUpToSubsingleton: could not prove `{e1}` = `{e2}`"

end

/-- Prove `eC = eP` where `eC` is on concrete `State` and `eP` is on `PackedK`. -/
private def proveConcEqPacked (ctx : SimCtx) (eC eP : Expr) : MetaM Expr := do
  let (eC', hP) ← rewritePackedExpr ctx eP
  let hC ← proveDefEqUpToSubsingleton ctx.stateConstName.getPrefix eC eC'
  mkEqTrans hC (← mkEqSymm hP)

/-- Prove `pP = encodePacked sC`, keeping `encodePacked sC` explicit so downstream `isDefEq`
    never unfolds `encodePacked` when comparing `sC'` against `sC`. -/
private def proveStateMatches (ctx : SimCtx) (sC pP : Expr) : MetaM Expr := do
  let (sC', hP) ← rewritePackedState ctx pP
  let hS ← proveDefEqUpToSubsingleton ctx.stateConstName.getPrefix sC' sC
  let hEnc ← mkAppOptM ``congrArg
    #[some ctx.stateTy, some (mkConst ``PackedK), some sC', some sC, some (mkConst ctx.encodeConstName), some hS]
  mkEqTrans hP hEnc

/-! ### Part 4: `proveSimRes` for `VeilMultiExecM` Forward Simulation -/

/-- Recursively reduce the `.val` projection of a `ConstrainedExtractResult` (matching `BridgeCore.reduceExtractVal?`). -/
private partial def reduceConcExtractVal? (modNs : Name) (s : Expr) : MetaM (Option Expr) := do
  let s := s.consumeMData.headBeta.consumeMData
  if s.isAppOf ``MultiExtractor.ConstrainedExtractResult.mk then
    let args := s.getAppArgs
    if args.size >= 2 then return some args[args.size - 2]!
  if let .letE n ty v b nondep := s then
    if b == .bvar 0 then return ← reduceConcExtractVal? modNs v
    return some (.letE n ty v (.proj ``MultiExtractor.ConstrainedExtractResult 0 b) nondep)
  if let some c := s.getAppFn.constName? then
    let str := c.toString
    if str.startsWith "MultiExtractor.ConstrainedExtractResult." ||
       str.startsWith "Veil.Extract.ConstrainedExtractResult." ||
       modNs.isPrefixOf c then
      if let some u ← unfoldDefinition? s then
        return ← reduceConcExtractVal? modNs u.headBeta
  return none

/-- Unfold an internal Veil procedure `(M.Proc.extracted ...).val` or `M.<act>.ext.extracted ...`. -/
private def unfoldConcExtracted? (modNs : Name) (m : Expr) : MetaM (Option Expr) := do
  let m := m.consumeMData.headBeta.consumeMData
  if let .proj ``MultiExtractor.ConstrainedExtractResult 0 inner := m then
    return ← reduceConcExtractVal? modNs inner
  let fn := m.getAppFn
  let args := m.getAppArgs
  if fn.isConstOf ``MultiExtractor.ConstrainedExtractResult.val then
    if let some pInfo := (← getEnv).getProjectionFnInfo? ``MultiExtractor.ConstrainedExtractResult.val then
      if pInfo.numParams < args.size then
        if let some v ← reduceConcExtractVal? modNs args[pInfo.numParams]! then
          return some (v.beta args[pInfo.numParams + 1:].toArray)
  if let some c := fn.constName? then
    if modNs.isPrefixOf c && c.toString.endsWith ".extracted" then
      if let some u ← unfoldDefinition? m then
        return some u.headBeta
  return none

/-- Prove `SimRes encodePacked rsC rsP` (LHS concrete, RHS packed pre-`unfoldPackedSA`). -/
private partial def proveSimRes (ctx : SimCtx) (rsC rsP : Expr) : MetaM Expr := do
  let modNs := ctx.stateConstName.getPrefix
  let encFn := mkConst ctx.encodeConstName
  let rsC := rsC.consumeMData.headBeta.consumeMData
  let rsP := rsP.consumeMData.headBeta.consumeMData

  -- 1. Peel `let`/`have` on LHS
  if let .letE n ty val body _ := rsC then
    return ← withLetDecl n ty val (nondep := false) fun f => do
      mkLetFVars #[f] (← proveSimRes ctx (body.instantiate1 f) rsP)
  -- 2. Peel `let`/`have` on RHS
  if let .letE n ty val body _ := rsP then
    let tyW ← whnf ty
    if tyW.isConstOf ``PackedK then
      let (valS, hVal) ← rewritePackedState ctx val
      return ← withLetDecl n ty val (nondep := false) fun fP => do
        let hBody ← proveSimRes { ctx with stMap := ctx.stMap.push (fP, valS, hVal) } rsC (body.instantiate1 fP)
        mkLetFVars #[fP] hBody
    else
      let (valC, hVal) ← rewritePackedExpr ctx val
      return ← withLetDecl n ty val (nondep := false) fun fP => do
        let hBody ← proveSimRes { ctx with valMap := ctx.valMap.push (fP.fvarId!, valC, hVal) } rsC (body.instantiate1 fP)
        mkLetFVars #[fP] hBody

  -- 3. Base `List.nil` on LHS
  if rsC.isAppOfArity ``List.nil 1 then
    let (κ1, ε, α, σ1) ← extractResultParams rsC
    let (κ2, _, _, σ2) ← extractResultParams rsP
    return mkAppN (mkConst ``simRes_nil_left) #[κ1, κ2, ε, α, σ1, σ2, encFn, rsP]

  -- 4. Bare `ite` / `dite` at result-list level
  if rsC.isAppOfArity ``ite 5 && rsP.isAppOfArity ``ite 5 then
    let (κ1, ε, α, σ1) ← extractResultParams rsC
    let (κ2, _, _, σ2) ← extractResultParams rsP
    let a1 := rsC.getAppArgs; let a2 := rsP.getAppArgs
    let hc ← proveConcEqPacked ctx a1[1]! a2[1]!
    let ht ← withLocalDeclD `_hc a1[1]! fun h => do mkLambdaFVars #[h] (← proveSimRes ctx a1[3]! a2[3]!)
    let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) a1[1]!) fun h => do mkLambdaFVars #[h] (← proveSimRes ctx a1[4]! a2[4]!)
    return mkAppN (mkConst ``simRes_ite)
      #[κ1, κ2, ε, α, σ1, σ2, encFn, a1[1]!, a2[1]!, a1[2]!, a2[2]!, a1[3]!, a1[4]!, a2[3]!, a2[4]!, hc, ht, he]
  if rsC.isAppOfArity ``dite 5 && rsP.isAppOfArity ``dite 5 then
    let (κ1, ε, α, σ1) ← extractResultParams rsC
    let (κ2, _, _, σ2) ← extractResultParams rsP
    let a1 := rsC.getAppArgs; let a2 := rsP.getAppArgs
    let hc ← proveConcEqPacked ctx a1[1]! a2[1]!
    let ht ← withLocalDeclD `_hc a1[1]! fun h => do
      let h2 ← mkAppM ``Eq.mp #[hc, h]
      mkLambdaFVars #[h] (← proveSimRes ctx (a1[3]!.beta #[h]) (a2[3]!.beta #[h2]))
    let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) a1[1]!) fun h => do
      let h2 ← mkAppM ``Eq.mp #[← mkCongrArg (mkConst ``Not) hc, h]
      mkLambdaFVars #[h] (← proveSimRes ctx (a1[4]!.beta #[h]) (a2[4]!.beta #[h2]))
    return mkAppN (mkConst ``simRes_dite)
      #[κ1, κ2, ε, α, σ1, σ2, encFn, a1[1]!, a2[1]!, a1[2]!, a2[2]!, a1[3]!, a1[4]!, a2[3]!, a2[4]!, hc, ht, he]

  -- 5. Unfold `M.<act>.extracted` at top-level `rsC` (which may take `rd st` explicitly)
  if let some rsC' ← unfoldConcExtracted? modNs rsC then
    return ← proveSimRes ctx rsC' rsP

  let (κ1, ε, α, σ1) ← extractResultParams rsC
  let (κ2, _, _, σ2) ← extractResultParams rsP
  let rsCTy ← inferType rsC
  let rsPTy ← inferType rsP

  -- 6a. Independent LHS normalizations (run even when RHS is already a bare `ite`/`dite`)
  let mC? ← splitMultiExecApp? rsC
  if let some (mC0, rdC, stC) := mC? then
    let mC := mC0.consumeMData.headBeta.consumeMData
    let ρTy ← inferType rdC
    if let .letE n ty val body _ := mC then
      return ← withLetDecl n ty val (nondep := false) fun f => do
        mkLetFVars #[f] (← proveSimRes ctx (mkApp2 (body.instantiate1 f) rdC stC) rsP)
    let fnC := mC.getAppFn; let argsC := mC.getAppArgs
    if let .fvar fvid := fnC then
      if let some ldecl := (← getLCtx).find? fvid then
        if let some val := ldecl.value? then
          return ← proveSimRes ctx (mkApp2 (val.beta argsC) rdC stC) rsP
    if let some mC' ← unfoldConcExtracted? modNs mC then
      return ← proveSimRes ctx (mkApp2 mC' rdC stC) rsP
    if fnC.isConstOf ``Veil.Extract.VeilMultiExecM.getThen && argsC.size == 8 then
      let h ← proveSimRes ctx (mkApp2 (argsC[7]!.beta #[stripReflSubState stC]) rdC stC) rsP
      if argsC[6]!.isAppOf ``instIsSubStateOfRefl then
        return mkAppN (mkConst ``simRes_getThen_refl_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, α, encFn, argsC[7]!, rdC, stC, rsP, h]
      return mkAppN (mkConst ``simRes_getThen_left)
        #[κ1, κ2, ε, ρTy, σ1, σ2, argsC[4]!, α, encFn, argsC[6]!, argsC[7]!, rdC, stC, rsP, h]
    if fnC.isConstOf ``Veil.Extract.VeilMultiExecM.readThen && argsC.size == 8 then
      let h ← proveSimRes ctx (mkApp2 (argsC[7]!.beta #[stripReflSubReader rdC]) rdC stC) rsP
      if argsC[6]!.isAppOf ``instIsSubReaderOfRefl then
        return mkAppN (mkConst ``simRes_readThen_refl_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, α, encFn, argsC[7]!, rdC, stC, rsP, h]
      return mkAppN (mkConst ``simRes_readThen_left)
        #[κ1, κ2, ε, ρTy, argsC[4]!, σ1, σ2, α, encFn, argsC[6]!, argsC[7]!, rdC, stC, rsP, h]
    if fnC.isConstOf ``Veil.Extract.VeilMultiExecM.modifyGetThen && argsC.size == 10 then
      let pair := (argsC[8]!.beta #[stripReflSubState stC]).consumeMData
      let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
      let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
      let h ← proveSimRes ctx (mkApp2 (argsC[9]!.beta #[aVal]) rdC newSt) rsP
      if argsC[7]!.isAppOf ``instIsSubStateOfRefl then
        return mkAppN (mkConst ``simRes_modifyGetThen_refl_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, argsC[5]!, α, encFn, argsC[8]!, argsC[9]!, rdC, stC, rsP, h]
      return mkAppN (mkConst ``simRes_modifyGetThen_left)
        #[κ1, κ2, ε, ρTy, σ1, σ2, argsC[4]!, argsC[5]!, α, encFn, argsC[7]!, argsC[8]!, argsC[9]!, rdC, stC, rsP, h]
    if fnC.isConstOf ``liftM && argsC.size >= 5 && argsC[4]!.isAppOf ``Veil.Extract.TsilT.empty then
      return mkAppN (mkConst ``simRes_empty_left) #[κ1, κ2, ε, ρTy, σ1, σ2, α, encFn, rdC, stC, rsP]
    if fnC.isConstOf ``Bind.bind && argsC.size == 6 then
      let m1 := argsC[4]!.consumeMData.headBeta.consumeMData
      let kFn := argsC[5]!
      let γ := argsC[2]!
      if let .letE n ty val body _ := m1 then
        return ← withLetDecl n ty val (nondep := false) fun f => do
          let b' := mkAppN fnC (argsC.set! 4 (body.instantiate1 f))
          mkLetFVars #[f] (← proveSimRes ctx (mkApp2 b' rdC stC) rsP)
      if let some m1' ← unfoldConcExtracted? modNs m1 then
        let b' := mkAppN fnC (argsC.set! 4 m1')
        return ← proveSimRes ctx (mkApp2 b' rdC stC) rsP
      let m1Fn := m1.getAppFn; let m1Args := m1.getAppArgs
      if let .fvar fvid := m1Fn then
        if let some ldecl := (← getLCtx).find? fvid then
          if let some val := ldecl.value? then
            let b' := mkAppN fnC (argsC.set! 4 (val.beta m1Args))
            return ← proveSimRes ctx (mkApp2 b' rdC stC) rsP
      if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.getThen && m1Args.size == 8 then
        let b' := mkAppN fnC (argsC.set! 4 (m1Args[7]!.beta #[stripReflSubState stC]))
        let h ← proveSimRes ctx (mkApp2 b' rdC stC) rsP
        if m1Args[6]!.isAppOf ``instIsSubStateOfRefl then
          return mkAppN (mkConst ``simRes_getThen_bind_refl_left)
            #[κ1, κ2, ε, ρTy, σ1, σ2, γ, α, encFn, m1Args[7]!, kFn, rdC, stC, rsP, h]
        return mkAppN (mkConst ``simRes_getThen_bind_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, m1Args[4]!, γ, α, encFn, m1Args[6]!, m1Args[7]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.readThen && m1Args.size == 8 then
        let b' := mkAppN fnC (argsC.set! 4 (m1Args[7]!.beta #[stripReflSubReader rdC]))
        let h ← proveSimRes ctx (mkApp2 b' rdC stC) rsP
        if m1Args[6]!.isAppOf ``instIsSubReaderOfRefl then
          return mkAppN (mkConst ``simRes_readThen_bind_refl_left)
            #[κ1, κ2, ε, ρTy, σ1, σ2, γ, α, encFn, m1Args[7]!, kFn, rdC, stC, rsP, h]
        return mkAppN (mkConst ``simRes_readThen_bind_left)
          #[κ1, κ2, ε, ρTy, m1Args[4]!, σ1, σ2, γ, α, encFn, m1Args[6]!, m1Args[7]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.modifyGetThen && m1Args.size == 10 then
        let pair := (m1Args[8]!.beta #[stripReflSubState stC]).consumeMData
        let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
        let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
        let b' := mkAppN fnC (argsC.set! 4 (m1Args[9]!.beta #[aVal]))
        let h ← proveSimRes ctx (mkApp2 b' rdC newSt) rsP
        if m1Args[7]!.isAppOf ``instIsSubStateOfRefl then
          return mkAppN (mkConst ``simRes_modifyGetThen_bind_refl_left)
            #[κ1, κ2, ε, ρTy, σ1, σ2, m1Args[5]!, γ, α, encFn, m1Args[8]!, m1Args[9]!, kFn, rdC, stC, rsP, h]
        return mkAppN (mkConst ``simRes_modifyGetThen_bind_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, m1Args[4]!, m1Args[5]!, γ, α, encFn, m1Args[7]!, m1Args[8]!, m1Args[9]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``MonadPersistentLog.log && m1Args.size == 4 then
        let sw :=
          let iArgs := m1Args[2]!.consumeMData.getAppArgs
          if iArgs.size > 0 then iArgs.back! else mkApp (mkConst ``Veil.LogSwitch.mk) (mkConst ``Bool.false)
        let h ← proveSimRes ctx (mkApp2 (kFn.beta #[mkConst ``PUnit.unit [Level.one]]) rdC stC) rsP
        return mkAppN (mkConst ``simRes_log_bind_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, α, sw, encFn, m1Args[3]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``Bind.bind && m1Args.size == 6 then
        let newK ← withLocalDeclD `_x m1Args[2]! fun x => do
          mkLambdaFVars #[x] (mkAppN fnC #[argsC[0]!, argsC[1]!, m1Args[3]!, α, m1Args[5]!.beta #[x], kFn])
        let assoc := mkAppN fnC #[argsC[0]!, argsC[1]!, m1Args[2]!, α, m1Args[4]!, newK]
        let h ← proveSimRes ctx (mkApp2 assoc rdC stC) rsP
        return mkAppN (mkConst ``simRes_bind_assoc_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, m1Args[2]!, m1Args[3]!, α, encFn, m1Args[4]!, m1Args[5]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``MonadFlatMap'.opMap && m1Args.size == 6 then
        let τ := m1Args[3]!
        let newF ← withLocalDeclD `x τ fun x => do
          mkLambdaFVars #[x] (mkAppN fnC #[argsC[0]!, argsC[1]!, γ, α, m1Args[5]!.beta #[x], kFn])
        let pushed := mkAppN m1Fn #[m1Args[0]!, m1Args[1]!, α, τ, m1Args[4]!, newF]
        let h ← proveSimRes ctx (mkApp2 pushed rdC stC) rsP
        return mkAppN (mkConst ``simRes_opMap_bind_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, τ, γ, α, encFn, m1Args[4]!, m1Args[5]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``ite && m1Args.size == 5 then
        let tB := mkApp2 (mkAppN fnC #[argsC[0]!, argsC[1]!, γ, α, m1Args[3]!, kFn]) rdC stC
        let eB := mkApp2 (mkAppN fnC #[argsC[0]!, argsC[1]!, γ, α, m1Args[4]!, kFn]) rdC stC
        let iteRs := mkAppN (mkConst ``ite [Level.one]) #[rsCTy, m1Args[1]!, m1Args[2]!, tB, eB]
        let h ← proveSimRes ctx iteRs rsP
        return mkAppN (mkConst ``simRes_ite_bind_left)
          #[κ1, κ2, ε, ρTy, γ, α, σ1, σ2, encFn, m1Args[1]!, m1Args[2]!, m1Args[3]!, m1Args[4]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``dite && m1Args.size == 5 then
        let tB ← withLocalDeclD `_hc m1Args[1]! fun hc => do
          mkLambdaFVars #[hc] (mkApp2 (mkAppN fnC #[argsC[0]!, argsC[1]!, γ, α, m1Args[3]!.beta #[hc], kFn]) rdC stC)
        let eB ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) m1Args[1]!) fun hnc => do
          mkLambdaFVars #[hnc] (mkApp2 (mkAppN fnC #[argsC[0]!, argsC[1]!, γ, α, m1Args[4]!.beta #[hnc], kFn]) rdC stC)
        let diteRs := mkAppN (mkConst ``dite [Level.one]) #[rsCTy, m1Args[1]!, m1Args[2]!, tB, eB]
        let h ← proveSimRes ctx diteRs rsP
        return mkAppN (mkConst ``simRes_dite_bind_left)
          #[κ1, κ2, ε, ρTy, γ, α, σ1, σ2, encFn, m1Args[1]!, m1Args[2]!, m1Args[3]!, m1Args[4]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``Pure.pure && m1Args.size == 4 then
        let h ← proveSimRes ctx (mkApp2 (kFn.beta #[m1Args[3]!]) rdC stC) rsP
        return mkAppN (mkConst ``simRes_pure_bind_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, γ, α, encFn, m1Args[3]!, kFn, rdC, stC, rsP, h]
      if m1Fn.isConstOf ``liftM && m1Args.size >= 5 && m1Args[4]!.isAppOf ``Veil.Extract.TsilT.empty then
        return mkAppN (mkConst ``simRes_empty_bind_left)
          #[κ1, κ2, ε, ρTy, σ1, σ2, γ, α, encFn, kFn, rdC, stC, rsP]
      if m1Fn.isConstOf ``MonadFlatMapGo.go && m1Args.size == 5 then
        let mode1 ← extractExecMode m1
        let inner := m1Args[4]!.consumeMData
        if inner.isAppOf ``MonadState.get then
          let τ1 := inner.getAppArgs[0]!
          let sub1 ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ1 σ1)
          let h ← proveSimRes ctx (mkApp2 (kFn.beta #[stripReflSubState stC]) rdC stC) rsP
          return mkAppN (mkConst ``simRes_go_get_bind_left)
            #[κ1, κ2, ρTy, σ1, σ2, τ1, α, mode1, encFn, sub1, kFn, rdC, stC, rsP, h]
        if inner.isAppOf ``MonadReader.read then
          let ρ0 := inner.getAppArgs[0]!
          let subR ← synthInstance (mkApp2 (mkConst ``IsSubReaderOf) ρ0 ρTy)
          let h ← proveSimRes ctx (mkApp2 (kFn.beta #[stripReflSubReader rdC]) rdC stC) rsP
          return mkAppN (mkConst ``simRes_go_read_bind_left)
            #[κ1, κ2, ρTy, ρ0, σ1, σ2, α, mode1, encFn, subR, kFn, rdC, stC, rsP, h]
        if inner.isAppOf ``MonadState.modifyGet && inner.getAppNumArgs == 5 then
          let τ1 := inner.getAppArgs[0]!
          let fFn := inner.getAppArgs[4]!
          let pair := (fFn.beta #[stripReflSubState stC]).consumeMData
          let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
          let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
          let h ← proveSimRes ctx (mkApp2 (kFn.beta #[aVal]) rdC newSt) rsP
          if τ1 == σ1 && pair.isAppOfArity ``Prod.mk 4 then
            let hf ← mkEqRefl pair
            return mkAppN (mkConst ``simRes_go_modifyGet_bind_refl_left)
              #[κ1, κ2, ρTy, σ1, σ2, γ, α, mode1, encFn, fFn, kFn, rdC, stC, rsP, aVal, newSt, hf, h]
          let sub1 ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ1 σ1)
          return mkAppN (mkConst ``simRes_go_modifyGet_bind_left)
            #[κ1, κ2, ρTy, σ1, σ2, τ1, γ, α, mode1, encFn, sub1, fFn, kFn, rdC, stC, rsP, h]

  -- 6b. Independent RHS normalizations (run even when LHS is already a bare `ite`/`dite`)
  let mP? ← splitMultiExecApp? rsP
  if let some (mP0, rdP, stP) := mP? then
    let mP := mP0.consumeMData.headBeta.consumeMData
    let ρTy ← inferType rdP
    if let .letE n ty val body _ := mP then
      let tyW ← whnf ty
      if tyW.isConstOf ``PackedK then
        let (valS, hVal) ← rewritePackedState ctx val
        return ← withLetDecl n ty val (nondep := false) fun fP => do
          let hBody ← proveSimRes { ctx with stMap := ctx.stMap.push (fP, valS, hVal) } rsC (mkApp2 (body.instantiate1 fP) rdP stP)
          mkLetFVars #[fP] hBody
      else
        let (valC, hVal) ← rewritePackedExpr ctx val
        return ← withLetDecl n ty val (nondep := false) fun fP => do
          let hBody ← proveSimRes { ctx with valMap := ctx.valMap.push (fP.fvarId!, valC, hVal) } rsC (mkApp2 (body.instantiate1 fP) rdP stP)
          mkLetFVars #[fP] hBody
    let fnP := mP.getAppFn; let argsP := mP.getAppArgs
    if let .fvar fvid := fnP then
      if let some ldecl := (← getLCtx).find? fvid then
        if let some val := ldecl.value? then
          return ← proveSimRes ctx rsC (mkApp2 (val.beta argsP) rdP stP)
    if fnP.isConstOf ``Veil.Extract.VeilMultiExecM.getThen && argsP.size == 8 then
      let h ← proveSimRes ctx rsC (mkApp2 (argsP[7]!.beta #[stripReflSubState stP]) rdP stP)
      if argsP[6]!.isAppOf ``instIsSubStateOfRefl then
        return mkAppN (mkConst ``simRes_getThen_refl_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, α, encFn, rsC, argsP[7]!, rdP, stP, h]
      return mkAppN (mkConst ``simRes_getThen_right)
        #[κ1, κ2, ε, ρTy, σ1, σ2, argsP[4]!, α, encFn, argsP[6]!, rsC, argsP[7]!, rdP, stP, h]
    if fnP.isConstOf ``Veil.Extract.VeilMultiExecM.readThen && argsP.size == 8 then
      let h ← proveSimRes ctx rsC (mkApp2 (argsP[7]!.beta #[stripReflSubReader rdP]) rdP stP)
      if argsP[6]!.isAppOf ``instIsSubReaderOfRefl then
        return mkAppN (mkConst ``simRes_readThen_refl_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, α, encFn, rsC, argsP[7]!, rdP, stP, h]
      return mkAppN (mkConst ``simRes_readThen_right)
        #[κ1, κ2, ε, ρTy, argsP[4]!, σ1, σ2, α, encFn, argsP[6]!, rsC, argsP[7]!, rdP, stP, h]
    if fnP.isConstOf ``Veil.Extract.VeilMultiExecM.modifyGetThen && argsP.size == 10 then
      let pair := (argsP[8]!.beta #[stripReflSubState stP]).consumeMData
      let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
      let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
      let (newS, hNew) ← rewritePackedState ctx newSt
      let h ← proveSimRes { ctx with stMap := ctx.stMap.push (newSt, newS, hNew) } rsC (mkApp2 (argsP[9]!.beta #[aVal]) rdP newSt)
      if argsP[7]!.isAppOf ``instIsSubStateOfRefl then
        return mkAppN (mkConst ``simRes_modifyGetThen_refl_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, argsP[5]!, α, encFn, rsC, argsP[8]!, argsP[9]!, rdP, stP, h]
      return mkAppN (mkConst ``simRes_modifyGetThen_right)
        #[κ1, κ2, ε, ρTy, σ1, σ2, argsP[4]!, argsP[5]!, α, encFn, argsP[7]!, rsC, argsP[8]!, argsP[9]!, rdP, stP, h]
    if fnP.isConstOf ``Bind.bind && argsP.size == 6 then
      let m1 := argsP[4]!.consumeMData.headBeta.consumeMData
      let kFn := argsP[5]!
      let γ := argsP[2]!
      if let .letE n ty val body _ := m1 then
        let tyW ← whnf ty
        if tyW.isConstOf ``PackedK then
          let (valS, hVal) ← rewritePackedState ctx val
          return ← withLetDecl n ty val (nondep := false) fun fP => do
            let b' := mkAppN fnP (argsP.set! 4 (body.instantiate1 fP))
            mkLetFVars #[fP] (← proveSimRes { ctx with stMap := ctx.stMap.push (fP, valS, hVal) } rsC (mkApp2 b' rdP stP))
        else
          let (valC, hVal) ← rewritePackedExpr ctx val
          return ← withLetDecl n ty val (nondep := false) fun fP => do
            let b' := mkAppN fnP (argsP.set! 4 (body.instantiate1 fP))
            mkLetFVars #[fP] (← proveSimRes { ctx with valMap := ctx.valMap.push (fP.fvarId!, valC, hVal) } rsC (mkApp2 b' rdP stP))
      let m1Fn := m1.getAppFn; let m1Args := m1.getAppArgs
      if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.getThen && m1Args.size == 8 then
        let b' := mkAppN fnP (argsP.set! 4 (m1Args[7]!.beta #[stripReflSubState stP]))
        let h ← proveSimRes ctx rsC (mkApp2 b' rdP stP)
        if m1Args[6]!.isAppOf ``instIsSubStateOfRefl then
          return mkAppN (mkConst ``simRes_getThen_bind_refl_right)
            #[κ1, κ2, ε, ρTy, σ1, σ2, γ, α, encFn, rsC, m1Args[7]!, kFn, rdP, stP, h]
        return mkAppN (mkConst ``simRes_getThen_bind_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, m1Args[4]!, γ, α, encFn, m1Args[6]!, rsC, m1Args[7]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.readThen && m1Args.size == 8 then
        let b' := mkAppN fnP (argsP.set! 4 (m1Args[7]!.beta #[stripReflSubReader rdP]))
        let h ← proveSimRes ctx rsC (mkApp2 b' rdP stP)
        if m1Args[6]!.isAppOf ``instIsSubReaderOfRefl then
          return mkAppN (mkConst ``simRes_readThen_bind_refl_right)
            #[κ1, κ2, ε, ρTy, σ1, σ2, γ, α, encFn, rsC, m1Args[7]!, kFn, rdP, stP, h]
        return mkAppN (mkConst ``simRes_readThen_bind_right)
          #[κ1, κ2, ε, ρTy, m1Args[4]!, σ1, σ2, γ, α, encFn, m1Args[6]!, rsC, m1Args[7]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``Veil.Extract.VeilMultiExecM.modifyGetThen && m1Args.size == 10 then
        let pair := (m1Args[8]!.beta #[stripReflSubState stP]).consumeMData
        let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
        let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
        let (newS, hNew) ← rewritePackedState ctx newSt
        let b' := mkAppN fnP (argsP.set! 4 (m1Args[9]!.beta #[aVal]))
        let h ← proveSimRes { ctx with stMap := ctx.stMap.push (newSt, newS, hNew) } rsC (mkApp2 b' rdP newSt)
        if m1Args[7]!.isAppOf ``instIsSubStateOfRefl then
          return mkAppN (mkConst ``simRes_modifyGetThen_bind_refl_right)
            #[κ1, κ2, ε, ρTy, σ1, σ2, m1Args[5]!, γ, α, encFn, rsC, m1Args[8]!, m1Args[9]!, kFn, rdP, stP, h]
        return mkAppN (mkConst ``simRes_modifyGetThen_bind_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, m1Args[4]!, m1Args[5]!, γ, α, encFn, m1Args[7]!, rsC, m1Args[8]!, m1Args[9]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``MonadPersistentLog.log && m1Args.size == 4 then
        let sw :=
          let iArgs := m1Args[2]!.consumeMData.getAppArgs
          if iArgs.size > 0 then iArgs.back! else mkApp (mkConst ``Veil.LogSwitch.mk) (mkConst ``Bool.false)
        let h ← proveSimRes ctx rsC (mkApp2 (kFn.beta #[mkConst ``PUnit.unit [Level.one]]) rdP stP)
        return mkAppN (mkConst ``simRes_log_bind_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, α, sw, encFn, rsC, m1Args[3]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``Bind.bind && m1Args.size == 6 then
        let newK ← withLocalDeclD `_x m1Args[2]! fun x => do
          mkLambdaFVars #[x] (mkAppN fnP #[argsP[0]!, argsP[1]!, m1Args[3]!, α, m1Args[5]!.beta #[x], kFn])
        let assoc := mkAppN fnP #[argsP[0]!, argsP[1]!, m1Args[2]!, α, m1Args[4]!, newK]
        let h ← proveSimRes ctx rsC (mkApp2 assoc rdP stP)
        return mkAppN (mkConst ``simRes_bind_assoc_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, m1Args[2]!, m1Args[3]!, α, encFn, rsC, m1Args[4]!, m1Args[5]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``MonadFlatMap'.opMap && m1Args.size == 6 then
        let τ := m1Args[3]!
        let newF ← withLocalDeclD `x τ fun x => do
          mkLambdaFVars #[x] (mkAppN fnP #[argsP[0]!, argsP[1]!, γ, α, m1Args[5]!.beta #[x], kFn])
        let pushed := mkAppN m1Fn #[m1Args[0]!, m1Args[1]!, α, τ, m1Args[4]!, newF]
        let h ← proveSimRes ctx rsC (mkApp2 pushed rdP stP)
        return mkAppN (mkConst ``simRes_opMap_bind_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, τ, γ, α, encFn, rsC, m1Args[4]!, m1Args[5]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``ite && m1Args.size == 5 then
        let tB := mkApp2 (mkAppN fnP #[argsP[0]!, argsP[1]!, γ, α, m1Args[3]!, kFn]) rdP stP
        let eB := mkApp2 (mkAppN fnP #[argsP[0]!, argsP[1]!, γ, α, m1Args[4]!, kFn]) rdP stP
        let iteRs := mkAppN (mkConst ``ite [Level.one]) #[rsPTy, m1Args[1]!, m1Args[2]!, tB, eB]
        let h ← proveSimRes ctx rsC iteRs
        return mkAppN (mkConst ``simRes_ite_bind_right)
          #[κ1, κ2, ε, ρTy, γ, α, σ1, σ2, encFn, rsC, m1Args[1]!, m1Args[2]!, m1Args[3]!, m1Args[4]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``dite && m1Args.size == 5 then
        let tB ← withLocalDeclD `_hc m1Args[1]! fun hc => do
          mkLambdaFVars #[hc] (mkApp2 (mkAppN fnP #[argsP[0]!, argsP[1]!, γ, α, m1Args[3]!.beta #[hc], kFn]) rdP stP)
        let eB ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) m1Args[1]!) fun hnc => do
          mkLambdaFVars #[hnc] (mkApp2 (mkAppN fnP #[argsP[0]!, argsP[1]!, γ, α, m1Args[4]!.beta #[hnc], kFn]) rdP stP)
        let diteRs := mkAppN (mkConst ``dite [Level.one]) #[rsPTy, m1Args[1]!, m1Args[2]!, tB, eB]
        let h ← proveSimRes ctx rsC diteRs
        return mkAppN (mkConst ``simRes_dite_bind_right)
          #[κ1, κ2, ε, ρTy, γ, α, σ1, σ2, encFn, rsC, m1Args[1]!, m1Args[2]!, m1Args[3]!, m1Args[4]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``Pure.pure && m1Args.size == 4 then
        let h ← proveSimRes ctx rsC (mkApp2 (kFn.beta #[m1Args[3]!]) rdP stP)
        return mkAppN (mkConst ``simRes_pure_bind_right)
          #[κ1, κ2, ε, ρTy, σ1, σ2, γ, α, encFn, rsC, m1Args[3]!, kFn, rdP, stP, h]
      if m1Fn.isConstOf ``MonadFlatMapGo.go && m1Args.size == 5 then
        let mode2 ← extractExecMode m1
        let inner := m1Args[4]!.consumeMData
        if inner.isAppOf ``MonadState.get then
          let τ2 := inner.getAppArgs[0]!
          let sub2 ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ2 σ2)
          let h ← proveSimRes ctx rsC (mkApp2 (kFn.beta #[stripReflSubState stP]) rdP stP)
          return mkAppN (mkConst ``simRes_go_get_bind_right)
            #[κ1, κ2, ρTy, σ1, σ2, τ2, α, mode2, encFn, sub2, rsC, kFn, rdP, stP, h]
        if inner.isAppOf ``MonadReader.read then
          let ρ0 := inner.getAppArgs[0]!
          let subR ← synthInstance (mkApp2 (mkConst ``IsSubReaderOf) ρ0 ρTy)
          let h ← proveSimRes ctx rsC (mkApp2 (kFn.beta #[stripReflSubReader rdP]) rdP stP)
          return mkAppN (mkConst ``simRes_go_read_bind_right)
            #[κ1, κ2, ρTy, ρ0, σ1, σ2, α, mode2, encFn, subR, rsC, kFn, rdP, stP, h]
        if inner.isAppOf ``MonadState.modifyGet && inner.getAppNumArgs == 5 then
          let τ2 := inner.getAppArgs[0]!
          let fFn := inner.getAppArgs[4]!
          let pair := (fFn.beta #[stripReflSubState stP]).consumeMData
          let aVal := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[2]! else Expr.proj ``Prod 0 pair
          let newSt := if pair.isAppOfArity ``Prod.mk 4 then pair.getAppArgs[3]! else Expr.proj ``Prod 1 pair
          let (newS, hNew) ← rewritePackedState ctx newSt
          let h ← proveSimRes { ctx with stMap := ctx.stMap.push (newSt, newS, hNew) } rsC (mkApp2 (kFn.beta #[aVal]) rdP newSt)
          if τ2 == σ2 && pair.isAppOfArity ``Prod.mk 4 then
            let hf ← mkEqRefl pair
            return mkAppN (mkConst ``simRes_go_modifyGet_bind_refl_right)
              #[κ1, κ2, ρTy, σ1, σ2, γ, α, mode2, encFn, rsC, fFn, kFn, rdP, stP, aVal, newSt, hf, h]
          let sub2 ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ2 σ2)
          return mkAppN (mkConst ``simRes_go_modifyGet_bind_right)
            #[κ1, κ2, ρTy, σ1, σ2, τ2, γ, α, mode2, encFn, sub2, rsC, fFn, kFn, rdP, stP, h]

  -- 7. Synchronized structural matching on `(mC, mP)`
  let some (mC0, rdC, stC) := mC?
    | throwError "proveSimRes: expected VeilMultiExecM app on LHS, got `{rsC}`"
  let some (mP0, rdP, stP) := mP?
    | throwError "proveSimRes: expected VeilMultiExecM app on RHS, got `{rsP}`"
  let mC := mC0.consumeMData.headBeta.consumeMData
  let mP := mP0.consumeMData.headBeta.consumeMData
  let fnC := mC.getAppFn; let argsC := mC.getAppArgs
  let fnP := mP.getAppFn; let argsP := mP.getAppArgs
  let ρTy ← inferType rdC
  -- 7a. `pure` vs `pure`
  if fnC.isConstOf ``Pure.pure && fnP.isConstOf ``Pure.pure && argsC.size == 4 && argsP.size == 4 then
    let hx ← proveConcEqPacked ctx argsC[3]! argsP[3]!
    let hst ← proveStateMatches ctx stC stP
    return mkAppN (mkConst ``simRes_pure)
      #[κ1, κ2, ε, ρTy, σ1, σ2, α, encFn, argsC[3]!, argsP[3]!, rdC, stC, stP, hx, hst]

  -- 7b. `MonadFlatMapGo.go` vs `MonadFlatMapGo.go`
  if fnC.isConstOf ``MonadFlatMapGo.go && fnP.isConstOf ``MonadFlatMapGo.go && argsC.size == 5 && argsP.size == 5 then
    let mode1 ← extractExecMode mC
    let mode2 ← extractExecMode mP
    let inC := argsC[4]!.consumeMData; let inP := argsP[4]!.consumeMData
    if inC.isAppOf ``MonadState.modifyGet && inP.isAppOf ``MonadState.modifyGet &&
        inC.getAppNumArgs == 5 && inP.getAppNumArgs == 5 then
      let fC := inC.getAppArgs[4]!; let fP := inP.getAppArgs[4]!
      let pC := (fC.beta #[stripReflSubState stC]).consumeMData
      let pP := (fP.beta #[stripReflSubState stP]).consumeMData
      let aC := if pC.isAppOfArity ``Prod.mk 4 then pC.getAppArgs[2]! else Expr.proj ``Prod 0 pC
      let sC' := if pC.isAppOfArity ``Prod.mk 4 then pC.getAppArgs[3]! else Expr.proj ``Prod 1 pC
      let aP := if pP.isAppOfArity ``Prod.mk 4 then pP.getAppArgs[2]! else Expr.proj ``Prod 0 pP
      let sP' := if pP.isAppOfArity ``Prod.mk 4 then pP.getAppArgs[3]! else Expr.proj ``Prod 1 pP
      let ha ← proveConcEqPacked ctx aC aP
      let hs ← proveStateMatches ctx sC' sP'
      let τ1 := inC.getAppArgs[0]!
      let τ2 := inP.getAppArgs[0]!
      if τ1 == σ1 && τ2 == σ2 && pC.isAppOfArity ``Prod.mk 4 && pP.isAppOfArity ``Prod.mk 4 then
        let hf1 ← mkEqRefl pC
        let hf2 ← mkEqRefl pP
        return mkAppN (mkConst ``simRes_modifyGet_refl)
          #[κ1, κ2, ρTy, σ1, σ2, α, mode1, mode2,
            encFn, fC, fP, rdC, stC, stP, aC, aP, sC', sP', hf1, hf2, ha, hs]
      let sub1 ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ1 σ1)
      let sub2 ← synthInstance (mkApp2 (mkConst ``IsSubStateOf) τ2 σ2)
      return mkAppN (mkConst ``simRes_modifyGet)
        #[κ1, κ2, ρTy, σ1, σ2, τ1, τ2, α, mode1, mode2,
          encFn, sub1, sub2, fC, fP, rdC, stC, stP, ha, hs]
    if inC.isAppOf ``MonadReader.read && inP.isAppOf ``MonadReader.read then
      let ρ0 := inC.getAppArgs[0]!
      let subR ← synthInstance (mkApp2 (mkConst ``IsSubReaderOf) ρ0 ρTy)
      let hst ← proveStateMatches ctx stC stP
      return mkAppN (mkConst ``simRes_read)
        #[κ1, κ2, ρTy, ρ0, σ1, σ2, mode1, mode2, encFn, subR, rdC, stC, stP, hst]

  -- 7c. `MonadFlatMap'.opMap` vs `MonadFlatMap'.opMap`
  if fnC.isConstOf ``MonadFlatMap'.opMap && fnP.isConstOf ``MonadFlatMap'.opMap && argsC.size == 6 && argsP.size == 6 then
    let xsC := argsC[4]!; let fC := argsC[5]!
    let xsP := argsP[4]!; let fP := argsP[5]!
    let elemTy := argsC[3]!
    let hxs ← do
      if xsC.isAppOfArity ``MultiExtractor.findOfCandidates 5 && xsP.isAppOfArity ``MultiExtractor.findOfCandidates 5 then
        let cA := xsC.getAppArgs; let pA := xsP.getAppArgs
        let hImp ← withLocalDeclD `x elemTy fun x => do
          let hEq ← proveConcEqPacked ctx (cA[2]!.beta #[x]) (pA[2]!.beta #[x])
          withLocalDeclD `hx (cA[2]!.beta #[x]) fun hx => do
            mkLambdaFVars #[x, hx] (← mkAppM ``Eq.mp #[hEq, hx])
        pure <| mkAppN (mkConst ``mem_findOfCandidates_of_imp) #[cA[0]!, elemTy, cA[2]!, pA[2]!, cA[3]!, pA[3]!, hImp]
      else
        let hEq ← proveConcEqPacked ctx xsC xsP
        withLocalDeclD `x elemTy fun x => do
          let memTy ← mkAppM ``Membership.mem #[xsC, x]
          withLocalDeclD `hx memTy fun hx => do
            let predLam ← withLocalDeclD `_l (← inferType xsC) fun l => do
              mkLambdaFVars #[l] (← mkAppM ``Membership.mem #[l, x])
            let hMem ← mkCongrArg predLam hEq
            mkLambdaFVars #[x, hx] (← mkAppM ``Eq.mp #[hMem, hx])
    let hf ← withLocalDeclD `x elemTy fun x => do
      mkLambdaFVars #[x] (← proveSimRes ctx (mkApp2 (fC.beta #[x]) rdC stC) (mkApp2 (fP.beta #[x]) rdP stP))
    return mkAppN (mkConst ``simRes_opMap)
      #[κ1, κ2, ε, ρTy, σ1, σ2, elemTy, α, encFn, xsC, xsP, fC, fP, rdC, stC, stP, hxs, hf]

  -- 7d. `ite` vs `ite` (applied to `rd st`)
  if fnC.isConstOf ``ite && fnP.isConstOf ``ite && argsC.size == 5 && argsP.size == 5 then
    let hc ← proveConcEqPacked ctx argsC[1]! argsP[1]!
    let ht ← withLocalDeclD `_hc argsC[1]! fun h => do
      mkLambdaFVars #[h] (← proveSimRes ctx (mkApp2 argsC[3]! rdC stC) (mkApp2 argsP[3]! rdP stP))
    let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) argsC[1]!) fun h => do
      mkLambdaFVars #[h] (← proveSimRes ctx (mkApp2 argsC[4]! rdC stC) (mkApp2 argsP[4]! rdP stP))
    return mkAppN (mkConst ``simRes_ite_app)
      #[κ1, κ2, ε, ρTy, α, σ1, σ2, encFn, argsC[1]!, argsP[1]!, argsC[2]!, argsP[2]!,
        argsC[3]!, argsC[4]!, argsP[3]!, argsP[4]!, rdC, stC, stP, hc, ht, he]

  -- 7e. `dite` vs `dite` (applied to `rd st`)
  if fnC.isConstOf ``dite && fnP.isConstOf ``dite && argsC.size == 5 && argsP.size == 5 then
    let hc ← proveConcEqPacked ctx argsC[1]! argsP[1]!
    let ht ← withLocalDeclD `_hc argsC[1]! fun h => do
      let h2 ← mkAppM ``Eq.mp #[hc, h]
      mkLambdaFVars #[h] (← proveSimRes ctx (mkApp2 (argsC[3]!.beta #[h]) rdC stC) (mkApp2 (argsP[3]!.beta #[h2]) rdP stP))
    let he ← withLocalDeclD `_hnc (mkApp (mkConst ``Not) argsC[1]!) fun h => do
      let h2 ← mkAppM ``Eq.mp #[← mkCongrArg (mkConst ``Not) hc, h]
      mkLambdaFVars #[h] (← proveSimRes ctx (mkApp2 (argsC[4]!.beta #[h]) rdC stC) (mkApp2 (argsP[4]!.beta #[h2]) rdP stP))
    return mkAppN (mkConst ``simRes_dite_app)
      #[κ1, κ2, ε, ρTy, α, σ1, σ2, encFn, argsC[1]!, argsP[1]!, argsC[2]!, argsP[2]!,
        argsC[3]!, argsC[4]!, argsP[3]!, argsP[4]!, rdC, stC, stP, hc, ht, he]

  -- 7f. `Ind.casesOn` vs `Ind.casesOn` (same inductive)
  if let (some (cNameC, indInfo, cArgsC), some (cNameP, _, cArgsP)) :=
      (← isCasesOnApp? mC, ← isCasesOnApp? mP) then
    if cNameC == cNameP then
      let majorIdx := indInfo.numParams + 1
      let majC := cArgsC[majorIdx]!; let majP := cArgsP[majorIdx]!
      let hMaj ← proveConcEqPacked ctx majC majP
      let majTy ← inferType majC
      let rhsLam ← withLocalDeclD `_scrut majTy fun x => do
        mkLambdaFVars #[x] (mkApp2 (mkAppN fnP (cArgsP.set! majorIdx x)) rdP stP)
      let hRhsEq ← mkCongrArg rhsLam (← mkEqSymm hMaj)
      let motive ← withLocalDeclD `_scrut majTy fun x => do
        let l := mkApp2 (mkAppN fnC (cArgsC.set! majorIdx x)) rdC stC
        let r := mkApp2 (mkAppN fnP (cArgsP.set! majorIdx x)) rdP stP
        mkLambdaFVars #[x] (mkAppN (mkConst ``SimRes) #[κ1, κ2, ε, α, σ1, σ2, encFn, l, r])
      let mut newMinors : Array Expr := #[]
      for i in [majorIdx + 1 : cArgsC.size] do
        let arm ← lambdaTelescope cArgsC[i]! fun xs bodyC => do
          let bodyP := cArgsP[i]!.beta xs
          mkLambdaFVars xs (← proveSimRes ctx (mkApp2 bodyC rdC stC) (mkApp2 bodyP rdP stP))
        newMinors := newMinors.push arm
      let newLvls := match fnC.constLevels! with | _ :: rest => Level.zero :: rest | [] => [Level.zero]
      let hSim := mkAppN (mkConst cNameC newLvls) (cArgsC[:indInfo.numParams].toArray ++ #[motive, majC] ++ newMinors)
      return mkAppN (mkConst ``simRes_of_eq_right)
        #[κ1, κ2, ε, α, σ1, σ2, encFn, rsC, rsP, rhsLam.beta #[majC], hRhsEq, hSim]

  -- 7g. General `Bind.bind` vs `Bind.bind`
  if fnC.isConstOf ``Bind.bind && fnP.isConstOf ``Bind.bind && argsC.size == 6 && argsP.size == 6 then
    let hm ← proveSimRes ctx (mkApp2 argsC[4]! rdC stC) (mkApp2 argsP[4]! rdP stP)
    let hk ←
      withLocalDeclD `a argsC[2]! fun a =>
      withLocalDeclD `s₁ σ1 fun s1 => do
        let body ← proveSimRes ctx (mkApp2 (argsC[5]!.beta #[a]) rdC s1) (mkApp2 (argsP[5]!.beta #[a]) rdP (mkApp encFn s1))
        mkLambdaFVars #[a, s1] body
    return mkAppN (mkConst ``simRes_bind)
      #[κ1, κ2, ε, ρTy, σ1, σ2, argsC[2]!, α, encFn, argsC[4]!, argsC[5]!, argsP[4]!, argsP[5]!, rdC, stC, stP, hm, hk]

  throwError "proveSimRes: mismatched heads LHS=`{fnC}` ({mC}) vs RHS=`{fnP}` ({mP})"

/-! ### Part 5: `EnumerableTransitionSystem` Extraction & Top-Level Per-Model Proof Builders -/

/-- Instantiated `M.enumerableTransitionSystem` together with its exact `initConc`/`nextConc`/`enumInst`. -/
structure EnumSysInfo where
  sysExpr       : Expr
  enumInst      : Expr
  lblsExpr      : Expr
  initConc      : Expr
  initConcStart : Expr
  nextConc      : Expr

/-- Instantiate `M.enumerableTransitionSystem` at `thFVar` and extract its exact `initConc`/`nextConc`/`enumInst`. -/
def buildEnumSysInfo? (stateConstName : Name) (domExpr theoryTy actLabelTy thFVar : Expr)
    (availInsts : Array Expr) : MetaM (Option EnumSysInfo) := do
  let modNs := stateConstName.getPrefix
  let sysName := modNs ++ `enumerableTransitionSystem
  let some info := (← getEnv).find? sysName | return none
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut fn := mkConst sysName lvls
  let mut ty := info.type.instantiateLevelParams info.levelParams lvls
  let modArgs := domExpr.getAppArgs
  let mut modIdx := 0
  let mut enumInst? : Option Expr := none
  let logSwitchFalse := mkApp (mkConst ``Veil.LogSwitch.mk) (mkConst ``Bool.false)
  let actLabelTyClean := actLabelTy.consumeMData
  let enumGoalTy ← mkAppM ``Veil.Enumeration #[actLabelTyClean]
  while true do
    match ← whnf ty with
    | .forallE _ domTy body bi =>
      let domTy ← instantiateMVars domTy
      if bi.isInstImplicit then
        let inst? ←
          if ← isDefEq domTy enumGoalTy then
            match ← trySynthInstance domTy with
            | .some i => enumInst? := some i; pure (some i)
            | _ => pure none
          else if domTy.isConstOf ``Veil.LogSwitch then
            match ← trySynthInstance domTy with
            | .some i => pure (some i)
            | _ => pure (some logSwitchFalse)
          else
            match ← trySynthInstance domTy with
            | .some i => pure (some i)
            | _ =>
              let mut found : Option Expr := none
              for cand in availInsts do
                if ← isDefEq (← inferType cand) domTy then
                  found := some cand; break
              pure found
        let some inst := inst?
          | trace[veil.packed] "buildEnumSysInfo?: failed to synth instance `{domTy}`"; return none
        fn := mkApp fn inst
        ty := body.instantiate1 inst
      else if ← isDefEq domTy theoryTy then
        fn := mkApp fn thFVar
        ty := body.instantiate1 thFVar
      else if modIdx < modArgs.size then
        fn := mkApp fn modArgs[modIdx]!
        ty := body.instantiate1 modArgs[modIdx]!
        modIdx := modIdx + 1
      else
        trace[veil.packed] "buildEnumSysInfo?: extra explicit arg `{domTy}`"; return none
    | _ => break
  let some enumInst := enumInst?
    | trace[veil.packed] "buildEnumSysInfo?: enumInst not matched for `{actLabelTy}`"; return none
  let sysExpr ← instantiateMVars fn
  -- Delta-unfold `sysExpr` once to read `initStates` and `tr` struct fields
  let some unfolded ← unfoldDefinition? sysExpr
    | trace[veil.packed] "buildEnumSysInfo?: unfoldDefinition? failed on {sysExpr}"; return none
  let unfolded ← zetaReduce unfolded.headBeta
  let mkArgs := unfolded.getAppArgs
  if !unfolded.isAppOf ``Veil.EnumerableTransitionSystem.mk || mkArgs.size < 2 then
    trace[veil.packed] "buildEnumSysInfo?: unexpected sys body {unfolded.getAppFn} ({mkArgs.size} args)"; return none
  let initStatesExpr := mkArgs[mkArgs.size - 2]!.consumeMData
  let trExpr := mkArgs[mkArgs.size - 1]!.consumeMData
  -- Extract `initConc` and `initConcStart` from `List.filterMap id (extractValidStates initConc th start)`
  let extractCall? := initStatesExpr.find? fun sub =>
    sub.isAppOf ``Veil.Extract.extractValidStates && sub.getAppNumArgs >= 3
  let some extractCall := extractCall?
    | trace[veil.packed] "buildEnumSysInfo?: extractValidStates not found in {initStatesExpr}"; return none
  let exArgs := extractCall.getAppArgs
  let initConc := exArgs[exArgs.size - 3]!
  let initConcStart := exArgs[exArgs.size - 1]!
  -- Extract `nextConc` from `transitionsOfLabelsRev nextConc mk rd st ls acc`
  let transCall? := trExpr.find? fun sub =>
    sub.isAppOf ``Veil.Extract.transitionsOfLabelsRev && sub.getAppNumArgs >= 6
  let some transCall := transCall?
    | trace[veil.packed] "buildEnumSysInfo?: transitionsOfLabelsRev not found in {trExpr}"; return none
  let trArgs := transCall.getAppArgs
  let nextConc := trArgs[trArgs.size - 6]!
  let lblsExpr ← mkAppOptM ``Veil.Enumeration.allValues #[some actLabelTyClean, some enumInst]
  return some { sysExpr, enumInst, lblsExpr, initConc, initConcStart, nextConc }

/-- Prove `LawfulPackedKModel Ctx` for a packed model via `mkLawfulPackedKModel`. -/
def buildLawfulPackedKModelProof
    (k : Nat) (ctxTy actLabelTy theoryTy : Expr)
    (ctxName pmInstName saPackedName encodeConstName wordsSizeName
     initPackedName initPackedSAName initPackedEqName
     nextExtractedName nextFoldName nextFoldEqName : Name)
    (initPackedValSA : Expr) (armExtractedSAs : Array Expr)
    (indName : Name) (indInfo : InductiveVal) (casesArgs : Array Expr) : MetaM (Expr × Expr) := do
  let kExpr := mkNatLit k
  let hKpos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, kExpr])
  let pmInst := mkConst pmInstName
  let hnum ← mkEqRefl kExpr
  let getTh ← withLocalDeclD `c ctxTy fun c => mkLambdaFVars #[c] (Expr.proj ctxName 0 c)
  let getLabels ← withLocalDeclD `c ctxTy fun c => mkLambdaFVars #[c] (Expr.proj ctxName 1 c)
  let stateTy := (← inferType (mkConst encodeConstName)).bindingDomain!
  let inhState ← synthInstance (mkApp (mkConst ``Inhabited [Level.one]) stateTy)
  let defaultState := mkApp2 (mkConst ``Inhabited.default [Level.one]) stateTy inhState
  let initStart := mkApp (mkConst encodeConstName) defaultState
  let hinitDef ← withLocalDeclD `c ctxTy fun c => do
    mkLambdaFVars #[c] (← mkEqRefl (mkApp3 (mkConst ``PackedKModel.initStates) ctxTy pmInst c))
  let hexpDef ←
    withLocalDecl `α .implicit (mkSort Level.one) fun α => do
      let emitTy ← mkArrow α (← mkArrow (mkConst ``PackedK) α)
      withLocalDeclD `emit emitTy fun emit =>
      withLocalDeclD `c ctxTy fun c =>
      withLocalDeclD `p (mkConst ``PackedK) fun p =>
      withLocalDeclD `acc α fun acc => do
        mkLambdaFVars #[α, emit, c, p, acc]
          (← mkEqRefl (mkAppN (mkConst ``PackedKModel.expand) #[ctxTy, pmInst, α, emit, c, p, acc]))

  let szCtx : SizeCtx := { k, kExpr, saPackedName, encodeConstName, wordsSizeName }
  -- `hinitSz : ∀ rd, AllOkSize K (initPackedSA rd (encodePacked default))`
  let hinitSz ← withLocalDeclD `rd theoryTy fun rd => do
    let hBody ← proveAllOkSize szCtx (mkApp2 initPackedValSA rd initStart)
    mkLambdaFVars #[rd] hBody

  -- `hstepSz : ∀ l rd p, p.words.size = K → AllOkSize K (nextExtracted l rd p)`
  let hstepSz ←
    withLocalDeclD `l actLabelTy fun l =>
    withLocalDeclD `rd theoryTy fun rd =>
    withLocalDeclD `p (mkConst ``PackedK) fun p => do
      let hpTy ← mkEq (mkApp2 (mkConst ``Array.size [Level.zero]) (mkConst ``Nat) (Expr.proj ``PackedK 0 p)) kExpr
      withLocalDeclD `hp hpTy fun hp => do
        let motive ← mkLambdaFVars #[l] (← mkForallFVars #[rd, p, hp]
          (← mkAppOptM ``AllOkSize #[none, none, none, some kExpr,
            some (mkApp3 (mkConst nextExtractedName) l rd p)]))
        let mut minors : Array Expr := #[]
        for armIdx in [:armExtractedSAs.size] do
          let armLam := armExtractedSAs[armIdx]!
          let arm ← lambdaTelescope armLam fun paramFVars actSA => do
            withLocalDeclD `rd theoryTy fun rdF =>
            withLocalDeclD `p (mkConst ``PackedK) fun pF => do
              let hpFTy ← mkEq (mkApp2 (mkConst ``Array.size [Level.zero]) (mkConst ``Nat) (Expr.proj ``PackedK 0 pF)) kExpr
              withLocalDeclD `hp hpFTy fun hpF => do
                let hArm ← proveAllOkSize { szCtx with szMap := #[(pF, hpF)] } (mkApp2 actSA rdF pF)
                mkLambdaFVars (paramFVars ++ #[rdF, pF, hpF]) hArm
          minors := minors.push arm
        let casesConst := mkConst (indName ++ `casesOn) [Level.zero]
        let body := mkApp3 (mkAppN casesConst (casesArgs[:indInfo.numParams].toArray ++ #[motive, l] ++ minors)) rd p hp
        mkLambdaFVars #[l, rd, p, hp] body

  let prf := mkAppN (mkConst ``mkLawfulPackedKModel)
    #[ctxTy, actLabelTy, theoryTy, pmInst,
      kExpr, hKpos, hnum, getTh, getLabels,
      mkConst initPackedName, mkConst initPackedSAName, initStart,
      mkConst nextExtractedName, mkConst nextFoldName,
      hinitDef, mkConst initPackedEqName, hexpDef, mkConst nextFoldEqName,
      hinitSz, hstepSz]
  let ty := mkApp2 (mkConst ``LawfulPackedKModel) ctxTy pmInst
  return (ty, prf)

/-- Build `Base.refinement` and `Base.safety_of_packed` binding the exact `M.enumerableTransitionSystem`
    and exact emitted `PackedKModel` + `LawfulPackedKModel`. -/
def buildRefinementAndSafetyProofs
    (stateConstName labelConstName : Name)
    (labelTy domExpr codExpr stateTy theoryTy actLabelTy ctxTy invExpr : Expr)
    (ctxName pmInstName saPackedName encodeConstName
     initPackedName initPackedSAName initPackedEqName
     nextExtractedName nextFoldName nextFoldEqName
     checkInvName checkInvSAName checkInvEqName : Name)
    (laws : EncodeLaws)
    (initPackedValSA : Expr) (armExtractedSAs : Array Expr) (checkInvValSA : Expr)
    (indName : Name) (indInfo : InductiveVal) (casesArgs : Array Expr)
    (availInsts : Array Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  withLocalDeclD `th theoryTy fun thFVar => do
    let some sysInfo ← buildEnumSysInfo? stateConstName domExpr theoryTy actLabelTy thFVar availInsts
      | return none
    let ctxVal := mkApp2 (mkConst (ctxName ++ `mk)) thFVar
      (mkApp2 (mkConst ``List.toArray [Level.zero]) actLabelTy sysInfo.lblsExpr)
    let pmInst := mkConst pmInstName
    let encFn := mkConst encodeConstName
    let getTh ← withLocalDeclD `c ctxTy fun c => mkLambdaFVars #[c] (Expr.proj ctxName 0 c)
    let getLabels ← withLocalDeclD `c ctxTy fun c => mkLambdaFVars #[c] (Expr.proj ctxName 1 c)
    let simCtx : SimCtx := {
      stateConstName, labelConstName, saPackedName, encodeConstName,
      getFieldEncName := laws.getFieldName, setFieldEncName := laws.setFieldName,
      labelTy, domExpr, codExpr, stateTy, saConc := laws.saConc
    }

    -- 1. `hInitSim : SimRes encodePacked (initConc th initConcStart) (initPackedSA th (encodePacked initConcStart))`
    let hInitSim ← proveSimRes simCtx
      (mkApp2 sysInfo.initConc thFVar sysInfo.initConcStart)
      (mkApp2 initPackedValSA thFVar (mkApp encFn sysInfo.initConcStart))

    -- 2. `hStepSim : ∀ l s, SimRes encodePacked (nextConc l th s) (nextExtracted l th (encodePacked s))`
    let some nextConcUnf ← unfoldDefinition? sysInfo.nextConc | return none
    let nextConcUnf := nextConcUnf.headBeta
    let concMinors ← lambdaTelescope nextConcUnf fun xs body => do
      let cArgs := body.consumeMData.getAppArgs
      let firstMinor := indInfo.numParams + 2
      pure (xs, cArgs[firstMinor:].toArray)
    let (_, concArmArr) := concMinors
    if concArmArr.size != armExtractedSAs.size then return none

    let hStepSim ←
      withLocalDeclD `l actLabelTy fun l =>
      withLocalDeclD `s stateTy fun s => do
        let motive ← mkLambdaFVars #[l] (← mkForallFVars #[s]
          (← mkAppOptM ``SimRes #[none, none, none, none, none, none, some encFn,
            some (mkApp3 sysInfo.nextConc l thFVar s),
            some (mkApp3 (mkConst nextExtractedName) l thFVar (mkApp encFn s))]))
        let mut minors : Array Expr := #[]
        for i in [:armExtractedSAs.size] do
          let arm ← lambdaTelescope armExtractedSAs[i]! fun paramFVars actSA => do
            let concAct := concArmArr[i]!.beta paramFVars
            withLocalDeclD `s stateTy fun sF => do
              let hArm ← proveSimRes simCtx
                (mkApp2 concAct thFVar sF)
                (mkApp2 actSA thFVar (mkApp encFn sF))
              mkLambdaFVars (paramFVars ++ #[sF]) hArm
          minors := minors.push arm
        let casesConst := mkConst (indName ++ `casesOn) [Level.zero]
        let body := mkApp (mkAppN casesConst (casesArgs[:indInfo.numParams].toArray ++ #[motive, l] ++ minors)) s
        mkLambdaFVars #[l, s] body

    -- 3. `hInvOk : ∀ s, checkInvPackedSA th (encodePacked s) = true → inv th s`
    let hInvOk ← withLocalDeclD `s stateTy fun s => do
      let decApp := (checkInvValSA.beta #[thFVar, mkApp encFn s]).consumeMData
      let decArgs := decApp.getAppArgs
      unless decApp.isAppOfArity ``decide 2 do
        throwError "buildRefinement: expected `decide` in checkInvPacked, got `{decApp}`"
      let propP := decArgs[0]!
      let decInstP := decArgs[1]!
      let invGoal := (invExpr.beta #[thFVar, s]).consumeMData
      let (propC', hP) ← rewritePackedExpr simCtx propP
      let hC ← proveDefEqUpToSubsingleton stateConstName.getPrefix propC' invGoal
      let hProp ← mkEqTrans hP hC
      let hCheckTy ← mkEq (mkApp2 (mkConst checkInvSAName) thFVar (mkApp encFn s)) (mkConst ``Bool.true)
      withLocalDeclD `hinv hCheckTy fun hinv => do
        let hTrue := mkApp3 (mkConst ``of_decide_eq_true) propP decInstP hinv
        let hRes ← mkAppM ``Eq.mp #[hProp, hTrue]
        mkLambdaFVars #[s, hinv] hRes

    let hTh ← mkEqRefl thFVar
    let hLbls ← mkAppOptM ``List.toList_toArray #[some actLabelTy, some sysInfo.lblsExpr]
    let hSysInit ← mkEqRefl (← mkAppM ``Veil.EnumerableTransitionSystem.initStates #[sysInfo.sysExpr])
    let hSysTr ← withLocalDeclD `s stateTy fun s => do
      mkLambdaFVars #[s] (← mkEqRefl (mkApp2 (← mkAppM ``Veil.EnumerableTransitionSystem.tr #[sysInfo.sysExpr]) thFVar s))
    let hinitDef ← mkEqRefl (mkApp3 (mkConst ``PackedKModel.initStates) ctxTy pmInst ctxVal)
    let hexpDef ← withLocalDeclD `p (mkConst ``PackedK) fun p => do
      let pushLam ← withLocalDeclD `a (mkApp (mkConst ``Array [Level.zero]) (mkConst ``PackedK)) fun a =>
        withLocalDeclD `x (mkConst ``PackedK) fun x =>
          mkLambdaFVars #[a, x] (mkApp3 (mkConst ``Array.push [Level.zero]) (mkConst ``PackedK) a x)
      let emptyArr := mkApp (mkConst ``Array.empty [Level.zero]) (mkConst ``PackedK)
      mkLambdaFVars #[p] (← mkEqRefl (mkAppN (mkConst ``PackedKModel.expand) #[ctxTy, pmInst, ← inferType emptyArr, pushLam, ctxVal, p, emptyArr]))
    let hinvDef ← withLocalDeclD `p (mkConst ``PackedK) fun p => do
      mkLambdaFVars #[p] (← mkEqRefl (mkAppN (mkConst ``PackedKModel.checkInv) #[ctxTy, pmInst, ctxVal, p]))

    let refVal := mkAppN (mkConst ``mkPackedKRefinement)
      #[theoryTy, stateTy, actLabelTy, ctxTy, pmInst,
        thFVar, ctxVal, invExpr, sysInfo.sysExpr,
        encFn, getTh, getLabels, hTh,
        sysInfo.lblsExpr, hLbls,
        sysInfo.initConc, sysInfo.initConcStart, sysInfo.nextConc,
        mkConst initPackedName, mkConst initPackedSAName,
        mkConst nextExtractedName, mkConst nextFoldName,
        mkConst checkInvName, mkConst checkInvSAName,
        hSysInit, hSysTr, hinitDef, mkConst initPackedEqName,
        hexpDef, hinvDef, mkConst checkInvEqName, mkConst nextFoldEqName,
        hInitSim, hStepSim, hInvOk]
    let refTy ← inferType refVal
    return some (← mkForallFVars #[thFVar] refTy, ← mkLambdaFVars #[thFVar] refVal,
                 ← mkLambdaFVars #[thFVar] sysInfo.sysExpr, ← mkLambdaFVars #[thFVar] ctxVal)

/-- Build `Base.safety_of_packed` referencing the already-emitted `Base.refinement` constant. -/
def buildSafetyOfPackedProof
    (theoryTy ctxTy invExpr : Expr)
    (pmInstName lawfulInstName refinementName : Name)
    (sysLam ctxLam : Expr) : MetaM (Expr × Expr) := do
  withLocalDeclD `th theoryTy fun thFVar => do
    let sysExpr := sysLam.beta #[thFVar]
    let ctxVal := ctxLam.beta #[thFVar]
    let pmInst := mkConst pmInstName
    let lawfulInst := mkConst lawfulInstName
    let refApp := mkApp (mkConst refinementName) thFVar
    withLocalDeclD `maxStates (mkConst ``Nat) fun maxStates =>
    withLocalDeclD `initPow2 (mkConst ``Nat) fun initPow2 =>
    withLocalDeclD `maxLevels (mkConst ``Nat) fun maxLevels => do
      let runCall := mkAppN (mkConst ``runPackedKSeq) #[ctxTy, pmInst, ctxVal, maxStates, initPow2, maxLevels]
      let hSafeTy ← mkEq (mkApp (mkConst ``PackedResult.safe) runCall) (mkConst ``Bool.true)
      let hUncapTy ← mkEq (mkApp (mkConst ``PackedResult.capped) runCall) (mkConst ``Bool.false)
      withLocalDeclD `hsafe hSafeTy fun hsafe =>
      withLocalDeclD `huncapped hUncapTy fun huncapped => do
        let prf ← mkAppOptM ``PackedKRefinement.safety_of_enumerable
          #[none, none, none, none, none, none, none, some ctxTy,
            none, none, none, none, none, none, some pmInst, some lawfulInst,
            some thFVar, some sysExpr, some ctxVal, some (invExpr.beta #[thFVar]),
            some refApp, some maxStates, some initPow2, some maxLevels, some hsafe, some huncapped]
        let resTy ← inferType prf
        return (← mkForallFVars #[thFVar, maxStates, initPow2, maxLevels, hsafe, huncapped] resTy,
                ← mkLambdaFVars #[thFVar, maxStates, initPow2, maxLevels, hsafe, huncapped] prf)

end Veil.ModelChecker.Packed

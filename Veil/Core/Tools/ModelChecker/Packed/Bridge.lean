module

public meta import Lean
public import Veil.Frontend.DSL.State.StateAccess
public import Veil.Frontend.DSL.State.SubState
public import Veil.Frontend.DSL.Action.Extract
public import Veil.Core.Tools.ModelChecker.Packed.Word
public import Veil.Core.Tools.ModelChecker.Packed.BitCodec
public import Veil.Core.Tools.ModelChecker.Packed.PackedStateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Layout
public import Veil.Core.Tools.ModelChecker.Packed.DeriveStateAccess
public import Veil.Core.Tools.ModelChecker.Packed.Engine

/-!
# Automatic Zero-Rewrite Bridge from Unmodified Veil Modules to `Packed1` / `Packed2`

Pure Lean 4, zero `unsafe`, zero `sorry`, strictly 3 axioms.

Because Veil's `DoElab` routes all state reads/writes through `Veil.StateAccess.getField` and
`Veil.StateAccess.setField`, every unmodified Veil module's `#gen_executable` artifacts
(`initializer.ext.extracted` and `NextAct.fold`) are ALREADY expressed purely in terms of
`StateAccess`!

This module provides `#veil_pack_model`, which:
1. Computes the optimal non-straddling 62-bit-lane layout via `Layout.lean` (`Packed1` ≤ 62b,
   `Packed2` ≤ 124b) and derives `@[inline] instance : StateAccess Dom Cod PackedTy`.
2. Retargets `initializer.ext.extracted`, `NextAct.fold`, and the module's invariant(s) from
   `State (FieldConcreteType ...)` to `PackedTy` by substituting the `StateAccess` carrier and
   instance (no data-structure reverse-engineering).
3. Kernel-typechecks the resulting `initStates`, `checkInv`, and `expand` definitions and
   registers `Packed1Model` / `Packed2Model` so `runPacked1Seq`/`Par` or `runPacked2Seq`/`Par`
   runs directly on the unmodified Veil module at unboxed `uint64_t` speed.
-/

public meta section

open Lean Meta Elab Command

namespace Veil.ModelChecker.Packed

private structure RetargetCtx where
  stateTy        : Expr
  stateConstName : Name
  ctorName       : Name
  casesOnName    : Name
  labelConstName : Name
  labelTy        : Expr
  domExpr        : Expr
  codExpr        : Expr
  packedTy       : Expr
  packedSA       : Expr
  fieldNames     : Array Name
  /-- Maps `State.casesOn` concrete field fvars to `(State.Label ctorName, retargeted scrutinee)`. -/
  concFields     : Std.HashMap FVarId (Name × Expr) := {}

private def isStateTy (ctx : RetargetCtx) (e : Expr) : MetaM Bool := do
  if e.getAppFn.constName? == some ctx.stateConstName then
    isDefEq e ctx.stateTy
  else
    let eW ← withTransparency .reducible <| whnf e
    if eW.getAppFn.constName? == some ctx.stateConstName then
      isDefEq eW ctx.stateTy
    else
      pure false

private def mentionsStateConst (ctx : RetargetCtx) (e : Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf ctx.stateConstName).isSome

private def shouldUnfoldConst (ctx : RetargetCtx) (name : Name) : MetaM Bool := do
  -- Unfold Veil action folds, extracted actions, and reducible invariant/ghost definitions
  -- whose body manipulates `State`.
  let str := name.toString
  if str.endsWith ".fold" || str.endsWith ".extracted" then
    return true
  -- Also unfold module-local invariants / ghost relations (e.g. `TwoPhaseCommit.TCConsistency`)
  let modPrefix := ctx.stateConstName.getPrefix
  if modPrefix.isPrefixOf name && name != ctx.stateConstName && name != ctx.casesOnName
      && !ctx.labelConstName.isPrefixOf name then
    if let some info := (← getEnv).find? name then
      if info.hasValue && mentionsStateConst ctx info.type then
        return true
  return false

private def isSynthesizableClassHead (name : Name) : Bool :=
  name == ``Decidable || name == ``MonadStateOf || name == ``Monad || name == ``Bind ||
  name == ``Pure || name == ``Functor || name == ``Seq || name == ``SeqLeft || name == ``SeqRight ||
  name == ``MonadLift || name == ``MonadLiftT || name == ``MonadExceptOf || name == ``MonadReaderOf ||
  name == ``IsSubStateOf || name == ``IsSubReaderOf || name == ``Inhabited ||
  name == ``Veil.StateAccess || name == ``MonadState

private partial def retargetExpr (ctx : RetargetCtx) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  -- 1. Direct match on `stateTy` itself
  if ← isStateTy ctx e then
    return ctx.packedTy

  match e with
  | .fvar _ | .bvar _ | .sort _ | .lit _ | .const _ _ | .mvar _ =>
    return e
  | .mdata md inner =>
    return .mdata md (← retargetExpr ctx inner)
  | .proj typeName idx struct =>
    return .proj typeName idx (← retargetExpr ctx struct)
  | .lam n ty body bi =>
    let ty' ← retargetExpr ctx ty
    withLocalDecl n bi ty' fun fvar => do
      let body' ← retargetExpr ctx (body.instantiate1 fvar)
      mkLambdaFVars #[fvar] body'
  | .forallE n ty body bi =>
    let ty' ← retargetExpr ctx ty
    withLocalDecl n bi ty' fun fvar => do
      let body' ← retargetExpr ctx (body.instantiate1 fvar)
      mkForallFVars #[fvar] body'
  | .letE n ty val body nondep =>
    let ty' ← retargetExpr ctx ty
    let val' ← retargetExpr ctx val
    withLetDecl n ty' val' (nondep := nondep) fun fvar => do
      let body' ← retargetExpr ctx (body.instantiate1 fvar)
      return .letE n ty' val' (body'.abstract #[fvar]) nondep
  | .app _ _ =>
    e.withApp fun fn args => do
      -- Case A: `Veil.StateAccess.getField {Label} Dom Cod σ [inst] f s`
      if fn.isConstOf ``Veil.StateAccess.getField && args.size >= 5 then
        if ← isStateTy ctx args[3]! then
          let mut newArgs := args
          newArgs := newArgs.set! 3 ctx.packedTy
          newArgs := newArgs.set! 4 ctx.packedSA
          for i in [5:newArgs.size] do
            newArgs := newArgs.set! i (← retargetExpr ctx newArgs[i]!)
          return mkAppN fn newArgs

      -- Case B: `Veil.StateAccess.setField {Label} Dom Cod σ [inst] f fa v s`
      if fn.isConstOf ``Veil.StateAccess.setField && args.size >= 5 then
        if ← isStateTy ctx args[3]! then
          let mut newArgs := args
          newArgs := newArgs.set! 3 ctx.packedTy
          newArgs := newArgs.set! 4 ctx.packedSA
          for i in [5:newArgs.size] do
            newArgs := newArgs.set! i (← retargetExpr ctx newArgs[i]!)
          return mkAppN fn newArgs

      -- Case C: `IsSubStateOf.getFrom {σ σ'} [inst] s`
      if fn.isConstOf ``IsSubStateOf.getFrom && args.size >= 4 then
        if (← isStateTy ctx args[0]!) && (← isStateTy ctx args[1]!) then
          let s' ← retargetExpr ctx args[3]!
          let rest ← args[4:].toArray.mapM (retargetExpr ctx)
          return mkAppN s' rest

      -- Case D: `IsSubStateOf.setIn {σ σ'} [inst] x y`
      if fn.isConstOf ``IsSubStateOf.setIn && args.size >= 5 then
        if (← isStateTy ctx args[0]!) && (← isStateTy ctx args[1]!) then
          let x' ← retargetExpr ctx args[3]!
          let rest ← args[5:].toArray.mapM (retargetExpr ctx)
          return mkAppN x' rest

      -- Case E: `instIsSubStateOfRefl {σ}`
      if fn.isConstOf ``instIsSubStateOfRefl && args.size >= 1 then
        if ← isStateTy ctx args[0]! then
          let mut newArgs := args.set! 0 ctx.packedTy
          for i in [1:newArgs.size] do
            newArgs := newArgs.set! i (← retargetExpr ctx newArgs[i]!)
          return mkAppN fn newArgs

      -- Case F: `Veil.FieldRepresentation.get {Dom} {Cod} {Conc} [inst] cf` on a `State.casesOn` binder
      if fn.isConstOf ``Veil.FieldRepresentation.get && args.size >= 5 then
        let cf := args[4]!.consumeMData
        let fvid? := match cf with
          | .fvar id => some id
          | _ => none
        if let some fvid := fvid? then
          if let some (ctorName, st') := ctx.concFields[fvid]? then
            let getApp := mkAppN (mkConst ``Veil.StateAccess.getField)
              #[ctx.labelTy, ctx.domExpr, ctx.codExpr, ctx.packedTy, ctx.packedSA, mkConst ctorName, st']
            let rest ← args[5:].toArray.mapM (retargetExpr ctx)
            return mkAppN getApp rest

      -- Case G: `State.casesOn ... motive scrutinee branch` (used in Veil invariants)
      if fn.isConstOf ctx.casesOnName && args.size >= 3 then
        let scrutIdx := args.size - 2
        let branchIdx := args.size - 1
        let scrut' ← retargetExpr ctx args[scrutIdx]!
        let branch := args[branchIdx]!
        let rec peelFields (idx : Nat) (curBranch : Expr) (fmap : Std.HashMap FVarId (Name × Expr)) : MetaM Expr := do
          let curBranch := curBranch.consumeMData
          if idx >= ctx.fieldNames.size then
            retargetExpr { ctx with concFields := fmap } curBranch
          else
            match curBranch with
            | .lam n ty body bi =>
              withLocalDecl n bi ty fun fvar => do
                let ctorName := ctx.labelConstName ++ ctx.fieldNames[idx]!
                peelFields (idx + 1) (body.instantiate1 fvar) (fmap.insert fvar.fvarId! (ctorName, scrut'))
            | _ =>
              retargetExpr { ctx with concFields := fmap } curBranch
        return ← peelFields 0 branch ctx.concFields

      -- Case G2: `Theory.casesOn ... motive scrutinee branch` → replace with projections `scrut.i`
      if let some cName := fn.constName? then
        if cName.isStr && cName.getString! == "casesOn" && cName != ctx.casesOnName && args.size >= 3 then
          let structName := cName.getPrefix
          if let some sInfo := getStructureInfo? (← getEnv) structName then
            let scrutIdx := args.size - 2
            let branchIdx := args.size - 1
            let mut scrut' ← retargetExpr ctx args[scrutIdx]!
            -- Strip `IsSubReaderOf.readFrom` if present
            if scrut'.isAppOfArity ``IsSubReaderOf.readFrom 4 then
              scrut' := scrut'.appArg!
            let mut curBranch := args[branchIdx]!
            let mut projArgs : Array Expr := #[]
            for i in [:sInfo.fieldNames.size] do
              projArgs := projArgs.push (Expr.proj structName i scrut')
            let reduced := curBranch.beta projArgs
            return ← retargetExpr ctx reduced

      -- Case G3: `State.mk ... (x.f0) (x.f1) ...` (eta-expanded state from `elabExactState`
      -- when an action calls a Veil ghost function) → collapse back to `x`!
      if fn.isConstOf ctx.ctorName && args.size >= ctx.fieldNames.size && ctx.fieldNames.size > 0 then
        let firstIdx := args.size - ctx.fieldNames.size
        let mut base? : Option Expr := none
        let mut allMatch := true
        for i in [:ctx.fieldNames.size] do
          let fi := args[firstIdx + i]!.consumeMData
          let projBase? : Option Expr :=
            match fi with
            | .proj _ idx b => if idx == i then some b else none
            | _ =>
              if fi.getAppFn.isConstOf (ctx.stateConstName ++ ctx.fieldNames[i]!) && fi.getAppNumArgs >= 1 then
                some fi.appArg!
              else none
          match projBase? with
          | some b =>
            match base? with
            | none => base? := some b
            | some b0 => if b0 != b then allMatch := false
          | none => allMatch := false
        if allMatch then
          if let some b := base? then
            return ← retargetExpr ctx b

      -- Case H: Unfold Veil `.fold` / `.extracted` / module invariant constants that take `stateTy`
      if let .const cName lvls := fn then
        if ← shouldUnfoldConst ctx cName then
          if let some info := (← getEnv).find? cName then
            if let some val := info.value? then
              let unfolded := val.instantiateLevelParams info.levelParams lvls
              let reduced := unfolded.beta args
              return ← retargetExpr ctx reduced

      -- Case I: Generic application — retarget function & args, re-synthesizing typeclass args
      -- whose expected type changed because of `stateTy ↦ packedTy`.
      let fn' ← retargetExpr ctx fn
      let mut curFn := fn'
      for arg in args do
        let fnTy ← whnf (← inferType curFn)
        let arg' ←
          match fnTy with
          | .forallE _ expectedTy _ bi =>
            if bi.isInstImplicit then
              let origArgTy ← inferType arg
              if mentionsStateConst ctx origArgTy || (expectedTy.find? fun sub => sub == ctx.packedTy).isSome then
                let head? := expectedTy.getForallBody.getAppFn.constName?
                if head?.any isSynthesizableClassHead then
                  match ← trySynthInstance expectedTy with
                  | .some inst => pure inst
                  | _ => retargetExpr ctx arg
                else
                  retargetExpr ctx arg
              else
                retargetExpr ctx arg
            else
              retargetExpr ctx arg
          | _ =>
            retargetExpr ctx arg
        curFn := .app curFn arg'
      return curFn

/-- Command `#veil_pack_model <ModelName> (label := ...) (dom := ...) (cod := ...) (state := ...) (init := ...) (nextFold := ...) (inv := ...)`
    automatically derives a `Packed1Model` (≤ 62b) or `Packed2Model` (≤ 124b) directly from an
    unmodified Veil module's `#gen_executable` definitions (`initializer.ext.extracted`,
    `NextAct.fold`, and invariant(s)), with zero data-structure reverse-engineering and
    strictly 3 axioms. -/
syntax (name := veilPackModelCmd)
  "#veil_pack_model" ident
  "(" "label" ":=" term ")"
  "(" "dom" ":=" term ")"
  "(" "cod" ":=" term ")"
  "(" "state" ":=" term ")"
  "(" "init" ":=" term ")"
  "(" "nextFold" ":=" term ")"
  "(" "inv" ":=" term ")" : command

@[command_elab veilPackModelCmd]
def elabVeilPackModel : CommandElab := fun stx => do
  let `(#veil_pack_model $nameId:ident
        (label := $labelStx)
        (dom := $domStx)
        (cod := $codStx)
        (state := $stateStx)
        (init := $initStx)
        (nextFold := $nextFoldStx)
        (inv := $invStx)) := stx
    | throwUnsupportedSyntax

  let baseName := nameId.getId
  let saInstName := baseName ++ `instStateAccess

  -- Step 1: Derive `StateAccess Dom Cod PackedTy` automatically via `DeriveStateAccess`
  let deriveCmd ← `(command|
    #veil_derive_packed_state_access $(mkIdent saInstName)
      ($labelStx) ($domStx) ($codStx) ($stateStx))
  elabCommand deriveCmd

  -- Step 2: Inspect layout & elaborate input expressions, then retarget to `PackedTy`
  let (numWords, totalBits, theoryTy, actLabelTy, initPackedVal, initPackedTy,
       nextFoldPackedVal, nextFoldPackedTy, checkInvVal, checkInvTy) ← liftTermElabM do
    let labelTy ← Term.elabType labelStx
    let domExpr ← Term.elabTerm domStx none
    let codExpr ← Term.elabTerm codStx none
    let stateTy ← Term.elabType stateStx
    let some layout ← computeStateBitLayout stateTy
      | throwError "state type is unbounded or exceeds 248 bits"
    if layout.numWords > 2 then
      throwError "packed layout requires {layout.numWords} words ({layout.totalBits} bits); Packed1/Packed2 supports ≤ 124 bits"
    let some stateConstName := stateTy.getAppFn.constName?
      | throwError "expected Veil State structure type"
    let some labelConstName := labelTy.getAppFn.constName?
      | throwError "expected Veil State.Label inductive type"
    let packedTy := if layout.numWords == 1 then mkConst ``UInt64 else mkConst ``Packed2
    let saType := mkAppN (mkConst ``Veil.StateAccess) #[labelTy, domExpr, codExpr, packedTy]
    let packedSA ← Meta.synthInstance saType
    let some structInfo := getStructureInfo? (← getEnv) stateConstName
      | throwError "{stateConstName} is not a structure"
    let fieldNames := structInfo.fieldNames

    let ctx : RetargetCtx := {
      stateTy
      stateConstName
      ctorName := (getStructureCtor (← getEnv) stateConstName).name
      casesOnName := stateConstName ++ `casesOn
      labelConstName
      labelTy
      domExpr
      codExpr
      packedTy
      packedSA
      fieldNames
    }

    -- Provide `LogSwitch := ⟨false⟩` in local context so models with `pick` elaborate cleanly.
    let logSwitchFalse := mkApp (mkConst ``Veil.LogSwitch.mk) (mkConst ``Bool.false)
    withLetDecl `_veilLogSwitch (mkConst ``Veil.LogSwitch) logSwitchFalse (nondep := false) fun lsFVar => do
    -- Elaborate `init` (`VeilMultiExecM Choice Int Theory StateTy Unit`)
    let initExpr ← Term.elabTerm initStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let initExpr ← instantiateMVars initExpr
    let initExpr := (← mkLetFVars #[lsFVar] initExpr).headBeta
    let initTy ← whnf (← inferType initExpr)
    -- `VeilMultiExecM Choice Int Theory StateTy Unit` = `Theory → StateTy → ...`
    let .forallE _ theoryTy _ _ := initTy
      | throwError "expected `init` to take Theory → State → ..., got {initTy}"

    -- Retarget `init`
    let initPackedVal ← retargetExpr ctx (← zetaReduce initExpr)
    let initPackedVal ← zetaReduce (← mkLetFVars #[lsFVar] initPackedVal)
    let initPackedTy ← inferType initPackedVal

    -- Elaborate `nextFold` (`{α β} → ActLabel → Theory → StateTy → FoldAcc α β → ...`)
    let nextFoldExpr ← Term.elabTerm nextFoldStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let nextFoldExpr ← instantiateMVars nextFoldExpr
    let nextFoldExpr ← zetaReduce (← mkLetFVars #[lsFVar] nextFoldExpr)
    let makeTypeLambdasImplicit : Expr → Expr :=
      let rec go : Expr → Expr
        | .lam n ty body .default =>
          if ty.isSort then .lam n ty (go body) .implicit else .lam n ty body .default
        | e => e
      go
    let nextFoldExpr := makeTypeLambdasImplicit (← abstractMVars nextFoldExpr).expr
    -- Retarget `nextFold`
    let nextFoldPackedVal ← retargetExpr ctx nextFoldExpr
    let nextFoldPackedVal ← zetaReduce (← mkLetFVars #[lsFVar] nextFoldPackedVal)
    let nextFoldPackedTy ← inferType nextFoldPackedVal
    -- Extract `ActLabel` from `nextFoldPackedTy`: it is the explicit binder immediately
    -- preceding `(rd : theoryTy)`.
    let actLabelTy ← forallTelescopeReducing nextFoldPackedTy fun xs _ => do
      for i in [1:xs.size] do
        let ti ← inferType xs[i]!
        if ← isDefEq ti theoryTy then
          return ← inferType xs[i - 1]!
      throwError "could not locate action Label parameter in nextFold type: {nextFoldPackedTy}"

    -- Elaborate `inv` (`Theory → StateTy → Prop`) and build `checkInv : Theory → PackedTy → Bool`
    let invExpectedTy ← mkArrow theoryTy (← mkArrow stateTy (mkSort .zero))
    let invExpr ← Term.elabTerm invStx (some invExpectedTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let invExpr ← instantiateMVars invExpr
    let invRetargeted ← retargetExpr ctx invExpr
    let checkInvVal ←
      withLocalDeclD `th theoryTy fun thFVar =>
      withLocalDeclD `st packedTy fun stFVar => do
        -- Beta-reduce and zeta-reduce `have` bindings so `Decidable` synthesizes directly
        -- on the unfolded proposition over `StateAccess.getField`.
        let prop0 := invRetargeted.beta #[thFVar, stFVar]
        let prop1 ← Core.betaReduce prop0
        let prop ← zetaReduce prop1
        let decTy := mkApp (mkConst ``Decidable) prop
        let decInst ← Meta.synthInstance decTy
        let decideApp := mkApp2 (mkConst ``decide) prop decInst
        mkLambdaFVars #[thFVar, stFVar] decideApp
    let checkInvTy ← inferType checkInvVal

    pure (layout.numWords, layout.totalBits, theoryTy, actLabelTy,
          initPackedVal, initPackedTy, nextFoldPackedVal, nextFoldPackedTy, checkInvVal, checkInvTy)

  -- Step 3: Kernel-typecheck & add the retargeted definitions!
  let initDefName := baseName ++ `initPacked
  let nextFoldDefName := baseName ++ `nextFoldPacked
  let checkInvDefName := baseName ++ `checkInvPacked

  let addDef (name : Name) (ty val : Expr) (inlineAttr : Bool) : CommandElabM Unit := do
    liftTermElabM do
      let val ← instantiateMVars val
      let ty ← instantiateMVars ty
      if val.hasFVar then
        let fvs := (collectFVars {} val).fvarIds
        let names ← fvs.mapM fun id => do
          match (← getLCtx).find? id with
          | some d => pure s!"{d.userName}:{← ppExpr d.type}"
          | none => pure s!"<dangling:{id.name}>"
        throwError "free vars in {name}: {names}"
      addAndCompile <| Declaration.defnDecl {
        name := name
        levelParams := []
        «type» := ty
        value := val
        hints := .abbrev
        «safety» := .safe
      }
      if inlineAttr then
        match Compiler.setInlineAttribute (← getEnv) name .inline with
        | .ok env => setEnv env
        | .error msg => throwError "{msg}"

  addDef initDefName initPackedTy initPackedVal false
  addDef nextFoldDefName nextFoldPackedTy nextFoldPackedVal true
  addDef checkInvDefName checkInvTy checkInvVal true

  -- Step 4: Emit `Ctx` structure & `Packed1Model` / `Packed2Model` instance
  let ctxName := baseName ++ `Ctx
  let theoryTyStx ← liftTermElabM <| PrettyPrinter.delab theoryTy
  let actLabelTyStx ← liftTermElabM <| PrettyPrinter.delab actLabelTy
  let initId := mkIdent initDefName
  let nextFoldId := mkIdent nextFoldDefName
  let checkInvId := mkIdent checkInvDefName
  let ctxId := mkIdent ctxName

  let thField ← `(Lean.Parser.Command.structSimpleBinder| $(mkIdent `th):ident : $theoryTyStx)
  let lblField ← `(Lean.Parser.Command.structSimpleBinder| $(mkIdent `labels):ident : Array $actLabelTyStx)
  let ctxCmd ← `(command|
    structure $ctxId:ident where
      $(mkIdent `mk):ident ::
      $thField
      $lblField)
  elabCommand ctxCmd

  let instName := mkIdent (baseName ++ `instPackedModel)
  let instCmd ← if numWords == 1 then
    `(command|
      @[inline] instance $instName:ident : Veil.ModelChecker.Packed.Packed1Model $ctxId where
        initStates ctx :=
          ((Veil.Extract.extractValidStates $initId ctx.th (0 : UInt64)).filterMap id).toArray
        checkInv ctx w := $checkInvId ctx.th w
        expand emit ctx w acc :=
          let res := Array.foldl (fun facc l =>
            $nextFoldId l ctx.th w facc (fun _ a _ w' => emit a w') (fun u _ => u))
            (Veil.Extract.FoldAcc.mk 0 acc ()) ctx.labels
          res.accS)
  else
    `(command|
      @[inline] instance $instName:ident : Veil.ModelChecker.Packed.Packed2Model $ctxId where
        initStates ctx :=
          ((Veil.Extract.extractValidStates $initId ctx.th (⟨0, 0⟩ : Veil.ModelChecker.Packed.Packed2)).filterMap id).toArray
        checkInv ctx w0 w1 := $checkInvId ctx.th ⟨w0, w1⟩
        expand emit ctx w0 w1 acc :=
          let res := Array.foldl (fun facc l =>
            $nextFoldId l ctx.th ⟨w0, w1⟩ facc (fun _ a _ p' => emit a p'.w0 p'.w1) (fun u _ => u))
            (Veil.Extract.FoldAcc.mk 0 acc ()) ctx.labels
          res.accS)
  elabCommand instCmd

  logInfo m!"[veil_pack_model] derived {baseName} : Packed{numWords}Model ({totalBits} bits, kernel-checked)"

end Veil.ModelChecker.Packed

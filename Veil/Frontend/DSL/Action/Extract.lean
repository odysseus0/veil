module

public meta import Veil.Frontend.DSL.Module.Util
public meta import Veil.Frontend.DSL.Module.Names
public import Veil.Core.Tools.ModelChecker.ExecutionOutcome
public import Veil.Core.Tools.ModelChecker.TransitionSystem
public import Veil.Frontend.DSL.Action.Semantics.WP

public import Veil.Frontend.DSL.State.Types
public import Veil.Frontend.DSL.State.StateAccess

public section

open Lean Elab Command Term Meta Lean.Parser

namespace Veil.Extract

open scoped Veil.TermReduce

meta section FrontendExtraction

syntax injectBindersStx := "injection_begin" bracketedBinder* "injection_end"

/-- Options of `#gen_executable`, passed on to the `#extract` it runs. -/
structure ExecutableConfig where
  /-- Whether the actions dispatched by `NextAct` take the theory and the state borrowed (`@&`);
  see `specializeAndExtractExternalActions`. -/
  borrowArgs : Bool := true
  deriving Repr

declare_command_config_elab elabExecutableConfig ExecutableConfig

namespace Preprocessing

attribute [dsimpFieldRepresentationGet ↓] FieldRepresentation.get
  instFinmapLikeAsFieldRep IteratedArrow.curry
  Equiv.coe_fn_mk Function.comp IteratedProd'.equiv IteratedProd.toIteratedProd'
attribute [dsimpFieldRepresentationSet ↓] FieldRepresentation.setSingle
  instFinmapLikeAsFieldRep FieldRepresentation.FinmapLike.setSingle'
  IteratedArrow.curry IteratedProd'.equiv Equiv.coe_fn_mk IteratedProd.toIteratedProd' IteratedArrow.uncurry List.foldr
  IteratedProd.foldMap FieldUpdatePat.footprintRaw IteratedProd.zipWith Option.elim List.foldl

-- ad-hoc subprocedure for finding the target `State.Label.toDomain/toCodomain`
private def getLocalDSimpTargets (a b : Expr) : Array Name := Id.run do
  let mut res := #[]
  if let some nm := a.getAppFn.constName? then res := res.push nm
  if let some nm := b.getAppFn.constName? then res := res.push nm
  pure res

private def isStateAccessStateInst (inst : Expr) : Option Name :=
  match inst.getAppFn.constName? with
  | some (n@(.str _ "instStateAccessState")) => some n
  | _ => none

dsimproc_decl simpStateAccess (_) := fun e => do
  let fn := e.getAppFn
  if fn.isConstOf ``Veil.StateAccess.getField then
    let args := e.getAppArgs
    if args.size == 7 then
      let some instName := isStateAccessStateInst args[4]! | return .continue
      let res ← Veil.Simp.dsimp #[``Veil.StateAccess.getField, instName] {} e
      return .visit res.expr
  else if fn.isConstOf ``Veil.StateAccess.setField then
    let args := e.getAppArgs
    if args.size == 8 then
      let some instName := isStateAccessStateInst args[4]! | return .continue
      let body ← withLocalDeclD `st args[3]! fun st => do
        let app := mkApp e st
        let res ← Veil.Simp.dsimp #[``Veil.StateAccess.setField, instName] {} app
        mkLambdaFVars #[st] res.expr
      return .visit body
    else if args.size == 9 then
      let some instName := isStateAccessStateInst args[4]! | return .continue
      let res ← Veil.Simp.dsimp #[``Veil.StateAccess.setField, instName] {} e
      return .visit res.expr
  return .continue

dsimproc_decl simpFieldRepresentationGet (Veil.FieldRepresentation.get _) := fun e => do
  let_expr FieldRepresentation.get a b c inst d := e | return .done e
  let inst' ← whnfI inst
  trace[veil.debug] m!"[{decl_name%}]: {e}, with inst = {inst'}"
  let e' := mkAppN (mkConst ``FieldRepresentation.get) #[a, b, c, inst', d]
  let res ← Veil.Simp.dsimp (#[`dsimpFieldRepresentationGet] ++ getLocalDSimpTargets a b) {} e'
  -- Not `.done`: when this runs before the subterms are visited (as in `veil_dsimp%`),
  -- that would skip the arguments `e` is applied to, which can hold reads as well
  -- (`pc (nxt i)` in a `Decidable` instance).
  return .continue res.expr

dsimproc_decl simpFieldRepresentationSetSingle (Veil.FieldRepresentation.setSingle _ _ _) := fun e => do
  let_expr FieldRepresentation.setSingle a b c inst fa v fc := e | return .done e
  let inst' ← whnfI inst
  trace[veil.debug] m!"[{decl_name%}]: {e} with inst = {inst'}"
  let e' := mkAppN (mkConst ``FieldRepresentation.setSingle) #[a, b, c, inst', fa, v, fc]
  let res ← Veil.Simp.dsimp (#[`dsimpFieldRepresentationSet] ++ getLocalDSimpTargets a b) {} e'
  return .done res.expr

end Preprocessing

/-
NOTE: The following approach for generating specialized versions of
actions and their extracted counterparts is __based on syntax manipulation__.
Therefore, it is inherently hacky and fragile.

If the specialization is done by "injecting elaboration gadgets" (e.g.,
`delta$`, `veil_dsimp%`), then it must be done in a separate `def`.
Currently, it is done where each `act.ext` appears in the syntax
(i.e., the same timing as when `NextAct` is defined).

A difficulty here is the substitution of the specialized variables
(e.g., `χ`, `χ_rep`, `χ_rep_lawful`) at the syntax level. The current
solution is to insert `letI` for them before they are used.

Further checks:
- It might be more principled and simpler (?) to do this at the `Expr` level.
- Since doing simplification that preserves the definitional equality
  is already tricky, we might as well do some more aggressive simplifications
  that requires a non-trivial proof of equality.

-/

/-- A term built by `buildingTermWithInjectionAndParameterSpecialized`, together
with the call convention its binder structure implies.

Specializing a parameter turns it into a `letI` rather than a binder, so a caller
must not supply it. Both fields are read off the same segmentation, and the
constructor is private, so the two cannot disagree. -/
structure SpecializedTerm where
  private mk ::
  /-- The definition's body. -/
  body : Term
  /-- The binders a call site supplies positionally, in order. -/
  explicitParams : Array Parameter

/-- Apply a specialized definition to the arguments its binders call for. The
parameters keep the names they were bound under, so this is the call to make
from inside a definition that binds the same parameters. -/
def SpecializedTerm.callSyntax [Monad m] [MonadQuotation m] (d : SpecializedTerm) (f : Ident) : m Term := do
  `($f $(← d.explicitParams.mapM (·.arg))*)

section Specialization

variable [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadTrace m] [MonadOptions m] [AddMessageContext m]
  (baseParams extraParams : Array Parameter)
  (injectedBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder))
  (finalBody : Term)

def buildingTermWithInjectionAndParameterSpecialized
  (specializedTo : Parameter → Option Term) : m SpecializedTerm := do
  let baseSegments := segmentingParameters baseParams
  let extraSegments := segmentingParameters extraParams
  let body ← do
    let part1 ← mkFunctionWithSegments extraSegments finalBody
    let part2 ← `(remove_unused_binders% $injectedBinders* => $part1)
    mkFunctionWithSegments baseSegments part2
  -- Read the call convention off the same segmentation that emitted the
  -- binders: `Sum.inl` segments became binders, `Sum.inr` ones became `letI`s.
  -- `mkFunctionWithSegments` puts the base binders outside the extra ones, so
  -- this order matches the order arguments are applied in. The injected binders
  -- in between are all instance binders, so they are never positional.
  let binderParams (segs : Array (Sum (Array Parameter) (Parameter × Term))) : Array Parameter :=
    segs.flatMap fun seg => match seg with | .inl ps => ps | .inr _ => #[]
  -- NOTE: We cannot simply switch `callSyntax` to `@` and pass all these parameters:
  -- injected binders are absent from these segments, and `remove_unused_binders%`
  -- drops unused ones. Ordinary application lets Lean infer the retained instances.
  let explicit := (binderParams baseSegments ++ binderParams extraSegments).filter (·.isExplicit)
  return ⟨body, explicit⟩
where
 segmentingParameters (params : Array Parameter) : Array (Sum (Array Parameter) (Parameter × Term)) := Id.run do
  let mut res : Array (Sum (Array Parameter) (Parameter × Term)) := #[]
  let mut tmpArr : Array Parameter := #[]
  for p in params do
    match specializedTo p with
    | some t =>
      if !tmpArr.isEmpty then
        res := res.push (Sum.inl tmpArr)
        tmpArr := #[]
      res := res.push (Sum.inr (p, t))
    | none =>
      tmpArr := tmpArr.push p
  if !tmpArr.isEmpty then
    res := res.push (Sum.inl tmpArr)
  return res
 mkFunctionWithSegments (segments : Array (Sum (Array Parameter) (Parameter × Term))) (body : Term) : m Term := do
  segments.foldrM (init := body) fun seg curBody => do
    match seg with
    | Sum.inl params =>
      let binders ← params.mapM fun (a : Parameter) => a.binder >>= bracketedBinderToFunBinder
      mkFunSyntax binders curBody
    | Sum.inr (p, t) =>
      `(letI $(mkIdent p.name) : $p.type := $t
        $curBody)

def buildingTermWithχSpecialized
  (χ χ_rep χ_rep_lawful : Term)
  (specializedToOther : Parameter → Option Term := fun _ => none) : m SpecializedTerm := do
  -- HACK: `χ` depends on `injectedBinders`, so split `baseParams` accordingly.
  -- There seems no better way to do so
  let idx := baseParams.findIdx fun p => p.kind == .fieldConcreteType
  buildingTermWithInjectionAndParameterSpecialized (baseParams.take idx)
    (baseParams.drop idx ++ extraParams)
    injectedBinders finalBody fun p =>
    match p.kind with
    | .fieldConcreteType => some χ
    | .moduleTypeclass .fieldRepresentation => some χ_rep
    | .moduleTypeclass .lawfulFieldRepresentation => some χ_rep_lawful
    | _ => specializedToOther p

def buildingTermWithDefaultχSpecialized (mod : Module)
  (specializedToOther : Parameter → Option Term := fun _ => none) : m SpecializedTerm := do
  buildingTermWithχSpecialized baseParams extraParams injectedBinders finalBody
    (← `(($fieldConcreteDispatcher $(← mod.uninterpretedParamIdents)*)))
    (← `($instFieldRepresentation $(← mod.uninterpretedParamIdents)*))
    (← `($instLawfulFieldRepresentation $(← mod.uninterpretedParamIdents)*))
    specializedToOther

end Specialization

-- Ideally, we should not require this, but the `DefEq` check during
-- typeclass resolution seems to really have difficulty without this.
-- NOTE: This simplification still seems incomplete (it doesn't perform
-- certain beta-reductions), but `DefEq` checking seems to work fine with this,
-- as long as `simpFieldRepresentationGet` and `simpFieldRepresentationSetSingle`
-- are applied.
open Tactic in
/-- Simplify the types of `Decidable` instance arguments in the local context. -/
scoped elab "veil_dsimp_decidable_instances_before_extraction" : tactic => withMainContext do
  let mut targets : Array Ident := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    let ltype := ldecl.type
    if ltype.getForallBody.isAppOfArity ``Decidable 1 then
      targets := targets.push (mkIdent ldecl.userName)
  if targets.isEmpty then return
  let simps := #[``Preprocessing.simpStateAccess, ``Preprocessing.simpFieldRepresentationSetSingle,
    ``Preprocessing.simpFieldRepresentationGet].map Lean.mkIdent
  evalTactic <| ← `(tactic| dsimp -$(mkIdent `failIfUnchanged) only [$[$simps:ident],*] at $targets:ident* )

/-- `veil_dsimp_field_reads% t` simplifies the field reads in `t`, instance
arguments included.

It wraps the call that runs the model checker. That call is where the
`Decidable` instances of invariants, and of the `require` conditions that
actions take as instance parameters, are synthesized for the concrete field
representation. Otherwise each read in them,
`FieldRepresentation.get (instFieldRepresentation … f) fc`, would rebuild
the representation of field `f` and go through its generic `get` every time
the condition is checked. -/
macro (name := dsimpFieldReadsStx) "veil_dsimp_field_reads% " t:term : term =>
  `(veil_dsimp% -$(mkIdent `zeta) +$(mkIdent `instances)
    [$(mkIdent ``Preprocessing.simpStateAccess),
     $(mkIdent ``Preprocessing.simpFieldRepresentationGet)] $t)

open Tactic in
/--
Run Loom's extraction tactic, but turn leftover generated proof goals into a
short Veil-facing diagnostic. In particular, this avoids Lean's noisy
"could not synthesize default value" report when a `let x :| p` ranges over a
type that cannot be enumerated.
-/
scoped elab "veil_extract_list_tactic" : tactic => do
  let tac ←
    if veil.extract.shareValueLets.get (← getOptions)
    then `(tactic| extract_list_step +$(mkIdent `shareValueLets))
    else `(tactic| extract_list_step -$(mkIdent `shareValueLets))
  evalTactic (← `(tactic|
    repeat' (intros; first | $tac:tactic | (split <;> try dsimp))))
  unless (← getUnsolvedGoals).isEmpty do
    throwError
      "could not extract executable choices for a nondeterministic pick.\n\n\
      A `let x :| p` choice must have finitely enumerable candidates. \
      Provide a `Veil.Enumeration`/`MultiExtractor.Candidates` instance for \
      the picked type, or use a finite/enumerated type instead of an infinite \
      type such as `Nat`."

section Extraction

variable [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
  (injectedBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (extraDsimpsForSpecialize : TSyntaxArray `ident)
  (κ : TSyntax `term) (useWeak intoMonadicActions : Bool)

def specializeAndExtractCore
  (actName : Name) (allParams : Array Parameter) : m Term := do
  -- Fully applied such that this term should have type `VeilM ..`
  let fullyAppliedAction ← buildFullyAppliedAction actName allParams
  let actionBody ← simplifyActionAfterSpecialization fullyAppliedAction
  buildExtractBody actionBody fullyAppliedAction
where
 buildFullyAppliedAction (actName : Name) (allParams : Array Parameter) : m Term := do
  -- CHECK There are some issues with assigning typeclass instance arguments
  -- using names; also, typeclass synthesis fails if we do not provide the instance
  -- in the local context explicitly, which is weird
  /-
  let allNamedArgs ← allParams.mapM fun x => do
    let arg ← x.arg
    `(Lean.Parser.Term.namedArgument| ($(mkIdent x.name) := $arg:term))
  let head := Lean.mkIdent actName
  let body : Term := ⟨mkNode `Lean.Parser.Term.app #[head, mkNullNode allNamedArgs]⟩
  pure body
  -/
  let allArgs ← allParams.mapM (·.arg)
  `(@$(mkIdent actName) $allArgs*)
 simplifyActionAfterSpecialization (fullyAppliedAction : Term) : m Term := do
  let extraDsimpsForSpecialize := extraDsimpsForSpecialize.push <| Lean.mkIdent ``id
  -- `+instances`: the `Decidable` instances synthesized inside the action (e.g.
  -- for `require` on a ghost relation) read fields too
  `(veil_dsimp% -$(mkIdent `zeta) -$(mkIdent `failIfUnchanged) +$(mkIdent `instances)
    [$(mkIdent ``Preprocessing.simpStateAccess),
    $(mkIdent ``Preprocessing.simpFieldRepresentationSetSingle),
    $(mkIdent ``Preprocessing.simpFieldRepresentationGet),
    $(mkIdent `Veil.VeilM.returnUnit),
    $[$extraDsimpsForSpecialize:ident],*]
    (delta% $fullyAppliedAction))
 buildExtractBody (body bodyBeforeSimp : Term) : m Term := do
  let multiExecMonadType ← `(term| $(mkIdent ``VeilMultiExecM) ($κ) Int $environmentTheory $environmentState)
  let extractor := mkIdent <| (if useWeak then ``MultiExtractor.NonDetT.extractPartialList else ``MultiExtractor.NonDetT.extractList)
  -- HACK: when not `intoMonadicActions`, `targetType` is actually partial
  let targetType ← if intoMonadicActions then `($multiExecMonadType Unit)
    else
      let tmp ← if useWeak
        then `(term| $(mkIdent ``MultiExtractor.findOfPartialCandidates) _)
        else `(term| $(mkIdent ``MultiExtractor.findOfCandidates) _)
      `(term| $(mkIdent ``MultiExtractor.ConstrainedExtractResult) ($κ) _ ($multiExecMonadType) ($tmp))
  let extractSimps : Array Ident :=
    #[`multiExtractSimp, ``instMonadLiftT,
      -- NOTE: The following are added to work around a bug (?) fixed in Lean v4.27.0-rc1
      ``id, ``inferInstance, ``«inferInstanceAs», instFieldRepresentationName].map Lean.mkIdent
  let extractSimps := if intoMonadicActions then extractSimps.push extractor else extractSimps
  -- Give the computational `by` block a type before running its tactics. Public
  -- definitions in the module system postpone tactics whose goal still has metavariables.
  let extractedBody ← if intoMonadicActions then
      `((by
          veil_dsimp_decidable_instances_before_extraction
          exact $extractor ($κ) _ _ ($body) (h := by veil_extract_list_tactic) : $targetType))
    -- Use the first `show` to have more concise type information that can be
    -- registered to the discrimination tree.
    else `(show $targetType ($bodyBeforeSimp) from by
      veil_dsimp_decidable_instances_before_extraction
      exact (show $targetType ($body) by veil_extract_list_tactic))
  `((veil_dsimp% -$(mkIdent `zeta) -$(mkIdent `failIfUnchanged) [$[$extractSimps:ident],*]
    ($extractedBody)))

def specializeAndExtractSingle (mod : Module) (pi : ProcedureInfo) (extractedName : Name := toExtractedName pi.name)
  (attrs : Array (TSyntax ``Lean.Parser.Term.attrInstance) := #[])
  (toExtract : Name := pi.name) (borrowArgs : Bool := false) : CommandElabM SpecializedTerm := do
  let (baseParams, extraParams, actualParams) ← mod.declarationSplitParams pi.name (.procedure pi)
  let extractBody ← specializeAndExtractCore extraDsimpsForSpecialize κ useWeak intoMonadicActions toExtract (baseParams ++ extraParams ++ actualParams)
  -- `@&` on the binders of a lambda is honored by the compiler and survives
  -- specialization; see `specializeAndExtractExternalActions` for why actions borrow.
  let extractBody ← if borrowArgs then
      let rd := mkIdent `__veil_rd
      let st := mkIdent `__veil_st
      `(fun ($rd : @& $environmentTheory) ($st : @& $environmentState) => ($extractBody) $rd $st)
    else pure extractBody
  let defBody ← buildingTermWithDefaultχSpecialized baseParams (extraParams ++ actualParams) injectedBinders extractBody mod
  let cmd ← if attrs.isEmpty
    then `(command| def $(mkIdent extractedName):ident := $(defBody.body):term)
    else `(command| @[$[$attrs],*] def $(mkIdent extractedName):ident := $(defBody.body):term)
  elabVeilCommand cmd
  return defBody

-- NOTE: We only add `multiextracted` and `multiExtractSimp` attributes to
-- procedures. Ideally, we also need to add them to the internal mode
-- actions, but actions are not usually called in the internal mode,
-- and extracting them would double the time spent in extraction.

def specializeAndExtractInitializer (mod : Module) : CommandElabM Unit := do
  discard <| specializeAndExtractSingle injectedBinders extraDsimpsForSpecialize κ useWeak true mod ProcedureInfo.initializer (toExtName initializerName |> toExtractedName)

def specializeAndExtractInternalMode (mod : Module) : CommandElabM Unit := do
  let procs := mod.procedures.filter fun p => match p.info with | .procedure _ => true | _ => false
  for ps in procs do
    let attr1 ← `(Parser.Term.attrInstance| $(mkIdent `multiextracted):ident )
    -- let attr2 ← `(Parser.Term.attrInstance| multiExtractSimp ↓)
    discard <| specializeAndExtractSingle injectedBinders extraDsimpsForSpecialize κ useWeak false mod ps.info (attrs := #[attr1/-, attr2 -/])

/-- Extract each action into its own definition, returning them in `mod.actions`
order so the dispatcher can call each one the way its binders require.

With `borrowArgs` (the default; `#gen_executable -borrowArgs` turns it off), the
actions take the theory and the state borrowed. If owned and the
state dies at the first `require` (all its fields are projected before it), then
the compiler resets it there to reuse its memory for the successor. However, that only
pays off when the state is exclusive, and here it never is: every caller goes
through `tr`, which applies every label's action to the same state and keeps it
(the model checker's frontier, the simulator's trace, `recoverTrace`), and in
the parallel search the state is multi-threaded, which is never exclusive. On a
shared state the reset costs an `inc` per field and a `dec` of the state before
the guard, and a `dec` per field when the guard fails.

The cost of borrowing: a caller that hands over its last reference to the state
gets no in-place update; the successor copies every field it changes (an
`Array.set!` copies the array). If a caller that passes its last reference to
the state is ever added, extract the actions a second time without `borrowArgs`
(owned) for it, and keep the borrowed ones for `NextAct`. The borrowed ones must
stay separate extractions under `@&` binders: a wrapper
`fun (st : @& State) => ownedAction st` costs an `inc` of `st` to pass it,
and the owned action still resets it. -/
def specializeAndExtractExternalActions (mod : Module) (borrowArgs : Bool := true) :
    CommandElabM (Array SpecializedTerm) :=
  mod.actions.mapM fun a => do
    let pi := a.info
    let extName := toExtName pi.name
    specializeAndExtractSingle injectedBinders extraDsimpsForSpecialize κ useWeak true mod pi
      (extractedName := toExtractedName extName) (toExtract := extName) (borrowArgs := borrowArgs)

/-- Extract each action into its own definition and assemble `NextAct` as a
dispatcher over them.

Keeping every action in one definition made compilation superlinear in the
number of actions: LCNF's `simp` re-traverses the whole declaration on each of
its fixpoint iterations, and its cost per node grows with the declaration's
size. One definition per action turns that back into a sum of independent
costs. It also stops `#extract` from re-elaborating an action's body inside
`NextAct` after having already extracted it. -/
def specializeAndExtractActions (mod : Module) (extractedActions : Array SpecializedTerm) : CommandElabM Unit := do
  let lIdent := mkIdent `l
  let labelT ← mod.labelTypeStx
  let alts ← (mod.actions.zip extractedActions).mapM fun (a, extracted) => do
    let pi := a.info
    let (_, actualParams) ← mod.declarationAllParams pi.name (.procedure pi)
    let call ← extracted.callSyntax (mkIdent (toExtractedName (toExtName pi.name)))
    let args ← actualParams.mapM (·.arg)
    mkFunSyntax args call
  let finalBody ← do
    let multiExecType ← `(term| $(mkIdent ``VeilMultiExecM) ($κ) Int $environmentTheory $environmentState $(mkIdent ``Unit))
    -- Need this annotation to avoid the `failed to elaborate eliminator, expected type is not available` error
    `(fun ($lIdent : @& $labelT) => (($lIdent.$(mkIdent `casesOn) $alts*) : $multiExecType))
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let (baseParams, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition .actionLike actionNames)
  let defBody ← buildingTermWithDefaultχSpecialized baseParams extraParams injectedBinders finalBody mod
  let extractedName := toExtractedName assembledNextActName
  elabVeilCommand <| ←  `(command| def $(mkIdent extractedName):ident := $(defBody.body):term)

/-- Unfold `MultiExtractor.findOfCandidates` / `ExtCandidates` / `Candidates` wrappers
to expose the underlying candidate list expression (`[a]`, `xs.filter p`, `xs.unattach`,
`Veil.Enumeration.allValues`, etc.) without unfolding `Enumeration.allValues` itself. -/
private partial def unfoldCandidateList (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  let fn := e.getAppFn
  if let .proj sName idx s := fn then
    let s' ← unfoldCandidateList s
    let fn' := Expr.proj sName idx s'
    if let some reduced ← reduceProj? fn' then
      return ← unfoldCandidateList (mkAppN reduced e.getAppArgs)
    return mkAppN fn' e.getAppArgs
  if let .const nm _ := fn then
    let isWrapper :=
      nm == ``MultiExtractor.findOfCandidates ||
      nm == ``MultiExtractor.findOfPartialCandidates ||
      nm == ``MultiExtractor.ExtCandidates.named ||
      nm == ``MultiExtractor.ExtCandidates.core ||
      nm == ``MultiExtractor.ExtCandidates.subtype ||
      nm == ``MultiExtractor.Candidates.find ||
      nm == `Veil.Extract.instExtCandidatesChoice ||
      nm == `Veil.Extract.instCandidatesEqWithoutSubst ||
      nm == `Veil.Extract.instCandidatesTrue ||
      nm == `Veil.Extract.instCandidatesOfEnumerationSubtype ||
      nm == `Veil.Extract.instCandidatesOfEnumeration
    if isWrapper then
      -- First unfold any wrapper arguments (e.g. `ExtCandidates.named` inside `Candidates.find`)
      let args := e.getAppArgs
      let mut args' := args
      for i in [:args.size] do
        let a := args[i]!
        let a' ← unfoldCandidateList a
        if a' != a then
          args' := args'.set! i a'
      let e' := mkAppN fn args'
      if let some reduced ← withoutExporting do delta? e' then
        return ← unfoldCandidateList reduced
      return e'
  return e

/-- Simplify `List.foldl g acc xs` by eliminating singleton lists (`veil_let`), `List.unattach`,
`List.filter`, and `Array.toList`, returning `(res, prf)` where `prf : List.foldl g acc xs = res`. -/
private partial def simplifyFoldl (xs g acc : Expr) : MetaM (Expr × Expr) := do
  let xs' ← unfoldCandidateList xs
  let origFold ← mkAppM ``List.foldl #[g, acc, xs']
  -- Empty list: `List.nil`
  if xs'.isAppOfArity ``List.nil 1 then
    return (acc, ← mkEqRefl acc)
  -- Singleton list: `[a]` -> `let x := a; g acc x` (zero list, zero loop, no duplication of `a`)
  if xs'.isAppOfArity ``List.cons 3 then
    let consArgs := xs'.getAppArgs
    let a := consArgs[1]!
    let tl := consArgs[2]!
    if tl.isAppOfArity ``List.nil 1 then
      let aTy ← inferType a
      let xName := match g with
        | .lam _ _ (.lam n _ _ _) _ => n
        | _ => `x
      let res ← withLetDecl xName aTy a fun xFVar => do
        let body := g.beta #[acc, xFVar]
        mkLetFVars #[xFVar] body (usedLetOnly := false) (generalizeNondepLet := false)
      return (res, ← mkEqRefl res)
  -- `List.unattach ys` -> fold directly over `ys` projecting `.val`
  if xs'.isAppOfArity ``List.unattach 3 then
    let uArgs := xs'.getAppArgs
    let ys := uArgs[2]!
    let p0 ← mkAppM `Veil.Extract.foldl_unattach #[ys, g, acc]
    let accTy ← inferType acc
    let ysTy ← inferType ys
    let elemTy := ysTy.appArg!
    let g2 ← withLocalDeclD `acc accTy fun accFV =>
      withLocalDeclD `y elemTy fun yFV => do
        let yVal ← mkAppM ``Subtype.val #[yFV]
        let body := g.beta #[accFV, yVal]
        mkLambdaFVars #[accFV, yFV] body
    let (res, p1) ← simplifyFoldl ys g2 acc
    return (res, ← mkEqTrans p0 p1)
  -- `List.filter p ys` -> fold directly over `ys` with `if p y then ... else acc`
  if xs'.isAppOfArity ``List.filter 3 then
    let fArgs := xs'.getAppArgs
    let p := fArgs[1]!
    let ys := fArgs[2]!
    let p0 ← mkAppM `Veil.Extract.foldl_filter #[p, ys, g, acc]
    let accTy ← inferType acc
    let ysTy ← inferType ys
    let elemTy := ysTy.appArg!
    let g2 ← withLocalDeclD `acc accTy fun accFV =>
      withLocalDeclD `y elemTy fun yFV => do
        let cond ← mkAppM ``Eq #[p.beta #[yFV], mkConst ``Bool.true]
        let dec ← synthInstance (← mkAppM ``Decidable #[cond])
        let body := g.beta #[accFV, yFV]
        let iteExpr ← mkAppOptM ``ite #[accTy, cond, dec, body, accFV]
        mkLambdaFVars #[accFV, yFV] iteExpr
    let (res, p1) ← simplifyFoldl ys g2 acc
    return (res, ← mkEqTrans p0 p1)
  -- `Array.toList arr` -> `Array.foldl g acc arr`
  if xs'.isAppOfArity ``Array.toList 2 then
    let arr := xs'.getAppArgs[1]!
    let res ← mkAppM ``Array.foldl #[g, acc, arr]
    let p0 ← mkEqSymm (← mkAppM ``Array.foldl_toList #[g, acc, arr])
    return (res, p0)
  return (origFold, ← mkEqRefl origFold)

/-- Recursively push `Veil.Extract.foldMultiExec` inside `rs` to turn nondeterministic picks
(`MonadFlatMap'.opMap` / `List.flatMap`) into direct `List.foldl` / `Array.foldl` loops,
eliminate `MonadPersistentLog.log`, and turn `veil_let` into plain `let` bindings.
Returns `(streamed, prf)` where `prf : foldMultiExec rs l acc onS onF = streamed`. -/
private partial def pushFoldMultiExec (κ κᵣ σ α β rs l acc onS onF : Expr) : MetaM (Expr × Expr) := do
  let rs := rs.headBeta
  let mkFold (rs' acc' : Expr) : Expr :=
    mkAppN (mkConst `Veil.Extract.foldMultiExec) #[κ, κᵣ, σ, α, β, rs', l, acc', onS, onF]
  -- 1. `let` / `have` (bare or applied to `rd st`): push `foldMultiExec` under the binder without zeta-inlining
  if rs.getAppFn.isLet then
    let args := rs.getAppArgs
    let .letE n ty val body nonDep := rs.getAppFn | unreachable!
    return ← withLetDecl n ty val (nondep := nonDep) fun fvar => do
      let rs' := mkAppN (body.instantiate1 fvar) args
      let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β rs' l acc onS onF
      let res' ← mkLetFVars #[fvar] res (usedLetOnly := false) (generalizeNondepLet := false)
      let prf' ← mkLetFVars #[fvar] prf (usedLetOnly := false) (generalizeNondepLet := false)
      return (res', prf')
  -- 2. `VeilMultiExecM.getThen k rd st` -> `let x := getFrom st; foldMultiExec (k x rd st) ...`
  if rs.isAppOfArity `Veil.Extract.VeilMultiExecM.getThen 10 then
    let args := rs.getAppArgs
    let τ := args[4]!
    let instSub := args[6]!
    let k := args[7]!
    let rd := args[8]!
    let st := args[9]!
    let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_getThen
      #[none, none, none, none, some τ, none, none, some instSub, some k, some rd, some st, some l, some acc, some onS, some onF]
    let getVal ← mkAppOptM ``getFrom #[τ, σ, instSub, st]
    let xName := match k with | .lam n _ _ _ => n | _ => `x
    return ← withLetDecl xName τ getVal fun xFV => do
      let rs' := mkApp2 (k.beta #[xFV]) rd st
      let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β rs' l acc onS onF
      let res' ← mkLetFVars #[xFV] res (usedLetOnly := false) (generalizeNondepLet := false)
      let prf' ← mkLetFVars #[xFV] prf (usedLetOnly := false) (generalizeNondepLet := false)
      return (res', ← mkEqTrans p0 prf')
  -- 3. `VeilMultiExecM.readThen k rd st` -> `let x := readFrom rd; foldMultiExec (k x rd st) ...`
  if rs.isAppOfArity `Veil.Extract.VeilMultiExecM.readThen 10 then
    let args := rs.getAppArgs
    let ρ := args[2]!
    let ρ' := args[4]!
    let instSub := args[6]!
    let k := args[7]!
    let rd := args[8]!
    let st := args[9]!
    let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_readThen
      #[none, none, some ρ, none, some ρ', none, none, some instSub, some k, some rd, some st, some l, some acc, some onS, some onF]
    let readVal ← mkAppOptM ``readFrom #[ρ', ρ, instSub, rd]
    let xName := match k with | .lam n _ _ _ => n | _ => `x
    return ← withLetDecl xName ρ' readVal fun xFV => do
      let rs' := mkApp2 (k.beta #[xFV]) rd st
      let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β rs' l acc onS onF
      let res' ← mkLetFVars #[xFV] res (usedLetOnly := false) (generalizeNondepLet := false)
      let prf' ← mkLetFVars #[xFV] prf (usedLetOnly := false) (generalizeNondepLet := false)
      return (res', ← mkEqTrans p0 prf')
  -- 4. `VeilMultiExecM.modifyGetThen f k rd st` when `f = fun s => (a, s')`
  if rs.isAppOfArity `Veil.Extract.VeilMultiExecM.modifyGetThen 12 then
    let args := rs.getAppArgs
    let τ := args[4]!
    let instSub := args[7]!
    let f := args[8]!
    let k := args[9]!
    let rd := args[10]!
    let st := args[11]!
    if let .lam sName _ fBody _ := f then
      if fBody.isAppOfArity ``Prod.mk 4 then
        let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_modifyGetThen
          #[none, none, none, none, some τ, none, none, none, some instSub, some f, some k, some rd, some st, some l, some acc, some onS, some onF]
        let getVal ← mkAppOptM ``getFrom #[τ, σ, instSub, st]
        return ← withLetDecl sName τ getVal fun sFV => do
          let prodExpr := fBody.instantiate1 sFV
          let pArgs := prodExpr.getAppArgs
          let aVal := pArgs[2]!
          let x'Val := pArgs[3]!
          let newSt ← mkAppOptM ``setIn #[τ, σ, instSub, x'Val, st]
          withLetDecl `st' σ newSt fun st'FV => do
            let rs' := mkApp2 (k.beta #[aVal]) rd st'FV
            let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β rs' l acc onS onF
            let res' ← mkLetFVars #[sFV, st'FV] res (usedLetOnly := false) (generalizeNondepLet := false)
            let prf' ← mkLetFVars #[sFV, st'FV] prf (usedLetOnly := false) (generalizeNondepLet := false)
            return (res', ← mkEqTrans p0 prf')
  -- 5. `MonadFlatMap'.opMap xs f rd st` -> `xs.foldl (fun acc x => foldMultiExec (f x rd st) ...) acc`
  if rs.isAppOfArity ``MonadFlatMap'.opMap 8 then
    let args := rs.getAppArgs
    let τ := args[3]!
    let xs := args[4]!
    let f := args[5]!
    let rd := args[6]!
    let st := args[7]!
    let p0 ← mkAppM `Veil.Extract.foldMultiExec_opMap #[xs, f, rd, st, l, acc, onS, onF]
    let accTy ← inferType acc
    let xName := match f with | .lam n _ _ _ => n | _ => `x
    let (g', hFun) ← withLocalDeclD `acc accTy fun accFV =>
      withLocalDeclD xName τ fun xFV => do
        let innerRs := mkApp2 (f.beta #[xFV]) rd st
        let (innerRes, innerPrf) ← pushFoldMultiExec κ κᵣ σ α β innerRs l accFV onS onF
        return (← mkLambdaFVars #[accFV, xFV] innerRes, ← mkLambdaFVars #[accFV, xFV] innerPrf)
    let p1 ← mkAppM `Veil.Extract.foldl_congr_fn #[xs, acc, hFun]
    let p01 ← mkEqTrans p0 p1
    let (finalRes, p2) ← simplifyFoldl xs g' acc
    return (finalRes, ← mkEqTrans p01 p2)
  -- 6. `Bind.bind mx k rd st`
  if rs.isAppOfArity ``Bind.bind 8 then
    let args := rs.getAppArgs
    let mx := args[4]!.headBeta
    let k := args[5]!
    let rd := args[6]!
    let st := args[7]!
    -- 6a. `let` / `have` in `mx`
    if mx.isLet then
      let .letE n ty val body nonDep := mx | unreachable!
      return ← withLetDecl n ty val (nondep := nonDep) fun fvar => do
        let rs' := mkAppN rs.getAppFn (args.set! 4 (body.instantiate1 fvar))
        let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β rs' l acc onS onF
        let res' ← mkLetFVars #[fvar] res (usedLetOnly := false) (generalizeNondepLet := false)
        let prf' ← mkLetFVars #[fvar] prf (usedLetOnly := false) (generalizeNondepLet := false)
        return (res', prf')
    -- 6b. `MonadPersistentLog.log w >>= k`: drop the log completely!
    if mx.isAppOfArity ``MonadPersistentLog.log 4 then
      let w := mx.getAppArgs[3]!
      try
        let p0 ← mkAppM `Veil.Extract.foldMultiExec_log_bind_switch #[w, k, rd, st, l, acc, onS, onF]
        let nextRs := mkApp2 (k.beta #[mkConst ``PUnit.unit]) rd st
        let (res, p1) ← pushFoldMultiExec κ κᵣ σ α β nextRs l acc onS onF
        return (res, ← mkEqTrans p0 p1)
      catch _ =>
        pure ()
    -- 6c. `(if c then t else e) >>= k`
    if mx.isAppOfArity ``ite 5 then
      let iArgs := mx.getAppArgs
      let c := iArgs[1]!
      let dec := iArgs[2]!
      let t := iArgs[3]!
      let e := iArgs[4]!
      let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_ite_bind
        #[none, none, none, none, none, none, none, c, dec, t, e, k, rd, st, l, acc, onS, onF]
      let rsT := mkAppN rs.getAppFn (args.set! 4 t)
      let rsE := mkAppN rs.getAppFn (args.set! 4 e)
      let (resT, prfT) ← pushFoldMultiExec κ κᵣ σ α β rsT l acc onS onF
      let (resE, prfE) ← pushFoldMultiExec κ κᵣ σ α β rsE l acc onS onF
      let accTy ← inferType acc
      let res ← mkAppOptM ``ite #[accTy, c, dec, resT, resE]
      let p1 ← mkAppOptM `Veil.Extract.ite_congr_branches #[accTy, c, dec, none, resT, none, resE, prfT, prfE]
      return (res, ← mkEqTrans p0 p1)
    -- 6d. `(if h : c then t h else e h) >>= k`
    if mx.isAppOfArity ``dite 5 then
      let iArgs := mx.getAppArgs
      let c := iArgs[1]!
      let dec := iArgs[2]!
      let t := iArgs[3]!
      let e := iArgs[4]!
      let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_dite_bind
        #[none, none, none, none, none, none, none, c, dec, t, e, k, rd, st, l, acc, onS, onF]
      let accTy ← inferType acc
      let (resT, prfT) ← withLocalDeclD `h c fun hFV => do
        let rsT := mkAppN rs.getAppFn (args.set! 4 (t.beta #[hFV]))
        let (rT, pT) ← pushFoldMultiExec κ κᵣ σ α β rsT l acc onS onF
        return (← mkLambdaFVars #[hFV] rT, ← mkLambdaFVars #[hFV] pT)
      let (resE, prfE) ← withLocalDeclD `h (mkApp (mkConst ``Not) c) fun hFV => do
        let rsE := mkAppN rs.getAppFn (args.set! 4 (e.beta #[hFV]))
        let (rE, pE) ← pushFoldMultiExec κ κᵣ σ α β rsE l acc onS onF
        return (← mkLambdaFVars #[hFV] rE, ← mkLambdaFVars #[hFV] pE)
      let res ← mkAppOptM ``dite #[accTy, c, dec, resT, resE]
      let p1 ← mkAppOptM `Veil.Extract.dite_congr_branches #[accTy, c, dec, none, resT, none, resE, prfT, prfE]
      return (res, ← mkEqTrans p0 p1)
    -- 6e. `(pure x) >>= k` -> `k x rd st`
    if mx.isAppOfArity ``Pure.pure 4 then
      let x := mx.getAppArgs[3]!
      let p0 ← mkAppM `Veil.Extract.foldMultiExec_pure_bind #[x, k, rd, st, l, acc, onS, onF]
      let nextRs := mkApp2 (k.beta #[x]) rd st
      let (res, p1) ← pushFoldMultiExec κ κᵣ σ α β nextRs l acc onS onF
      return (res, ← mkEqTrans p0 p1)
    -- 6f. `(liftM TsilT.empty) >>= k` -> `acc`
    if mx.isAppOf ``liftM then
      let mArgs := mx.getAppArgs
      if mArgs.size > 0 && mArgs.back!.isAppOf `Veil.Extract.TsilT.empty then
        let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_empty_bind
          #[some κ, some κᵣ, none, some σ, some args[2]!, some α, some β, some k, some rd, some st, some l, some acc, some onS, some onF]
        return (acc, p0)
    -- 6g. `(opMap xs f) >>= k` -> `xs.foldl (fun acc x => foldMultiExec ((f x >>= k) rd st) ...) acc`
    if mx.isAppOfArity ``MonadFlatMap'.opMap 6 then
      let opArgs := mx.getAppArgs
      let τ := opArgs[3]!
      let xs := opArgs[4]!
      let f := opArgs[5]!
      let p0 ← mkAppM `Veil.Extract.foldMultiExec_opMap_bind #[xs, f, k, rd, st, l, acc, onS, onF]
      let accTy ← inferType acc
      let xName := match f with | .lam n _ _ _ => n | _ => `x
      let (g', hFun) ← withLocalDeclD `acc accTy fun accFV =>
        withLocalDeclD xName τ fun xFV => do
          let innerRs := mkAppN rs.getAppFn (args.set! 4 (f.beta #[xFV]))
          let (innerRes, innerPrf) ← pushFoldMultiExec κ κᵣ σ α β innerRs l accFV onS onF
          return (← mkLambdaFVars #[accFV, xFV] innerRes, ← mkLambdaFVars #[accFV, xFV] innerPrf)
      let p1 ← mkAppM `Veil.Extract.foldl_congr_fn #[xs, acc, hFun]
      let p01 ← mkEqTrans p0 p1
      let (finalRes, p2) ← simplifyFoldl xs g' acc
      return (finalRes, ← mkEqTrans p01 p2)
    -- 6h. `(m1 >>= k1) >>= k2` -> `m1 >>= fun x => k1 x >>= k2`
    if mx.isAppOfArity ``Bind.bind 6 then
      let bArgs := mx.getAppArgs
      let m1 := bArgs[4]!
      let k1 := bArgs[5]!
      try
        let p0 ← mkAppM `Veil.Extract.foldMultiExec_bind_assoc #[m1, k1, k, rd, st, l, acc, onS, onF]
        let α1 := bArgs[2]!
        let k12 ← withLocalDeclD `x α1 fun xFV => do
          let inner ← mkAppM ``Bind.bind #[k1.beta #[xFV], k]
          mkLambdaFVars #[xFV] inner
        let nextRs ← mkAppM ``Bind.bind #[m1, k12]
        let nextRs := mkApp2 nextRs rd st
        let (res, p1) ← pushFoldMultiExec κ κᵣ σ α β nextRs l acc onS onF
        return (res, ← mkEqTrans p0 p1)
      catch _ =>
        pure ()
    -- 6i. `getThen k1 >>= k2` -> `let x := getFrom st; (k1 x >>= k2) rd st`
    if mx.isAppOfArity `Veil.Extract.VeilMultiExecM.getThen 8 then
      let gArgs := mx.getAppArgs
      let τ := gArgs[4]!
      let instSub := gArgs[6]!
      let k1 := gArgs[7]!
      let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_getThen_bind
        #[none, none, none, none, some τ, none, none, none, some instSub, some k1, some k, some rd, some st, some l, some acc, some onS, some onF]
      let getVal ← mkAppOptM ``getFrom #[τ, σ, instSub, st]
      let xName := match k1 with | .lam n _ _ _ => n | _ => `x
      return ← withLetDecl xName τ getVal fun xFV => do
        let rs' := mkAppN rs.getAppFn (args.set! 4 (k1.beta #[xFV]))
        let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β rs' l acc onS onF
        let res' ← mkLetFVars #[xFV] res (usedLetOnly := false) (generalizeNondepLet := false)
        let prf' ← mkLetFVars #[xFV] prf (usedLetOnly := false) (generalizeNondepLet := false)
        return (res', ← mkEqTrans p0 prf')
    -- 6j. `readThen k1 >>= k2` -> `let x := readFrom rd; (k1 x >>= k2) rd st`
    if mx.isAppOfArity `Veil.Extract.VeilMultiExecM.readThen 8 then
      let rArgs := mx.getAppArgs
      let ρ := rArgs[2]!
      let ρ' := rArgs[4]!
      let instSub := rArgs[6]!
      let k1 := rArgs[7]!
      let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_readThen_bind
        #[none, none, some ρ, none, some ρ', none, none, none, some instSub, some k1, some k, some rd, some st, some l, some acc, some onS, some onF]
      let readVal ← mkAppOptM ``readFrom #[ρ', ρ, instSub, rd]
      let xName := match k1 with | .lam n _ _ _ => n | _ => `x
      return ← withLetDecl xName ρ' readVal fun xFV => do
        let rs' := mkAppN rs.getAppFn (args.set! 4 (k1.beta #[xFV]))
        let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β rs' l acc onS onF
        let res' ← mkLetFVars #[xFV] res (usedLetOnly := false) (generalizeNondepLet := false)
        let prf' ← mkLetFVars #[xFV] prf (usedLetOnly := false) (generalizeNondepLet := false)
        return (res', ← mkEqTrans p0 prf')
    -- 6k. `modifyGetThen f k1 >>= k2` when `f = fun s => (a, s')`
    if mx.isAppOfArity `Veil.Extract.VeilMultiExecM.modifyGetThen 10 then
      let mArgs := mx.getAppArgs
      let τ := mArgs[4]!
      let instSub := mArgs[7]!
      let f := mArgs[8]!
      let k1 := mArgs[9]!
      if let .lam sName _ fBody _ := f then
        if fBody.isAppOfArity ``Prod.mk 4 then
          let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_modifyGetThen_bind
            #[none, none, none, none, some τ, none, none, none, none, some instSub, some f, some k1, some k, some rd, some st, some l, some acc, some onS, some onF]
          let getVal ← mkAppOptM ``getFrom #[τ, σ, instSub, st]
          return ← withLetDecl sName τ getVal fun sFV => do
            let prodExpr := fBody.instantiate1 sFV
            let pArgs := prodExpr.getAppArgs
            let aVal := pArgs[2]!
            let x'Val := pArgs[3]!
            let newSt ← mkAppOptM ``setIn #[τ, σ, instSub, x'Val, st]
            withLetDecl `st' σ newSt fun st'FV => do
              let rs' := mkAppN rs.getAppFn ((args.set! 4 (k1.beta #[aVal])).set! 7 st'FV)
              let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β rs' l acc onS onF
              let res' ← mkLetFVars #[sFV, st'FV] res (usedLetOnly := false) (generalizeNondepLet := false)
              let prf' ← mkLetFVars #[sFV, st'FV] prf (usedLetOnly := false) (generalizeNondepLet := false)
              return (res', ← mkEqTrans p0 prf')
    -- 6l. `MonadFlatMapGo.go (modifyGet f) >>= k2` when `f = fun s => (a, s')`
    if mx.isAppOfArity ``MonadFlatMapGo.go 5 then
      let inner := mx.getAppArgs[4]!.headBeta
      if inner.isAppOfArity ``MonadState.modifyGet 5 then
        let mgArgs := inner.getAppArgs
        let f := mgArgs[4]!
        if let .lam sName sTy fBody _ := f then
          if fBody.isAppOfArity ``Prod.mk 4 then
            if let .some instSub ← trySynthInstance (← mkAppM ``IsSubStateOf #[sTy, σ]) then
              let getVal ← mkAppOptM ``getFrom #[sTy, σ, instSub, st]
              return ← withLetDecl sName sTy getVal fun sFV => do
                let prodExpr := fBody.instantiate1 sFV
                let pArgs := prodExpr.getAppArgs
                let aVal := pArgs[2]!
                let x'Val := pArgs[3]!
                let newSt ← mkAppOptM ``setIn #[sTy, σ, instSub, x'Val, st]
                withLetDecl `st' σ newSt fun st'FV => do
                  let nextRs := mkApp2 (k.beta #[aVal]) rd st'FV
                  let (res, prf) ← pushFoldMultiExec κ κᵣ σ α β nextRs l acc onS onF
                  let res' ← mkLetFVars #[sFV, st'FV] res (usedLetOnly := false) (generalizeNondepLet := false)
                  let prf' ← mkLetFVars #[sFV, st'FV] prf (usedLetOnly := false) (generalizeNondepLet := false)
                  return (res', prf')
  -- 7. Top-level `ite` / `dite` (bare or applied to `rd st`)
  if rs.isAppOfArity ``ite 5 then
    let iArgs := rs.getAppArgs
    let c := iArgs[1]!
    let dec := iArgs[2]!
    let t := iArgs[3]!
    let e := iArgs[4]!
    let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_ite
      #[none, none, none, none, none, c, dec, t, e, l, acc, onS, onF]
    let (resT, prfT) ← pushFoldMultiExec κ κᵣ σ α β t l acc onS onF
    let (resE, prfE) ← pushFoldMultiExec κ κᵣ σ α β e l acc onS onF
    let accTy ← inferType acc
    let res ← mkAppOptM ``ite #[accTy, c, dec, resT, resE]
    let p1 ← mkAppOptM `Veil.Extract.ite_congr_branches #[accTy, c, dec, none, resT, none, resE, prfT, prfE]
    return (res, ← mkEqTrans p0 p1)
  if rs.isAppOfArity ``ite 7 then
    let iArgs := rs.getAppArgs
    let c := iArgs[1]!
    let dec := iArgs[2]!
    let t := iArgs[3]!
    let e := iArgs[4]!
    let rd := iArgs[5]!
    let st := iArgs[6]!
    let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_ite_app
      #[none, none, none, none, none, none, c, dec, t, e, rd, st, l, acc, onS, onF]
    let (resT, prfT) ← pushFoldMultiExec κ κᵣ σ α β (mkApp2 t rd st) l acc onS onF
    let (resE, prfE) ← pushFoldMultiExec κ κᵣ σ α β (mkApp2 e rd st) l acc onS onF
    let accTy ← inferType acc
    let res ← mkAppOptM ``ite #[accTy, c, dec, resT, resE]
    let p1 ← mkAppOptM `Veil.Extract.ite_congr_branches #[accTy, c, dec, none, resT, none, resE, prfT, prfE]
    return (res, ← mkEqTrans p0 p1)
  if rs.isAppOfArity ``dite 5 then
    let iArgs := rs.getAppArgs
    let c := iArgs[1]!
    let dec := iArgs[2]!
    let t := iArgs[3]!
    let e := iArgs[4]!
    let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_dite
      #[none, none, none, none, none, c, dec, t, e, l, acc, onS, onF]
    let accTy ← inferType acc
    let (resT, prfT) ← withLocalDeclD `h c fun hFV => do
      let (rT, pT) ← pushFoldMultiExec κ κᵣ σ α β (t.beta #[hFV]) l acc onS onF
      return (← mkLambdaFVars #[hFV] rT, ← mkLambdaFVars #[hFV] pT)
    let (resE, prfE) ← withLocalDeclD `h (mkApp (mkConst ``Not) c) fun hFV => do
      let (rE, pE) ← pushFoldMultiExec κ κᵣ σ α β (e.beta #[hFV]) l acc onS onF
      return (← mkLambdaFVars #[hFV] rE, ← mkLambdaFVars #[hFV] pE)
    let res ← mkAppOptM ``dite #[accTy, c, dec, resT, resE]
    let p1 ← mkAppOptM `Veil.Extract.dite_congr_branches #[accTy, c, dec, none, resT, none, resE, prfT, prfE]
    return (res, ← mkEqTrans p0 p1)
  if rs.isAppOfArity ``dite 7 then
    let iArgs := rs.getAppArgs
    let c := iArgs[1]!
    let dec := iArgs[2]!
    let t := iArgs[3]!
    let e := iArgs[4]!
    let rd := iArgs[5]!
    let st := iArgs[6]!
    let p0 ← mkAppOptM `Veil.Extract.foldMultiExec_dite_app
      #[none, none, none, none, none, none, c, dec, t, e, rd, st, l, acc, onS, onF]
    let accTy ← inferType acc
    let (resT, prfT) ← withLocalDeclD `h c fun hFV => do
      let (rT, pT) ← pushFoldMultiExec κ κᵣ σ α β (mkApp2 (t.beta #[hFV]) rd st) l acc onS onF
      return (← mkLambdaFVars #[hFV] rT, ← mkLambdaFVars #[hFV] pT)
    let (resE, prfE) ← withLocalDeclD `h (mkApp (mkConst ``Not) c) fun hFV => do
      let (rE, pE) ← pushFoldMultiExec κ κᵣ σ α β (mkApp2 (e.beta #[hFV]) rd st) l acc onS onF
      return (← mkLambdaFVars #[hFV] rE, ← mkLambdaFVars #[hFV] pE)
    let res ← mkAppOptM ``dite #[accTy, c, dec, resT, resE]
    let p1 ← mkAppOptM `Veil.Extract.dite_congr_branches #[accTy, c, dec, none, resT, none, resE, prfT, prfE]
    return (res, ← mkEqTrans p0 p1)
  -- 8. Empty result
  if rs.isAppOfArity ``List.nil 1 then
    return (acc, ← mkEqRefl acc)
  if rs.getAppFn.isConstOf ``liftM && rs.getAppArgs.size >= 2 then
    let mArgs := rs.getAppArgs
    -- `(liftM TsilT.empty) rd st`
    if mArgs.any (·.isAppOf `Veil.Extract.TsilT.empty) then
      return (acc, ← mkEqRefl acc)
  -- Base case: keep `foldMultiExec rs l acc onS onF` (deforested by LCNF for 0/1 results)
  let orig := mkFold rs acc
  return (orig, ← mkEqRefl orig)

def streamFoldMultiExec (e : Expr) : MetaM (Expr × Expr) := do
  if e.isAppOfArity `Veil.Extract.foldMultiExec 10 then
    let args := e.getAppArgs
    pushFoldMultiExec args[0]! args[1]! args[2]! args[3]! args[4]!
      args[5]! args[6]! args[7]! args[8]! args[9]!
  else
    return (e, ← mkEqRefl e)

scoped elab "veil_stream_fold% " t:term : term => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let (streamed, _) ← streamFoldMultiExec e
  return streamed

open Tactic in
/-- Close a goal of the form `<act>.ext.fold ... = foldMultiExec (<act>.ext.extracted ... rd st) ...`
by replaying `streamFoldMultiExec` on the delta-unfolded RHS and using its kernel proof. -/
scoped elab "veil_stream_fold_eq" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.eq? | throwError "veil_stream_fold_eq: expected equality goal, got {target}"
  if ← isDefEq lhs rhs then
    goal.assign (← mkEqRefl lhs)
    return
  unless rhs.isAppOfArity `Veil.Extract.foldMultiExec 10 do
    throwError "veil_stream_fold_eq: expected `foldMultiExec` on RHS, got {rhs}"
  let rArgs := rhs.getAppArgs
  let rs := rArgs[5]!
  -- Unfold `NextAct.extracted` (if present), reduce `Label.casesOn`, then delta-unfold `<act>.ext.extracted`
  let rsUnfolded ← withoutExporting do
    let rs1 := match ← delta? rs with | some e => e.headBeta | none => rs
    let rs2 ← whnfCore rs1
    let rs3 := match ← delta? rs2 with | some e => e.headBeta | none => rs2
    pure rs3
  let rhsUnfolded := mkAppN rhs.getAppFn (rArgs.set! 5 rsUnfolded)
  let (_, prf) ← streamFoldMultiExec rhsUnfolded
  goal.assign (← mkEqSymm prf)

/-- Generate a per-action streaming fold definition (`<act>.ext.fold`) that pushes
`foldMultiExec` inside `delta% <act>.ext.extracted`, turning nondeterministic picks
into direct `List.foldl`/`Array.foldl` loops, eliminating pick logging, and turning
`veil_let` into plain `let` bindings. -/
def specializeAndExtractExternalActionFolds (mod : Module) (extractedActions : Array SpecializedTerm) :
    CommandElabM (Array SpecializedTerm) := do
  let labelT ← mod.labelTypeStx
  (mod.actions.zip extractedActions).mapM fun (a, extracted) => do
    let pi := a.info
    let extName := toExtName pi.name
    let extExtractedName := toExtractedName extName
    let extFoldName := toFoldName extName
    let (baseParams, extraParams, actualParams) ← mod.declarationSplitParams pi.name (.procedure pi)
    let call ← extracted.callSyntax (mkIdent extExtractedName)
    let αIdent := mkVeilImplementationDetailIdent `α
    let βIdent := mkVeilImplementationDetailIdent `β
    let rdIdent := mkVeilImplementationDetailIdent `rd
    let stIdent := mkVeilImplementationDetailIdent `st
    let lIdent := mkVeilImplementationDetailIdent `l
    let accIdent := mkVeilImplementationDetailIdent `acc
    let onSIdent := mkVeilImplementationDetailIdent `onS
    let onFIdent := mkVeilImplementationDetailIdent `onF
    let foldBody ← `(fun {$αIdent $βIdent : Type}
      ($rdIdent : @& $environmentTheory) ($stIdent : @& $environmentState)
      ($lIdent : @& $labelT) ($accIdent : $(mkIdent `Veil.Extract.FoldAcc) $αIdent $βIdent)
      ($onSIdent : @& ($(mkIdent ``Nat) → $αIdent → $labelT → $environmentState → $αIdent))
      ($onFIdent : @& ($βIdent → $(mkIdent ``Veil.FailedTransition) $labelT $(mkIdent ``Int) $environmentState → $βIdent)) =>
      veil_stream_fold% ($(mkIdent `Veil.Extract.foldMultiExec) (delta% ($call $rdIdent $stIdent)) $lIdent $accIdent $onSIdent $onFIdent))
    let defBody ← buildingTermWithDefaultχSpecialized baseParams (extraParams ++ actualParams) injectedBinders foldBody mod
    elabVeilCommand <| ← `(command| @[specialize] def $(mkIdent extFoldName):ident := $(defBody.body):term)
    return defBody

/-- Assemble `NextAct.fold` dispatching a borrowed `Label` to each per-action `.ext.fold`. -/
def specializeAndExtractActionFolds (mod : Module) (foldedActions : Array SpecializedTerm) : CommandElabM Unit := do
  let lIdent := mkVeilImplementationDetailIdent `l
  let αIdent := mkVeilImplementationDetailIdent `α
  let βIdent := mkVeilImplementationDetailIdent `β
  let rdIdent := mkVeilImplementationDetailIdent `rd
  let stIdent := mkVeilImplementationDetailIdent `st
  let accIdent := mkVeilImplementationDetailIdent `acc
  let onSIdent := mkVeilImplementationDetailIdent `onS
  let onFIdent := mkVeilImplementationDetailIdent `onF
  let labelT ← mod.labelTypeStx
  let alts ← (mod.actions.zip foldedActions).mapM fun (a, folded) => do
    let pi := a.info
    let (_, actualParams) ← mod.declarationAllParams pi.name (.procedure pi)
    let call ← folded.callSyntax (mkIdent (toFoldName (toExtName pi.name)))
    let args ← actualParams.mapM (·.arg)
    let body ← `($call $rdIdent $stIdent $lIdent $accIdent $onSIdent $onFIdent)
    mkFunSyntax args body
  let finalBody ← do
    let resTy ← `(term| $(mkIdent `Veil.Extract.FoldAcc) $αIdent $βIdent)
    `(fun {$αIdent $βIdent : Type} ($lIdent : @& $labelT)
        ($rdIdent : @& $environmentTheory) ($stIdent : @& $environmentState)
        ($accIdent : $(mkIdent `Veil.Extract.FoldAcc) $αIdent $βIdent)
        ($onSIdent : @& ($(mkIdent ``Nat) → $αIdent → $labelT → $environmentState → $αIdent))
        ($onFIdent : @& ($βIdent → $(mkIdent ``Veil.FailedTransition) $labelT $(mkIdent ``Int) $environmentState → $βIdent)) =>
      (($lIdent.$(mkIdent `casesOn) $alts*) : $resTy))
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let (baseParams, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition .actionLike actionNames)
  let defBody ← buildingTermWithDefaultχSpecialized baseParams extraParams injectedBinders finalBody mod
  let foldName := toFoldName assembledNextActName
  elabVeilCommand <| ← `(command| @[inline, specialize] def $(mkIdent foldName):ident := $(defBody.body):term)

def specializeAndExtract (cfg : ExecutableConfig) : CommandElabM Unit := do
  let mod ← getCurrentModule
  specializeAndExtractInitializer injectedBinders extraDsimpsForSpecialize κ useWeak mod
  specializeAndExtractInternalMode injectedBinders extraDsimpsForSpecialize κ useWeak mod
  let extractedActions ← specializeAndExtractExternalActions injectedBinders extraDsimpsForSpecialize κ useWeak mod
    (borrowArgs := cfg.borrowArgs)
  specializeAndExtractActions injectedBinders κ mod extractedActions
  let foldedActions ← specializeAndExtractExternalActionFolds injectedBinders mod extractedActions
  specializeAndExtractActionFolds injectedBinders mod foldedActions

-- The options go before `log_entry_being`: after its `term`, `(borrowArgs := false)` would parse
-- as a named argument of that term.
syntax (name := specializeAndExtractCmdStx) "#extract" ("!")? Parser.Tactic.optConfig "log_entry_being" term
  ("dsimp_with " "[" ident,* "]")? (injectBindersStx)? : command

elab_rules : command
  | `(#extract $[!%$notUseWeakSign]? $cfg log_entry_being $logelem:term $[dsimp_with [$[$extraDsimps:ident],*]]? $[injection_begin $injectedBinders:bracketedBinder* injection_end]?) => do
    let extraDsimps := extraDsimps.getD #[]
    let injectedBinders := injectedBinders.getD #[]
    specializeAndExtract injectedBinders extraDsimps logelem notUseWeakSign.isNone (← elabExecutableConfig cfg)

private def bindersToInjectForExecution [AddMessageContext m] [MonadOptions m] [MonadTrace m] [MonadEnv m]
    (mod : Veil.Module) : m (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) := do
  let repConfigs ← resolveConcreteRepConfigs mod._concreteRepConfig
  /- NOTE: Assume `Display` of every sort, as `Repr` is, for the pick log (`Choice`). Extraction works on
      the generic module, where a sort is still a parameter: without this binder, `Display` of a
      sort would resolve to `displayOfRepr` here, and a picked value would show by its `Repr`, e.g.
      `Std.ExtTreeSet.ofList [0, 1]` instead of `{0, 1}`. But `Repr` is still needed: a tuple, an
      `Option` or a `@[veil_decl]` type of sorts shows by its `Repr`, which uses the `Repr` of the
      sorts; without that binder, `reprOfUnrepresentable` would fill it in silently, e.g.
      `(<unrepresentable>, some <unrepresentable>)`. -/
  let binders ← mod.assumeInstArgsWithConcreteRepConfig mod.mutableComponents repConfigs
    ConcreteRepConfig.domainLawfulFieldRepInstances ConcreteRepConfig.codomainLawfulFieldRepInstances
    #[``Repr, ``Display, ``Enumeration] #[``Inhabited, ``DecidableEq] false
  -- Whether picks are logged is up to the caller: the model checker searches with the log off,
  -- and recovers traces with it on
  return binders.push (← `(bracketedBinder| [$(mkCIdent ``LogSwitch)]))

def runGenExtractCommand (mod : Veil.Module) (cfg : ExecutableConfig := {}) : CommandElabM Unit := do
  let binders ← bindersToInjectForExecution mod
  let cfgStx ← `(Lean.Parser.Tactic.optConfig|
    ($(mkIdent `borrowArgs):ident := $(mkIdent (if cfg.borrowArgs then ``true else ``false))))
  let execListCmd ← `(command |
    attribute [local dsimpFieldRepresentationGet, local dsimpFieldRepresentationSet] $instEnumerationForIteratedProd in
    #extract! $cfgStx log_entry_being $(mkIdent ``Veil.Choice)
    injection_begin
      $[$binders]*
    injection_end)
  elabVeilCommand execListCmd

end Extraction
end FrontendExtraction

@[expose] section RuntimeExtraction

section VeilSpecificExtractionUtils

open MultiExtractor

instance (priority := high) instCandidatesOfEnumeration {α : Type u} {p : α → Prop} [Veil.Enumeration α] [DecidablePred p] : MultiExtractor.Candidates p where
  find := fun _ => Veil.Enumeration.allValues |>.filter p
  find_iff := by simp ; grind

instance (priority := high + 100) instCandidatesOfEnumerationSubtype {α : Type u} {p : α → Prop} [inst : Veil.Enumeration {a : α // p a }] : MultiExtractor.Candidates p where
  find := fun _ => inst.allValues.unattach
  find_iff := by simp ; grind

instance (priority := high + 200) instCandidatesTrue {α : Type u} [Veil.Enumeration α] : MultiExtractor.Candidates (fun (_ : α) => True) where
  find := fun _ => Veil.Enumeration.allValues
  find_iff := by simp ; grind

instance (priority := high + 250) instCandidatesEqWithoutSubst {α : Type u} (a : α) :
    MultiExtractor.Candidates (fun x => Veil.eqWithoutSubst x a) where
  find := fun _ => [a]
  find_iff := by intro x; simp [Veil.eqWithoutSubst]

instance (priority := high) {α : Type u} (a : α) : Veil.Enumeration {x : α // Veil.eqWithoutSubst x a} where
  allValues := [⟨a, rfl⟩]
  complete := by rintro ⟨x, h⟩ ; simp [Veil.eqWithoutSubst] at h ; simp [h]

set_option checkBinderAnnotations false in
/-- Picks are logged as `Choice`s: each candidate as its `Display` shows it, under the name of what
the pick is bound to. Under a `LogSwitch`, the `Display` is computed only when the switch is on. -/
instance {p : α → Prop} [inst : c p] [Display α] : ExtCandidates c Choice p where
  core := inst
  rep a := { value := Display.display a }

instance : NamedRep Choice where
  withName n ch := { ch with name := some n }

/- The rules below take the log instance as a parameter, as Loom's do, rather than fixing the one
   found here: extraction for the model checker uses the one under a `LogSwitch` (`Definitions.lean`),
   and Loom's lifted instance applies only where there is no switch. They also take the type of log
   entries, which is `Choice` for Veil's actions (`runGenExtractCommand`). -/

section

variable {κ ρ σ : Type} [inst4 : MonadPersistentLog κ (VeilMultiExecM κ Int ρ σ)]

def ConstrainedExtractResult.pickSuchThat_VeilM (p : τ → Prop) [∀ x, Decidable (p x)] {name : Option String} [instec : ExtCandidates Candidates κ p] [NamedRep κ] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ Int ρ σ)
  (findOfCandidates _) (VeilM.pickSuchThat τ p name) := ConstrainedExtractResult.pickList _ _ _ _ p (instec := instec)

def ConstrainedExtractResult.assume_VeilM {m} (p : Prop) [decp : Decidable p] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ Int ρ σ)
  (findOfCandidates _) (@VeilM.assume m ρ σ p decp) := ConstrainedExtractResult.assume _ _ _ _ p (decp := decp)

def ConstrainedExtractResult.require_VeilM {m ex} (p : Prop) [decp : Decidable p] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ Int ρ σ)
  (findOfCandidates _) (@VeilM.require m ρ σ p decp ex) :=
  match m with
  | .external => ConstrainedExtractResult.assume_VeilM p (decp := decp)
  | .internal => ConstrainedExtractResult.liftM _ _ _ _ (@VeilExecM.assert m ρ σ p decp ex)

def ConstrainedExtractResult.pickSubtype_VeilM (p : τ → Prop) [∀ x, Decidable (p x)]
    {name : Option String} [instec : ExtCandidates Candidates κ p] [NamedRep κ] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ Int ρ σ)
  (findOfCandidates _) (VeilM.pickSubtype τ p name) :=
  ConstrainedExtractResult.pickSubtype _ _ _ p (instec := instec.named name)

def ConstrainedExtractResult.assumeSubtype_VeilM {m} (p : Prop) [decp : Decidable p] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ Int ρ σ)
  (findOfCandidates _) (@VeilM.assumeSubtype m ρ σ p decp) :=
  ConstrainedExtractResult.assumeSubtype _ _ _ _ p (decp := decp)

def ConstrainedExtractResult.requireSubtype_VeilM {m ex} (p : Prop) [decp : Decidable p] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ Int ρ σ)
  (findOfCandidates _) (@VeilM.requireSubtype m ρ σ p decp ex) :=
  match m with
  | .external => ConstrainedExtractResult.assumeSubtype_VeilM p (decp := decp)
  | .internal => ConstrainedExtractResult.liftM _ _ _ _ (@VeilExecM.assertSubtype m ρ σ p decp ex)

end

/-- The computation without results: the empty choice. -/
@[inline]
def TsilT.empty {m : Type u → Type v} {α : Type u} : TsilT m α := []

/-- The failure branch of `assume` and `require` as extraction produces it
(`ConstrainedExtractResult.assume`) is the empty `TsilT` computation, lifted. If it's in the form
`MonadFlatMap'.op []`, the compiler cannot see that the branch has no results, since `op`
maps over the list at every layer of the monad; so the bind that follows, together with the
rest of the action, stays compiled into the most common path of the model checker. -/
@[multiExtractSimp] theorem VeilMultiExecM.op_nil :
    (MonadFlatMap'.op ([] : List (VeilMultiExecM κ ε ρ σ α)) : VeilMultiExecM κ ε ρ σ α)
      = liftM (TsilT.empty : TsilT (PeDivM (List κ)) α) := rfl

/-! ### Pre-simplified continuation-facing primitives

Extraction leaves an action as a chain of `bind`s in `VeilMultiExecM`, one per statement. For the
deterministic ones (`get`, `read`, `modifyGet`, `pure`, a pick candidate's `log; pure`), the rules
below rewrite the `bind` into a definitionally equal form that applies the continuation directly,
e.g. `go get >>= k` into `getThen k`. They are `rfl` thanks to the `LogMonoid.isEmpty` fast path
in Loom's `bind`.

The compiler does not get there by itself: `cse` runs before `simp` and merges all the
`MonadFlatMapGo.go … get` of an action into one local function, which is never inlined (used
several times, larger than `compiler.small`), so every read, used or not, costs a closure call,
five allocations and `match`es on the result list, log, `DivM` and `Except`. Hence one rule per
primitive: the generic `go x >>= k = fun r s => match x r s with …` is `rfl` too, but keeps `x`
for `cse` to share.

`getThen` and the like are not unfolded in the term: `simp` would beta-reduce the over-applied `k`
with `betaRev (useZeta := true)`, inlining a `let`-bound join point at its head once per jump, the
growth `ConstrainedExtractResult.joinPoint` exists to prevent. The compiler unfolds them in ANF,
where beta does not duplicate.

The `IsSubStateOf` and `IsSubReaderOf` assumptions are those of the actions themselves: their
`get`, `read` and `modifyGet` are elaborated through Veil's sub-state and sub-reader instances
(`SubState.lean`), `dsimp` matches the left-hand sides syntactically, and `getFrom`, `setIn` and
`readFrom` come from the same classes. `VeilExecM` fixes its exception type to `Int`, so the
`go` rules do too. -/

section PreSimplifiedContinuationFacingPrimitives

namespace VeilMultiExecM

variable {κ ε ρ σ τ ρ' α β : Type} {mode : Mode}

/-- `go get >>= k`, run directly: the continuation receives the current sub-state. -/
@[always_inline, inline]
def getThen [IsSubStateOf τ σ] (k : τ → VeilMultiExecM κ ε ρ σ α) :
    VeilMultiExecM κ ε ρ σ α :=
  fun r s => k (getFrom s) r s

/-- `go read >>= k`, run directly: the continuation receives the theory. -/
@[always_inline, inline]
def readThen [IsSubReaderOf ρ' ρ] (k : ρ' → VeilMultiExecM κ ε ρ σ α) :
    VeilMultiExecM κ ε ρ σ α :=
  fun r s => k (readFrom r) r s

/-- `go (modifyGet f) >>= k`, run directly: the continuation runs on the updated state. -/
@[always_inline, inline]
def modifyGetThen [IsSubStateOf τ σ] (f : τ → β × τ)
    (k : β → VeilMultiExecM κ ε ρ σ α) : VeilMultiExecM κ ε ρ σ α :=
  fun r s => match f (getFrom s) with
    | (a, x') => k a r (setIn x' s)

@[multiExtractSimp] theorem go_get_bind [IsSubStateOf τ σ]
    (k : τ → VeilMultiExecM κ Int ρ σ α) :
    (MonadFlatMapGo.go (m := VeilExecM mode ρ σ) (n := VeilMultiExecM κ Int ρ σ)
        (MonadStateOf.get : VeilExecM mode ρ σ τ) >>= k)
      = getThen k := rfl

@[multiExtractSimp] theorem go_read_bind [IsSubReaderOf ρ' ρ]
    (k : ρ' → VeilMultiExecM κ Int ρ σ α) :
    (MonadFlatMapGo.go (m := VeilExecM mode ρ σ) (n := VeilMultiExecM κ Int ρ σ)
        (MonadReader.read : VeilExecM mode ρ σ ρ') >>= k)
      = readThen k := rfl

@[multiExtractSimp] theorem go_modifyGet_bind [IsSubStateOf τ σ]
    (f : τ → β × τ) (k : β → VeilMultiExecM κ Int ρ σ α) :
    (MonadFlatMapGo.go (m := VeilExecM mode ρ σ) (n := VeilMultiExecM κ Int ρ σ)
        (MonadState.modifyGet f : VeilExecM mode ρ σ β) >>= k)
      = modifyGetThen f k := rfl

/-- A state read whose result is unused (the frontend reopens the state after every statement)
is no read at all. The pattern `fun _ => k` only unifies with a continuation that does not
depend on its binder. -/
@[multiExtractSimp] theorem getThen_const [IsSubStateOf τ σ]
    (k : VeilMultiExecM κ ε ρ σ α) : getThen (τ := τ) (fun _ => k) = k := rfl

@[multiExtractSimp] theorem readThen_const [IsSubReaderOf ρ' ρ]
    (k : VeilMultiExecM κ ε ρ σ α) : readThen (ρ' := ρ') (fun _ => k) = k := rfl

theorem getThen_bind [IsSubStateOf τ σ]
    (k1 : τ → VeilMultiExecM κ ε ρ σ β) (k2 : β → VeilMultiExecM κ ε ρ σ α) :
    (getThen k1 >>= k2) = getThen (fun x => k1 x >>= k2) := rfl

theorem readThen_bind [IsSubReaderOf ρ' ρ]
    (k1 : ρ' → VeilMultiExecM κ ε ρ σ β) (k2 : β → VeilMultiExecM κ ε ρ σ α) :
    (readThen k1 >>= k2) = readThen (fun x => k1 x >>= k2) := rfl

theorem modifyGetThen_bind [IsSubStateOf τ σ] (f : τ → β × τ)
    (k1 : β → VeilMultiExecM κ ε ρ σ γ) (k2 : γ → VeilMultiExecM κ ε ρ σ α) :
    (modifyGetThen f k1 >>= k2) = modifyGetThen f (fun x => k1 x >>= k2) := rfl

-- Using `let` to avoid duplicating the expression in `k`
@[multiExtractSimp] theorem pure_bind (x : β) (k : β → VeilMultiExecM κ ε ρ σ α) :
    ((pure x : VeilMultiExecM κ ε ρ σ β) >>= k) = (let y := x ; k y) := rfl

/-- A pick's per-candidate computation: log the candidate, then return it.

Only for Loom's log instance, which always logs. Under a `LogSwitch` the log is
`if sw.enabled then [w] else []`: whether it is empty depends on the switch, which is unknown
here, so the `bind` does not reduce and there is no `rfl` form. The `bind` then stays in the
extracted term, and the compiler inlines it: what it compiles to is the result above with the
switch tested at run time, `[(if sw.enabled then [w] else [], DivM.res (Except.ok x, s))]`, with
`w` only computed when the switch is on. -/
@[multiExtractSimp] theorem log_bind_pure (w : κ) (x : β) :
    ((MonadPersistentLog.log w : VeilMultiExecM κ ε ρ σ PUnit) >>= fun _ => pure x)
      = fun _ s => [([w], DivM.res (Except.ok x, s))] := rfl

end VeilMultiExecM

end PreSimplifiedContinuationFacingPrimitives

/-! ### Binds of picks and the trailing `pure ()`

Two binds survive the rewrites above, because their left-hand side has no statically known
results: a pick followed by its continuation, and the `pure ()` that `VeilM.returnUnit` puts
after every action. Loom's generic rule would extract a pick as `MonadFlatMap'.op` over one
computation per candidate, and the `bind` after it would collect their results into a list,
then take it apart again with a runtime `match` on its length; the trailing bind would then run
over the whole action's results once more. Loom's rules for these two shapes avoid both:

- A pick followed by `f` (`ConstrainedExtractResult.pickList_bind`, `pick_bind`) becomes
  `MonadFlatMap'.opMap candidates fun x => log (rep x) >>= fun _ => f' x`. On `VeilMultiExecM`,
  `opMap` passes the theory and the state down to `TsilT`, where it is one `List.flatMap` over
  the candidates, and each candidate's `bind` compiles to prefixing its log entry to the
  results of `f' x` (of which there are none, most often, when a `require` fails), or to nothing
  when the log is off (`LogSwitch`).
- `act >>= fun _ => pure ()` becomes `act'` itself (`bind_pure_unit`).

They are registered with a high priority (below), so that `extract_list_use_extracted` tries
them before the generic `bind`, which matches the same goals. -/

section PicksAndTrailingPure

variable {κ ρ σ τ β : Type} {mode : Mode} [inst4 : MonadPersistentLog κ (VeilMultiExecM κ Int ρ σ)]

open MultiExtractor

/-- `ConstrainedExtractResult.pickList_bind` for `VeilM.pickSuchThat`, which the discrimination
tree does not see through (see `pickSuchThat_VeilM`). -/
def ConstrainedExtractResult.pickSuchThat_bind_VeilM (p : τ → Prop) [∀ x, Decidable (p x)]
    {name : Option String}
    [instec : ExtCandidates Candidates κ p] [NamedRep κ] {f : τ → VeilM mode ρ σ β}
    (hf : ∀ x, ConstrainedExtractResult κ (VeilExecM mode ρ σ)
      (VeilMultiExecM κ Int ρ σ) (findOfCandidates _) (f x)) :
    ConstrainedExtractResult κ (VeilExecM mode ρ σ) (VeilMultiExecM κ Int ρ σ)
      (findOfCandidates _) (VeilM.pickSuchThat τ p name >>= f) :=
  ConstrainedExtractResult.pickList_bind _ _ _ _ p (instec := instec) hf

/-- `ConstrainedExtractResult.pickSubtype_bind` for `VeilM.pickSubtype`, which the discrimination
tree does not see through either. -/
def ConstrainedExtractResult.pickSubtype_bind_VeilM (p : τ → Prop) [∀ x, Decidable (p x)]
    {name : Option String} [instec : ExtCandidates Candidates κ p] [NamedRep κ]
    {f : {x // p x} → VeilM mode ρ σ β}
    (hf : ∀ x, ConstrainedExtractResult κ (VeilExecM mode ρ σ)
      (VeilMultiExecM κ Int ρ σ) (findOfCandidates _) (f x)) :
    ConstrainedExtractResult κ (VeilExecM mode ρ σ) (VeilMultiExecM κ Int ρ σ)
      (findOfCandidates _) (VeilM.pickSubtype τ p name >>= f) :=
  ConstrainedExtractResult.pickSubtype_bind _ _ _ p (instec := instec.named name) hf

end PicksAndTrailingPure

end VeilSpecificExtractionUtils

open MultiExtractor in
attribute [multiextracted] ConstrainedExtractResult.pure
  ConstrainedExtractResult.bind
  ConstrainedExtractResult.filterAuxM
  ConstrainedExtractResult.pick
  -- ConstrainedExtractResult.assume  -- This will be handled with a tactic
  -- ConstrainedExtractResult.pickList
  ConstrainedExtractResult.liftM ConstrainedExtractResult.ite
  ConstrainedExtractResult.pickSuchThat_VeilM
  ConstrainedExtractResult.assume_VeilM
  ConstrainedExtractResult.require_VeilM
  ConstrainedExtractResult.dite
  ConstrainedExtractResult.pickSubtype_VeilM
  ConstrainedExtractResult.assumeSubtype_VeilM
  ConstrainedExtractResult.requireSubtype_VeilM

open MultiExtractor in
/- These match goals that `ConstrainedExtractResult.bind` matches too, and must be tried first.
   The key of `bind_pure_unit` has the continuation as a lambda, which the discrimination tree
   does not index, so it is tried (and fails to unify) on the other binds of `PUnit` as well. -/
attribute [multiextracted high] ConstrainedExtractResult.bind_pure
  ConstrainedExtractResult.bind_pure_unit
  ConstrainedExtractResult.pick_bind
  ConstrainedExtractResult.pickSuchThat_bind_VeilM
  ConstrainedExtractResult.pickSubtype_bind_VeilM

open MultiExtractor in
attribute [multiExtractSimp]
  /- Run after the operand has been simplified, and only in extraction's simpset.
     `dsimproc_decl` itself does not register this with ordinary `dsimp`. -/
  simpExtractedValueLet

open MultiExtractor in
attribute [multiExtractSimp ↓] ConstrainedExtractResult.pure
  ConstrainedExtractResult.bind ConstrainedExtractResult.assume
  ConstrainedExtractResult.filterAuxM
  ConstrainedExtractResult.pick
  -- findOfCandidates Candidates.find ExtCandidates.rep ExtCandidates.core
  -- instEnumerationEqWithoutSubst
  ConstrainedExtractResult.pickList ConstrainedExtractResult.liftM ConstrainedExtractResult.ite
  ConstrainedExtractResult.val
  ConstrainedExtractResult.pickSuchThat_VeilM
  ConstrainedExtractResult.assume_VeilM
  ConstrainedExtractResult.require_VeilM
  ConstrainedExtractResult.pickList_bind ConstrainedExtractResult.pick_bind
  ConstrainedExtractResult.pickSuchThat_bind_VeilM
  ConstrainedExtractResult.bind_pure ConstrainedExtractResult.bind_pure_unit
  ConstrainedExtractResult.dite
  ConstrainedExtractResult.pickSubtype ConstrainedExtractResult.assumeSubtype
  ConstrainedExtractResult.pickSubtype_VeilM
  ConstrainedExtractResult.assumeSubtype_VeilM
  ConstrainedExtractResult.requireSubtype_VeilM
  ConstrainedExtractResult.pickSubtype_bind ConstrainedExtractResult.pickSubtype_bind_VeilM
  /- `change` wraps the new extraction goal in `id` as a type checkpoint. Expose
     its let-bound result so the projection simproc can remove the certificate. -/
  id

/-- Extract the execution result from a DivM-wrapped result. Unlike `getPostState`
which only returns `Option σ`, this preserves the return value of a successful
execution as well as information about assertion failures, both of which can be
used as counter-examples by the model checker. -/
@[inline]
def getExecutionResult (c : DivM ((Except ε α) × σ)) : Veil.ExecutionResult ε σ α :=
  match c with
  | .res ((.ok a, st)) => .success a st
  | .res ((.error e, st)) => .assertionFailure e st
  | .div => .divergence

/-- Extract the resulting post-state from a DivM-wrapped result pair. The
semantics of exceptions in Veil is that the whole computation is reverted, so
there is no post-state in the `error` case. -/
@[inline]
def getPostState (c : DivM ((Except ε α) × σ)) : Option σ :=
  getExecutionResult c |>.toPostState

def getAllPostStates (c : List (DivM ((Except ε α) × σ))) : List (Option σ) :=
  c.map getPostState

/-- Extract all valid states from a VeilMultiExecM computation -/
def extractValidStates (exec : Veil.VeilMultiExecM κᵣ Int ρ σ Unit) (rd : ρ) (st : σ) : List (Option σ) :=
  exec rd st |>.map Prod.snd |> getAllPostStates

/-- The valid states of a VeilMultiExecM computation, in the order of `extractValidStates`, each with
the log of the execution that reached it. -/
def extractValidStatesWithLog (exec : Veil.VeilMultiExecM κᵣ Int ρ σ Unit) (rd : ρ) (st : σ) :
    List (σ × List κᵣ) :=
  exec rd st |>.filterMap fun (log, r) => (getPostState r).map (·, log)

/-- The transitions of all labels, in label order, built in one pass and already split into the
successful ones and the assertion failures, which is how the model checker consumes them
(`EnumerableTransitionSystem.tr`). `next` is specialized in, so there is no closure per label, and
only the results that exist are allocated: no intermediate `(label, outcome)` list, no partition
afterwards. The model checker runs this on every state, and most labels fail their `require`, so
the per-label cost matters more than the per-result cost.

Each transition is labelled with `mk` of its label and the log of its result: the system labels it
with its label alone, and the pick source (`PickSource`) with the picks in the log as well.

The labels are traversed last to first and each label's results are pushed in front of `acc`,
which keeps the loop tail recursive and the order unchanged; the caller passes the reversed label
list, computed once rather than per state. -/
@[specialize]
def transitionsOfLabelsRev (next : κ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit) (mk : κ → List κᵣ → κ')
    (rd : ρ) (st : σ) : List κ → Veil.Transitions κ' Int σ → Veil.Transitions κ' Int σ
  | [], acc => acc
  | l :: ls, acc =>
    match next l rd st with
    -- the usual case: `require` failed
    | [] => transitionsOfLabelsRev next mk rd st ls acc
    -- a deterministic step
    | [(log, r)] => transitionsOfLabelsRev next mk rd st ls (prependResult (mk l log) r acc)
    | rs => transitionsOfLabelsRev next mk rd st ls (prependResults l rs acc)
where
  /-- One result in front of the transitions. -/
  @[inline] prependResult (l : κ') (r : DivM ((Except Int Unit) × σ)) (acc : Veil.Transitions κ' Int σ) :
      Veil.Transitions κ' Int σ :=
    match r with
    | .res (.ok _, s) => { acc with successes := (l, s) :: acc.successes }
    | .res (.error e, s) => { acc with failures := ⟨l, e, s⟩ :: acc.failures }
    | .div => acc
  /-- Several results (a pick) in front of the transitions, in their order, with one allocation per
  result; `map` and `++` would cost four (`map` compiles to `mapTR`, `++` to `appendTR`). Only
  labels with two or more results get here. -/
  @[specialize] prependResults (l : κ) : List (List κᵣ × DivM ((Except Int Unit) × σ)) →
      Veil.Transitions κ' Int σ → Veil.Transitions κ' Int σ
    | [], acc => acc
    | (log, r) :: rs, acc => prependResult (mk l log) r (prependResults l rs acc)

/-- Accumulator threaded linearly through a streaming transition fold so failing guards return
the accumulator untouched with zero allocations, and enabled transitions update it in place. -/
structure FoldAcc (α β : Type) where
  idx : Nat
  accS : α
  accF : β

/-- Fold the raw `VeilMultiExecM` results of one label directly into `acc`.
The 0- and 1-result arms are non-recursive and `@[always_inline]`, allowing LCNF to deforest
the monad result wrappers (`List.cons`, `Prod`, `DivM.res`, `Prod`) inside each action's `.fold`. -/
@[always_inline]
def foldMultiExec {κ κᵣ σ α β : Type}
    (rs : List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (l : @& κ) (acc : FoldAcc α β)
    (onSuccess : @& (Nat → α → κ → σ → α))
    (onFailure : @& (β → Veil.FailedTransition κ Int σ → β)) : FoldAcc α β :=
  match rs with
  | [] => acc
  | [(_, .res (.ok _, s))] =>
    let ⟨idx, accS, accF⟩ := acc
    ⟨idx + 1, onSuccess idx accS l s, accF⟩
  | [(_, .res (.error e, s))] =>
    let ⟨idx, accS, accF⟩ := acc
    ⟨idx, accS, onFailure accF ⟨l, e, s⟩⟩
  | [(_, .div)] => acc
  | rs => foldMultiExecLoop rs l acc onSuccess onFailure
where
  @[specialize]
  foldMultiExecLoop : List (List κᵣ × DivM ((Except Int Unit) × σ)) →
      @& κ → FoldAcc α β → @& (Nat → α → κ → σ → α) → @& (β → Veil.FailedTransition κ Int σ → β) → FoldAcc α β
    | [], _, acc, _, _ => acc
    | (_, .res (.ok _, s)) :: rest, l, ⟨idx, accS, accF⟩, onS, onF =>
      foldMultiExecLoop rest l ⟨idx + 1, onS idx accS l s, accF⟩ onS onF
    | (_, .res (.error e, s)) :: rest, l, ⟨idx, accS, accF⟩, onS, onF =>
      foldMultiExecLoop rest l ⟨idx, accS, onF accF ⟨l, e, s⟩⟩ onS onF
    | (_, .div) :: rest, l, acc, onS, onF =>
      foldMultiExecLoop rest l acc onS onF

/-- Stream all transitions over a borrowed `Array κ` of labels in forward order using `Array.foldl`
(which compiles to an unboxed `USize` loop with borrowed array reads), without allocating
`Transitions`, `List (κ × σ)`, or refcounting a shared `List κ` across threads. -/
@[inline]
def foldTransitionsOfLabelsArray {κ ρ σ α β : Type}
    (foldNext : @& κ → @& ρ → @& σ → FoldAcc α β →
      @& (Nat → α → κ → σ → α) → @& (β → Veil.FailedTransition κ Int σ → β) → FoldAcc α β)
    (rd : @& ρ) (st : @& σ) (lbls : @& Array κ)
    (initS : α) (onSuccess : @& (Nat → α → κ → σ → α))
    (initF : β) (onFailure : @& (β → Veil.FailedTransition κ Int σ → β)) : Nat × α × β :=
  let res := lbls.foldl (init := ⟨0, initS, initF⟩) fun acc l =>
    foldNext l rd st acc onSuccess onFailure
  (res.idx, res.accS, res.accF)

section StreamingEquivalence

private def resultsSuccesses {κ κᵣ σ : Type} (l : κ) :
    List (List κᵣ × DivM ((Except Int Unit) × σ)) → List (κ × σ)
  | [] => []
  | (_, .res (.ok _, s)) :: rs => (l, s) :: resultsSuccesses l rs
  | (_, .res (.error _, _)) :: rs => resultsSuccesses l rs
  | (_, .div) :: rs => resultsSuccesses l rs

private def resultsFailures {κ κᵣ σ : Type} (l : κ) :
    List (List κᵣ × DivM ((Except Int Unit) × σ)) → List (Veil.FailedTransition κ Int σ)
  | [] => []
  | (_, .res (.ok _, _)) :: rs => resultsFailures l rs
  | (_, .res (.error e, s)) :: rs => ⟨l, e, s⟩ :: resultsFailures l rs
  | (_, .div) :: rs => resultsFailures l rs

private theorem prependResults_eq {κ κᵣ σ : Type} (l : κ)
    (rs : List (List κᵣ × DivM ((Except Int Unit) × σ))) (acc : Veil.Transitions κ Int σ) :
    transitionsOfLabelsRev.prependResults (fun l _ => l) l rs acc =
      ⟨resultsSuccesses l rs ++ acc.successes, resultsFailures l rs ++ acc.failures⟩ := by
  induction rs with
  | nil => rcases acc with ⟨s, f⟩; rfl
  | cons hd tl ih =>
    rcases hd with ⟨log, r⟩
    simp only [transitionsOfLabelsRev.prependResults, ih]
    rcases r with ⟨e | _, s⟩ | _ <;> rfl

private theorem transitionsOfLabelsRev_eq {κ κᵣ ρ σ : Type}
    (next : κ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (ls : List κ) (acc : Veil.Transitions κ Int σ) :
    transitionsOfLabelsRev next (fun l _ => l) rd st ls acc =
      ⟨(ls.reverse.flatMap fun l => resultsSuccesses l (next l rd st)) ++ acc.successes,
       (ls.reverse.flatMap fun l => resultsFailures l (next l rd st)) ++ acc.failures⟩ := by
  induction ls generalizing acc with
  | nil => rcases acc with ⟨s, f⟩; simp [transitionsOfLabelsRev]
  | cons l ls ih =>
    simp only [transitionsOfLabelsRev, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    cases h : next l rd st with
    | nil =>
      simpa [resultsSuccesses, resultsFailures] using ih acc
    | cons hd tl =>
      rcases hd with ⟨log, r⟩
      cases tl with
      | nil =>
        dsimp only
        rw [ih]
        rcases r with ⟨e | _, s⟩ | _ <;>
          simp [transitionsOfLabelsRev.prependResult, resultsSuccesses, resultsFailures]
      | cons hd2 tl2 =>
        dsimp only
        rw [ih, prependResults_eq]

private theorem foldMultiExecLoop_eq {κ κᵣ σ α β : Type}
    (rs : List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (l : κ) (idx : Nat) (accS : α) (accF : β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec.foldMultiExecLoop rs l ⟨idx, accS, accF⟩ onS onF =
      ⟨idx + (resultsSuccesses l rs).length,
       (resultsSuccesses l rs).foldlIdx (fun i a (lbl, s) => onS i a lbl s) accS idx,
       (resultsFailures l rs).foldl onF accF⟩ := by
  induction rs generalizing idx accS accF with
  | nil => simp [foldMultiExec.foldMultiExecLoop, resultsSuccesses, resultsFailures]
  | cons hd tl ih =>
    rcases hd with ⟨log, r⟩
    rcases r with ⟨e | _, s⟩ | _
    · simp only [foldMultiExec.foldMultiExecLoop, resultsSuccesses, resultsFailures, List.foldl_cons]
      exact ih idx accS (onF accF ⟨l, e, s⟩)
    · simp only [foldMultiExec.foldMultiExecLoop, resultsSuccesses, resultsFailures,
        List.length_cons, List.foldlIdx_cons]
      rw [ih (idx + 1) (onS idx accS l s) accF]
      congr 1; omega
    · simp only [foldMultiExec.foldMultiExecLoop, resultsSuccesses, resultsFailures]
      exact ih idx accS accF

private theorem foldMultiExec_eq_loop {κ κᵣ σ α β : Type}
    (rs : List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec rs l acc onS onF = foldMultiExec.foldMultiExecLoop rs l acc onS onF := by
  rcases acc with ⟨idx, accS, accF⟩
  rcases rs with _ | ⟨⟨log, r⟩, _ | _⟩
  · rfl
  · rcases r with ⟨e | _, s⟩ | _ <;> rfl
  · rcases r with ⟨e | _, s⟩ | _ <;> rfl

private theorem foldMultiExecLoop_append {κ κᵣ σ α β : Type}
    (rs₁ rs₂ : List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec.foldMultiExecLoop (rs₁ ++ rs₂) l acc onS onF =
      foldMultiExec.foldMultiExecLoop rs₂ l (foldMultiExec.foldMultiExecLoop rs₁ l acc onS onF) onS onF := by
  induction rs₁ generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases acc with ⟨idx, accS, accF⟩
    rcases hd with ⟨log, r⟩
    rcases r with ⟨e | _, s⟩ | _ <;> exact ih _

private theorem foldMultiExecLoop_prependAll {κ κᵣ σ α β : Type}
    (k1 : List κᵣ) (ys : List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec.foldMultiExecLoop (PeDivM.prependAll k1 ys) l acc onS onF =
      foldMultiExec.foldMultiExecLoop ys l acc onS onF := by
  rw [PeDivM.prependAll_eq]
  induction ys generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases acc with ⟨idx, accS, accF⟩
    rcases hd with ⟨log, r⟩
    rcases r with ⟨e | _, s⟩ | _ <;> exact ih _

theorem foldMultiExec_flatMap {κ κᵣ σ τ α β : Type}
    (xs : List τ) (f : τ → List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (xs.flatMap f) l acc onS onF =
      xs.foldl (fun acc x => foldMultiExec (f x) l acc onS onF) acc := by
  rw [foldMultiExec_eq_loop]
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.foldl_cons]
    rw [foldMultiExecLoop_append, ih, ← foldMultiExec_eq_loop]

theorem foldMultiExec_opMap {κ κᵣ ρ σ τ α β : Type}
    (xs : List τ) (f : τ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κᵣ Int ρ σ) xs f rd st) l acc onS onF =
      xs.foldl (fun acc x => foldMultiExec (f x rd st) l acc onS onF) acc :=
  foldMultiExec_flatMap xs (fun x => f x rd st) l acc onS onF

theorem foldMultiExec_pure_bind {κ κᵣ ρ σ γ α β : Type}
    (x : γ) (k : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (((pure x : Veil.VeilMultiExecM κᵣ Int ρ σ γ) >>= k) rd st) l acc onS onF =
      foldMultiExec (k x rd st) l acc onS onF :=
  rfl

theorem foldMultiExec_empty_bind {κ κᵣ ρ σ γ α β : Type}
    (k : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (((liftM (TsilT.empty : TsilT (PeDivM (List κᵣ)) γ) : Veil.VeilMultiExecM κᵣ Int ρ σ γ) >>= k) rd st)
      l acc onS onF = acc :=
  rfl

theorem foldMultiExec_getThen {κ κᵣ ρ σ τ α β : Type} [IsSubStateOf τ σ]
    (k : τ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (VeilMultiExecM.getThen k rd st) l acc onS onF =
      foldMultiExec (k (getFrom st) rd st) l acc onS onF :=
  rfl

theorem foldMultiExec_readThen {κ κᵣ ρ σ ρ' α β : Type} [IsSubReaderOf ρ' ρ]
    (k : ρ' → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (VeilMultiExecM.readThen k rd st) l acc onS onF =
      foldMultiExec (k (readFrom rd) rd st) l acc onS onF :=
  rfl

theorem foldMultiExec_modifyGetThen {κ κᵣ ρ σ τ γ α β : Type} [IsSubStateOf τ σ]
    (f : τ → γ × τ) (k : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (VeilMultiExecM.modifyGetThen f k rd st) l acc onS onF =
      foldMultiExec (match f (getFrom st) with | (a, x') => k a rd (setIn x' st)) l acc onS onF :=
  rfl

theorem foldMultiExec_getThen_bind {κ κᵣ ρ σ τ γ α β : Type} [IsSubStateOf τ σ]
    (k1 : τ → Veil.VeilMultiExecM κᵣ Int ρ σ γ)
    (k2 : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec ((VeilMultiExecM.getThen k1 >>= k2) rd st) l acc onS onF =
      foldMultiExec ((k1 (getFrom st) >>= k2) rd st) l acc onS onF :=
  rfl

theorem foldMultiExec_readThen_bind {κ κᵣ ρ σ ρ' γ α β : Type} [IsSubReaderOf ρ' ρ]
    (k1 : ρ' → Veil.VeilMultiExecM κᵣ Int ρ σ γ)
    (k2 : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec ((VeilMultiExecM.readThen k1 >>= k2) rd st) l acc onS onF =
      foldMultiExec ((k1 (readFrom rd) >>= k2) rd st) l acc onS onF :=
  rfl

theorem foldMultiExec_modifyGetThen_bind {κ κᵣ ρ σ τ δ γ α β : Type} [IsSubStateOf τ σ]
    (f : τ → δ × τ)
    (k1 : δ → Veil.VeilMultiExecM κᵣ Int ρ σ γ)
    (k2 : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec ((VeilMultiExecM.modifyGetThen f k1 >>= k2) rd st) l acc onS onF =
      foldMultiExec (match f (getFrom st) with | (a, x') => (k1 a >>= k2) rd (setIn x' st)) l acc onS onF :=
  rfl

theorem foldMultiExec_bind_assoc {κ κᵣ ρ σ α₁ α₂ α β : Type}
    (m : Veil.VeilMultiExecM κᵣ Int ρ σ α₁)
    (f : α₁ → Veil.VeilMultiExecM κᵣ Int ρ σ α₂)
    (g : α₂ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (((m >>= f) >>= g) rd st) l acc onS onF =
      foldMultiExec ((m >>= fun x => f x >>= g) rd st) l acc onS onF := by
  rw [bind_assoc]

theorem foldMultiExec_opMap_bind {κ κᵣ ρ σ τ γ α β : Type}
    (xs : List τ) (f : τ → Veil.VeilMultiExecM κᵣ Int ρ σ γ)
    (k : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (((MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κᵣ Int ρ σ) xs f) >>= k) rd st) l acc onS onF =
      xs.foldl (fun acc x => foldMultiExec (((f x) >>= k) rd st) l acc onS onF) acc := by
  have h : ((MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κᵣ Int ρ σ) xs f) >>= k) =
      MonadFlatMap'.opMap (m := Veil.VeilMultiExecM κᵣ Int ρ σ) xs (fun x => f x >>= k) := by
    rw [MonadFlatMap'.opMap_eq, MonadFlatMap'.opMap_eq, ← MonadFlatMap'BindDistributive.bind_distrib, List.map_map]
    rfl
  rw [h]
  exact foldMultiExec_opMap xs (fun x => f x >>= k) rd st l acc onS onF

theorem foldMultiExec_log_bind_switch {κ κᵣ ρ σ α β : Type} [sw : LogSwitch]
    (w : κᵣ) (k : PUnit → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (((MonadPersistentLog.log w : Veil.VeilMultiExecM κᵣ Int ρ σ PUnit) >>= k) rd st) l acc onS onF =
      foldMultiExec (k PUnit.unit rd st) l acc onS onF := by
  change foldMultiExec (if Loom.LogMonoid.isEmpty (if sw.enabled then [w] else [])
    then k PUnit.unit rd st
    else PeDivM.prependAll (if sw.enabled then [w] else []) (k PUnit.unit rd st)) l acc onS onF = _
  by_cases h : Loom.LogMonoid.isEmpty (if sw.enabled then [w] else []) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [foldMultiExec_eq_loop, foldMultiExecLoop_prependAll, ← foldMultiExec_eq_loop]

theorem foldMultiExec_ite {κ κᵣ σ α β : Type} (c : Prop) [Decidable c]
    (t e : List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (if c then t else e) l acc onS onF =
      if c then foldMultiExec t l acc onS onF else foldMultiExec e l acc onS onF := by
  split <;> rfl

theorem foldMultiExec_ite_app {κ κᵣ ρ σ α β : Type} (c : Prop) [Decidable c]
    (t e : Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec ((if c then t else e) rd st) l acc onS onF =
      if c then foldMultiExec (t rd st) l acc onS onF else foldMultiExec (e rd st) l acc onS onF := by
  split <;> rfl

theorem foldMultiExec_dite {κ κᵣ σ α β : Type} (c : Prop) [Decidable c]
    (t : c → List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (e : ¬ c → List (List κᵣ × DivM ((Except Int Unit) × σ)))
    (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (if h : c then t h else e h) l acc onS onF =
      if h : c then foldMultiExec (t h) l acc onS onF else foldMultiExec (e h) l acc onS onF := by
  split <;> rfl

theorem foldMultiExec_dite_app {κ κᵣ ρ σ α β : Type} (c : Prop) [Decidable c]
    (t : c → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (e : ¬ c → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec ((if h : c then t h else e h) rd st) l acc onS onF =
      if h : c then foldMultiExec (t h rd st) l acc onS onF else foldMultiExec (e h rd st) l acc onS onF := by
  split <;> rfl

theorem foldMultiExec_ite_bind {κ κᵣ ρ σ γ α β : Type} (c : Prop) [Decidable c]
    (t e : Veil.VeilMultiExecM κᵣ Int ρ σ γ) (k : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (((if c then t else e) >>= k) rd st) l acc onS onF =
      if c then foldMultiExec ((t >>= k) rd st) l acc onS onF
      else foldMultiExec ((e >>= k) rd st) l acc onS onF := by
  split <;> rfl

theorem foldMultiExec_dite_bind {κ κᵣ ρ σ γ α β : Type} (c : Prop) [Decidable c]
    (t : c → Veil.VeilMultiExecM κᵣ Int ρ σ γ)
    (e : ¬ c → Veil.VeilMultiExecM κᵣ Int ρ σ γ)
    (k : γ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (rd : ρ) (st : σ) (l : κ) (acc : FoldAcc α β)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldMultiExec (((if h : c then t h else e h) >>= k) rd st) l acc onS onF =
      if h : c then foldMultiExec ((t h >>= k) rd st) l acc onS onF
      else foldMultiExec ((e h >>= k) rd st) l acc onS onF := by
  split <;> rfl

theorem foldl_congr_fn {α β : Type} (xs : List β) (acc : α) {f g : α → β → α}
    (h : ∀ a x, f a x = g a x) : xs.foldl f acc = xs.foldl g acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h, ih]

theorem foldl_filter {α β : Type} (p : β → Bool) (xs : List β) (f : α → β → α) (acc : α) :
    (xs.filter p).foldl f acc = xs.foldl (fun acc x => if p x then f acc x else acc) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases p x <;> simp [ih]

theorem foldl_unattach {α β : Type} {p : β → Prop} (xs : List {x : β // p x}) (f : α → β → α) (acc : α) :
    xs.unattach.foldl f acc = xs.foldl (fun acc x => f acc x.val) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.unattach_cons, List.foldl_cons, ih]

theorem ite_congr_branches {α : Type} {c : Prop} [Decidable c] {t t' e e' : α}
    (ht : t = t') (he : e = e') :
    (if c then t else e) = (if c then t' else e') := by
  subst ht; subst he; rfl

theorem dite_congr_branches {α : Type} {c : Prop} [Decidable c]
    {t t' : c → α} {e e' : ¬ c → α}
    (ht : ∀ h, t h = t' h) (he : ∀ h, e h = e' h) :
    (if h : c then t h else e h) = (if h : c then t' h else e' h) := by
  split <;> [exact ht _; exact he _]

private theorem foldlIdx_append {α β : Type} (f : Nat → α → β → α) (l₁ l₂ : List β)
    (init : α) (start : Nat) :
    (l₁ ++ l₂).foldlIdx f init start =
      l₂.foldlIdx f (l₁.foldlIdx f init start) (start + l₁.length) := by
  induction l₁ generalizing init start with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.foldlIdx_cons, List.length_cons]
    rw [ih (f start init x) (start + 1)]
    congr 1; omega

private theorem foldl_foldNext_eq {κ κᵣ ρ σ α β : Type}
    (next : κ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (foldNext : κ → ρ → σ → FoldAcc α β →
      (Nat → α → κ → σ → α) → (β → Veil.FailedTransition κ Int σ → β) → FoldAcc α β)
    (hfold : ∀ l rd st acc onS onF,
      foldNext l rd st acc onS onF = foldMultiExec (next l rd st) l acc onS onF)
    (rd : ρ) (st : σ) (lbls : List κ)
    (onS : Nat → α → κ → σ → α) (onF : β → Veil.FailedTransition κ Int σ → β)
    (idx : Nat) (accS : α) (accF : β) :
    lbls.foldl (fun acc l => foldNext l rd st acc onS onF) ⟨idx, accS, accF⟩ =
      let ss := lbls.flatMap fun l => resultsSuccesses l (next l rd st)
      let fs := lbls.flatMap fun l => resultsFailures l (next l rd st)
      ⟨idx + ss.length,
       ss.foldlIdx (fun i a (lbl, s) => onS i a lbl s) accS idx,
       fs.foldl onF accF⟩ := by
  induction lbls generalizing idx accS accF with
  | nil => simp
  | cons l ls ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.length_append, foldlIdx_append, List.foldl_append]
    rw [hfold, foldMultiExec_eq_loop, foldMultiExecLoop_eq, ih]
    exact congrArg (fun n => FoldAcc.mk n _ _) (Nat.add_assoc _ _ _)

/-- Exact equivalence between `foldTransitionsOfLabelsArray` and `transitionsOfLabelsRev`
used by `enumerableTransitionSystem.tr`. -/
theorem foldTransitionsOfLabelsArray_eq {κ κᵣ ρ σ α β : Type}
    (next : κ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit)
    (foldNext : κ → ρ → σ → FoldAcc α β →
      (Nat → α → κ → σ → α) → (β → Veil.FailedTransition κ Int σ → β) → FoldAcc α β)
    (hfold : ∀ l rd st acc onS onF,
      foldNext l rd st acc onS onF = foldMultiExec (next l rd st) l acc onS onF)
    (rd : ρ) (st : σ) (lbls : List κ)
    (initS : α) (onS : Nat → α → κ → σ → α)
    (initF : β) (onF : β → Veil.FailedTransition κ Int σ → β) :
    foldTransitionsOfLabelsArray foldNext rd st lbls.toArray initS onS initF onF =
      ((transitionsOfLabelsRev next (fun l _ => l) rd st lbls.reverse ⟨[], []⟩).successes.length,
       (transitionsOfLabelsRev next (fun l _ => l) rd st lbls.reverse ⟨[], []⟩).successes.foldlIdx
         (fun i a (lbl, s) => onS i a lbl s) initS,
       (transitionsOfLabelsRev next (fun l _ => l) rd st lbls.reverse ⟨[], []⟩).failures.foldl onF initF) := by
  unfold foldTransitionsOfLabelsArray
  rw [← Array.foldl_toList, List.toList_toArray,
    foldl_foldNext_eq next foldNext hfold rd st lbls onS onF 0 initS initF,
    transitionsOfLabelsRev_eq]
  simp

end StreamingEquivalence

/-- Extract all execution results, preserving successful return values. -/
def extractAllResults (exec : Veil.VeilMultiExecM κᵣ ε ρ σ α) (rd : ρ) (st : σ) : List (ExecutionResult ε σ α) :=
  exec rd st |>.map fun (_, st) => getExecutionResult st

end RuntimeExtraction

/-- The executable model of the module, as two definitions that take the same arguments:
`enumerableTransitionSystem`, which labels each transition with its label alone, and `pickSource`,
the same initial states and transitions with the picks that led to them, from which recovery takes
the picks of a counterexample trace. -/
meta def Module.assembleEnumerableTransitionSystem [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadTrace m] [MonadEnv m] [MonadOptions m] [AddMessageContext m] (mod : Module) : m (Array Command) := do
  mod.throwIfAlreadyDeclared enumerableTransitionSystemName
  mod.throwIfAlreadyDeclared transitionFolderName
  mod.throwIfAlreadyDeclared pickSourceName

  -- Step 1: Use mkDerivedDefinitionsParamsMapFn pattern (like specializeActionsCore)
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let (baseParams, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition .actionLike actionNames)

  -- HACK: filter out `ρ`, `σ`, `IsSubStateOf` and `IsSubReaderOf` from `baseParams`
  -- ... and put them at the beginning of `extraParams` instead
  let (baseParams, others) := baseParams.partition fun p => !(p.kind matches .environmentState | .backgroundTheory | .moduleTypeclass .environmentState | .moduleTypeclass .backgroundTheory)
  let theoryStx ← mod.theoryStx
  let stateStx ← mod.stateStx
  let specializeToOther (p : Parameter) : Option Term :=
    match p.kind with
    | .environmentState => some stateStx
    | .backgroundTheory => some theoryStx
    | .moduleTypeclass .environmentState => some <| mkCIdent ``instIsSubStateOfRefl
    | .moduleTypeclass .backgroundTheory => some <| mkCIdent ``instIsSubReaderOfRefl
    | _ => none

  -- Step 2: Prepare injectedBinders
  let nextAct'Binders ← bindersToInjectForExecution mod
  let labelsId := mkVeilImplementationDetailIdent `labels
  let labelsBinder ← `(bracketedBinder| [$labelsId : $(mkIdent ``Veil.Enumeration) $(← mod.labelTypeStx)])
  let theoryId := mkVeilImplementationDetailIdent `theory
  let theoryBinder ← `(bracketedBinder| ($theoryId : $theoryStx))
  let injectedBinders := nextAct'Binders ++ #[labelsBinder, theoryBinder]

  -- Step 3: Build the bodies as struct literals
  let (sysBody, pickSourceBody, nextExec, nextFold, labelsAll) ← do
    let fieldConcrete ← `($fieldConcreteDispatcher $(← mod.uninterpretedParamIdents)*)
    let stateStx ← `($stateIdent $fieldConcrete)
    let labelStx ← mod.labelTypeStx
    let (CInit, CNext) := (mkVeilImplementationDetailIdent `CInit, mkVeilImplementationDetailIdent `CNext)
    let (th, st) := (mkVeilImplementationDetailIdent `th, mkVeilImplementationDetailIdent `st)
    let lbls := mkVeilImplementationDetailIdent `lbls
    let filterMap ← `($(mkIdent ``List.filterMap) $(mkIdent ``id))

    -- NOTE: Use the `ext` version of `initializer` below!!!
    let initExec ← `($(mkIdent <| toExtractedName <| toExtName initializerName) $theoryStx $stateStx $(← mod.uninterpretedParamIdents)*)
    let nextExec ← `($(mkIdent <| toExtractedName assembledNextActName) $theoryStx $stateStx $(← mod.uninterpretedParamIdents)*)
    let nextFold ← `($(mkIdent <| toFoldName assembledNextActName) $theoryStx $stateStx $(← mod.uninterpretedParamIdents)*)
    let labelsAll ← `(@$(mkIdent ``Veil.Enumeration.allValues) _ $labelsId)
    let labelsRev ← `($(mkIdent ``List.reverse) $labelsAll)
    let sysBody ← `({
      $(mkIdent `initStates):ident :=
        let $CInit := $initExec
        $(mkIdent ``extractValidStates) $CInit $theoryId $(mkIdent ``default) |> $filterMap
      $(mkIdent `tr):ident := let $lbls := $labelsRev ; fun $th $st =>
        let $CNext := $nextExec
        $(mkIdent ``transitionsOfLabelsRev) $CNext (fun l _ => l) $th $st $lbls ⟨[], []⟩
      : $(mkIdent ``Veil.EnumerableTransitionSystem)
        $theoryStx ($(mkIdent ``List) $theoryStx)
        $stateStx ($(mkIdent ``List) $stateStx)
        $(mkIdent ``Int)
        $labelStx ($(mkIdent ``Veil.Transitions) $labelStx $(mkIdent ``Int) $stateStx)
        $theoryId
     })
    -- The same initial states and transitions, for the same theory, with the picks that led to them
    let pickSourceBody ← `({
      $(mkIdent `initStates):ident :=
        let $CInit := $initExec
        $(mkIdent ``extractValidStatesWithLog) $CInit $theoryId $(mkIdent ``default)
      $(mkIdent `tr):ident := let $lbls := $labelsRev ; fun $st =>
        let $CNext := $nextExec
        $(mkIdent ``transitionsOfLabelsRev) $CNext $(mkIdent ``Veil.ModelChecker.LabelWithPicks.mk) $theoryId $st $lbls ⟨[], []⟩
      : $(mkIdent ``Veil.ModelChecker.PickSource) $stateStx $labelStx
     })
    pure (sysBody, pickSourceBody, nextExec, nextFold, labelsAll)

  -- Step 4: Specialize `χ`, `χ_rep`, `χ_rep_lawful` and build the definitions
  let sysTerm ← buildingTermWithDefaultχSpecialized baseParams (others ++ extraParams)
    injectedBinders sysBody mod specializeToOther
  let sysCmd ← `(command| @[inline] def $enumerableTransitionSystem:ident := $(sysTerm.body))

  let folderBody ← do
    let (CNext, lbls) := (mkVeilImplementationDetailIdent `CNext, mkVeilImplementationDetailIdent `lbls)
    let (th, st) := (mkVeilImplementationDetailIdent `th, mkVeilImplementationDetailIdent `st)
    let (initS, onS, initF, onF) := (mkVeilImplementationDetailIdent `initS, mkVeilImplementationDetailIdent `onS, mkVeilImplementationDetailIdent `initF, mkVeilImplementationDetailIdent `onF)
    let sysArgs ← sysTerm.explicitParams.mapM (·.arg)
    let sysApp ← `($enumerableTransitionSystem $sysArgs* ($labelsId := $labelsId) $theoryId)
    `(let $lbls := ($labelsAll).$(mkIdent `toArray)
      {
        $(mkIdent `foldTr):ident := fun $th $st $initS $onS $initF $onF =>
          let $CNext := $nextFold
          $(mkIdent ``foldTransitionsOfLabelsArray) $CNext $th $st $lbls $initS $onS $initF $onF
        $(mkIdent `foldTr_eq):ident := fun $th $st $initS $onS $initF $onF =>
          $(mkIdent ``foldTransitionsOfLabelsArray_eq)
            $nextExec $nextFold
            (fun l _ _ _ _ _ => by cases l <;> veil_stream_fold_eq)
            $th $st $labelsAll $initS $onS $initF $onF
        : $(mkIdent ``Veil.TransitionFolder) $sysApp
      })
  let folderTerm ← buildingTermWithDefaultχSpecialized baseParams (others ++ extraParams)
    injectedBinders folderBody mod specializeToOther
  let folderCmd ← `(command| @[inline] def $transitionFolder:ident := $(folderTerm.body))

  let pickSourceTerm ← buildingTermWithDefaultχSpecialized baseParams (others ++ extraParams)
    injectedBinders pickSourceBody mod specializeToOther
  let pickSourceCmd ← `(command| @[inline] def $pickSource:ident := $(pickSourceTerm.body))

  return #[sysCmd, folderCmd, pickSourceCmd]

end Veil.Extract

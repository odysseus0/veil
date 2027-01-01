module

public meta import Lean
public import Veil.Frontend.DSL.State.SetMask
public meta import Veil.Frontend.DSL.State.SetMask
public import Veil.Frontend.DSL.Action.Extract
public import Veil.Core.Tools.ModelChecker.Interface

/-!
# Turning loops over a set into masks

`veil_masks% t` elaborates `t`, the transition system that `#model_check` is about to search, or one of the
properties it checks. If the state has a `WordSet`, the loops over that set become masks, and the result is the new
system or property. It takes three steps:

1. `unfoldActions` unfolds the actions, or the property, down to the questions they ask of a set. This is by definition.
2. `maskStep?` and `coversStep?` recognize five such questions and rewrite each with a lemma of `State/SetMask.lean`:
   `∃` and `∀` over the elements of a set, `∀ x, r x → f x ∈ s`, `TSet.filter`, and the list of the elements to pick
   from. A question about a filtered set becomes one about the whole set first, so the filtered set is never built.
   `simp` puts the rewrites together, with their proof.
3. `elabMasks` adds the theorem `system_eq` or `property_eq`, that the result equals what it was given.

The parts of a condition that don't mention the element, such as the ballot in "is there a 1a message for
ballot `b`?", are the key of its table of masks. A condition whose key has too many values stays a loop.
-/

public meta section

open Lean Meta

namespace Veil.SetMask

initialize registerTraceClass `veil.setMask

register_option veil.modelChecker.setMasks : Bool := {
  defValue := true
  descr := "`#model_check` turns the loops over a `WordSet` in the actions and the properties into masks"
}

/-! ## The condition and its key -/

/-- The most masks a table may have. -/
private def maxMasks : Nat := 4096

/-- The tables made so far, by the condition they are for. -/
structure MaskState where
  tables : Array (Expr × Name) := #[]

abbrev MaskRef := IO.Ref MaskState

/-- `s`, if `ty` is `{ a : α // a ∈ s }` for a `WordSet`. -/
private def elemSet? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← instantiateMVars ty
  let some (α, p) := ty.app2? ``Subtype | return none
  let .lam _ _ body _ := p | return none
  let .app (.app (.app (.app (.app (.const ``Membership.mem _) _) κ) _) s) (.bvar 0) := body | return none
  if s.hasLooseBVars then return none
  unless (← whnfR κ).isAppOf ``Veil.WordSet do return none
  return some (α, s)

/-- Replace `x.val` by `a`. -/
private def replaceVal (e x a : Expr) : Expr :=
  e.replace fun
    | .app (.app (.app (.const ``Subtype.val _) _) _) y => if y == x then some a else none
    | .proj ``Subtype 0 y => if y == x then some a else none
    | _ => none

/-- A part of a condition that varies: the expression, its type, how its values are numbered, and how many
there are. -/
private structure KeyPart where
  val  : Expr
  ty   : Expr
  inst : Expr
  size : Nat
  deriving Inhabited

private def evalNatAll? (e : Expr) : MetaM (Option Nat) := do
  let e ← withTransparency .all <| whnf e
  return e.rawNatLit? <|> e.nat?

private def keyPart? (e ty : Expr) : MetaM (Option KeyPart) := do
  let inst ← match ty.app2? ``Veil.WordSet with
    | some (α, fe) =>
      let card ← mkAppOptM ``Veil.FinEncodable.card #[α, fe]
      unless (← evalNatAll? card).any (· ≤ 12) do return none
      mkAppOptM ``Veil.WordSet.finEncodable #[α, fe, ← mkDecideProof (← mkAppM ``LE.le #[card, mkNatLit 62])]
    | none =>
      let .some inst ← trySynthInstance (← mkAppM ``Veil.FinEncodable #[ty]) | return none
      pure inst
  let some size ← evalNatAll? (← mkAppOptM ``Veil.FinEncodable.card #[ty, inst]) | return none
  return if size ≤ maxMasks then some { val := e, ty, inst, size } else none

/-- The largest parts of `e` that vary but don't mention the element `a`. -/
private partial def collectKeys (a : Expr) (e : Expr) (acc : Array KeyPart) : OptionT MetaM (Array KeyPart) := do
  if !e.hasFVar || e == a || acc.any (·.val == e) then return acc
  if !e.hasLooseBVars && !e.containsFVar a.fvarId! then
    let ty ← whnfD (← inferType e)
    if !ty.isSort && !ty.isForall && !(← isProp ty) then
      if let some k ← liftM (n := OptionT MetaM) (keyPart? e ty) then return acc.push k
  match e with
  | .app f x => collectKeys a x (← collectKeys a f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectKeys a b (← collectKeys a t acc)
  | .letE _ t v b _ => collectKeys a b (← collectKeys a v (← collectKeys a t acc))
  | .mdata _ b | .proj _ _ b => collectKeys a b acc
  | _ => failure

/-- A condition `q k a` on an element `a`, with its key. -/
private structure MaskedCond where
  key     : Expr
  keyInst : Expr
  /-- `fun k a => …`, closed. -/
  cond    : Expr

private def abstractCond (a body : Expr) : OptionT MetaM MaskedCond := do
  let parts ← collectKeys a body #[]
  if parts.foldl (· * ·.size) 1 > maxMasks then failure
  -- The key is the tuple of the parts.
  let whole : KeyPart ← if let some last := parts.back? then
      parts.pop.foldrM (init := last) fun k t => return {
        val := ← mkAppM ``Prod.mk #[k.val, t.val], ty := ← mkAppM ``Prod #[k.ty, t.ty]
        inst := ← mkAppOptM ``Veil.instFinEncodableProd #[k.ty, t.ty, k.inst, t.inst], size := k.size * t.size }
    else pure {
      val := mkConst ``Unit.unit, ty := mkConst ``Unit
      inst := mkConst ``Veil.instFinEncodableUnit, size := 1 }
  let cond ← withLocalDeclD `k whole.ty fun k => do
    let mut b := body
    let mut rest := k
    for i in [:parts.size] do
      let last := i + 1 == parts.size
      let comp ← if last then pure rest else mkAppM ``Prod.fst #[rest]
      b := (← kabstract b parts[i]!.val).instantiate1 comp
      unless last do rest ← mkAppM ``Prod.snd #[rest]
    mkLambdaFVars #[k, a] b
  if cond.hasFVar || cond.hasMVar then failure
  unless ← isTypeCorrect cond do failure
  return { key := whole.val, keyInst := whole.inst, cond }

/-! ## The tables -/

/-- Add a definition that is computed once, when the program starts. -/
private def addTable (baseName : Name) (value : Expr) (ref : MaskRef) : MetaM Expr := do
  let tables := (← ref.get).tables
  if let some (_, n) := tables.find? (·.1 == value) then return mkConst n
  let name := baseName ++ Name.mkSimple s!"table_{tables.size}"
  let decl := Declaration.defnDecl {
    name, levelParams := [], «type» := ← inferType value, value, hints := .abbrev, «safety» := .safe }
  addDecl decl
  -- The compiler could inline the table otherwise, and make it again at every use.
  setEnv (← ofExcept <| Compiler.setInlineAttribute (← getEnv) name .noinline)
  withOptions (Elab.async.set · false) <| compileDecl decl
  ref.modify fun s => { s with tables := s.tables.push (value, name) }
  return mkConst name

/-- What a table is for. -/
private inductive TableUse where
  /-- Filter by a `Bool`. -/
  | filter
  /-- List the elements with a property. -/
  | values
  /-- Ask whether some element has a property. -/
  | ask
  /-- Ask whether some element doesn't have it. -/
  | askNot

/-- The table for a condition, and the proof that it is one. -/
private def condTable (ref : MaskRef) (baseName : Name) (c : MaskedCond) (use : TableUse) : MetaM (Expr × Expr) := do
  let boolCond ← if use matches .filter then pure c.cond else
    lambdaTelescope c.cond fun xs b => do
      mkLambdaFVars xs (← mkDecide (if use matches .askNot then mkNot b else b))
  let table ← instantiateMVars (← mkAppOptM ``Veil.WordSet.maskTable #[none, none, none, some c.keyInst, some boolCond])
  let t ← addTable baseName table ref
  return (t, ← mkExpectedTypeHint (← mkEqRefl t) (← mkEq t table))

/-! ## The rewrites -/

/-- `prf : lhs = rhs`, as the result of rewriting `e`, which `lhs` must match. -/
private def rewriteBy (e prf : Expr) : OptionT MetaM Simp.Result := do
  -- Instances that the lemma leaves open are read off `e`.
  let (ms, _, ty) ← forallMetaTelescope (← instantiateMVars (← inferType prf))
  let some (_, lhs, rhs) := ty.eq? | failure
  unless ← isDefEq lhs e do failure
  let prf ← instantiateMVars (mkAppN prf ms)
  if prf.hasMVar then failure
  return { expr := (← instantiateMVars rhs).headBeta, proof? := some (← mkExpectedTypeHint prf (← mkEq e rhs)) }

/-- Rewrite `e` by the lemma `thm {t} {q} … (ht : t = …) s k`. -/
private def useMask (ref : MaskRef) (baseName thm : Name) (c : MaskedCond) (e s : Expr) (use : TableUse) :
    OptionT MetaM Simp.Result := do
  let (t, ht) ← condTable ref baseName c use
  rewriteBy e <| ← if use matches .filter then
      mkAppOptM thm #[none, none, some c.keyInst, none, some t, some c.cond, some ht, some s, some c.key]
    else mkAppOptM thm #[none, none, some c.keyInst, none, some t, some c.cond, none, some ht, some s, some c.key]

/-- Rewrite the question `q` about `s`, if `s` is a filtered set, to one about the whole set. -/
private def filterStep? (thm : Name) (e s q : Expr) : OptionT MetaM Simp.Result := do
  let r ← rewriteBy e (← mkAppM thm #[s.getAppArgs[3]!, s.appArg!, q])
  return { r with expr := ← Core.betaReduce r.expr }

/-- Rewrite `e` if it is `∀ x, r x → f x ∈ s`. -/
private def coversStep? (ref : MaskRef) (baseName : Name) (e : Expr) : OptionT MetaM Simp.Result := do
  let .forallE _ β (.forallE _ r (.app (.app (.app (.const ``Eq _) _) mem) (.const ``Bool.true _)) _) _ := e | failure
  unless mem.isAppOfArity ``Veil.TSet.contains 5 && !mem.hasLooseBVar 0 do failure
  let s := mem.appArg!
  if s.hasLooseBVars || !(← whnfR mem.getAppArgs[1]!).isAppOf ``Veil.WordSet then failure
  let r := Expr.lam `x β r .default
  unless ← (withLocalDeclD `x β fun x => isProp (r.beta #[x])) do failure
  let f := Expr.lam `x β (mem.appFn!.appArg!.lowerLooseBVars 1 1) .default
  let q ← withLocalDeclD `a mem.getAppArgs[0]! fun a => do
    let body ← withLocalDeclD `x β fun x => do
      mkAppM ``Exists #[← mkLambdaFVars #[x] (mkAnd (r.beta #[x]) (← mkEq (f.beta #[x]) a))]
    return (← abstractCond a body, ← mkLambdaFVars #[a] (← mkAppM ``Iff.refl #[body]))
  let (c, hq) := q
  let (t, ht) ← condTable ref baseName c .values
  rewriteBy e <| ← mkAppOptM ``Veil.WordSet.forall_imp_contains_eq_covers
    #[none, none, some c.keyInst, none, some t, some c.cond, none, some ht, some s, some c.key, some β, some r, some f, some hq]

/-- Rewrite `e` if it is one of the other four questions, or the list of all values of a type. -/
private def maskStep? (ref : MaskRef) (baseName : Name) (e : Expr) : OptionT MetaM Simp.Result := do
  -- `∃ x : { a // a ∈ s }, q x.val`
  if let some (ty, p) := e.app2? ``Exists then
    let (α, s) ← OptionT.mk (elemSet? ty)
    let q ← withLocalDeclD `x ty fun x => withLocalDeclD `a α fun a => do
      let b := replaceVal (p.beta #[x]) x a
      if b.containsFVar x.fvarId! then failure
      mkLambdaFVars #[a] b
    if s.isAppOfArity ``Veil.TSet.filter 5 then return ← filterStep? ``Veil.WordSet.exists_mem_filter e s q
    let c ← withLocalDeclD `a α fun a => abstractCond a (q.beta #[a])
    return ← useMask ref baseName ``Veil.WordSet.exists_mem_eq_meets c e s .ask
  -- `∀ x : { a // a ∈ s }, q x.val`
  if let .forallE _ ty b _ := e then
    let (α, s) ← OptionT.mk (elemSet? ty)
    let q ← withLocalDeclD `x ty fun x => withLocalDeclD `a α fun a => do
      let b := replaceVal (b.instantiate1 x) x a
      if b.containsFVar x.fvarId! then failure
      unless ← Meta.isProp b do failure
      mkLambdaFVars #[a] b
    if s.isAppOfArity ``Veil.TSet.filter 5 then return ← filterStep? ``Veil.WordSet.forall_mem_filter e s q
    let c ← withLocalDeclD `a α fun a => abstractCond a (q.beta #[a])
    return ← useMask ref baseName ``Veil.WordSet.forall_mem_eq_not_meets c e s .askNot
  -- `TSet.filter s p`
  if e.isAppOfArity ``Veil.TSet.filter 5 then
    let args := e.getAppArgs
    unless (← whnfR args[1]!).isAppOf ``Veil.WordSet do failure
    let c ← withLocalDeclD `a args[0]! fun a => abstractCond a (args[4]!.beta #[a])
    return ← useMask ref baseName ``Veil.WordSet.filter_eq_inter c e args[3]! .filter
  -- the list of all `{ x : { a // a ∈ s } // q x.val }`
  if e.isAppOfArity ``Veil.Enumeration.allValues 2 then
    -- the list of all values of a fixed type: make it once
    if !e.hasFVar && !e.hasMVar then
      let c ← addTable baseName e ref
      return { expr := c, proof? := some (← mkExpectedTypeHint (← mkEqRefl c) (← mkEq e c)) }
    let some (ty, p) := (← instantiateMVars e.appFn!.appArg!).app2? ``Subtype | failure
    let (α, s) ← OptionT.mk (elemSet? ty)
    let c ← withLocalDeclD `x ty fun x => withLocalDeclD `a α fun a => do
      let b := replaceVal (← Core.betaReduce (p.beta #[x])) x a
      if b.containsFVar x.fvarId! then failure
      abstractCond a b
    return ← useMask ref baseName ``Veil.WordSet.allValues_eq_maskedValues c e s .values
  failure

/-- `veil_let x := a`, a pick from `[a]`, is a `let`. If `a` is a filtered `WordSet`, put it where it is
asked, which is free. -/
private def nameStep? (e : Expr) : OptionT MetaM Simp.Result := do
  unless e.isAppOfArity ``Extract.VeilMultiExecM.pickThen 8 do failure
  let some (_, a, l) := e.appFn!.appArg!.app3? ``List.cons | failure
  unless l.isAppOf ``List.nil do failure
  let prf ← mkAppM ``Extract.VeilMultiExecM.pickThen_singleton #[a, e.appArg!]
  let k := e.appArg!
  let filtered := a.isAppOfArity ``Veil.TSet.filter 5 && (← whnfR a.getAppArgs[1]!).isAppOf ``Veil.WordSet
  let expr ← if filtered then Core.betaReduce (mkApp k a)
    else pure <| .letE `x (← inferType a) a (k.beta #[.bvar 0]) true
  return { expr, proof? := some (← mkExpectedTypeHint prf (← mkEq e expr)) }

/-- Rewrite the loops in `e` to masks. The result carries a proof of `e = e'`. -/
private partial def rewriteToMasks (ref : MaskRef) (baseName : Name) (e : Expr) : MetaM Simp.Result := do
  if e.isLambda then
    return ← lambdaTelescope e fun xs b => do
      let r ← rewriteToMasks ref baseName b
      let h ← xs.foldrM (fun x h => do mkFunExt (← mkLambdaFVars #[x] h)) (← r.getProof)
      return { expr := ← mkLambdaFVars xs r.expr, proof? := some h }
  -- `simp` unfolds a `casesOn` with a variable major premise to `rec`, which doesn't compile. Do the
  -- arms, which are the actions, one by one instead.
  if let .const (.str ind "casesOn") _ := e.getAppFn then
    if let some (.inductInfo info) := (← getEnv).find? ind then
      let args := e.getAppArgs
      let firstMinor := info.numParams + info.numIndices + 2
      let mut cur := mkAppN e.getAppFn args[:firstMinor].toArray
      let mut h ← mkEqRefl cur
      for arm in args[firstMinor:] do
        let r ← rewriteToMasks ref baseName arm
        h ← mkCongr h (← r.getProof)
        cur := mkApp cur r.expr
      return { expr := cur, proof? := some h }
  let e' := (← Veil.Simp.dsimp #[``Extract.Preprocessing.simpFieldRepresentationGet]
    { zeta := false, failIfUnchanged := false } e).expr
  let ctx ← Simp.mkContext
    { zeta := false, zetaDelta := false, beta := true, eta := false, proj := false, decide := false,
      implicitDefEqProofs := false, ground := false, maxSteps := 1000000 }
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let pre : Simp.Simproc := fun e => do
    -- The log is switched off during the search.
    if e.isAppOf ``MonadPersistentLog.log then return .done { expr := e }
    try
      if let some r ← (nameStep? e <|> coversStep? ref baseName e <|> maskStep? ref baseName e).run then return .visit r
    catch ex => trace[veil.setMask] "not a mask: {ex.toMessageData}"
    return .continue
  let (r, _) ← Simp.main e' ctx (methods := { pre })
  return { expr := r.expr, proof? := some (← mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr)) }

/-! ## Unfolding the actions -/

/-- The list that a pick draws from, if `e` is one. -/
private def candidates? (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``MultiExtractor.findOfCandidates 5 do return none
  let c := e.getAppArgs[3]!
  let c := if c.isAppOf ``MultiExtractor.ExtCandidates.named then c.appArg! else c
  unless c.isAppOf ``Veil.Extract.instExtCandidatesChoice do return none
  let c := c.getAppArgs[3]!
  -- `veil_let x := a` is a pick from the list `[a]`.
  if c.isAppOfArity ``Veil.Extract.instCandidatesOfEnumerationSubtype 3 then
    if c.appArg!.isAppOfArity ``Veil.Extract.instEnumerationSubtypeEqWithoutSubst 2 then
      return some (← mkListLit c.appArg!.getAppArgs[0]! [c.appArg!.appArg!])
  let find ← mkAppOptM ``MultiExtractor.Candidates.find #[none, none, some c]
  some <$> whnfHeadPred (mkApp find (mkConst ``Unit.unit)) fun e =>
    return !(e.isAppOf ``Veil.Enumeration.allValues || e.isAppOf ``List.unattach || e.isAppOf ``List.filter)

/-- Unfold the actions, procedures and ghost relations of the module, and the lists that its picks draw
from. The result is equal by definition. -/
private def unfoldActions (modName : Name) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if let some l ← candidates? e then return .visit l
    let .const n us := e.getAppFn | return .continue
    -- A ghost relation takes the state apart, and here the state is a constructor.
    if let .str ind "casesOn" := n then
      let some (.inductInfo info) := (← getEnv).find? ind | return .continue
      let args := e.getAppArgs
      let i := info.numParams + 1 + info.numIndices
      unless i < args.size do return .continue
      let major ← whnfI args[i]!
      unless major.isFVar && info.ctors.length == 1 && info.numIndices == 0 && !info.isRec || (← isConstructorApp? major).isSome do return .continue
      return .visit <| ← withConfig (fun c => { c with zeta := false, zetaDelta := false }) <|
        whnfCore (mkAppN e.getAppFn (args.set! i major))
    unless modName.isPrefixOf n do return .continue
    let some (.defnInfo d) := (← getEnv).find? n | return .continue
    unless n matches .str _ "extracted" || (← forallTelescope d.type fun _ b => return b.isProp) do
      return .continue
    return .visit ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs))

/-! ## The new system -/

/-- Put the instantiation in: replace the variables that `let` defines by their values, and read the
fields of the resulting structures. -/
private def inlineInstantiation (e : Expr) : MetaM Expr := do
  Meta.transform (← Meta.zetaReduce e) (pre := fun e => do
    if let some info ← e.getAppFn.constName?.bindM getProjectionFnInfo? then
      unless info.fromClass do
        if let some e' ← unfoldDefinition? e then
          let e' ← whnfCore e'
          unless e'.getAppFn.isProj do return .visit e'
    return .continue)

/-- The step of the system: the application of the module's `NextAct.extracted` in it. -/
private def step? (sys : Expr) : Option Expr :=
  sys.find? fun e => e.isApp && !e.hasLooseBVars &&
    e.getAppFn.constName?.any fun n => n matches .str (.str _ "NextAct") "extracted"

syntax (name := veilMasks) "veil_masks% " term : term

/-- Put masks in the step of `sys`, whose body is `body`. -/
private def maskSystem (baseName : Name) (sys : Expr) : MetaM (Option Expr) := do
  let some body ← unfoldDefinition? sys | return none
  let some step := step? body | trace[veil.setMask] "no step in {body}"; return none
  let modName := step.getAppFn.constName!.getPrefix.getPrefix
  let r ← rewriteToMasks (← IO.mkRef {}) baseName (← unfoldActions modName step)
  trace[veil.setMask] "the step with masks: {r.expr}"
  let name := baseName ++ `step
  let decl := Declaration.defnDecl {
    name, levelParams := [], «type» := ← inferType step, value := r.expr, hints := .abbrev, «safety» := .safe }
  addDecl decl
  compileDecl decl
  -- `system_eq`: the system that is searched is the one that was asked for.
  let ofStep := Expr.lam `step (← inferType step) (← kabstract body step) .default
  let new := ofStep.beta #[mkConst name]
  let eqTy ← mkEq new sys
  let h ← mkCongrArg ofStep (← mkEqSymm (← mkExpectedTypeHint (← r.getProof) (← mkEq step (mkConst name))))
  addDecl <| .thmDecl {
    name := baseName ++ `system_eq, levelParams := [], «type» := eqTy, value := ← mkExpectedTypeHint h eqTy }
  return new

/-- Write the reads of the state's fields where they are used. A property names each field first, and
`∀ a, r a → f a ∈ s` isn't to be seen behind `let s := st.msgs`. -/
private def inlineReads (e : Expr) : MetaM Expr := do
  let e := (← Veil.Simp.dsimp #[``id, ``instIsSubStateOfRefl.getFrom_id, ``instIsSubReaderOfRefl.readFrom_id,
    -- a quorum is its bits, which are a better key than its place in the list of quorums
    ``BitVecAsFinset.instMembershipSubtype] { zeta := false, instances := true, failIfUnchanged := false } e).expr
  Core.transform e (post := fun e => do
    let .letE _ _ v b _ := e | return .done e
    let v' := v.consumeMData
    unless v'.isLambda || v'.getAppFn.isConst && (← getProjectionFnInfo? v'.getAppFn.constName!).isSome do return .done e
    return .visit (b.instantiate1 v).headBeta)

/-- Put masks in the property `sys`, such as an invariant. -/
private def maskProperty (baseName : Name) (sys : Expr) : MetaM (Option Expr) := do
  let args := sys.getAppArgs
  let prop := args[3]!
  let some modName := (prop.getLambdaBody.getAppFn.constName?).map (·.getPrefix) | return none
  let ref ← IO.mkRef {}
  let prop' ← inlineReads (← unfoldActions modName prop)
  let r0 ← Veil.Simp.simp #[``and_imp, ``WordSet.forall_imp_const] {} prop'
  let r ← r0.mkEqTrans (← rewriteToMasks ref baseName r0.expr)
  if (← ref.get).tables.isEmpty then return none
  trace[veil.setMask] "the property with masks: {r.expr}"
  let dec ← synthInstance <| ← lambdaTelescope r.expr fun xs b => do mkForallFVars xs (← mkAppM ``Decidable #[b])
  let new := mkAppN sys.getAppFn (args.set! 3 r.expr |>.set! 4 dec)
  let eqTy ← mkEq new sys
  let h ← mkAppOptM ``Veil.ModelChecker.SafetyProperty.mk_congr
    #[none, none, some args[2]!, none, none, some dec, some args[4]!, some (← mkEqSymm (← r.getProof))]
  addDecl <| .thmDecl {
    name := baseName ++ `property_eq, levelParams := [], «type» := eqTy, value := ← mkExpectedTypeHint h eqTy }
  return new

open Elab Term in
@[term_elab veilMasks] def elabMasks : TermElab := fun stx ty? => do
  if (← ty?.mapM instantiateMVars).any (·.hasExprMVar) then tryPostpone
  let sys ← elabTerm stx[1] ty?
  unless veil.modelChecker.setMasks.get (← getOptions) do return sys
  -- `.partial`: the errors about what is left open are for the command to report.
  synthesizeSyntheticMVars (postpone := .partial)
  let sys ← instantiateMVars sys
  if sys.hasExprMVar then
    trace[veil.setMask] "left open: {sys}"
    return sys
  let closed ← inlineInstantiation sys
  -- Nothing changes for a model without a `WordSet`.
  let usesWordSet ← closed.getUsedConstants.anyM fun n =>
    return n == ``Veil.WordSet || (← whnfR (← mkConstWithLevelParams n)).isAppOf ``Veil.WordSet
  unless usesWordSet do return sys
  if closed.hasFVar || closed.hasMVar then
    trace[veil.setMask] "the term isn't closed: {closed}"
    return sys
  let baseName ← mkAuxDeclName `masks
  withOptions (Elab.async.set · false) do
    let new ← if closed.isAppOfArity ``Veil.ModelChecker.SafetyProperty.mk 5 then maskProperty baseName closed
      else maskSystem baseName closed
    return new.getD sys

end Veil.SetMask

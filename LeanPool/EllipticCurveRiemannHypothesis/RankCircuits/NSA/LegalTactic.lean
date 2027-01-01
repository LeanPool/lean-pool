/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.InternalLaw

/-!
# Legality automation

Syntax-directed, committed choice. Goals become Plot/intermediate probe goals;
to prove a plot goal, match a rule for the pointwise expression (or an
application prefix thereof), recursively proving legality of arguments.
Function plots by introducing another probe. Also uses `AllLegal` on constants.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab
namespace LegalMeta

initialize registerTraceClass `NSA.legal

/-- The head symbol key of a legality rule: a constant, a free variable, or a function type. -/
inductive Key
  | const (n : Name)
  | var (id : FVarId)
  | forallE
  deriving BEq, Hashable, Inhabited

/-- The key of an expression: the constant or free variable at the head of its application, or
`forallE` for a function type. -/
def getKey? (e : Expr) : Option Key :=
  match e.getAppFn.consumeMData with
  | .const n _ => some (.const n)
  | .fvar id => some (.var id)
  | .forallE .. => some .forallE
  | _ => none

/-- The check that an expression is an application of `Legal` with four arguments. -/
def isLegal (t : Expr) : Bool := t.isAppOfArity ``Legal 4
/-- The check that an expression is an application of `Plot` with five arguments. -/
def isPlot (t : Expr) : Bool := t.isAppOfArity ``Plot 5

/-- A legality rule: a head term with its arity and a priority. -/
structure Rule (α : Type) where
  /-- The head term of the legality rule. -/
  head : α
  /-- The arity recorded for the head term of the rule. -/
  arity : Nat
  /-- The priority of the legality rule, a natural number. -/
  priority : Nat
  deriving Inhabited

/-- The persistent map from keys to prioritized lists of rules. -/
abbrev Rules (α : Type) := PersistentHashMap Key (List (Rule α))

/-- The key and argument count under which a rule of the given type is indexed, read from its
`Legal` or `Plot` conclusion. -/
def ruleIndex? (type : Expr) : Option (Key × Nat) := do
  let t := type.getForallBody.consumeMData
  if isLegal t then
    let b := t.appArg!.getLambdaBody.consumeMData
    return (← getKey? b,b.getAppNumArgs)
  if isPlot t then
    let f := t.appArg!.consumeMData
    let b := if f.isLambda then f.bindingBody!.consumeMData else mkApp f (.bvar 0)
    return (← getKey? b,b.getAppNumArgs)
  none

/-- The rule table with a rule inserted into the list of its key, ordered by decreasing priority. -/
def insertRule {α} (s : Rules α) (p : Key × Rule α) : Rules α :=
  let (k,r) := p
  let es := (s.find? k).getD []
  let (higher,lower) := es.span (·.priority > r.priority)
  s.insert k (higher ++ (r :: lower))

/-- The environment extension storing the prioritized rules used by the legality tactic, keyed by
pattern. -/
initialize ext : SimpleScopedEnvExtension (Key × Rule Name) (Rules Name) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := insertRule
  }

initialize registerBuiltinAttribute {
  name := `legal
  descr := "rule for the legal tactic"
  add := fun n stx k => do
    ensureAttrDeclIsPublic `legal n k
    let some (key,arity) := ruleIndex? (← getConstInfo n).type |
      throwError "expected legality rule (result Legal or Plot with fixed head)"
    let p ← Attribute.Builtin.getPrio stx
    ext.add (key,⟨n,arity,p⟩) k
}

/-- The state of the legality solver: accumulated notes, the rule table and a cache of solved goals.
-/
structure Frame where
  /-- The accumulated diagnostic messages of the legality solver. -/
  notes : MessageData := .nil
  /-- The table of legality rules indexed by expressions. -/
  rules : Rules Expr := {}
  /-- A cache from pairs of expressions to the optional solution of solved goals. -/
  cache : Std.HashMap (Expr × Expr) (Option Expr) := {}

/-- The monad of the legality solver, state over the meta monad. -/
abbrev M := StateT Frame MetaM
/-- A solver function turning a goal expression into a proof expression. -/
abbrev Solve := Expr → M Expr

/-- Runs a solver step and restores the solver state afterwards. -/
def scopedFrame (x : M Expr) : M Expr := fun s => do
  let (p,_) ← x s
  return (p,s)

/-- Adds a hypothesis as a local legality rule when its type is a legality or plot statement. -/
def addLocalRule (h : Expr) : M Unit := do
  if let some (k,n) := ruleIndex? (← instantiateMVars (← inferType h)) then
    modify fun s => { s with rules := insertRule s.rules (k,⟨h,n,0⟩) }

/-- Use plot hypotheses also as legal functions on probes. -/
def addHyp (h : Expr) : M Unit := do
  let t ← instantiateMVars (← inferType h)
  if isPlot t then
    if let some leg ← liftM (m := MetaM) <| observing? (mkAppM ``Plot.asLegal #[h]) then
      addLocalRule leg
  addLocalRule h

/-- Checks that the type of the proof `pf` is definitionally equal to the goal, throwing a legality
mismatch error otherwise. -/
def expect (goal pf : Expr) : MetaM Unit := do
  let ty ← inferType pf
  unless ← isDefEq ty goal do
    throwError "legality type mismatch:{indentExpr ty}\nexpected:{indentExpr goal}"

/-- Bounded recursion implementing `betaHead`; the first argument limits the depth. -/
def betaHeadAux (recursionLimit : Nat) (e : Expr) : MetaM Expr :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => withIncRecDepth do
    let f := e.consumeMData.headBeta
    if f != e then betaHeadAux bound f
    else
      let hd := f.getAppFn
      if hd.isMData then betaHeadAux bound (mkAppN hd.consumeMData f.getAppArgs)
      else if let .letE _ _ v b _ :=
          hd then betaHeadAux bound (mkAppN (b.instantiate1 v) f.getAppArgs)
      else return f

/-- Point expression as body in a lambda, index has de Bruijn index 0. -/
def betaHead (e : Expr) : MetaM Expr :=
  betaHeadAux 1000000000 e
/-- The type of elements of the object of the probe `i`. -/
def idxType (i : Expr) : Expr :=
  mkApp (mkConst ``Obj.El [Level.zero.succ.succ.succ]) (mkApp (mkConst ``Probe.obj) i)

/-- The lambda abstracting over an element of the probe type of `i` in `body`. -/
def fam (i body : Expr) : Expr := mkLambda `i .default (idxType i) body

/-- The head-beta-reduced application of `f` to the bound variable `0`. -/
def point (f : Expr) : MetaM Expr := betaHead (mkApp f (.bvar 0))

/-- Bounded recursion implementing `pattern`; the first argument limits the depth. -/
private def patternAux (recursionLimit : Nat) (i : Expr) (body : Expr) (xs : Array Expr) : MetaM
    (Expr × Array Expr) :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => withIncRecDepth do
    let .lam _ t b _ := body.consumeMData | return (body,xs)
    let x ← mkFreshExprMVar (some <| mkForall `i .default (idxType i) t)
    (patternAux bound) i (b.instantiate1 (mkApp x (.bvar 0))) (xs.push x)

/-- Open a lambda pattern against plots. -/
private def pattern (i : Expr) (body : Expr) (xs : Array Expr := #[]) : MetaM (Expr × Array Expr) :=
  patternAux 1000000000 i body xs
/-- Unify one argument. Assigning a pattern variable only compares types, which may differ by
unfolding an internal object, so that case falls back to default transparency. -/
def unifyArg (a b : Expr) : MetaM Bool := do
  if ← isDefEq a b then return true
  let a ← instantiateMVars a
  if a.getAppFn.isMVar then withDefault <| isDefEq a b else return false

/-- Try unifying arguments in syntactic order. -/
def unifyArgs (i pat tgt : Expr) : MetaM Bool :=
  withLocalDeclD `i (idxType i) fun x => do
    let p ← betaHead (pat.instantiate1 x)
    let t := tgt.instantiate1 x
    unless p.getAppNumArgs == t.getAppNumArgs do return false
    for a in p.getAppArgs, b in t.getAppArgs do
      unless ← unifyArg a b do return false
    isDefEq p.getAppFn t.getAppFn

/-- A plan for a rule application: a starting proof, side goals and the arguments that complete it.
-/
structure Plan where
  /-- The starting proof expression for the prefix, possibly unapplied for `Legal` patterns. -/
  start : Expr     -- proof for prefix (possibly unapplied for Legal patterns)
  /-- The side goals, as metavariables, left by the rule application. -/
  sides : Array MVarId
  /-- The argument expressions to which the starting proof is applied to complete it. -/
  args : Array Expr -- applications to complete it

/-- Appends a message to the notes of the solver state. -/
def note (msg : MessageData) : M Unit := do
  let msg ← addMessageContext msg
  modify (fun s => {s with notes := s.notes ++ msg})

/-- Runs a planning step and restores the meta state when it produces no plan. -/
def commitPlan (go : M (Option Plan)) : M (Option Plan) := fun s => do
  let state ← saveState
  let (p,s) ← go s
  if p.isNone then state.restore
  return (p,s)

/-- Tries to plan the application of the rule `r` to a legality or plot goal at the probe `i` and
body `body`. -/
def plan? (i body : Expr) (r : Rule Expr) : M (Option Plan) :=
  commitPlan <| withReducibleAndInstances do
    let (ps,bis,t) ← forallMetaTelescope (← inferType r.head)
    let t := t.consumeMData
    unless isLegal t || isPlot t do return none
    if isPlot t then unless ← isDefEq (t.getArg! 0) i do return none
    let (pat,xs) ← if isLegal t then pattern i t.appArg!
      else pure (mkApp t.appArg! (.bvar 0), #[])
    let args := body.getAppArgs
    let tgt := body.getBoundedAppFn (args.size - r.arity)
    unless ← unifyArgs i pat tgt do return none
    -- Resolve instance implicit parameters.
    for p in ps, bi in bis do
      if bi.isInstImplicit && !(← p.mvarId!.isAssigned) then
        let ty ← instantiateMVars (← inferType p)
        let .some inst ← trySynthInstance ty | do
          note m!"\nNote: instance not found ({r.head}):{indentExpr ty}"
          trace[NSA.legal] "instance not found ({r.head}):{indentExpr ty}"
          return none
        unless ← isDefEq p inst do return none
    for x in xs do
      unless ← x.mvarId!.isAssigned do
        -- Attempt synthesis, e.g. to support legality rules like
        -- Legal (fun (I : Obj) [Testable I] => @op I).
        let ty ← instantiateMVars (← inferType x)
        unless ← isProp ty do return none
        unless ← isClass? ty <&> Option.isSome do return none
        let .some inst ← trySynthInstance ty | do
          note m!"\nNote: instance not found ({r.head}):{indentExpr ty}"
          trace[NSA.legal] "instance not found ({r.head}):{indentExpr ty}"
          return none
        unless ← isDefEq x inst do return none
    let mut sides := #[]
    for p in ps do
      unless ← p.mvarId!.isAssigned do
        unless ← isProp (← inferType p) do
          trace[NSA.legal] "unassigned parameter ({r.head}): {p}"
          return none
        sides := sides.push p.mvarId!
    let h := mkAppN r.head ps
    let h := if isLegal t then mkApp h i else h
    return some {
      start := h, sides,
      args := xs ++ ((args.extract r.arity).map (fam i)) }

/-- Instantiate, requiring all solver-created metavariables resolved. -/
def freeze (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if ← hasAssignableMVar e then
    throwError "unresolved parameters during legality:{indentExpr e}"
  if e.hasExprMVar then
    for m in ← getMVars e do
      if (← m.getDecl).depth ≥ (← getMCtx).depth then
        throwError "unresolved metavariable during legality: {mkMVar m}"
  return e

/-- Each side condition is a proposition parameter. -/
def side (solve : Solve) (id : MVarId) : M Unit := do
  unless ← id.isAssigned do
    let t ← freeze (← id.getType)
    let t := t.consumeMData
    if isLegal t || isPlot t then
      let pf ← freeze (← solve t)
      unless ← occursCheck id pf do throwError "cyclic legality side condition"
      id.checkNotAssigned `legal
      id.assign pf
    else id.assumption

/-- Executes a plan by solving its side goals and recursively proving each argument. -/
def execute (solve : Solve) (p : Plan) : M Expr := do
  for id in p.sides do side solve id
  let mut h ← freeze p.start
  for x in p.args do
    let f ← mkAppM ``Plot.app #[h]
    let g := mkApp f (← freeze x)
    let t ← inferType g
    h := mkApp g (← solve t.bindingDomain!)
  return h

/-- Unifies a goal with the conclusion of `plot_fun` and returns the partially applied lemma with
its argument type. -/
def plotFunAt (goal : Expr) : MetaM (Expr × Expr) := do
  let t ← mkConstWithFreshMVarLevels ``plot_fun
  let (ps,_,out) ← forallMetaTelescope (← inferType t)
  unless ← isDefEq out goal do
    throwError "cannot abstract legality goal:{indentExpr goal}"
  let argType ← freeze (← inferType ps.back!)
  return (← instantiateMVars (mkAppN t ps.pop),argType)

/-- Proves a function-plot goal by introducing another probe and solving the body. -/
def abstractFun (solve : Solve) (goal : Expr) : M Expr := do
  let (f,argType) ← plotFunAt goal
  let arg ← forallBoundedTelescope argType (some 4) fun xs b =>
    scopedFrame do
      addHyp xs.back!
      mkLambdaFVars xs (← solve b)
  return mkApp f arg

/-- Unfold the definition of Legal. -/
def solveLegal (solve : Solve) (goal : Expr) : M Expr := do
  let some t ← delta? goal | throwError "expected Legal"
  forallBoundedTelescope t (some 1) fun xs b =>
    scopedFrame do mkLambdaFVars xs (← solve b)

/-- Applies a meta function to the body of a probe-indexed family under a fresh local variable. -/
def mapBody (i b : Expr) (f : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `i (idxType i) fun x => do
    return (← f (b.instantiate1 x)).abstract #[x]

/-- Canonicalizes a family body by rewriting structure projections to their projection functions. -/
def canon (i b : Expr) : MetaM Expr := do
  let t ← betaHead b
  if t.getAppFn.isProj then
    return ← mapBody i t fun e => do
      if let .proj name idx s := e.getAppFn then
        if let some n := (getStructureInfo? (← getEnv) name).bind (·.getProjFn? idx) then
          let ty ← whnf (← inferType s)
          if ty.isAppOf name && (← getEnv).contains n then
            let p := mkApp (mkAppN (mkConst n ty.getAppFn.constLevels!) ty.getAppArgs) s
            return mkAppN p e.getAppArgs
      return e
  return t

/-- Reduces a probe-indexed family body by unfolding or weakening transfer terms and then
canonicalizing it. -/
def reduce (i b : Expr) : MetaM Expr := do
  let t ← mapBody i b fun e => do
    if let some d ← TransferMeta.unfolded? e then return d
    TransferMeta.weak e
  canon i t

/-- Tries to prove a plot goal for a constant body using `legal_auto`. -/
def constantValue? (goal i x : Expr) : MetaM (Option Expr) :=
  observing? do
    let t ← inferType x
    let t := match ← TransferMeta.internalDataType? t with
    | some d => d.type
    | _ => t
    let h ← mkAppOptM ``legal_auto #[some t, none, none, none, some x]
    let pf := mkApp h i
    expect goal pf
    return pf

/-- Checks whether the type of the family body is a function type. -/
def isArrowGoal (i b : Expr) : MetaM Bool :=
  withLocalDeclD `i (idxType i) fun x => do
    return (← whnf (← inferType (b.instantiate1 x))).isForall

/-- Solves a plot goal: uses the identity rule on a bound variable, the proof law for propositions,
and the constant case, before applying rules. -/
def solvePlot (solve : Solve) (goal i body : Expr) : M Expr := do
  if body == .bvar 0 then return mkApp (mkConst ``plot_id) i
  let u := goal.getAppFn.constLevels!.head!
  if (← normalizeLevel u).isZero then
    -- canonical law for proofs
    return mkApp3 (mkConst ``plot_proof) i (goal.getArg! 1) goal.appArg!
  if !body.hasLooseBVars then
    if let some pf ← constantValue? goal i body then return pf
  if body.isLambda then return ← abstractFun solve goal
  let n := body.getAppNumArgs
  if let some k := getKey? body then
    let mut eta := false
    for r in ((← get).rules.find? k).getD [] do
      if r.arity > n then eta := true
      else if let some p ← plan? i body r then
        trace[NSA.legal] "local rule {r.head}"
        return ← execute solve p
    for r in ((ext.getState (← getEnv)).find? k).getD [] do
      if (← getEnv).contains r.head then
        if r.arity > n then eta := true
        else if let some p ← plan? i body {r with head := ← mkConstWithFreshMVarLevels r.head} then
          trace[NSA.legal] "rule {r.head}"
          return ← execute solve p
    if eta && (← isArrowGoal i body) then return ← abstractFun solve goal
  let t ← reduce i body
  if t != body then return ← solve (mkApp goal.appFn! (fam i t))
  throwError "no legality rule for:{indentExpr goal}{(← get).notes}"

/-- Bounded recursion implementing `run`; the first argument limits the depth. -/
def runAux (recursionLimit : Nat) (goal : Expr) : M Expr :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 =>
    let go : M Expr := do
      Core.checkSystem "legal"
      let goal := (← instantiateMVars goal).consumeMData
      if isLegal goal then return ← solveLegal (runAux bound) goal
      unless isPlot goal do throwError "expected Legal or Plot:{indentExpr goal}"
      let i := goal.getArg! 0
      let body ← canon i (← point goal.appArg!)
      let key := (i,body)
      if let some pf? := (← get).cache[key]? then
        let some pf := pf? | throwError "cycle in legality rules:{indentExpr goal}"
        expect goal pf
        return pf
      modify fun s => { s with cache := s.cache.insert key none }
      let norm := mkApp goal.appFn! (fam i body)
      let notes := (← get).notes
      let pf ← solvePlot (runAux bound) norm i body
      expect goal pf
      modify fun s => { s with notes, cache := s.cache.insert key (some pf) }
      return pf
    fun s => withIncRecDepth <|
      withTraceNode `NSA.legal (fun _ => return m!"{goal}") (go s)

/-- Runs the legality solver on a goal with a large fuel bound. -/
def run (goal : Expr) : M Expr :=
  runAux 1000000000 goal
/-- Proves a legality goal with the local context hypotheses as rules and validates the resulting
proof. -/
def prove (goal : Expr) : MetaM Expr := withNewMCtxDepth do
  let go : M Expr := do
    for d in ← getLCtx do
      unless d.isImplementationDetail do addHyp d.toExpr
    run goal
  let (pf,_) ← go {}
  let pf ← freeze pf
  TransferMeta.validate pf
  expect goal pf
  return pf

end LegalMeta

/-- Prove legality by registered rules. Use `set_option trace.NSA.legal true`
to see rule applications. -/
scoped syntax (name := legalTac) &"legal" : tactic

open Lean Meta Elab Tactic

/-- The `legal` tactic: closes a goal by the legality prover. -/
@[tactic legalTac] def evalLegal : Tactic := fun _ =>
  liftMetaTactic fun g => g.withContext do
    g.checkNotAssigned `legal
    g.assign (← LegalMeta.prove (← instantiateMVars (← g.getType)))
    return []

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab Tactic

namespace LegalMeta

/-- Builds the `Plot` statement for the probe `i` and family `f`. -/
def mkPlot (i f : Expr) : MetaM Expr :=
  mkAppOptM ``Plot #[some i, none, none, none, some f]

/-- Build flat premise: at a single probe, introduce n plots. -/
def flat (i : Expr) (body : Expr) (n : Nat) : MetaM Expr :=
  match n with
  | 0 => mkPlot i (fam i body)
  | n+1 => withIncRecDepth do
    let dom ← mapBody i body fun e => do
      let .forallE _ d .. ← whnf (← inferType e) | throwError "too many legal_intro variables"
      return d
    withLocalDeclD `x (mkForall `i .default (idxType i) dom) fun x => do
      let hx ← mkPlot i x
      let b ← betaHead (mkApp body (mkApp x (.bvar 0)))
      mkForallFVars #[x] (mkForall `hx .default hx (← flat i b n))

/-- Prove nested goal from flat premise. `hs` collects plots at current probe. -/
def nest (goal premise : Expr) (hs : Array Expr) (n : Nat) : MetaM Expr :=
  match n with
  | 0 => do
    hs.foldlM (init := mkApp premise (goal.getArg! 0)) fun f h => do
      return mkApp2 f (← instantiateMVars (← inferType h)).appArg! h
  | n+1 => withIncRecDepth do
    let (f,argType) ← plotFunAt goal
    let arg ← forallBoundedTelescope argType (some 4) fun xs b => do
      let hs ← hs.mapM fun h => mkAppM ``Plot.reindex #[h,xs[1]!]
      mkLambdaFVars xs (← nest b premise (hs.push xs.back!) n)
    return mkApp f arg

/-- Builds the introduction rule and premise for a `Legal` goal after introducing `n` variables. -/
def introRule (goal : Expr) (n : Nat) : MetaM (Expr × Expr) := do
  unless isLegal goal do throwError "expected Legal"
  let premise ← withLocalDeclD `I (mkConst ``Probe) fun i => do
    mkForallFVars #[i] (← flat i goal.appArg! n)
  let some t ← delta? goal | throwError "expected Legal"
  let proof ← withLocalDeclD `h premise fun h =>
    forallBoundedTelescope t (some 1) fun xs b => do
      mkLambdaFVars (#[h] ++ xs) (← nest b h #[] n)
  return (proof,premise)

/-- The core of the `legal_intro` tactic: introduces a probe and pairs of names into a legality
goal. -/
def legalIntro (g : MVarId) (names : Array Name) : MetaM MVarId :=
  g.withContext do
  g.checkNotAssigned `legal_intro
  unless names.size % 2 == 1 do throwError "give probe name and pairs of names"
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let (rule,premise) ← withNewMCtxDepth do
    let (rule,premise) ← introRule goal (names.size / 2)
    let rule ← freeze rule
    TransferMeta.validate rule
    return (rule, ← freeze premise)
  let x ← mkFreshExprSyntheticOpaqueMVar premise (← g.getTag)
  g.assign (mkApp rule x)
  return (← x.mvarId!.introN names.size names.toList).2

end LegalMeta

/-- To prove legality, introduce plots on a probe. Give the name of the probe,
and names for variables and plot hypotheses (two names per variable). -/
scoped syntax (name := legalIntroTac) &"legal_intro" (ppSpace colGt ident)+ : tactic

/-- The `legal_intro` tactic. -/
@[tactic legalIntroTac] def evalLegalIntro : Tactic := fun stx =>
  liftMetaTactic fun g => return [← LegalMeta.legalIntro g (stx[1].getArgs.map (·.getId))]

end OAI.NumberTheory.RankCircuits.NSA

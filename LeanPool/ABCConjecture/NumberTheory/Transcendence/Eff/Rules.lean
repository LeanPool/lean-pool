/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Steps
public meta import Lean.Meta.DiscrTree.Basic
public meta import Lean.Meta.SynthInstance

/-!
# eff rule selection, matching and application

A rule is a lemma, equipped with a sequence of eliminations: specializing
ALLs, applying arrows, taking projections. This gives a pattern (a task
which we can match to a goal), subgoals to solve (arrow inputs), and a proof
builder. A lemma can give rise to multiple rules; we generate them when
registering the lemma.

Also precomputed: discrimination keys. We want the task operator (getE or
a custom operator), head symbols of arguments (under lambdas) and one level
of arguments to these. To support the common case of many rules like
`getE (X = Y)`, distinguished by the type, we look inside implicit type
arguments too (head reduced at instance transparency).

Within a bucket we match by definitional equality, with some extra effort to
get good instantiations in the case of a syntactic match.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.Effective.Tactic

open Lean Meta

/-! ## Shared machinery -/

/-- Beta and zeta (but not zetaDelta); strip metadata. Works on open terms too. -/
def strip (e : Expr) : MetaM Expr :=
  recurse 1024 e
where
  recurse (fuel : Nat) (e : Expr) : MetaM Expr :=
    match fuel with
    | 0 => return e
    | remaining + 1 => do
      match e.getAppFn with
      | .mdata _ f =>
        withIncRecDepth <| recurse remaining (mkAppN f e.getAppArgs)
      | .letE _ _ v b _ =>
        withIncRecDepth <| recurse remaining (mkAppN (b.instantiate1 v) e.getAppArgs)
      | .lam .. =>
        if e.isApp then withIncRecDepth <| recurse remaining e.headBeta
        else return e
      | _ => return e

/-- Canonical key head for value arguments of tasks, and their fields.
Beta, zeta, reducible aliases; preserve projections. Works also under binders. -/
def keyHead (e : Expr) : MetaM Expr :=
  recurse 1024 e
where
  recurse (fuel : Nat) (e : Expr) : MetaM Expr :=
    match fuel with
    | 0 => return e
    | remaining + 1 => withReducible do
      let e ← strip e
      match e.getAppFn with
      | .const name us =>
        if ← isProjectionFn name then return e
        if let some ci ← getUnfoldableConst? name then
          if let some v := ci.value? then
            let f := v.instantiateLevelParams ci.levelParams us
            return ← withIncRecDepth <| recurse remaining (mkAppN f e.getAppArgs)
        return e
      | .fvar id =>
        if let some val ← id.getValue? then
          return ← withIncRecDepth
            <| recurse remaining (mkAppN (← instantiateMVars val) e.getAppArgs)
        return e
      | _ => return e

/-! ## Syntactic matching help for defeq -/

private structure Seeds where
  seen : Std.HashSet (Expr × Expr) := {}
  values : Std.HashMap MVarId Expr := {}

private def sameHead (f g : Expr) : Bool :=
  match f, g with
  | .const c _, .const d _ => c == d
  | _, _ => f == g

/-- Collect candidate arguments for pattern metavariables, syntactically.
May run under binders (locally well-typed but loose indices). -/
private def collectSeeds (pat target : Expr) : StateRefT Seeds MetaM Unit :=
  recurse 1024 pat target
where
  recurse (fuel : Nat) (pat target : Expr) : StateRefT Seeds MetaM Unit :=
    match fuel with
    | 0 => pure ()
    | remaining + 1 => do
      unless pat.hasExprMVar do return
      Meta.withIncRecDepth do
        let key := (pat, target)
        if (← get).seen.contains key then return
        modify fun st => { st with seen := st.seen.insert key }
        let pat ← strip pat
        if let .mvar m := pat then
          if !target.hasLooseBVars && !(← get).values.contains m then
            modify fun st => { st with values := st.values.insert m target }
          return
        let target ← strip target
        if pat.isApp && sameHead pat.getAppFn target.getAppFn &&
            pat.getAppNumArgs == target.getAppNumArgs then
          for p in pat.getAppArgs, v in target.getAppArgs do
            recurse remaining p v
        else if pat.isLambda && target.isLambda || pat.isForall && target.isForall then
          recurse remaining pat.bindingDomain! target.bindingDomain!
          recurse remaining pat.bindingBody! target.bindingBody!
        else
          let p ← keyHead pat
          let v ← keyHead target
          unless p == pat && v == target do recurse remaining p v

/-- Test whether a metavariable is assignable and remains an unresolved rule parameter. -/
def isOpenParam (m : MVarId) : MetaM Bool := do
  return (← m.isAssignable) && !(← m.isAssignedOrDelayedAssigned) &&
    !(← m.getKind).isSyntheticOpaque

/-- Try TC synthesis for an open parameter. -/
def fillTC (m : MVarId) (groundOnly := false) : MetaM Bool := do
  unless ← isOpenParam m do return false
  m.withContext do
    let ty ← instantiateMVars (← m.getType)
    if groundOnly && ty.hasExprMVar then return false
    if (← isClass? ty).isNone then return false
    if let .some v ← trySynthInstance ty then
      isDefEq (mkMVar m) v
    else return false

/-- Make a first pass assigning pattern params in dependency order. -/
def seedMatch (params : Array MVarId) (pat target : Expr) : MetaM Unit := do
  if !pat.hasExprMVar then return
  let (_, seeds) ← (collectSeeds pat target).run {}
  for m in params do
    if let some arg := seeds.values[m]? then
      if (← isOpenParam m) && (← isDefEq (mkMVar m) arg) then continue
    discard <| fillTC m true


/-! ## Index -/

/-- An encoded key path with subtree boundaries for discrimination tree lookup. -/
structure Path where
  /-- The discrimination tree keys in preorder. -/
  keys : Array DiscrTree.Key := #[]
  /-- For each key, the index just after its encoded subtree. -/
  stops : Array Nat := #[] -- first index after subtree
  deriving Inhabited

/-- The number of keys that are not wildcards. -/
def Path.specificity (p : Path) : Nat := p.keys.countP (· != .star)

namespace Index

/-- The encoding modes distinguishing the task head from its value arguments. -/
inductive Mode where
  | root
  | value
  | type
  deriving BEq

/-- Given a constant's (possible) binder, whether to index this argument. -/
private def argMode? (ty : Expr) : Option Mode :=
  if let .forallE _ d _ bi := ty then
    if d.isSort && d.sortLevel! != Level.zero then some .type
    else if bi.isExplicit then some .value
    else none
  else none

/-- While encoding patterns, use wildcard for fvars not in the fixed context. -/
structure Input where
  /-- The local context used to classify variables while encoding a task. -/
  locals : LocalContext
  /-- Whether to encode an input as a rule pattern instead of a concrete query. -/
  pattern : Bool

private def mark (key : DiscrTree.Key) (path : Path) : Path :=
  ⟨path.keys.push key, path.stops.push (path.keys.size + 1)⟩

private def wild (ctx : Input) (path : Path) : Path :=
  mark (if ctx.pattern then .star else .other) path

/-- Depth-limited keys; custom use of DiscrTree (we just need a trie and
are *not* using keys per its arity convention). A value may be a lambda;
we look at its body and try to be independent of eta expansion. -/
private def encodeNode (ctx : Input) (mode : Mode) (depth : Nat)
    (path : Path) (e : Expr) (lams : Nat := 0) : MetaM Path :=
  recurse 1024 ctx mode depth path e lams
where
  recurse (fuel : Nat) (ctx : Input) (mode : Mode) (depth : Nat)
    (path : Path) (e : Expr) (lams : Nat := 0) : MetaM Path :=
    match fuel with
    | 0 => pure (wild ctx path)
    | remaining + 1 => do
      if ctx.pattern && mode == .value && lams == 0 then
        if DiscrTree.hasNoindexAnnotation e then return wild ctx path
        if ← isProof e then return wild ctx path
      withIncRecDepth do
        let e ← match mode with
          | .root => pure e
          | .value => keyHead e
          | .type => withTransparency .instances (whnf e)
        if let .lam n d b bi := e then
          return ← withLocalDecl n bi d fun x =>
            recurse remaining ctx mode depth path (b.instantiate1 x) (lams + 1)
        let count := e.getAppNumArgs - lams
        match e.getAppFn with
        | .const c _ =>
          if ctx.pattern && mode == .type && (← isProjectionFn c) then
            return wild ctx path
          let pos := path.keys.size
          let mut path := mark (.const c count) path
          if mode != .type && depth != 0 && count != 0 then
            let mut ty := (← getAsyncConstInfo c).sig.get.type.consumeMData
            let args := e.getAppArgs
            for i in [:count] do
              unless ty.isForall do break
              if let some am := argMode? ty then
                path ← recurse remaining ctx am (depth-1) path args[i]!
              ty := ty.bindingBody!.consumeMData
            path := { path with stops := path.stops.set! pos path.keys.size }
          return path
        | .forallE .. => return mark .arrow path
        | .sort .. => return mark .other path
        | .lit val => return mark (.lit val) path
        | .fvar id =>
          if ctx.locals.contains id then return mark (.fvar id count) path
          else return wild ctx path
        | _ => return wild ctx path

/-- Encode the head and arguments of a task for the discrimination tree. -/
def encode (ctx : Input) (task : Expr) : MetaM Path :=
  encodeNode ctx .root 2 {} task


/-- Find the entries whose key patterns match the encoded task, respecting wildcard subtree
boundaries. -/
def lookup {α : Type} (tree : DiscrTree α) (path : Path) : Array α := Id.run do
  let mut matches_ := #[]
  if let some node := tree.root.find? path.keys[0]! then
    matches_ := visit path.keys.size 1 node matches_
  if let some node := tree.root.find? .star then
    if let .node vs _ := node.force.val then
      matches_ := matches_ ++ vs.reverse
  return matches_
where
  visit (fuel : Nat) (i : Nat) (node : DiscrTree.Trie α) (acc : Array α) : Array α :=
    match fuel with
    | 0 => acc
    | remaining + 1 => Id.run do
      match node.force with
      | ⟨.chain childKey child, _⟩ =>
        let some key := path.keys[i]? | return acc
        if childKey == .star then
          return visit remaining path.stops[i]! child acc
        if childKey == key then
          return visit remaining (i + 1) child acc
        return acc
      | ⟨.node values children, _⟩ =>
        let some key := path.keys[i]? | return acc ++ values.reverse
        let some first := children[0]? | return acc
        let found := children.binSearch (key, default) (fun a b => a.1 < b.1)
        let acc := if let some (_, child) := found then visit remaining (i + 1) child acc else acc
        if first.1 == .star then
          return visit remaining path.stops[i]! first.2 acc
        return acc

end Index


/-! ## Rule representation -/

/-- An elimination step applying or unpacking evidence for a task. -/
inductive Elim where
  | spec (x : Expr)
  | arg (A B : Expr)
  | fst (A B : Expr)
  | snd (A B : Expr)
  | unensure

/-- A sequence of eliminations turning evidence for a source claim into evidence for a resulting
task. -/
structure Plan where
  /-- The effective claim that supplies the starting evidence. -/
  claim : Claim
  /-- The expression giving the proof of the starting claim. -/
  proof : Expr
  /-- The elimination steps in the order in which they are applied. -/
  steps : Array Elim := #[]
  /-- The task obtained after all the elimination steps. -/
  result : Expr
  deriving Inhabited

/-- List the argument tasks that must be solved to apply the plan. -/
def Plan.subgoals (p : Plan) : Array Expr :=
  p.steps.filterMap fun
    | .arg A _ => some A
    | _ => none

/-- Try to recover usable evidence for the source claim in the given environment. -/
def Plan.source? (p : Plan) (env : Expr) : Option Evidence :=
  p.claim.evidence? env p.proof

/-- Complete plan. Arguments in order of `subgoals`. The source evidence
can first be checked for scope by `Evidence.uniform?`. -/
def Plan.build (p : Plan) (env : Expr) (src : Evidence)
    (args : Array Evidence) : Evidence := Id.run do
  let mut ev := src
  let mut i := 0
  for step in p.steps do
    match step with
    | .spec x => ev := ev.spec x
    | .arg A B =>
      ev := ev.apply env A B args[i]!
      i := i + 1
    | .fst A B => ev := ev.fst env A B
    | .snd A B => ev := ev.snd env A B
    | .unensure => ev := ev.unensure
  return ev

/-- Append an elimination step and record the new task it produces. -/
def Plan.more (p : Plan) (step : Elim) (result : Expr) : Plan :=
  { p with steps := p.steps.push step, result }


/-- Apply a monadic expression transformation throughout the claim and its elimination plan. -/
def Plan.mapExprM {m : Type → Type} [Monad m] (f : Expr → m Expr) (p : Plan) : m Plan := do
  let claim ← match p.claim with
    | .can A => returnClaim (.can (← f A))
    | .runs s e A => returnClaim (.runs (← f s) (← f e) (← f A))
  let steps ← p.steps.mapM fun step => do
    match step with
    | .spec x => return Elim.spec (← f x)
    | .arg A B => return .arg (← f A) (← f B)
    | .fst A B => return .fst (← f A) (← f B)
    | .snd A B => return .snd (← f A) (← f B)
    | .unensure => return .unensure
  return { claim, steps, proof := ← f p.proof, result := ← f p.result }
where
  returnClaim (c : Claim) := (pure c : m Claim)

/-- Apply an expression transformation throughout the claim and its elimination plan. -/
def Plan.mapExpr (f : Expr → Expr) (p : Plan) : Plan := p.mapExprM (m := Id) f

/-- The source of a rule, either a local hypothesis or a declaration registered with the effect
attribute. -/
inductive Origin where
  /-- A declaration registered through `[effect]`.
  If registered locally it may have used non-exported definitions. -/
  | attributeRule (declName : Name) (localAttr : Bool)
  | hyp
  deriving Inhabited

/-- The rule's origin, priority, and universe-parameter names. -/
structure RuleInfo where
  /-- The local hypothesis or attribute declaration that supplied the rule. -/
  origin : Origin := .hyp
  /-- The priority used to order candidate rules. -/
  priority : Nat := eval_prio default
  /-- The names of universe parameters to instantiate when trying the rule. -/
  levels : List Name := []
  deriving Inhabited

/-- An indexed elimination plan with its type parameters and matching priority. -/
structure Rule extends RuleInfo where
  /-- The number of non-wildcard keys in the indexed rule pattern. -/
  specificity : Nat
  /-- Parameter types. Bvars referencing previous parameters. -/
  types : Array Expr
  /-- Conclusion pattern and application template; bvars referencing all parameters. -/
  plan : Plan
  deriving Inhabited


/-- A discrimination tree indexing effective proof-search rules. -/
abbrev RuleTree := DiscrTree Rule
/-- A batch of rules paired with their discrimination tree paths. -/
abbrev Entry := Array (Array DiscrTree.Key × Rule)

/-- Insert every indexed rule in the batch into the discrimination tree. -/
def addRules (tree : RuleTree) (rules : Entry) : RuleTree :=
  letI : BEq Rule := ⟨fun _ _ => false⟩
  rules.foldl (fun t (keys, rule) => DiscrTree.insertKeyValue t keys rule) tree

/-- Prefer greater priority first and more specific patterns at equal priority. -/
def Rule.before (r s : Rule) : Bool :=
  r.priority > s.priority ||
    (r.priority == s.priority && r.specificity >= s.specificity)

/-! ## Compiling -/

private structure RuleParams where
  args : Array Expr := #[]
  types : Array Expr := #[]

private def RuleParams.push (ps : RuleParams) (x ty : Expr) : RuleParams :=
  { args := ps.args.push x, types := ps.types.push (ty.abstract ps.args) }

/-- Elaborate a claim type under `∀`s. -/
def forallClaim {α : Type} (ty : Expr) (k : Array Expr → Claim → MetaM α) :
    MetaM α := withDefault <| go 1024 ty #[]
where
  go (fuel : Nat) (ty : Expr) (args : Array Expr) : MetaM α :=
    match fuel with
    | 0 => throwError "eff: claim depth exhausted"
    | remaining + 1 => do
      let ty ← whnfCore ty
      if let some c := claim? ty then return ← k args c
      withIncRecDepth do
        if let .forallE n t b bi := ty then
          withLocalDecl n bi t fun x => go remaining (b.instantiate1 x) (args.push x)
        else if let some ty ← unfoldDefinition? ty then go remaining ty args
        else throwError "expected Eff, Can or Runs statement"

/-- Don't index structural arrows, conjunctions, etc.: the solver has
built-in introduction rules instead. Also avoid indexing under raw existential
constructors unfolded from an alias; that can cause lots of collisions. -/
private def wantRule (A : Expr) (unfolded : Bool) : Form → Bool
  | .atom => !(A.isAppOf ``ETask.mk)
  | .all .. => A.isAppOf ``getE
  | .some .. | .ensure .. => !unfolded
  | _ => false

/-- Compile a proof (possibly under `∀`s) into rules for use later.
Any free variables must still be valid when using these rules. If using
level parameters in `info`, must start in an empty context. -/
def compileRules (info : RuleInfo) (ty proof : Expr) : MetaM Entry := do
  let ctx : Index.Input := { locals := ← getLCtx, pattern := true }
  forallClaim ty fun args claim => do
    let mut ps : RuleParams := {}
    for x in args do ps := ps.push x (← inferType x)
    go 1024 ctx ps { claim, proof := mkAppN proof args, result := claim.task } false #[]
where
  go (fuel : Nat) (ctx : Index.Input) (ps : RuleParams) (p : Plan)
      (unfolded : Bool) (out : Entry) : MetaM Entry :=
    match fuel with
    | 0 => throwError "eff: rule compilation depth exhausted"
    | remaining + 1 => withIncRecDepth do
      let A ← normalize p.result
      let shape ← form A
      let initial := ps.args.isEmpty && p.steps.isEmpty && !unfolded &&
        (info.origin matches .hyp)
      let mut out := out
      if initial || wantRule A unfolded shape then
        let path ← Index.encode ctx A
        if initial || path.keys[0]! != .star then
          let p := { p with result := A }
          let rule : Rule := { info with
            types := ps.types, specificity := path.specificity,
              plan := p.mapExpr (·.abstract ps.args) }
          out := out.push (path.keys, rule)
      match shape with
      | .all scope _ =>
        withLocalDecl scope.name scope.bi scope.α fun x =>
          go remaining ctx (ps.push x scope.α) (p.more (.spec x) (scope.atArg x)) false out
      | .arrow b c => go remaining ctx ps (p.more (.arg b c) c) false out
      | .both b c =>
        out ← go remaining ctx ps (p.more (.fst b c) b) false out
        go remaining ctx ps (p.more (.snd b c) c) false out
      | .ensure _ b => go remaining ctx ps (p.more .unensure b) false out
      | .atom =>
        if let some b ← expand? A then go remaining ctx ps { p with result := b } true out
        else return out
      | .some .. | .idle => return out

/-! ## Matcher -/

/-- Used for proposition side conditions (not class arguments, which are
always tried with TC synthesis first). Success should not leave new
unsolved metavariables. -/
abbrev Discharger := Expr → MetaM (Option Expr)

/-- The default discharger for elementary side conditions in a rule match. -/
def dischargeBasic : Discharger := fun p => withReducible do
  let p ← strip (← instantiateMVars p)
  if p.isConstOf ``True then return some (mkConst ``True.intro)
  if p.isAppOfArity ``Eq 3 then
    let x := p.getArg! 1
    if ← isDefEq x p.appArg! then return some (← mkEqRefl x)
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let t ← strip (← instantiateMVars decl.type)
      if sameHead p.getAppFn t.getAppFn && (← isDefEq p t) then
        return some decl.toExpr
  return none

/-- Transparency, discharge, and fallback settings used to match rules against tasks. -/
structure MatchConfig where
  /-- The transparency mode used in definitional equality checks. -/
  transparency : TransparencyMode := .instances
  /-- The function for attempting side conditions not fixed by the target. -/
  discharge : Discharger := dischargeBasic
  /-- Also try plain definitional equality if syntax-assisted matching fails. -/
  fallback : Bool := true

/-- The universe levels and expression arguments used to specialize a rule. -/
structure RuleSubst where
  /-- The instantiated universe arguments of the rule. -/
  levels : List Level
  /-- The instantiated term arguments of the rule. -/
  args : Array Expr

/-- Instantiate the universe parameters and abstracted variables in a rule expression. -/
def RuleSubst.apply (s : RuleSubst) (r : Rule) (e : Expr) : Expr :=
  (e.instantiateLevelParams r.levels s.levels).instantiateRev s.args

/-- Create fresh metavariables for the universe and term parameters of the rule. -/
def Rule.fresh (r : Rule) : MetaM RuleSubst := do
  let us ← r.levels.mapM fun _ => mkFreshLevelMVar
  let mut s : RuleSubst := ⟨us, #[]⟩
  for ty in r.types do
    let x ← mkFreshExprMVar (s.apply r ty)
    s := { s with args := s.args.push x }
  return s


/-- Determine whether the rule remains available in the current environment. -/
def Rule.enabled (r : Rule) : MetaM Bool := do
  match r.origin with
  | .hyp => return true
  | .attributeRule name localAttr =>
    let env ← getEnv
    if !env.isExporting then return true
    if localAttr then return false
    return env.contains name

/-- The trace label identifying the origin of the rule. -/
def Rule.label (r : Rule) : MessageData :=
  match r.origin with
  | .attributeRule name _ => .ofConstName name
  | .hyp =>
    let f := r.plan.proof.getAppFn
    if f.hasLooseBVars then "local" else .ofExpr f

private def pending (args : Array Expr) (minIndex : Nat) : MetaM (Array MVarId) := do
  let (_, st) ← (args.forM (fun e => Meta.collectMVars e)).run {}
  st.result.filterM fun m => do
    return (← m.getDecl).index >= minIndex && !(← m.isDelayedAssigned)

private def fillOne (cfg : MatchConfig) (m : MVarId) : MetaM Bool := do
  if ← fillTC m then return true
  unless ← isOpenParam m do return false
  m.withContext do
    let p ← instantiateMVars (← m.getType)
    if ← isProp p then
      if let some h ← cfg.discharge p then isDefEq (mkMVar m) h
      else return false
    else return false

private def fillPending (cfg : MatchConfig) (s : RuleSubst) (minIndex : Nat) :
    MetaM (Option RuleSubst) := do
  let mut todo ← pending s.args minIndex
  for _ in [:4] do
    if todo.isEmpty then break
    let mut progress := false
    for m in todo do
      if ← fillOne cfg m then progress := true
    todo ← pending s.args minIndex
    unless progress do break
  if let some m := todo[0]? then
    m.withContext do
      trace[EffMatch] "unresolved parameter: {mkMVar m} : {← m.getType}"
    return none
  return some { args := ← s.args.mapM instantiateMVars,
                levels := ← s.levels.mapM instantiateLevelMVars }

/-- Try to specialize the rule so that its result is the target task and all its parameters are
resolved. -/
def Rule.match? (r : Rule) (cfg : MatchConfig) (target : Expr) :
    MetaM (Option RuleSubst) := withTransparency cfg.transparency do
  unless ← r.enabled do return none
  trace[EffMatch] "trying {r.label} on {target}"
  let before ← saveState
  let minIndex := (← getMCtx).mvarCounter
  let s ← r.fresh
  let pat := s.apply r r.plan.result
  let finish : MetaM (Option RuleSubst) := do
    unless ← isDefEq (← instantiateMVars pat) target do
      trace[EffMatch] "  mismatch: {pat}"
      return none
    fillPending cfg s minIndex
  let checkpoint ← saveState
  seedMatch (s.args.map (·.mvarId!)) pat target
  if let some subst ← finish then return some subst
  if cfg.fallback && !s.args.isEmpty then
    checkpoint.restore
    if let some subst ← finish then return some subst
  before.restore
  return none

/-- Return the instantiated elimination plan if the rule matches the target task. -/
def Rule.plan? (r : Rule) (cfg : MatchConfig) (target : Expr) :
    MetaM (Option Plan) := do
  let some s ← r.match? cfg target | return none
  return some (r.plan.mapExpr (s.apply r))

end OAI.NumberTheory.Transcendence.Effective.Tactic

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.EffMapDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.DataOps

/-! # Effective semialgebraic closure, basics

The node `ESABase` states basic operations on effective semialgebraic
descriptions. We derive closure under e.g. all propositional operations,
some real arithmetic, and constructions using subtypes.

Most of these operations are registered for the `esa_eff` tactic.

`esa` is the task of effectively describing a semialgebraic map,
via Boolean formulas in integer polynomial signs, query by query.
See `EffDefs`, and `EffMapDefs` for binder macros. In
`OAI.NumberTheory.Transcendence.Effective`.
For general effective tactics `eff`, `eff_intro`, `eff_obtain`, etc.,
see `OAI.NumberTheory.Transcendence.Eff.Tactic`.

* Use `esa_eff` for building algorithms including esa descriptions.
* Use `esa_via g` on goal `esa f` to reduce to `esa g` and `g = f`.
  Also works for other tasks, replacing the **last argument**.
* To decide a sentence (`getE p`): `eff_apply esa.decide`, then
  need `esaC p` (`esa` for constant), often by `esa_eff`.
* To describe a map via graph: `eff_apply esa.of_graph`, then need
  `saQuant` (effective projection property) for output type and
  `esa` of graph relation.
* `saEq` similarly is the task for comparison by equality.
* `eff_unbox` unfolds tasks like `esa` past an eta-expansion
  wrapper. Also `eff_unbox at h`.
* Examples throughout.
* More operations (general algebraic structures,
  finite-dimensional spaces/presentations, ...) in later modules.
-/

/-!
# Automation for effective semialgebraicity

`esa_eff` extends `eff` (same options) with a few search rules.

* For tasks `esa (fun x => ...)` it can match rules, including local
  hypotheses, **up to precomposition**.
* Uses this with rules under the same head symbol. E.g. from `esa f`
  one can handle `esa (fun x => f (g x))` provided one can handle
  `esa g`. Or `esa (fun p => f p.1 p.2)` and
  `esa (fun x => f (g x) (h x))`, by proving the goal for the pair.
  Or `esaC c` and `esa (fun _ => c)`.
* For global lemmas skips precomposition if the domain type is a bare
  variable. It's easiest to write compositional lemmas for those cases.
* Also tries taking off a constant trailing argument (indexing with
  an effective index); and lambda (the other direction, to make a
  function-valued esa by an algorithm given an index).
* Can use the `(unfoldVal := d)` option to allow unfolding in the
  body head position as well, as fallback.
* Uses `[ESACombinators]` (typically via a superclass projection).

Limitations include the same syntactic and uniformity considerations
as `eff`. Solving assumes typical goals with no holes. Use traces
`Eff`, `EffMatch`. For best indexing, try writing related goals
and hypotheses similarly - e.g., if working with membership in a set,
write `esa (fun x => x ∈ S)` rather than `esa S`.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

/-- Basic combinators for the esa search tactic. -/
class ESACombinators : Prop where
  comp : Can (ECODE X Y Z, ALL (f : Y → Z) (g : X → Y),
    esa f ⟶ₑ esa g ⟶ₑ esa (fun x => f (g x)))
  app : Can (ECODE X,
    ALL (ι : Type) [ERep ι] (Y : ι → Type) [∀ i, SACode (Y i)]
      (f : X → ∀ i, Y i) (i : ι),
      esa f ⟶ₑ getE i ⟶ₑ esa (fun x => f x i))
  pi : Can (ECODE X,
    ALL (ι : Type) [ERep ι] (Y : ι → Type) [∀ i, SACode (Y i)]
      (f : X → ∀ i, Y i),
      (INPUT i, esa (fun x => f x i)) ⟶ₑ esa f)

namespace Tactic.ESASearch
meta section

open Lean Meta Search
open Geo.SA

/-- An elaborated effective semialgebraic map task with its two code instances. -/
structure Shape extends Tac.Fn where
  /-- The expression of the domain's semialgebraic code instance. -/
  instX : Expr
  /-- The expression of the codomain's semialgebraic code instance. -/
  instY : Expr
  deriving Inhabited

/-- Recognize an effective semialgebraic map task and recover the representation data. -/
def shape? (e : Expr) : Option Shape := do
  guard <| e.isAppOf ``esa
  let #[x, y, ix, iy, f] := e.getAppArgs | none
  some ⟨Tac.mkFn x y f, ix, iy⟩

/-- Reconstruct the effective task for the semialgebraic map described by the shape. -/
def Shape.task (s : Shape) : Expr :=
  mkApp5 (mkConst ``esa) s.dom s.cod s.instX s.instY s.lam

/-- The discrimination tree key for effective semialgebraic map tasks. -/
def root : DiscrTree.Key := .const ``esa 5

/-- An effective combinator application with its current remaining task and evidence. -/
structure Partial where
  /-- The task remaining after the already supplied arguments. -/
  task : Expr
  /-- The program and proof evidence after the already supplied arguments. -/
  ev : Evidence

/-- Instantiate a combinator. -/
def combinator? (name : Name) (params : Array Expr) : SearchM (Option Partial) := do
  let .some inst ← trySynthInstance (mkConst ``ESACombinators) | return none
  let h := mkApp (mkConst name) inst
  let some (.can task) := claim? (← inferType h) | throwError "expected combinator"
  let some ev ← Search.uniform? (.ofCan (← here) task h) | return none
  let mut p := { task, ev }
  for x in params do
    let .all scope _ ← form p.task | throwError "expected quantifier"
    p := ⟨scope.atArg x, p.ev.spec x⟩
  return some p

/-- Supply one arrow argument to the partially instantiated combinator. -/
def Partial.apply (p : Partial) (arg : Evidence) : SearchM Partial := do
  let .arrow a b ← form p.task | throwError "expected arrow"
  return ⟨b, p.ev.apply (← here) a b arg⟩

/-- Solve the remaining specified number of arguments of an effective combinator. -/
def finish (solve : Solve) (p : Partial) (n : Nat) : SearchM Result := do
  let mut q := p
  for _ in [:n] do
    let .arrow a _ ← form q.task | throwError "expected arrow"
    let some ev ← solve a | return none
    q ← q.apply ev
  return some q.ev

/-! ### Lambda and app -/

/-- The elaborated representation of a family of type-indexed semialgebraic codes. -/
structure Family where
  /-- The type of indices of the family. -/
  idx : Expr
  /-- The effective representation of the index type. -/
  rep : Expr
  /-- The type family indexed by the represented indices. -/
  fam : Expr
  /-- The family of code instances for its component types. -/
  inst : Expr

/-- Assemble the family of codes into a code instance of the dependent product. -/
def Family.instPi (f : Family) : Expr :=
  mkApp4 (mkConst ``SACode.instForallOfERep) f.idx f.rep f.fam f.inst

/-- Recognize a dependent product whose index and component types have the required code
instances. -/
def family? (ty : Expr) : MetaM (Option Family) := withDefault do
  let .forallE n i b _ ← whnf ty | return none
  unless ← isLevelDefEq (← getLevel i) 1 do return none
  let .some rep ← trySynthInstance (mkApp (mkConst ``ERep [1]) i) | return none
  withLocalDeclD n i fun x => do
    let y := b.instantiate1 x
    unless ← isLevelDefEq (← getLevel y) 1 do return none
    let .some inst ← trySynthInstance (mkApp (mkConst ``SACode) y) | return none
    return some ⟨i, rep, ← mkLambdaFVars #[x] y, ← mkLambdaFVars #[x] inst⟩

/-- Try to solve the effective task for a lambda-valued function using the code family of its
values. -/
def lambda? (solve : Solve) (s : Shape) : SearchM Result := do
  unless s.body.isLambda do return none
  let some f ← family? s.cod | return none
  unless ← withDefault (isDefEq f.instPi s.instY) do return none
  trace[Eff] "esa lambda"
  let some p ← combinator? ``ESACombinators.pi
    #[s.dom, s.instX, f.idx, f.rep, f.fam, f.inst, s.lam] | return none
  finish solve p 1

/-- Try to peel an outer application from the function and solve its component tasks. -/
def peel? (solve : Solve) (s : Shape) : SearchM Result := do
  let some (g, i) ← s.toFn.peel? | return none
  let some f ← family? g.cod | return none
  unless ← withDefault (isDefEq (mkApp f.inst i) s.instY) do return none
  trace[Eff] "esa peel"
  let some p ← combinator? ``ESACombinators.app
    #[s.dom, s.instX, f.idx, f.rep, f.fam, f.inst, g.lam, i] | return none
  -- Keep the raw type (may be an alias such as Matrix) for search.
  let .some inst ← trySynthInstance (mkApp (mkConst ``SACode) g.cod) | return none
  unless ← withDefault (isDefEq inst f.instPi) do return none
  let some ev ← solve (Shape.task ⟨g, s.instX, inst⟩) | return none
  finish solve (← p.apply ev) 1

/-! ### Precomposition matching

Try to match the rule against the target function after plugging
a metavariable (function) or tuple of such for the precomposition.
Choose tuple grouping according to projection paths in the rule.
-/

/-- A path of projection indices from the root of a tuple expression. -/
abbrev ProjPath := List Nat

private def prodProj? (e : Expr) : Option (Nat × Expr) :=
  if let .proj ``Prod i p := e.getAppFn then some (i,p)
  else if e.isAppOf ``Prod.fst then e.getAppArgs[2]?.map (0, ·)
  else if e.isAppOf ``Prod.snd then e.getAppArgs[2]?.map (1, ·)
  else none

private def projPath? (x e : Expr) : Option ProjPath :=
  recurse 1024 x e
where
  recurse (fuel : Nat) (x e : Expr) : Option ProjPath :=
    match fuel with
    | 0 => none
    | remaining + 1 => do
      let e := e.consumeMData
      if e == x then return []
      let (i,p) ← prodProj? e
      return i :: (← recurse remaining x p)

/-- Find the tuple projection paths required by the function body. -/
def splits (r : Shape) : MetaM (Std.HashSet ProjPath) := do
  let b ← Tac.shrink r.body
  withLocalDeclD `x r.dom fun x => do
    let go : StateRefT (Std.HashSet ProjPath) MetaM Unit :=
      (b.instantiate1 x).forEach fun e => do
        if let some (_,p) := prodProj? e then
          if let some path := projPath? x p then
            modify (·.insert path)
    return (← go.run {}).2

/-- Reconstruct the tuple expression from its inputs along the paths selected by the split. -/
def tuple (s : Std.HashSet ProjPath) (x y : Expr)
    (path : ProjPath := []) : MetaM Expr :=
  recurse 1024 s x y path
where
  recurse (fuel : Nat) (s : Std.HashSet ProjPath) (x y : Expr) (path : ProjPath := [])
    : MetaM Expr :=
    match fuel with
    | 0 => throwError "sadef: effective tuple depth exhausted"
    | remaining + 1 => withIncRecDepth do
      let t ← whnf y
      if let .const ``PUnit us := t then
        return mkConst ``PUnit.unit us
      if s.contains path && t.isAppOfArity ``Prod 2 then
        let l := t.getArg! 0
        let r := t.getArg! 1
        return mkApp4 (mkConst ``Prod.mk t.getAppFn.constLevels!) l r
          (← recurse remaining s x l (0::path)) (← recurse remaining s x r (1::path))
      return mkApp (← mkFreshExprMVar (← mkArrow x y)) (.bvar 0)

/-- Fill as in the rule matcher in Eff.Rules (TC synthesis or discharger). -/
def fill (cfg : MatchConfig) (args : Array Expr) (minIndex : Nat) : MetaM Bool := do
  let mut todo ← pending
  for _ in [:4] do
    if todo.isEmpty then break
    let mut progress := false
    for m in todo do
      if ← fillOne m then progress := true
    todo ← pending
    unless progress do break
  if let some m := todo[0]? then
    m.withContext do
      trace[EffMatch] "unresolved parameter: {mkMVar m} : {← m.getType}"
    return false
  return true
where
  pending := do
    let (_, st) ← (args.forM (fun e => Meta.collectMVars e)).run {}
    st.result.filterM fun m => do
      return (← m.getDecl).index >= minIndex && !(← m.isDelayedAssigned)
  fillOne m := do
    if ← fillTC m then return true
    unless ← isOpenParam m do return false
    m.withContext do
      let p ← instantiateMVars (← m.getType)
      if ← isProp p then
        if let some h ← cfg.discharge p then return ← isDefEq (mkMVar m) h
      return false

/-- Specialized rule plan and the precomposition. -/
def matchComp? (cfg : MatchConfig) (t : Shape) (rule : Rule) :
    MetaM (Option (Plan × Expr)) := withTransparency cfg.transparency do
  unless ← rule.enabled do return none
  trace[EffMatch] "trying composition: {rule.label} on {t.task}"
  let before ← saveState
  let minIndex := (← getMCtx).mvarCounter
  let s ← rule.fresh
  let some r := shape? (s.apply rule rule.plan.result) | return none
  let checkpoint ← saveState
  let attempt (split : Std.HashSet ProjPath) : MetaM (Option (Plan × Expr)) := do
    let arg ← tuple split t.dom r.dom
    let pat : Shape := { r with
      dom := t.dom
      instX := t.instX
      body := ← Tac.shrink (r.body.instantiate1 arg) }
    seedMatch (s.args.map (·.mvarId!)) pat.task t.task
    unless (← agrees r.cod t.cod) && (← agrees r.instY t.instY) &&
        (← agrees pat.lam t.lam) do
      trace[EffMatch] "composition mismatch: {pat.task}"
      return none
    let pre := mkLambda `x .default t.dom arg
    unless ← fill cfg (s.args.push pre) minIndex do return none
    let s : RuleSubst := ⟨← s.levels.mapM instantiateLevelMVars, ← s.args.mapM instantiateMVars⟩
    return some (rule.plan.mapExpr (s.apply rule), ← instantiateMVars pre)
  if let some p ← attempt {} then return some p
  checkpoint.restore
  let paths ← splits r
  unless paths.isEmpty do
    if let some p ← attempt paths then return some p
  before.restore
  return none
where
  agrees p z := do isDefEq (← instantiateMVars p) z

/-- Try a rule by expressing the target as a composition with its indexed operation. -/
def comp? (solve : Solve) (t : Shape) (rule : Rule) : SearchM Result := do
  let cfg := (← read).config
  if let .attributeRule name _ := rule.origin then
    if cfg.skip.contains name then return none
    -- Prefer spelling those rules in compositional form
    unless rule.plan.result.isAppOfArity ``esa 5 do return none
    if (rule.plan.result.getArg! 0).consumeMData.isBVar then return none
  let some (plan, pre) ← matchComp? cfg.toMatchConfig t rule | return none
  trace[Eff] "esa precompose: {rule.label} with {pre}"
  let some r := shape? plan.result | return none
  let some p ← combinator? ``ESACombinators.comp
    #[t.dom, t.instX, r.dom, r.instX, r.cod, r.instY, r.lam, pre] | return none
  let some ev ← viaPlan solve plan | return none
  finish solve (← p.apply ev) 1

/-- Retrieve candidate rules by the function head key. For an esa task,
keys are (esa; domain; codomain; function; ...), since the two type heads
just have one key each. -/
def compRules (tree : RuleTree) (path : Path) : Array Rule := Id.run do
  let some cod := path.keys[2]? | return #[]
  let some hd := path.keys[3]? | return #[]
  let some rootTrie := tree.root.find? root | return #[]
  let mut out := #[]
  for (_, dom) in childrenOf rootTrie do
    for (k, codTrie) in childrenOf dom do
      unless k == cod || k == .star do continue
      let children := childrenOf codTrie
      if let some (_, trie) := children.binSearch (hd, default) (fun a b => a.1 < b.1) then
        out ← trie.foldValuesM (fun rs r => return rs.push r) out
  return out.reverse
where
  childrenOf (trie : DiscrTree.Trie Rule) : Array (DiscrTree.Key × DiscrTree.Trie Rule) :=
    match trie.force with
    | ⟨.node _ children, _⟩ => children
    | ⟨.chain key child, _⟩ => #[(key, child)]

/-! ### Solver -/

/-- Try to unfold a definition in the target semialgebraic function. -/
def expand? (cfg : Search.Config) (s : Shape) : MetaM (Option Shape) :=
  withLocalDeclD `x s.dom fun x => withReducible do
    let e := s.body.instantiate1 x
    let mut e' ← whnfCore e
    if e' == e then
      let user := e.getAppFn.constName?.any (cfg.unfoldValues.contains ·)
      if let some z ← (if user then withDefault (unfoldDefinition? e) else unfoldDefinition? e) then
        e' ← whnfCore z
    if e' == e then return none
    let b ← Tac.normBody s.dom (e'.abstract #[x])
    return if b == s.body then none else some { s with body := b }

/-- Hook. The global esa rules are passed separately, so we can use a
custom order. Thus when we get control on an esa task, direct matching of
local rules has already been tried. -/
def hook (globalEsa : RuleTree) : Hook := fun solve target => do
  let some s := shape? target | return none
  let b ← Tac.normBody s.dom s.body
  if b != s.body then
    return ← solve { s with body := b }.task
  let path ← Index.encode { locals := ← getLCtx, pattern := false } target
  for rule in (compRules (← read).localRules path).mergeSort Rule.before do
    if let some ev ← comp? solve s rule then return some ev
  let direct := Index.lookup globalEsa path
  let comp := compRules globalEsa path
  let all := (direct.map (false, ·) ++ comp.map (true, ·)).mergeSort
    fun a b => Rule.before a.2 b.2
  for (pre, rule) in all do
    if pre then
      if let some ev ← comp? solve s rule then return some ev
    else
      if let some ev ← viaRule solve rule target then return some ev
  if let some ev ← lambda? solve s then return some ev
  if let some ev ← peel? solve s then return some ev
  if let some u ← expand? (← read).config s then solve u.task
  else return none

/-- Split the rule index into effective semialgebraic rules and the remaining rules. -/
def partition (rules : RuleTree) : RuleTree × RuleTree :=
  if let some trie := rules.root.find? root then
    let s : RuleTree := {}
    ({ root := rules.root.erase root }, { root := s.root.insert root trie })
  else (rules, {})

/-- Like `eff` with extra rules for effective semialgebraicity. -/
elab &"esa_eff" opts:effOpts : tactic =>
  holeTactic fun hole => do
    let (cfg, rules) ← parseEffOpts opts
    let (other, sa) := partition rules
    solveHole hole cfg other (hook sa)
    return []

end
end Tactic.ESASearch

namespace Tactic.ESASearch

theorem viaArg (s : EEnv) (e : EProg) (α : Sort*) (t : α → ETask) (x y : α)
    (h : Runs s e (t y)) (eq : y = x) : Runs s e (t x) :=
  eq ▸ h

open Lean Meta

/-- On `esa x` (or generally `t x`), `esa_via y` gives tasks `esa y`
(resp. `t y`) and `y = x`. -/
elab &"esa_via " t:term : tactic => holeTactic fun hole => do
  let .app f x ← normalize hole.task | throwError "expected application"
  let .forallE _ α cod _ ← whnfD (← inferType f) | throwError "expected function"
  if cod.hasLooseBVars then throwError "expected nondependent application"
  let u ← getLevel α
  let (y, gs) ← elabWithHoles t α
  let g ← mkHole hole.env hole.slot (mkApp f y) (← hole.goal.getTag)
  let h ← hole.newProof (← mkEq y x)
  setProof hole.goal <| mkApp8 (mkConst ``viaArg [u]) hole.env (mkMVar hole.slot)
    α f x y (mkMVar g.goal) h
  return gs ++ [g.goal, h.mvarId!]

end Tactic.ESASearch

end OAI.NumberTheory.Transcendence.Effective
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo SACode

/-! ## Operations independent of QE

Most of these are definitional conversions, or just query dispatch.
-/

namespace esa

theorem unfold :
    Can (ECODE X Y, SAINPUT f : X → Y, esaImpl f) := by
  eff_intro X _ Y _ f _
  eff_change esa f
  eff

theorem mk :
    Can (ECODE X Y, ALL f : X → Y, esaImpl f ⟶ₑ esa f) := by
  eff_intro X _ Y _ f _
  eff_change esaImpl f
  eff

@[effect] theorem unit :
    Can (ECODE X, esa (fun _ : X => ())) := by
  eff_intro X _
  eff_apply mk
  eff_intro q
  eff_abort
  exact nomatch (q : Empty)

@[effect] theorem pair :
    Can (ECODE X Y Z, SAINPUT f : X → Y, SAINPUT g : X → Z,
      esa (fun x => (f x, g x))) := by
  eff_intro X _ Y _ Z _ f hf g hg
  eff_change esaImpl f at hf
  eff_change esaImpl g at hg
  eff_apply mk
  eff_intro q
  eff_destruct! q with [q] [q]
  · eff_apply hf q
    eff
  · eff_apply hg q
    eff

@[effect] theorem fst :
    Can (ECODE X Y Z, SAINPUT f : X → Y × Z,
      esa (fun x => (f x).1)) := by
  eff_intro X _ Y _ Z _ f hf
  eff_change esaImpl f at hf
  eff_apply mk
  eff_intro q
  eff_apply hf (.inl q)
  eff

@[effect] theorem snd :
    Can (ECODE X Y Z, SAINPUT f : X → Y × Z,
      esa (fun x => (f x).2)) := by
  eff_intro X _ Y _ Z _ f hf
  eff_change esaImpl f at hf
  eff_apply mk
  eff_intro q
  eff_apply hf (.inr q)
  eff

@[effect] theorem val :
    Can (ECODE X Y, ALL p : Y → Prop, SAINPUT f : X → Subtype p,
      esa (fun x => (f x).val)) := by
  eff_intro X _ Y _ p f _
  eff_change esa f
  eff

@[effect] theorem subtype_mk :
    Can (ECODE X Y, ALL p : Y → Prop, SAINPUT f : X → Y,
      ALL h : ∀ x, p (f x), esa (fun x => (⟨f x, h x⟩ : Subtype p))) := by
  eff_intro X _ Y _ p f _ h
  eff_change esa f
  eff

@[effect] theorem complex_mk :
    Can (ECODE X, SAINPUT f g : X → ℝ, esa (fun x => Complex.mk (f x) (g x))) := by
  eff_intro X _ f _ g _
  eff_change esa (fun x => (f x, g x))
  eff

@[effect] theorem re :
    Can (ECODE X, SAINPUT f : X → ℂ, esa (fun x => (f x).re)) := by
  eff_intro X _ f _
  eff_apply fst X ℝ ℝ (fun x => ((f x).re, (f x).im))
  eff_change esa f
  eff

@[effect] theorem im :
    Can (ECODE X, SAINPUT f : X → ℂ, esa (fun x => (f x).im)) := by
  eff_intro X _ f _
  eff_apply snd X ℝ ℝ (fun x => ((f x).re, (f x).im))
  eff_change esa f
  eff

theorem of_eval :
    Can (ECODE X Y, ALL f : X → Y,
      (INPUT q, esa (fun x => eval (f x) q)) ⟶ₑ esa f) := by
  eff_intro X _ Y _ f h
  eff_apply mk
  eff_intro q
  eff_have k := h q
  · eff
  eff_change esaImpl (fun x => eval (f x) q) at k
  eff_apply k ()
  eff

@[effect] theorem query :
    Can (ECODE X Y, SAINPUT f : X → Y, INPUT q, esa (fun x => eval (f x) q)) := by
  eff_intro X _ Y _ f h q
  eff_apply mk
  eff_intro _
  eff_change esaImpl f at h
  eff_apply h q
  eff

theorem app : Can (ECODE X,
    ALL (ι : Type) [ERep ι] (Y : ι → Type) [∀ i, SACode (Y i)]
      (f : X → ∀ i, Y i) (i : ι),
      esa f ⟶ₑ getE i ⟶ₑ esa (fun x => f x i)) := by
  eff_intro X _ ι _ Y _ f i _ _
  eff_apply of_eval
  eff_intro q
  eff_change esa (fun x => eval (f x) (⟨i,q⟩ : vars (∀ i, Y i)))
  eff

theorem pi : Can (ECODE X,
    ALL (ι : Type) [ERep ι] (Y : ι → Type) [∀ i, SACode (Y i)]
      (f : X → ∀ i, Y i),
      (INPUT i, esa (fun x => f x i)) ⟶ₑ esa f) := by
  eff_intro X _ ι _ Y _ f _
  eff_apply of_eval
  eff_intro q
  eff_change esa (fun x => eval (f x q.1) q.2)
  eff

@[effect] theorem getMap :
    Can (ECODE X Y, ALL [SACoord X] [SACoord Y],
      SAINPUT f : X → Y, ALL h : SA ∅ f, getE (SAMap.mk f h)) := by
  eff_intro X _ Y _ _ _ f _ h
  eff_change esa f
  eff

theorem ofMap :
    Can (ECODE X Y, ALL [SACoord X] [SACoord Y],
      INPUT f : SAMap X Y, esa f) := by
  eff_intro X _ Y _ _ _ f
  eff_change getE f
  eff

@[effect] theorem getPoint :
    Can (ECODE X, ALL [SACoord X] (x : X) (h : SA.Const ∅ x),
      esaC x ⟶ₑ getE (SAPoint.mk x h)) := by
  eff_intro X _ _ x h _
  eff_change esaC x
  eff

@[effect] theorem ofPoint :
    Can (ECODE X, ALL [SACoord X], INPUT x : SAPoint X, esaC x.val) := by
  eff_intro X _ _ x
  eff_change getE x
  eff

end esa

/-! ## Node -/

/-- Primitive closure operations. -/
class ESABase : Prop extends ESACombinators where
  self : Can (ECODE X, esa (fun x : X => x))
  of_raw : Can (ECODE X, ALL p : X → Prop, eraw p ⟶ₑ esa p)
  raw : Can (ECODE X, SAINPUT p : X → Prop, eraw p)
  top : Can (esaC True)
  conj : Can (ECODE X, SAINPUT p q : X → Prop, esa (fun x => p x ∧ q x))
  neg : Can (ECODE X, SAINPUT p : X → Prop, esa (fun x => ¬ p x))
  real_exists : Can (ECODE X, ALL p : X → ℝ → Prop,
    esa (fun z : X × ℝ => p z.1 z.2) ⟶ₑ esa (fun x => ∃ y, p x y))
  decide : Can (ALL p : Prop, esaC p ⟶ₑ getE p)
  zero : Can (esaC (0 : ℝ))
  one : Can (esaC (1 : ℝ))
  add : Can (esa (fun p : ℝ × ℝ => p.1 + p.2))
  mul : Can (esa (fun p : ℝ × ℝ => p.1 * p.2))
  lt : Can (esa (fun p : ℝ × ℝ => p.1 < p.2))

namespace ESABase
attribute [effect] self top conj neg real_exists zero one add mul lt
end ESABase

/-! ## Task wrappers -/

/-- Eta-expand an `ETask` to treat the definition as atomic for
automation (don't expand through to subtask conclusions). -/
scoped macro "boxE[" t:term "]" : term =>
  `(ETask.mk (ETask.criterion $t))

namespace Tactic

open Lean Meta

/-- Reduce a task to its underlying effective expression when it is boxed in the task
constructor. -/
meta def unboxTask (A : Expr) : MetaM Expr := do
  let t ← whnfD A
  if t.isAppOfArity ``ETask.mk 1 &&
      t.appArg!.isAppOfArity ``ETask.criterion 1 then
    return ← normalize t.appArg!.appArg!
  throwError "expected eta-expanded task"

/-- Unbox one level (task wrapped by `boxE` or like `esa`). -/
elab &"eff_unbox" h:(effLoc)? : tactic =>
  holeTactic fun hole => changeTask hole (fun e => unboxTask e) (readLoc h)

end Tactic

end OAI.NumberTheory.Transcendence.Effective

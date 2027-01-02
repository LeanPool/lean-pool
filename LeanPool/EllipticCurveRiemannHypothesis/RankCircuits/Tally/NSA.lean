/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.NSAOps

/-!
# Tally for NSA sums

Import this file for the instances, tactics and `Legal` side discharger.
-/

public section

namespace OAI.NumberTheory.RankCircuits.Tally.Engine

open NSA Growth

theorem strict_prob {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (0 : K) < 1 := zero_lt_one

meta section

open Lean Meta Elab Tactic

/-- The name of the lemma proving a probability-like goal of the form `Grow ... 1 1` or `0 < 1`. -/
def probLemma? (t : Expr) : Option Name :=
  if t.isAppOfArity ``Grow 6 && numeral t.appFn!.appArg! 1 && numeral t.appArg! 1 then
    some ``Grow.refl
  else if t.isAppOfArity ``LT.lt 4 && numeral t.appFn!.appArg! 0 && numeral t.appArg! 1 then
    some ``strict_prob
  else
    none

namespace LegalBatch

/-- A key for the legal side discharger: the telescope, predicate and lambda flag. -/
structure Key where
  /-- Telescope as `∀ xs, True`. -/
  telescope : Expr
  /-- Legal with all but final argument, under telescope. -/
  pred : Expr
  /-- Lambda argument. -/
  lambda : Bool
  deriving Inhabited, BEq, Hashable

/-- Parses an expression as a key with its remaining expression, if possible. -/
def parse? (t : Expr) : Option (Key × Expr) :=
  match t with
  | .forallE n d b bi => do
    let (k,a) ← parse? b
    return ({ k with telescope := mkForall n bi d k.telescope }, a)
  | .mdata _ b => parse? b
  | _ =>
    if LegalMeta.isLegal t then
      some (⟨mkConst ``True, t.appFn!, t.appArg!.consumeMData.isLambda⟩, t.appArg!)
    else none

/-- Partially apply `legal_fun` for fixed law. -/
def rule? (pred : Expr) : MetaM (Option Expr) :=
  observing? do
    let c ← mkConstWithFreshMVarLevels ``legal_fun
    let (xs,_,target) ← forallMetaTelescope (← inferType c)
    unless LegalMeta.isLegal target && (← isDefEq target.appFn! pred) do
      throwError "could not apply legal_fun"
    LegalMeta.freeze (mkAppN c xs.pop.pop)

/-- Bounded recursion implementing `conjunction`; the first argument limits the depth. -/
def conjunctionAux (recursionLimit : Nat) (ts ps : Array Expr) (start len : Nat) : Expr × Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    if len ≤ 1 then
      (ts[start]!, ps[start]!)
    else
      let n := len/2
      let (u,pu) := conjunctionAux bound ts ps start n
      let (v,pv) := conjunctionAux bound ts ps (start+n) (len-n)
      (mkApp2 (mkConst ``And) u v, mkApp4 (mkConst ``And.intro) u v pu pv)

/-- Conjunction, just for the meta-level type check. -/
def conjunction (ts ps : Array Expr) (start len : Nat) : Expr × Expr :=
  conjunctionAux 1000000000 ts ps start len
/-- Core calls with shared solver state. Must be within `withNewMCtxDepth`. -/
def prove (goals : Array Expr) : MetaM (Array Expr) := do
  let go : LegalMeta.M (Array Expr) := do
    for d in ← getLCtx do
      unless d.isImplementationDetail do LegalMeta.addHyp d.toExpr
    goals.mapM LegalMeta.run
  let (ps,_) ← go {}
  let ps ← ps.mapM LegalMeta.freeze
  if ps.size > 0 then TransferMeta.validate (conjunction goals ps 0 ps.size).2
  for p in ps, t in goals do
    LegalMeta.expect t p
  return ps

/-- Apply the rule to each function, opening shared binders.
The rule's premise is `∀ I x, Plot x → Plot ...`.
The three binder types don't depend on the function.
-/
def viaRule (rule : Expr) (args : Array Expr) : MetaM (Array Expr) := do
  let premises ← args.mapM fun f => do
    let .forallE _ prem .. ← inferType (mkApp rule f)
      | throwError "expected legal_fun premise"
    return prem
  let some first := premises[0]? | return #[]
  forallBoundedTelescope first (some 3) fun xs _ => do
    let goals ← premises.mapM fun prem => do
      let .forallE _ _ (.forallE _ _ (.forallE _ _ goal _) _) _ := prem
        | throwError "expected legal_fun telescope"
      return goal.instantiateRev xs
    let ps ← prove goals
    (args.zip ps).mapM fun (f,p) => do
      return mkApp2 rule f (← mkLambdaFVars xs p)

/-- Proves the predicate of `k` for each argument, by its rule when available, and freezes the
proofs. -/
def solve (k : Key) (args : Array Expr) : MetaM (Array Expr) :=
  withNewMCtxDepth <| forallTelescope k.telescope fun xs _ => do
    let pred := k.pred.instantiateRev xs
    let args := args.map (·.instantiateRev xs)
    let rule ← if k.lambda then rule? pred else pure none
    let proofs ← match rule with
      | some r => viaRule r args
      | none => prove (args.map (mkApp pred))
    proofs.mapM fun p => do
      LegalMeta.freeze (← mkLambdaFVars xs p)

/-- A batch of side goals sharing a key, with their arguments. -/
structure Group where
  /-- The shared key of the goals in the group. -/
  key : Key
  /-- The array of goal metavariables in the group. -/
  goals : Array MVarId
  /-- The array of argument expressions, one matched to each goal. -/
  args : Array Expr
  deriving Inhabited

/-- Tests whether two local contexts have the same free variables with matching types, dependency
flags and values. -/
def sameContext (u v : LocalContext) : Bool :=
  let xs := u.getFVarIds
  xs == v.getFVarIds && xs.all fun x =>
    let d := u.get! x
    let e := v.get! x
    d.type == e.type && d.isNondep == e.isNondep && d.value? true == e.value? true

/-- Solves all goals of the group at once, requiring a common local context, and assigns the proofs.
-/
def discharge (g : Group) : MetaM Unit := do
  let some first := g.goals[0]? | return
  first.withContext do
    for m in g.goals do
      unless m == first || sameContext (← getLCtx) (← m.getDecl).lctx do
        throwError "tally batch requires same context"
    let proofs ← solve g.key g.args
    for m in g.goals, p in proofs do
      m.checkNotAssigned `tally_batch
      unless ← occursCheck m p do throwError "cyclic tally side proof"
      m.assign p

end LegalBatch

/-- Solve `Legal` (possibly universally quantified) side goals.
Also solves strict positivity and growth bound for unit mass.
Returns remaining goals.

Assumes tally-engine style goals: distinct, common context,
current mctx depth, fully elaborated types.
-/
def solveNSA (gs : Array MVarId) : MetaM (Array MVarId) := do
  let mut groups : Array LegalBatch.Group := #[]
  let mut idx : Std.HashMap LegalBatch.Key Nat := {}
  let mut rest := #[]
  for g in gs do
    if ← g.isAssigned then continue
    let t ← g.withContext do head (← settled (← g.getType))
    if let some (k,a) := LegalBatch.parse? t then
      if let some i := idx[k]? then
        groups := groups.modify i fun s =>
          { s with goals := s.goals.push g, args := s.args.push a }
      else
        idx := idx.insert k groups.size
        groups := groups.push ⟨k,#[g],#[a]⟩
    else if let some rule := probLemma? t then
      g.withContext do
        let hs ← g.apply (← mkConstWithFreshMVarLevels rule)
        unless hs.isEmpty do
          throwError "failed trivial tally side:{indentExpr t}"
    else
      rest := rest.push g
  groups.forM LegalBatch.discharge
  return rest

/-- The tactic elaborator that solves nonstandard-analysis side goals in batches and then singly. -/
@[no_fallback, tactic batchTac]
def solveNSABatch : Tactic := fun _ => do
  setGoals (← solveNSA (← getUnsolvedGoals).toArray).toList
  solveSingles

end
end OAI.NumberTheory.RankCircuits.Tally.Engine

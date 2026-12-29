/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Build

/-!
The simple `cash_rule` attribute for extending the tactic.

Keys are syntactic: head symbol of the left hand side, plus optionally
head symbol of its last argument. Matching itself is by unification at
`.instances` transparency. In particular this intentionally does not
have `simp`'s handling of definitional variants.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

open Lean Meta

/-- A registered `cash_rule`: the lemma name, whether it rewrites or generates facts, and its field
specialization. -/
structure Rule where
  /-- The name of the rule's lemma. -/
  name : Name
  /-- none = rewrite; some = generate fact (false: trigger last arg; true: penultimate). -/
  fact : Option Bool
  /-- Specialize to ambient Setup before matching; for builtin rules
  with the single universe and first parameters (K)[Setup K]. -/
  atField : Bool := false
  deriving Inhabited

/-- A syntactic head key: a constant name and its number of arguments. -/
structure Head where
  /-- The name of the head constant. -/
  name : Name
  /-- The number of arguments applied to the head. -/
  arity : Nat
deriving BEq, Hashable, Inhabited

/-- The head constant and arity of an expression, if its head is a constant. -/
def head? (e : Expr) : Option Head := do
  return ⟨← e.getAppFn.consumeMData.constName?, e.getAppNumArgs⟩

/-- The rules matching a key, separated into rewrite rules and fact-generating rules. -/
structure Triggers where
  /-- The rewrite rules. -/
  rw : List Rule := []
  /-- The fact-generating rules. -/
  facts : List Rule := []

/-- The map from a head key, with optional argument head, to the applicable rules. -/
abbrev RuleMap := Std.HashMap (Head × Option Head) Triggers

/-- The registered `cash_rule` lemmas, indexed by their head symbols. -/
initialize ruleExt : SimpleScopedEnvExtension (Head × Option Head × Rule) RuleMap ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (h, k, r) =>
      let key := (h, k)
      let e := m.getD key {}
      if r.fact.isSome then m.insert key {e with facts := r :: e.facts}
      else m.insert key {e with rw := r :: e.rw}
  }

/-- Bounded recursion implementing `trigger`; the first argument limits the depth. -/
def triggerAux (recursionLimit : Nat) (fact : Option Bool) (type : Expr) : Option Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    match fact with
    | none => return (← type.eq?).2.1
    | some left =>
      if type.isAppOfArity ``And 2 || type.isAppOfArity ``Or 2 then
        return ← triggerAux bound fact (type.getAppArgs[0]!)
      let .app (.app _ x) y := type.consumeMData | none
      return if left then x else y

/-- The subexpression of a rule's conclusion type used to trigger the rule. -/
def trigger (fact : Option Bool) (type : Expr) : Option Expr :=
  triggerAux 1000000000 fact type
/-- A rewrite or fact-generation rule for the `cash` tactic. -/
syntax (name := cashRule) "cash_rule" (&"rhs")? (&"lhs")? (&"atField")? : attr

initialize registerBuiltinAttribute {
  name := `cashRule
  descr := "a cash tactic rule"
  add := fun decl stx kind => MetaM.run' do
    let fact : Option Bool :=
      if stx[1].getNumArgs != 0 then some false
      else if stx[2].getNumArgs != 0 then some true else none
    let atField := stx[3].getNumArgs != 0
    let info ← getConstInfo decl
    if atField then
      let [u] := info.levelParams | throwError "cash_rule atField expects one universe"
      let l := Level.param u
      let expected := mkApp (mkConst ``Proof.Setup [l]) (.bvar 0)
      unless info.type.isForall && info.type.bindingDomain! == .sort (.succ l) &&
          info.type.bindingBody!.isForall && info.type.bindingBody!.bindingDomain! == expected do
        throwError "cash_rule atField expects K : Type u and Setup K"
    forallTelescope info.type fun _ t => do
      let some key := trigger fact t | throwError "bad cash_rule type {t}"
      let some h := head? key | throwError "cash_rule trigger needs constant head symbol"
      ruleExt.add (h, key.getAppArgs.back?.bind head?, ⟨decl, fact, atField⟩) kind
}

/-- The rules whose keys match the head of `e` and optionally the head of its last argument. -/
def triggers (e : Expr) : MetaM Triggers := do
  let some h := head? e | return {}
  let m := ruleExt.getState (← getEnv)
  let a := m.getD (h, none) {}
  if let some k := e.getAppArgs.back?.bind head? then
    if let some b := m[(h, some k)]? then
      return ⟨b.rw ++ a.rw, b.facts ++ a.facts⟩
  return a

initialize registerTraceClass `cash.rule

/-- A proposition together with a proof of it. -/
structure Assertion where
  /-- The asserted proposition. -/
  type : Expr
  /-- The proof expression of the proposition. -/
  pf : Expr

/-- Match arguments in order via unification under the (one or two)
heads used for indexing. Compared with unifying the entire expression,
this helps avoid reductions and accidental semantic matches. -/
def matchHead (depth : Nat) (key e : Expr) : MetaM Bool :=
  match depth with
  | 0 => isDefEq key e
  | d+1 => do
    if (head? key).isNone then return ← isDefEq key e
    unless head? key == head? e do return false
    let us := key.getAppFn.consumeMData.constLevels!
    let vs := e.getAppFn.consumeMData.constLevels!
    for u in us, v in vs do
      unless ← isLevelDefEq u v do return false
    let x := key.getAppArgs
    for a in x, b in e.getAppArgs, i in [:x.size] do
      if i+1 == x.size then
        return ← matchHead d a b
      unless ← isDefEq a b do return false
    return true

/-- Instantiate the rule by unifying its trigger with `e`, returning the resulting assertion if
successful. -/
def Rule.apply? (b : Base) (r : Rule) (e : Expr) : MetaM (Option Assertion) :=
  withNewMCtxDepth <| withReducibleAndInstances do
    if !(← getEnv).contains r.name then return none
    let lem ← if r.atField then pure (b.app r.name) else mkConstWithFreshMVarLevels r.name
    let (xs, bis, t) ← forallMetaTelescope (← inferType lem)
    let some key := trigger r.fact t | throwError "cash_rule trigger disappeared"
    unless ← matchHead 2 key e do
      trace[cash.rule] "no match {r.name} on {e}"
      return none
    for x in xs, bi in bis do
      if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let type ← instantiateMVars (← inferType x)
        let some inst ← synthInstance? type | return none
        unless ← isDefEq x inst do return none
    unless ← processPostponed false do return none
    let pf ← instantiateMVars (mkAppN lem xs)
    let type ← instantiateMVars t
    if ← hasAssignableMVar pf <||> hasAssignableMVar type then return none
    trace[cash.rule] "{r.name} on {e}"
    return some ⟨type, pf⟩

end OAI.NumberTheory.RankCircuits.Cash

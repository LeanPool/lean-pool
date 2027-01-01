/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Brief.Star

/-! # Rule database for the brief tactic -/

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab
namespace BriefMeta

initialize registerTraceClass `NSA.brief

/-- Value goal. -/
structure Value where
  /-- The universe level of the value goal. -/
  u : Level
  /-- The expression `b` of the value goal. -/
  b : Expr
  /-- The expression `a` of the value goal. -/
  a : Expr
  /-- The expression `x` of the value goal. -/
  x : Expr

/-- The expression `Brief b a x` described by the goal data `g`. -/
def Value.type (g : Value) :=
  mkApp3 (mkConst ``Brief [g.u]) g.b g.a g.x

/-- A goal of the `brief` tactic: either a `Brief` value statement or an inequality between budgets.
-/
inductive Goal where
  | value (g : Value)
  | edge (a b : Expr)

/-- Recognize a type as a budget inequality or a `Brief` statement, returning the corresponding
`Goal`. -/
def goal? (t : Expr) : MetaM (Option Goal) := withReducible do
  -- detect before reduction for LE projection; no aliases for LE
  let t := t.headBeta.consumeMData
  if t.isAppOfArity ``LE.le 4 then
    if !(t.getArg! 0).isConstOf ``Budget then return none
    return some (.edge (t.getArg! 2) t.appArg!)
  let t ← whnf t
  unless t.isAppOfArity ``Brief 3 do return none
  return some (.value
    ⟨t.getAppFn.constLevels!.head!, t.getArg! 0, t.getArg! 1, t.appArg!⟩)

/-- The head symbol of an expression: a constant, a free variable or a structure projection. -/
inductive Head
  | const (n : Name)
  | var (id : FVarId)
  | proj (n : Name) (i : Nat)
  deriving BEq, Hashable, Inhabited

/-- Index keys for rules, tagging a head symbol as a value, object or edge key. -/
inductive Key
  | val (x : Head)
  | obj (x : Head)
  | edge (x : Head)
  deriving BEq, Hashable, Inhabited

/-- The head symbol of `e`, returning none for free variables listed in `xs` and for other head
shapes. -/
def head? (e : Expr) (xs : Array Expr) : Option Head :=
  match e.getAppFn.consumeMData with
  | .const n _ => some (.const n)
  | .fvar id => if xs.contains (.fvar id) then none else some (.var id)
  | .proj n i _ => some (.proj n i)
  | _ => none

/-- Index head both syntactically and after weak-head reduction
at instances transparency (e.g., abbreviations / structure projections). -/
def keys (e : Expr) (k : Head → Key) (xs : Array Expr := #[]) : MetaM (List Key) := do
  let a := head? e xs
  let b := head? (← TransferMeta.weak e) xs
  return ((if a == b then [] else a.toList) ++ b.toList).map k

/-- The index keys of a rule, read from the value, else object, of its conclusion, or from the upper
budget of an edge. -/
def ruleKeys (t : Expr) : MetaM (List Key) :=
  forallTelescope t fun xs body => do
    match ← goal? body with
    | some (.value g) =>
      let ks ← keys g.x .val xs
      if !ks.isEmpty then return ks
      keys g.a .obj xs
    | some (.edge _ b) => keys b .edge xs
    | none => return []

-- Query several key-lists; stable ties by key order, then more recent rule.
/-- A rule reference together with its priority. -/
structure Ref (α : Type) where
  /-- The referenced rule itself, of type `α`. -/
  head : α
  /-- The natural number priority of the rule. -/
  prio : Nat
  deriving Inhabited

/-- A hash map from keys to lists of prioritized rule references. -/
abbrev Rules (α : Type) := PersistentHashMap Key (List (Ref α))

/-- Insert a reference under each of the given keys. -/
def addRef {α} (s : Rules α) (p : List Key × Ref α) : Rules α :=
  p.1.foldl (init := s) fun s k => s.insert k (p.2 :: (s.find? k).getD [])

/-- The environment extension storing the keyed rules registered by the `@[brief]` attribute. -/
initialize ext : SimpleScopedEnvExtension (List Key × Ref Name) (Rules Name) ←
  registerSimpleScopedEnvExtension {initial := {}, addEntry := addRef}

initialize registerBuiltinAttribute {
  name := `brief
  descr := "rule for the brief tactic"
  add := fun n stx k => do
    ensureAttrDeclIsPublic `brief n k
    let t := (← getConstInfo n).type
    let keys ← MetaM.run' (ruleKeys t)
    if keys.isEmpty then
      throwError "expected Brief or Budget.Le rule (with fixed head)"
    let p ← Attribute.Builtin.getPrio stx
    ext.add (keys,⟨n,p⟩) k
}

/-- The rules filed under any of the keys `ks`, sorted by decreasing priority with duplicates
removed. -/
def lookup {α} [BEq α] (s : Rules α) (ks : List Key) : List α :=
  let rs := ks.flatMap fun k => (s.find? k).getD []
  ((rs.mergeSort (·.prio ≥ ·.prio)).map (·.head)).eraseDups

/-- The local search context: rules from hypotheses and the list of hint terms. -/
structure Roster where
  /-- The rules obtained from local hypotheses. -/
  hyps : Rules Expr := {}
  /-- The array of hint terms. -/
  hints : Array Expr := #[]

/-- The local hypotheses and global rules matching the keys, with local ones listed first. -/
def candidates (s : Roster) (ks : List Key) : MetaM (List (Expr ⊕ Name)) := do
  let env ← getEnv
  return (lookup s.hyps ks).map .inl ++
    ((lookup (ext.getState env) ks).filter (env.contains ·)).map .inr

/-- Turn a rule into an expression, instantiating a global constant with fresh universe
metavariables. -/
def freshRule (r : Expr ⊕ Name) : MetaM Expr :=
  match r with
  | .inl x => pure x
  | .inr n => mkConstWithFreshMVarLevels n

/-- Add `h` to the roster's rules, also adding its `Brief.type` consequence when `h` is a `Brief`
statement. -/
def addSingle (s : Roster) (h : Expr) : MetaM Roster := do
  let t ← instantiateMVars (← inferType h)
  let ks ← ruleKeys t
  let mut hyps := addRef s.hyps (ks,⟨h,2⟩)
  if let some (.value g) ← goal? t then
    let a := mkApp4 (mkConst ``Brief.type [g.u]) g.b g.a g.x h
    hyps := addRef hyps (← keys g.a .val,⟨a,1⟩)
  return { s with hyps }

/-- The weak head normal form of `t` if it is an application of `BriefArrow`. -/
def arrow? (t : Expr) : MetaM (Option Expr) := withReducible do
  let t ← whnf t
  return if t.isAppOfArity ``BriefArrow 4 then some t else none

/-- Add a hypothesis to the roster, splitting a `BriefArrow` into its `dom`, `cod` and `plain`
components. -/
def addHyp (s : Roster) (h : Expr) : MetaM Roster := do
  if let some t ← arrow? (← inferType h) then
    #[``BriefArrow.dom,``BriefArrow.cod,``BriefArrow.plain].foldlM (init := s) fun s n =>
      addSingle s (mkApp (mkAppN (mkConst n t.getAppFn.constLevels!) t.getAppArgs) h)
  else addSingle s h

/-- Build the roster from the hints and the local context. -/
def roster (hints : Array Expr) : MetaM Roster := do
  let mut s := {hints}
  for d in ← getLCtx do
    unless d.isImplementationDetail do s ← addHyp s d.toExpr
  hints.foldlM addHyp s

end BriefMeta
end OAI.NumberTheory.RankCircuits.NSA

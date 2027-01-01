/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Trop.Parse
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Frontend
public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Adapter
public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Label

/-!
Expression parser for xtrop; here, basic operations.

Parts of the parser are unchanged from Trop/Parse. This choice is to
let us have an extended parser for combining with Cash, without
perturbing a stable tactic high in the dependency graph.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean Meta

/-- Options of the `xtrop` tactic: parser options plus grids, tiers, effort, pair and power limits.
-/
structure Config extends parsing : Parse.Config where
  /-- The `cash` option of `xtrop`, false by default. -/
  cash : Bool := false
  /-- The `grids` option, enabled by default. -/
  grids : Bool := true
  /-- The `integers` option, disabled by default. -/
  integers : Bool := false
  /-- The optional tier setting, none by default. -/
  tier : Option Nat := none
  /-- The effort limit, 300000 by default. -/
  effort : Nat := 300000
  /-- The limit on generated pairs, 600 by default. -/
  pairs : Nat := 600
  /-- The limit on powers, 6 by default. -/
  powLimit : Nat := 6
  /-- The flag enabling an optional proof check, false by default. -/
  check : Bool := false

/-- A parser hook extended with the label setup and seeds for expressions. -/
structure Hook extends Parse.Hook where
  /-- The function giving the label setup for a field context, standard by default. -/
  setup : FieldCtx → Label.Setup := Label.Setup.std
  /-- The function providing grid label seeds for an expression, empty by default. -/
  seed : Expr → MetaM (Label.Seed Expr) := fun _ => pure {}

namespace Scan

/-- The configuration together with the set of names to unfold. -/
structure Flags extends Config where
  /-- The set of names to unfold. -/
  toUnfold : NameSet := {}

private def explicit? (flags : Flags) (e : Expr) : MetaM (Option Expr) := do
  if flags.toUnfold.isEmpty then return none
  match e.getAppFn with
  | .const n _ =>
    if flags.toUnfold.contains n then withTransparency .all (delta? e)
    else return none
  | .fvar id =>
    if flags.toUnfold.contains id.name then
      if let some v := (← id.getDecl).value? then
        let v ← instantiateMVars v
        if !v.hasExprMVar then return some (mkAppN v e.getAppArgs)
    return none
  | _ => return none

/-- Performs one reduction step of `e`: cleanup, parser reduction or explicit unfolding. -/
def step? (flags : Flags) (e : Expr) : MetaM (Option Expr) := do
  let t := e.cleanupAnnotations
  if t != e then return some t
  if let some t ← Parse.step? flags.parsing e then return some t
  explicit? flags e

/-- Classifies a proposition as a connective, comparison or atom. -/
def form (e : Expr) : MetaM Parse.Form := do
  if let .forallE _ p q _ := e then
    if !q.hasLooseBVars && (← isProp p) then return .imp p q
    return .atom
  return match_expr e with
    | Not p => .un p
    | And p q => .and p q
    | Or p q => .or p q
    | Iff p q => .iff p q
    | True => .tt
    | False => .ff
    | Eq k x y => .eq k x y
    | LE.le k _ x y => .order k false false ``Op.le x y
    | LT.lt k _ x y => .order k true false ``Op.lt x y
    | GE.ge k _ x y => .order k false true ``Op.ge x y
    | GT.gt k _ x y => .order k true true ``Op.gt x y
    | Growth.Grow k _ _ g x y => .cmp k g x y
    | _ => .atom

private def field? (cfg : Flags) (k : Expr) : MetaM (Option FieldCtx) := do
  if cfg.cash then
    if let some l ← Cash.preferred? k then
      if let some f ← Parse.field? l then return some f
  Parse.field? k

/-- Search the propositions `props` for a field, skipping those in `seen` and the carriers in
`tried`;
the first argument limits the number of steps. -/
def inferFieldAux? (recursionLimit : Nat) (cfg : Flags) (props : List Expr)
    (seen tried : Std.HashSet Expr) : MetaM (Option FieldCtx) :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => do
    Lean.Core.checkSystem "xtrop"
    let e::rest := props | return none
    if seen.contains e then return ← inferFieldAux? bound cfg rest seen tried
    let seen := seen.insert e
    if let some e' ← step? cfg e then return ← inferFieldAux? bound cfg (e'::rest) seen tried
    match ← form e with
    | .un p => inferFieldAux? bound cfg (p::rest) seen tried
    | .and p q | .or p q | .iff p q => inferFieldAux? bound cfg (p::q::rest) seen tried
    | .imp p q => inferFieldAux? bound cfg (q::p::rest) seen tried
    | .eq k .. | .order k .. | .cmp k .. =>
      if !tried.contains k then
        if let some f ← field? cfg k then return some f
      inferFieldAux? bound cfg rest seen (tried.insert k)
    | _ => inferFieldAux? bound cfg rest seen tried

/-- Guess the carrier from goals/hypotheses in order. -/
def inferField? (cfg : Flags) (hintTypes : Array Expr) (props : List Expr) : MetaM
    (Option FieldCtx) := do
  for k in hintTypes do
    if let some f ← field? cfg k then return some f
  if let some f ← inferFieldAux? 1000000000 cfg props {} {} then return some f
  if cfg.cash then Parse.field? (mkConst ``Rat) else return none
/-- The read-only parser context: field context, flags and hook. -/
structure Context where
  /-- The field context in which terms are parsed. -/
  f : FieldCtx
  /-- The option flags of the parser. -/
  flags : Flags
  /-- The extension hook used by the parser. -/
  hook : Hook

/-- The label setup provided by the hook for this context. -/
def Context.setup (ctx : Context) := ctx.hook.setup ctx.f

/-- The `Cash` base data for the field context. -/
def Context.base (ctx : Context) : Cash.Base :=
  ⟨ctx.f.u,ctx.f.type,ctx.f.fn ``NF.setup⟩

/-- A pending item: a trigger on an expression or rules to apply to it. -/
inductive Pending where
  | trigger (e : Expr) (f : Name) (ns : Array Name)
  | rule (e : Expr) (rules : List Cash.Rule)

/-- Parser state: DAG, parsed literals, atoms, checks, labels, embedding adapters and pending items.
-/
structure State where
  /-- The state of the operation DAG. -/
  dag : Dag.State
  /-- The recorded calls for natural-number chains, empty by default. -/
  chain : NatChain.Calls := {}
  /-- The cache mapping expressions to their parsed literals. -/
  parsed : Std.HashMap Expr Lit := {}
  /-- The map from known expressions to their DAG variables. -/
  known : Std.HashMap Expr Var := {}
  /-- The map from atomic expressions to their DAG variables. -/
  atoms : Std.HashMap Expr Var := {}
  /-- The cached Boolean results of checks on pairs of expressions. -/
  checks : Std.HashMap (Expr × Expr) Bool := {}
  /-- The label propagation data: seeds, operations and needs. -/
  labels : Label.Data := {}
  /-- The cache mapping expressions to optional embedding adapters. -/
  lifts : Std.HashMap Expr (Option Adapter) := {}
  /-- The additional recipes indexed by natural numbers. -/
  extra : Std.HashMap Nat Dag.Recipe := {}
  /-- The array of pending items. -/
  pending : Array Pending := #[]

/-- The parser monad: a context reader over the parser state on top of canonicalization. -/
abbrev M := ReaderT Context (StateRefT State Canon.M)

/-- Runs a DAG action on the DAG in the parser state. -/
def dag (t : Dag.M α) : M α :=
  modifyGet fun s =>
    let (x,d) := t.run s.dag
    (x,{ s with dag := d })

/-- Runs an input action on the problem inside the DAG. -/
def input (t : Input.M α) : M α := dag (Dag.input t)

/-- Cached test of definitional equality of two expressions at a given transparency. -/
def checkEq (x y : Expr) (mode : TransparencyMode := .instances) : M Bool := do
  if x == y then return true
  -- cache used with one mode per task
  if let some b := (← get).checks[(x,y)]? then return b
  let b ← withTransparency mode (isDefEq x y)
  modify fun s => { s with checks := s.checks.insert (x,y) b }
  return b

/-- The field-context constant named `n`. -/
def fn (n : Name) : M Expr := return (← read).f.fn n

/-- Tests whether `x` is definitionally the field type. -/
def checkK (x : Expr) : M Bool := do checkEq x (← read).f.type

/-- Queues the trigger names registered for the head constant of `e`. -/
def pend (e : Expr) : M Unit := do
  if (← read).flags.triggers then
    if let some f := e.getAppFn.constName? then
      if let some ns := (triggers.getState (← getEnv)).find? f then
        modify fun s => { s with pending := s.pending.push (.trigger e f ns) }

/-- Canonicalizes `e` if canonicalization is enabled for its kind. -/
def canonical (e : Expr) (isProp := false) : M Expr := do
  let c := (← read).flags
  if (if isProp then c.canonProp else c.canon) then
    liftM <| Canon.canon c.zetaDelta isProp c.canonDepth e
  else return e

/-- The underlying `Parse.Config` of the flags. -/
def depthConfig : M Parse.Config := return (← read).flags.parsing

/-- The cached `Cash` embedding adapter for type `X`, when `cash` is enabled. -/
def adapter (X : Expr) : M (Option Adapter) := do
  if !(← read).flags.cash then return none
  if let some r := (← get).lifts[X]? then return r
  let r ← adapter? (← read).f X
  modify fun s => { s with lifts := s.lifts.insert X r }
  return r

/-- Applies `f` to the label data in the parser state. -/
def labels (f : Label.Data → Label.Data) : M Unit :=
  modify fun s => { s with labels := f s.labels }

end Scan
end OAI.NumberTheory.RankCircuits.Tropic.X

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public meta import Lean

/-! # Evaluator rule attribute for derivation -/

public meta section

namespace OAI.NumberTheory.EllipticRank.XDerive
open Lean Meta

/-- Bounded recursion implementing `strip`; the first argument limits the depth. -/
def stripAux (recursionLimit : Nat) (e : Expr) : Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    let e' := e.headBeta.consumeMData
    if e == e' then e else stripAux bound e'

/-- The expression `e` with outer wrappers stripped, via `stripAux` with a large fuel. -/
def strip (e : Expr) : Expr :=
  stripAux 1000000000 e
/-- A rule table key made of a category name and an input name. -/
structure Key where
  /-- The category name of the rule table key. -/
  cat : Name
  /-- The input name of the rule table key. -/
  input : Name
deriving Inhabited, BEq, Hashable

/-- The table of evaluator rules: normal rules indexed by key, priority rules by category, and the
set of input heads. -/
structure Table where
  /-- The persistent hash map from keys to the names of the normal evaluator rules. -/
  normal : PHashMap Key (List Name) := {}
  /-- Rules tried regardless of input head, first. -/
  priority : NameMap (List Name) := {}
  /-- The set of input head names recorded in the table, empty by default. -/
  heads : NameSet := {}
deriving Inhabited

private def key (target : Expr) : Key :=
  ⟨target.getAppFn.constName?.getD .anonymous,
    (strip target.appArg!).getAppFn.constName?.getD .anonymous⟩

/-- The environment extension storing the `Table` of stage rules, keyed by pairs of head names. -/
initialize db : SimpleScopedEnvExtension (Key × Bool × Name) Table ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun t (k,p,n) =>
      let t := { t with heads := t.heads.insert k.cat }
      if p then
        { t with priority := t.priority.insert k.cat (n :: (t.priority.find? k.cat).getD []) }
      else
        { t with normal := t.normal.insert k (n :: (t.normal.find? k).getD []) }
  }

/-- Registers the evaluator rule attribute named `name`, optionally with priority. -/
def register (name : Name) (priority : Bool) : IO Unit :=
  registerBuiltinAttribute {
    name := name
    descr := "Evaluator rule for XDerive"
    add := fun n _ kind => do
      let decl ← getConstInfo n
      let k ← MetaM.run' <| forallTelescope decl.type fun _ e => do
        let .app target _ := strip e | throwError "expected evaluator relation"
        unless target.isApp && target.getAppFn.isConst do
          throwError "expected evaluator relation"
        return key target
      db.add (k,priority,n) kind
  }

initialize register `xderive false
initialize register `xderive_first true
initialize registerTraceClass `XDerive

/-- Bounded recursion implementing `matchesAux`; the first argument limits the depth. -/
def matchesAuxAux (recursionLimit : Nat) (pattern subject : Expr) : MetaM Bool :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => do
    let p := strip pattern
    let s := strip subject
    if p.hasMVar && p.getAppFn.isConst && p.isApp && s.isAppOfArity p.getAppFn.constName!
      p.getAppNumArgs then
      unless ← isDefEq p.getAppFn s.getAppFn do return false
      for a in p.getAppArgs, b in s.getAppArgs do
        unless ← matchesAuxAux bound a b do return false
      return true
    isDefEq p s

/-- While matching inputs, prefer to syntactically solve all variables in
applications (can't let projection simplification lose an argument). -/
def matchesAux (pattern subject : Expr) : MetaM Bool :=
  matchesAuxAux 1000000000 pattern subject
/-- The monad `StateT (Std.HashMap Expr (Option Expr)) MetaM` that caches derivation results. -/
abbrev M := StateT (Std.HashMap Expr (Option Expr)) MetaM

private def deeper {α} (m : M α) : M α := fun s => withIncRecDepth <| m s

/-- Tries to prove `target` with the rule `n`, solving its premises recursively with `solve`. -/
def attempt (solve : Expr → M (Option Expr)) (n : Name) (target : Expr) : M (Option Expr) := do
  let pf ← mkConstWithFreshMVarLevels n
  let (xs,bis,r) ← forallMetaTelescope (← inferType pf)
  let pattern := (strip r).appFn!
  unless ← matchesAux pattern target do return none
  trace[XDerive] "trying {n} at {target}"
  for x in xs,bi in bis do
    if ← x.mvarId!.isAssigned then continue
    let p ← instantiateMVars (← inferType x)
    if bi.isInstImplicit then
      let .some inst ← trySynthInstance p | return none
      unless ← isDefEq x inst do return none
    else if p.isApp then
      if let some h := p.getAppFn.constName? then
        if (db.getState (← getEnv)).heads.contains h && p.appFn!.isApp then
          let some sub ← solve p.appFn! | return none

          let type ← inferType sub
          unless ← matchesAux p type do return none
          unless ← isDefEq x sub do return none
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      trace[XDerive] "unassigned: {← inferType x}"
      return none
  return some (← instantiateMVars (mkAppN pf xs))

/-- Tries the priority rules and then the normal rules for the key of `target`, returning the first
proof found. -/
def runRules (solve : Expr → M (Option Expr)) (target : Expr) : M (Option Expr) := do
  let k := key target
  let table := db.getState (← getEnv)
  for n in (table.priority.find? k.cat).getD [] do
    if let some pf ← attempt solve n target then return some pf
  if !k.input.isAnonymous then
    for n in (table.normal.find? k).getD [] do
      if let some pf ← attempt solve n target then return some pf
  -- Try unfolding let input
  let x := strip target.appArg!
  if let .fvar id := x.getAppFn then
    if let some v := (← id.getDecl).value? then
      if let some pf ← solve (mkApp target.appFn! (mkAppN v x.getAppArgs)) then return some pf
  for n in (table.normal.find? { k with input := .anonymous }).getD [] do
    if let some pf ← attempt solve n target then return some pf
  trace[XDerive] "no solution for {target}"
  return none

/-- Bounded recursion implementing `solveCore`; the first argument limits the depth. -/
def solveCoreAux (recursionLimit : Nat) (target : Expr) : M (Option Expr) :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => do
    if let some result := (← get)[target]? then return result
    deeper do
      checkSystem "XDerive"
      let result ← runRules (solveCoreAux bound) target
      modify (·.insert target result)
      return result

/-- Core solver. Target is category, prefix args, and input, applied. Returns
a proof (including the output arg at the end of its type). -/
def solveCore (target : Expr) : M (Option Expr) :=
  solveCoreAux 1000000000 target

/-- Derives a proof of the evaluator relation `target`, failing with an error if no derivation is
found. -/
def solve (target : Expr) : MetaM Expr := do
  let result ← withNewMCtxDepth <| withReducibleAndInstances <| (solveCore target).run' {}
  let some pf := result
    | throwError "couldn't derive {target}; try trace.XDerive"
  return pf

end OAI.NumberTheory.EllipticRank.XDerive

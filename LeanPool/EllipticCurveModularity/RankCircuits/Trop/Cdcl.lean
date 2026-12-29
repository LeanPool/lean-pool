/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveModularity.RankCircuits.Trop.Builder

/-!
A small incremental CDCL core for `trop`.
Theory plugins add certified clauses and suggest splits.
Proof reconstruction traverses the used portion of the learned-clause DAG.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean

/-- A literal of the SAT core: an atom index with a negation flag. -/
structure Lit where
  /-- The index of the atom. -/
  atom : Nat
  /-- Whether the literal is negated. -/
  neg : Bool := false
deriving BEq, Hashable, Inhabited, Repr

/-- The negation of a literal. -/
def Lit.flip (l : Lit) : Lit := ⟨l.atom,!l.neg⟩

namespace Cdcl

/-- The justification of a clause: a given proof, a theory proof builder or a reverse unit
propagation chain. -/
inductive Justification where
  | givenClause (proof : Expr)
  | theory (make : Builder Expr)
  /-- RUP: derive the indicated literals from the premises and root assignments,
  then apply a conflicting clause. -/
  | rup (chain : Array (Lit × Nat)) (conflict : Nat)

instance : Inhabited Justification := ⟨.givenClause default⟩

/-- A clause forbidding the simultaneous truth of its literals, with an orientation flag and
justification. -/
structure Clause where
  /-- Forbidden simultaneous truth of all these literals. May have duplicates. -/
  prem : Array Lit
  /-- Orientation optimization: certified proposition, instead of contradiction,
      concludes with flip of the last literal (without using that premise). -/
  oriented : Bool
  /-- How the clause is proved. -/
  just : Justification
deriving Inhabited

/-- The assignment of an atom: trail position, polarity, decision level and reason clause. -/
structure Assignment where
  /-- The position of the assignment in the trail. -/
  pos : Nat
  /-- Whether the atom is assigned negatively. -/
  neg : Bool
  /-- The decision level of the assignment. -/
  level : Nat
  /-- The clause that forced the assignment, or `none`. -/
  reason : Option Nat
deriving Inhabited

/-- An atom: its proposition, current assignment and the clauses containing it with each polarity.
-/
structure Atom where
  /-- The proposition the atom stands for. -/
  prop : Expr
  /-- The current truth assignment, if any. -/
  asgn : Option Assignment := none
  /-- Indices of clauses containing the positive literal. -/
  posOcc : List Nat := []
  /-- Indices of clauses containing the negated literal. -/
  negOcc : List Nat := []
deriving Inhabited

/-- The solver state: atoms, clauses, pending clause checks, assignment trail and decision level. -/
structure State where
  /-- The atoms of the solver. -/
  atoms : Array Atom := #[]
  /-- The clauses added so far. -/
  clauses : Array Clause := #[]
  /-- Clauses still to check for conflict/propagation. -/
  pending : Array Nat := #[]
  /-- The assigned literals in order. -/
  trail : Array Lit := #[]
  /-- The current decision level. -/
  level : Nat := 0
deriving Inhabited

namespace State

/-- The positive literal of the next atom to be created. -/
def next (s : State) : Lit := { atom := s.atoms.size }

/-- Adds an atom for the proposition and returns its positive literal with the new state. -/
def newAtom (s : State) (prop : Expr) : Lit × State :=
  let l := s.next
  (l, { s with atoms := s.atoms.push { prop } })

/-- The number of clauses in the state. -/
def numClauses (s : State) : Nat := s.clauses.size

/-- Adds a clause, updating occurrence lists and marking it pending. -/
def addClause (s : State) (c : Clause) : State :=
  let idx := s.numClauses
  let atoms := c.prem.foldl (init := s.atoms) fun atoms l =>
    atoms.modify l.atom fun a =>
      if l.neg then { a with negOcc := idx :: a.negOcc }
      else { a with posOcc := idx :: a.posOcc }
  { s with atoms, clauses := s.clauses.push c, pending := s.pending.push idx }

/-- The proposition denoted by a literal. -/
def prop (s : State) (l : Lit) : Expr :=
  let p := s.atoms[l.atom]!.prop
  if l.neg then mkNot p else p

/-- Whether the literal is currently assigned true. -/
def holds (s : State) (l : Lit) : Bool :=
  match s.atoms[l.atom]!.asgn with
  | some a => a.neg == l.neg
  | none => false

/-- Whether the atom of the literal has no assignment. -/
def unassigned (s : State) (l : Lit) : Bool := s.atoms[l.atom]!.asgn.isNone

/-- The assignment of the atom of a literal, assumed to exist. -/
def assigned (s : State) (l : Lit) : Assignment := s.atoms[l.atom]!.asgn.get!

private def assign (s : State) (l : Lit) (reason : Option Nat) : State :=
  let a := s.atoms[l.atom]!
  let pending := (if l.neg then a.negOcc else a.posOcc).foldl Array.push s.pending
  let a := { a with asgn := some ⟨s.trail.size,l.neg,s.level,reason⟩ }
  { s with pending, atoms := s.atoms.set! l.atom a, trail := s.trail.push l }

-- Call only between saturation phases.
/-- Assigns the literal as a decision at a new level. -/
def decide (s : State) (l : Lit) : State :=
  assign { s with level := s.level + 1 } l none

/-- Bounded recursion implementing `backtrack`; the first argument limits the depth. -/
private def backtrackAux (recursionLimit : Nat) (s : State) (level : Nat) : CoreM State :=
  match recursionLimit with
  | 0 => throwError "trop: backtrack recursion limit exhausted"
  | bound + 1 =>
    if let some l := s.trail.back? then
      if level < (s.assigned l).level then
        let a := s.atoms[l.atom]!
        -- Recheck clauses where this assignment was blocking propagation.
        let pending := (if l.neg then a.posOcc else a.negOcc).foldl Array.push s.pending
        let atoms := s.atoms.set! l.atom { a with asgn := none }
        (backtrackAux bound) { s with atoms, pending, trail := s.trail.pop } level
      else pure { s with level }
    else pure { s with level }

private def backtrack (s : State) (level : Nat) : CoreM State :=
  backtrackAux 1000000000 s level
private inductive Check where
  | ok
  | clash
  | prop (l : Lit)

private def check (s : State) (c : Clause) : Check := Id.run do
  let mut missing : Option Lit := none
  for l in c.prem do
    if let some a := s.atoms[l.atom]!.asgn then
      if a.neg != l.neg then return .ok
    else
      if let some l' := missing then
        if l != l' then return .ok
      else missing := some l
  if let some l := missing then return .prop l.flip
  return .clash

/-- Bounded recursion implementing `propagate`; the first argument limits the depth. -/
private def propagateAux (recursionLimit : Nat) (s : State) : CoreM (Option Nat × State) :=
  match recursionLimit with
  | 0 => throwError "trop: propagation recursion limit exhausted"
  | bound + 1 =>
    if let some i := s.pending.back? then
      match s.check s.clauses[i]! with
      | .ok => propagateAux bound { s with pending := s.pending.pop }
      | .prop l => propagateAux bound (assign { s with pending := s.pending.pop } l i)
      | .clash => pure (some i, s)
    else pure (none, s)

private def propagate (s : State) : CoreM (Option Nat × State) :=
  propagateAux 1000000000 s
private structure Cut where
  seen : Std.HashSet Lit := {}
  n : Nat := 0
  lower : Array Lit := #[]
  back : Nat := 0

private def includeReasons (s : State) (level : Nat) (c : Clause) (init : Cut) : Cut := Id.run do
  let mut cut := init
  for l in c.prem do
    let a := s.assigned l
    -- False literal here is pivot of resolution.
    if a.level > 0 && a.neg == l.neg && !cut.seen.contains l then
      let seen := cut.seen.insert l
      if a.level == level then
        cut := { cut with seen, n := cut.n+1 }
      else
        cut := { cut with seen, lower := cut.lower.push l, back := max cut.back a.level }
  return cut

/-- Resolve until the learned clause will propagate after backtracking. -/
private def learn? (s : State) (conflict : Nat) : Option (Nat × Clause) := Id.run do
  let c := s.clauses[conflict]!
  let level := c.prem.foldl (init := 0) fun n l => max n (s.assigned l).level
  if level == 0 then return none
  let mut cut := s.includeReasons level c {}
  let mut chain := []
  for i in [:s.trail.size] do
    let l := s.trail[s.trail.size-1-i]!
    if cut.seen.contains l then
      if cut.n == 1 then
        return some (cut.back, ⟨cut.lower.push l, false, .rup chain.toArray conflict⟩)
      let reason := (s.assigned l).reason.get!
      cut := s.includeReasons level s.clauses[reason]! { cut with n := cut.n-1 }
      chain := (l,reason) :: chain
  return unreachable!

/-- Bounded recursion implementing `saturate`; the first argument limits the depth. -/
def saturateAux (recursionLimit : Nat) (s : State) : CoreM (Option Nat × State) :=
  match recursionLimit with
  | 0 => throwError "trop: saturation recursion limit exhausted"
  | bound + 1 => do
    Lean.Core.checkSystem "trop"
    let (c?,s) ← s.propagate
    let some i := c? | return (none,s)
    if let some (level,c) := s.learn? i then
      saturateAux bound ((← s.backtrack level).addClause c)
    else
      let id := s.numClauses
      return (some id, s.addClause ⟨#[],false,.rup #[] i⟩)

/-- Returns a clause index on final contradiction. -/
def saturate (s : State) : CoreM (Option Nat × State) :=
  saturateAux 1000000000 s
end State

namespace Reconstruction

/-- Apply a clause when all its premises are proven. -/
private def clash (c : Clause) (pr : Expr) (ps : Array Expr) : Expr :=
  if c.oriented then
    let r := mkAppN pr ps.pop
    if c.prem.back!.neg then mkApp ps.back! r else mkApp r ps.back!
  else mkAppN pr ps

/-- Apply a clause when all premises except `l.flip` are proven (dummy
arguments for that premise). For contraposition, generate a little lemma
so that premise proofs are not nested under abstractions. -/
private def one (s : State) (c : Clause) (pr : Expr) (l : Lit) (ps : Array Expr) :
    Expr := Id.run do
  let skip := l.flip
  if c.oriented && c.prem.back! == skip && !(c.prem.pop.contains skip) then
    return mkAppN pr ps.pop
  let arity := c.prem.foldl (fun n a => if a == skip then n else n+1) 0
  let mut args := #[]
  let mut types := #[]
  let mut kept := #[]
  for a in c.prem, p in ps do
    if a == skip then
      args := args.push (mkBVar 0)
    else
      args := args.push (mkBVar (arity-kept.size))
      kept := kept.push p
      types := types.push (s.prop a)
  let mut body := lam #[s.prop skip] (clash c pr args)
  if !l.neg then
    body := mkApp2 (mkConst ``Classical.byContradiction) (s.prop l) body
  return mkAppN (lam types body) kept

private inductive Need where
  | clause (i : Nat)
  | root (l : Lit)
deriving BEq, Hashable

private abbrev M := StateT (Std.HashMap Need Expr) Builder

/-- Bounded recursion implementing `prove`; the first argument limits the depth. -/
private def proveAux (recursionLimit : Nat) (s : State) (depth : Nat) (what : Need) : M Expr :=
  match recursionLimit with
  | 0 => throwError "trop: proof recursion limit exhausted"
  | bound + 1 => do
    if let some p := (← get)[what]? then return p
    if depth > 512 then throwError "trop: proof too deep"
    let call := proveAux bound s (depth+1)
    let applyClause := fun (id : Nat) (goal : Option Lit)
        (ctx : Std.HashMap Lit Expr) => do
      let pr ← call (.clause id)
      let c := s.clauses[id]!
      let ps ← c.prem.mapM fun a => do
        if some a.flip == goal then return default
        if let some p := ctx[a]? then return p
        call (.root a)
      return match goal with
      | some l => one s c pr l ps
      | none => clash c pr ps
    let p ← match what with
    | .root l =>
      applyClause (s.assigned l).reason.get! (some l) {}
    | .clause id =>
      let c := s.clauses[id]!
      match c.just with
      | .givenClause p => pure p
      | .theory make => liftM make
      | .rup chain conflict =>
        let mut ctx : Std.HashMap Lit Expr := {}
        for a in c.prem, i in [:c.prem.size] do
          ctx := ctx.insert a (mkBVar (c.prem.size-1-i))
        for (l,reason) in chain do
          ctx := ctx.insert l (← applyClause reason (some l) ctx)
        pure <| lam (c.prem.map s.prop) (← applyClause conflict none ctx)
    modify fun cache => cache.insert what p
    return p

private def prove (s : State) (depth : Nat) (what : Need) : M Expr :=
  proveAux 1000000000 s depth what
end Reconstruction

/-- Reconstructs the proof term of the clause `id` from the learned clause graph. -/
def State.proof (s : State) (f : FieldCtx) (id : Nat) : CoreM Expr :=
  Builder.run f <| (Reconstruction.prove s 0 (.clause id)).run' {}

/-- The clause stating that the premises imply `goal`, with a given proof. -/
def fact (prem : Array Lit) (goal : Lit) (pr : Expr) : Clause :=
  ⟨prem.push goal.flip,true,.givenClause pr⟩

/-- The clause stating that the premises are jointly contradictory, with a given proof. -/
def clash (prem : Array Lit) (pr : Expr) : Clause :=
  ⟨prem,false,.givenClause pr⟩

end Cdcl
end OAI.NumberTheory.RankCircuits.Tropic

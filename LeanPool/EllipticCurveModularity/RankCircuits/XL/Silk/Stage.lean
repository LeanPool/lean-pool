/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Silk.Grid

/-!
# Silk prover: SAT interface to ternary solver
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

meta section
open Lean

/-- A SAT variable: either an arbitrary proposition or a ternary triple. -/
inductive Var where
  | prop (type : Expr)
  | triple (t : Triple)
deriving Inhabited, BEq, Hashable

/-- A literal: a variable index with a polarity. -/
structure Lit where
  /-- The index of the variable. -/
  i : Nat
  /-- The polarity of the literal. -/
  pos : Bool
deriving Inhabited, BEq, Repr

/-- The negation of a literal. -/
def Lit.neg (l : Lit) : Lit := ⟨l.i,!l.pos⟩

/-- nogood: given proofs for the list of literals, derive False -/
structure Clause where
  /-- The literals of the clause. -/
  body : Array Lit
  /-- Builds the refutation term from proofs corresponding to the clause literals. -/
  make : Array Expr → Expr
deriving Inhabited

/-- A solver problem: a node space with its grid, rules, variables and clauses. -/
structure Problem extends Space where
  /-- The grid encoding the ternary relation table. -/
  g : Grid
  /-- The inference rules available to the solver. -/
  rules : Rules
  /-- The SAT variables of the problem. -/
  vars : Array Var
  /-- The clauses to be satisfied. -/
  clauses : Array Clause
deriving Inhabited

/-- The proposition, as an expression, denoted by variable `i`. -/
def Problem.typeOf (p : Problem) (i : Nat) : Expr :=
  match p.vars[i]! with
  | .prop t => t
  | .triple t => p.typeM t

/-- Why a variable has its value: an explicit proof, unit propagation from a clause, or a theory
triple. -/
inductive Reason where
  | explicit (pr : Expr)
  | unit (c : Clause)
  | theory (t : Triple)
deriving Inhabited

/-- The state of a variable: undecided, or known with a polarity and a reason. -/
inductive Fact where
  | undecided
  | known (pos : Bool) (why : Reason)
deriving Inhabited

/-- A contradiction: a falsified clause, or a true triple whose variable is assigned false. -/
inductive Conflict where
  | clause (c : Clause)
  | theory (t : Triple) (i : Nat) -- t true but its variable i false
deriving Inhabited

/-- The array of states of all SAT variables. -/
abbrev Facts := Array Fact
/-- A list of pairs of a variable index and the triple that the variable represents. -/
abbrev Watch := Array (Nat × Triple)

/-- The status of a clause under an assignment: satisfied, unit, pending or conflicting. -/
inductive Check where
  | sat
  | unit (l : Lit) -- falsify this
  | pending
  | conflict
deriving Inhabited

/-- Evaluates a clause under the current assignment. -/
@[inline] def Clause.check (c : Clause) (fs : Facts) : Check := Id.run do
  let mut missing := Check.conflict
  for l in c.body do
    match fs[l.i]! with
    | .known b _ =>
      if b != l.pos then return .sat
    | .undecided =>
      match missing with
      | .unit k =>
        if l != k then return .pending
      | _ => missing := .unit l
  return missing

/-- Body true in partial solution (all undecided assigned false)? Return
first undecided index to try setting true. -/
def Clause.choice (c : Clause) (fs : Facts) : Option Nat := Id.run do
  let mut result := none
  for l in c.body do
    match fs[l.i]! with
    | .known b _ => if b != l.pos then return none
    | .undecided =>
      if l.pos then return none
      if result.isNone then result := some l.i
  return result

/-- A record of the triple table rows, with the triples inserted since the previous snapshot. -/
structure Snapshot where
  /-- The rows of the triple table. -/
  rows : Array Nat
  /-- if nonempty, these inserted (with symmetry) since previous snapshot;
  otherwise a synchronous step (or initial) -/
  inserted : Watch := #[]
deriving Inhabited

/-- The solver state: assignments, pending clauses, the table trace, watched triples and seeds. -/
structure Stage where
  /-- The current assignment of the variables. -/
  facts : Facts
  /-- The clauses not yet discharged. -/
  pending : Array Clause
  /-- The history of triple table snapshots. -/
  trace : Array Snapshot
  /-- The watched triples with their variable indices. -/
  watch : Watch
  /-- The array of bit rows recording which triples have already been processed. -/
  seen : Array Nat
  /-- The triples supplied as starting facts for propagation. -/
  seeds : Array Triple := #[]
deriving Inhabited

/-- The starting stage: all variables undecided, all clauses pending, and triple variables watched.
-/
def Stage.initial (p : Problem) : Stage :=
  let watch := p.vars.zipIdx.filterMap fun
    | (.triple t, i) => some (i,t)
    | _ => none
  { facts := Array.replicate p.vars.size .undecided
    pending := p.clauses
    trace := #[{ rows := p.g.initial }]
    watch
    seen := Array.replicate p.g.n 0 }

/-- The result of unit propagation: updated facts and pending clauses, or a conflicting clause. -/
inductive UnitResult where
  | ok (facts : Facts) (pending : Array Clause)
  | conflict (facts : Facts) (c : Clause)
deriving Inhabited

/-- Bounded recursion implementing `units`; the first argument limits the depth. -/
def unitsAux (recursionLimit : Nat) (fs : Facts) (cs : Array Clause) : UnitResult :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>   Id.run do
    let mut fs := fs
    let mut pending := #[]
    let mut grew := false
    for c in cs do
      match c.check fs with
      | .unit l =>
        fs := fs.set! l.i (.known (!l.pos) (.unit c))
        grew := true
      | .sat => pure ()
      | .pending => pending := pending.push c
      | .conflict => return .conflict fs c
    if grew then return unitsAux bound fs pending
    return .ok fs pending

/-- Runs unit propagation on the clauses `cs` under the assignment `fs`. -/
def units (fs : Facts) (cs : Array Clause) : UnitResult :=
  unitsAux 1000000000 fs cs
/-- The result of propagation: a stable stage, or a stage together with a conflict. -/
inductive Output where
  | stable (s : Stage)
  | conflict (s : Stage) (c : Conflict)
deriving Inhabited

/-- Import ternary implications and SAT-saturate, then export to ternary. -/
def unitRound (g : Grid) (dirty : Bool) (s : Stage) : Output := Id.run do
  let rows := s.trace.back!.rows
  let mut dirty := dirty
  let mut fs := s.facts
  for (i,t) in s.watch do
    if g.has rows t.a t.b t.c then
      match fs[i]! with
      | .known b _ =>
        if !b then return .conflict { s with facts := fs } (.theory t i)
      | .undecided =>
        fs := fs.set! i (.known true (.theory t))
        dirty := true
  if !dirty then return .stable s
  match units fs s.pending with
  | .conflict facts c => return .conflict { s with facts } (.clause c)
  | .ok facts pending =>
    let mut rows := rows
    let mut inserted := #[]
    let mut watch := #[]
    let mut seeds := s.seeds
    for w in s.watch do
      let (i,t) := w
      match facts[i]! with
      | .known true _ =>
        if !(g.has rows t.a t.b t.c) then
          rows := g.add rows t
          inserted := inserted.push w
          if t.a != 1 && t.b != 1 then seeds := seeds.push t
      | _ => watch := watch.push w
    let trace := if inserted.isEmpty then s.trace else s.trace.push { rows, inserted }
    return .stable { s with facts, pending, trace, watch, seeds }

/-- Bounded recursion implementing `propagate`; the first argument limits the depth. -/
def propagateAux (recursionLimit : Nat) (p : Problem) (s : Stage) (dirty : Bool) : CoreM Output :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    Core.checkSystem "silk"
    let size := s.trace.size
    match unitRound p.g dirty s with
    | .conflict s c => return .conflict s c
    | .stable s =>
      let cur := s.trace.back!.rows
      if cur == s.seen then return .stable s
      let rows := p.g.step p.rules cur s.seen s.seeds
      let trace := if rows == cur then s.trace else s.trace.push { rows }
      let s := { s with seen := cur, trace }
      if trace.size == size then return .stable s
      (propagateAux bound) p s false

/-- Propagates clause and ternary inferences from stage `s` until stable or contradictory. -/
def propagate (p : Problem) (s : Stage) (dirty := true) : CoreM Output :=
  propagateAux 1000000000 p s dirty
/-- A branching variable taken from the first pending clause that offers one. -/
def Stage.choice (s : Stage) : Option Nat :=
  s.pending.findSome? fun c => c.choice s.facts

/-- The stage with variable `i` set to `b`, justified by the explicit proof `pr`. -/
def Stage.assign (s : Stage) (i : Nat) (b : Bool) (pr : Expr) : Stage :=
  { s with facts := s.facts.set! i (.known b (.explicit pr)) }

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave

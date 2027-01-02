/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveModularity.RankCircuits.Trop.Tableau

/-!
Sparse incremental simplex.

Variables obey homogeneous linear equations over ℚ. A typical solve requests
each variable zero or lying in the positive or negative halfline
(strict or not), or free. We return a solution or a witnessing linear
dependence.

We generalize to a finite lexicographic hierarchy. At each level the
requests have the same format, and bounds can only *weaken* on subsequent
levels (ignoring the strict bit). The strict bit shifts the origin to ±1
(at that level). Any variable, if it differs from its origin, has to
differ the right way (or be free) at the first level where they differ.
If a variable has sign requested at a level, all more significant
requests on it are of that sign or stricter (equality request), so
this behaves like a lex sign request truncated to that level.
A conflict witnesses infeasibility already in a single level's requests.
See Lex and Logs.

Tableau rows (indexed by their basic variables) are equations ∑ cᵢxᵢ=0
with integer coefficients. We keep sign and incidence masks.
Nonbasic variables sit at the origin. Like dual simplex: try to fix
a basic variable violating its bound by pivoting; find eligible pivots
from coefficient signs and request data at the violating level
(no ratio test).
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean

/-- Rough work limiter. Client can bail if spent exceeds limit. -/
structure Meter where
  /-- The amount of work spent so far. -/
  spent : Nat := 0
  /-- The work limit of the meter. -/
  limit : Nat

/-- The LP monad: failure with a step meter over `MetaM`. -/
abbrev Work := ExceptT Unit (StateT Meter Meta.MetaM)

/-- Adds `n` to the step meter and fails if the limit is exceeded. -/
def spend (n : Nat) : Work Unit := do
  modify fun m => { m with spent := m.spent + n }
  let m ← get
  if m.spent > m.limit then throwThe Unit ()

namespace LP

/-- The bitmask with only bit `i` set. -/
@[inline] def bit (i : Nat) : Nat := 1 <<< i
/-- The index of the lowest set bit of `b`. -/
@[inline] def low (b : Nat) : Nat := (b - (b &&& (b-1))).log2
/-- `b` with its lowest set bit cleared. -/
@[inline] def higher (b : Nat) := b &&& (b-1)
/-- The bitwise difference: the bits of `x` that are not in `y`. -/
@[inline] def minus (x y : Nat) := x - (x &&& y)

/-- Bounded recursion implementing `foldBits`; the first argument limits the depth. -/
@[specialize]
def foldBitsAux (recursionLimit : Nat) {α : Type} (f : α → Nat → α) (a : α) (b : Nat) : α :=
  match recursionLimit with
  | 0 => a
  | bound + 1 =>
    if b == 0 then a else foldBitsAux bound f (f a (low b)) (higher b)

/-- Folds `f` over the indices of the set bits of `b`. -/
@[specialize]
def foldBits {α : Type} (f : α → Nat → α) (a : α) (b : Nat) : α :=
  foldBitsAux 1000000000 f a b
/-- Request data.
`nonneg` and `nonpos` both set means zero request.
`strict` used only where exactly one sign is set.
-/
structure Bounds where
  /-- The bitmask of variables requested to be nonnegative. -/
  nonneg : Nat := 0
  /-- The bitmask of variables requested to be nonpositive. -/
  nonpos : Nat := 0
  /-- The bitmask of variables whose sign requirement is strict. -/
  strict : Nat := 0
deriving Inhabited, Repr

namespace Bounds

/-- The variables bounded both as nonnegative and as nonpositive, hence forced to zero. -/
def fixed (b : Bounds) := b.nonneg &&& b.nonpos
/-- The variables carrying a nonnegativity or a nonpositivity bound. -/
def touched (b : Bounds) := b.nonneg ||| b.nonpos

end Bounds

/-- A hierarchy of bounds, one per lexicographic level. -/
abbrev Request := Array Bounds

/-- The variables bounded at the first level of the request. -/
def Request.touched (b : Request) := (b[0]?.getD ({} : Bounds)).touched

/-- A sparse linear equation with bitmasks of its positive and negative variables and its width. -/
structure Line where
  /-- The sparse equation row, empty by default. -/
  eqn : Row := []
  /-- The bitmask of variables with positive coefficient. -/
  pos : Nat := 0
  /-- The bitmask of variables with negative coefficient. -/
  neg : Nat := 0
  /-- The width of the equation. -/
  width : Nat := 0
deriving Inhabited

namespace Line

/-- Builds a `Line` from a row, computing its sign masks and width. -/
def ofRow (r : Row) : Line := Id.run do
  let mut p := 0
  let mut n := 0
  let mut w := 0
  for (i,c) in r do
    if c < 0 then n := n ||| bit i else p := p ||| bit i
    w := w + 1
  return ⟨r,p,n,w⟩

/-- The bitmask of variables occurring in the line. -/
@[inline] def mask (r : Line) := r.pos ||| r.neg

/-- The negated line, with positive and negative masks swapped. -/
def opposite (r : Line) : Line := ⟨r.eqn.negate, r.neg, r.pos, r.width⟩

/-- The coefficient of variable `i` in the line. -/
def coeff (r : Line) (i : Nat) := Row.coeff i r.eqn

/-- Eligible negative terms of the sum (either positive coefficient
not bounded nonnegative, or negative coefficient not bounded nonpositive). -/
@[inline]
def eligibility (p n : Nat) (b : Bounds) :=
  minus p b.nonneg ||| minus n b.nonpos

/-- The signed sum of the line's coefficients over strictly bounded variables, negated for those not
marked nonnegative. -/
def eval (r : Line) (b : Bounds) : Int :=
  if r.mask &&& b.strict == 0 then 0
  else
    r.eqn.foldl (fun s pair =>
      if !b.strict.testBit pair.1 then s
      else if b.nonneg.testBit pair.1 then s + pair.2
      else s - pair.2) 0

/-- Outcome of checking a row: satisfied, needs a pivot among options, or a conflict witness. -/
inductive Violation where
  | ok
  | pivot (b : Bounds) (options : Nat)
  | conflict (witness : Line × Bounds)

/--
For basic index i, the difference between current induced value
and requested bound is `-eval b / c_i`. For nonbasic, empty row.
-/
def check (r : Line) (req : Request) (i : Nat) : Violation := Id.run do
  for b in req do
    let v := r.eval b
    if v == 0 then continue
    let n : Bool := v < 0
    let opts := if n then eligibility r.neg r.pos b else eligibility r.pos r.neg b
    if opts == 0 then return .conflict (if n then r.opposite else r, b)
    if opts.testBit i then return .ok
    return .pivot b opts
  return .ok

end Line

/-- A column of the tableau: the set of rows containing it and its size. -/
structure Column where
  /-- The bitmask of rows containing this column. -/
  rows : Nat := 0
  /-- The size of the column. -/
  size : Nat := 0
deriving Inhabited

/-- The simplex state: rows, columns, basic variables, requested bounds, dirty rows and pivot count.
-/
structure State where
  /-- The array of equation rows of the tableau. -/
  rows : Array Line
  /-- The array of columns of the tableau. -/
  cols : Array Column
  /-- The bitmask of basic variables. -/
  basic : Nat := 0
  /-- The requested bounds on the variables. -/
  b : Request := #[]
  /-- The bitmask of dirty entries needing repair. -/
  dirty : Nat := 0
  /-- The number of pivots performed. -/
  pivots : Nat := 0
deriving Inhabited

namespace State

/-- The empty simplex state with `n` rows and `n` columns. -/
def init (n : Nat) : State :=
  { rows := Array.replicate n {}, cols := Array.replicate n {} }

/-- The number of rows of the state. -/
@[inline] def size (s : State) := s.rows.size
/-- The `i`-th row of the tableau. -/
@[inline] def row (s : State) (i : Nat) := s.rows[i]!
/-- The set of rows containing variable `j`. -/
@[inline] def column (s : State) (j : Nat) := s.cols[j]!.rows

/-- The union of the column bitmasks over the variables in the set `vs`. -/
def incident (s : State) (vs : Nat) : Nat :=
  foldBits (fun b j => b ||| s.column j) 0 vs

/-- Installs the new bound request `b` in the state and updates the dirty set accordingly. -/
def request (s : State) (b : Request) : State := Id.run do
  let mut signDiff := 0
  let mut originDiff := 0
  for i in [:max b.size s.b.size] do
    let p := b[i]?.getD {}
    let q := s.b[i]?.getD {}
    let sd := (p.nonneg ^^^ q.nonneg) ||| (p.nonpos ^^^ q.nonpos)
    signDiff := signDiff ||| sd
    originDiff := originDiff ||| (p.strict ^^^ q.strict) ||| (sd &&& p.strict)
  let dirty := (s.dirty ||| (signDiff &&& s.basic) ||| s.incident originDiff) &&& b.touched
  return { s with b, dirty }

private def replace (s : State) (i : Nat) (r : Line) : State :=
  let old := (s.row i).mask
  let diff := old ^^^ r.mask
  let m := bit i
  let cols := foldBits (fun cs j =>
    cs.modify j fun c =>
      ⟨c.rows ^^^ m, if old.testBit j then c.size-1 else c.size+1⟩)
    s.cols diff
  { s with cols, rows := s.rows.set! i r }

/-- Initialization: basic row. Input sorted nonzero, including i,
with no other basic slots. -/
def initRow (s : State) (i : Nat) (eqn : Row) : State :=
  let s := s.replace i (.ofRow eqn)
  {s with basic := s.basic ||| bit i}

private def addVar (s : State) : State :=
  { s with cols := s.cols.push {}, rows := s.rows.push {} }

/-- Add new variable equal to given linear form on older variables.
Input must be sorted unique nonzero terms. -/
def extend (s : State) (eqn : Row) : State :=
  let i := s.size
  let row := eqn.foldl (init := eqn ++ [(i,-1)]) fun r (j,_) =>
    if !s.basic.testBit j then r
    else
      let q := s.row j
      r.elim (Row.coeff j r) q.eqn (q.coeff j)
  let s := { s.addVar with basic := s.basic ||| bit i }
  s.replace i (.ofRow row)

/--
Exchange basic i with nonbasic j. Only rows incident to j change.
-/
def pivot (s : State) (i j : Nat) : Work State := do
  Core.checkSystem "xtrop simplex"
  let r := s.row i
  let m := s.column j ^^^ bit i
  let d := r.coeff j
  let s := (s.replace i {}).replace j r
  let basic := s.basic ^^^ bit i ^^^ bit j
  let dirty := (s.dirty ||| bit j ||| m) &&& basic &&& s.b.touched
  let s := { s with basic, dirty, pivots := s.pivots + 1 }
  let mut out := s
  let mut k := m
  let mut work := 10 + 2*r.width
  while k != 0 do
    let h := low k
    let q := out.row h
    work := work + q.width + r.width
    out := out.replace h (.ofRow (q.eqn.elim (q.coeff j) r.eqn d))
    k := higher k
  spend work
  return out

/-- Picks an entering variable from `opts`, by Bland's rule or a randomized sparsity cost. -/
def choose (s : State) (b : Bounds) (opts : Nat) (bland : Bool := false) : Nat :=
  let free := minus opts s.b.touched
  let free := if free == 0 then minus opts b.touched else free
  let cand := if free == 0 then opts else free
  let j := low cand
  if bland then j else
    let cost i :=
      let k := s.cols[i]!.size
      let jitter := 1 + ((mixHash (hash i) (hash s.pivots)).toNat % 1024)
      jitter*k*k
    (foldBits (fun (p : Nat × Nat) i =>
      let v := cost i
      if v < p.2 then (i,v) else p)
      (j,cost j) (higher cand)).1

private inductive Next where
  | done
  | repair (b : Bounds) (i opts : Nat)
  | clash (witness : Line × Bounds)

private instance : Inhabited Next := ⟨.done⟩

/-- Bounded recursion implementing `scan`; the first argument limits the depth. -/
private def scanAux (recursionLimit : Nat) (s : State) (dirty steps : Nat) : Next × Nat × Nat :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    if dirty == 0 then (.done,0,steps)
    else
      let i := low dirty
      let steps := steps + 1
      match (s.row i).check s.b i with
      | .ok => scanAux bound s (higher dirty) steps
      | .pivot b opts => (.repair b i opts, dirty, steps)
      | .conflict witness => (.clash witness, dirty, steps)

private def scan (s : State) (dirty steps : Nat) : Next × Nat × Nat :=
  scanAux 1000000000 s dirty steps
/--
Either a conflict row (all terms requested weakly positive in one level, some strictly),
or a feasible assignment (all variables).
-/
def solve (s : State) (b : Request) : Work (Option (Line × Bounds) × State) := do
  let mut s := s.request b
  let cap := s.pivots + 64 + s.size
  repeat
    let (next,dirty,w) := s.scan s.dirty 0
    s := { s with dirty }
    spend w
    match next with
    | .done => break
    | .clash l => return (some l,s)
    | .repair b i opts => s ← s.pivot i (s.choose b opts (cap < s.pivots))
  return (none,s)

/-- Pivot to basis with pinned variables maximally nonbasic.
Assumes already so before `added`. This doesn't require current feasibility. -/
def isolate (s : State) (pin added : Nat) : Work State := do
  let mut t := s
  let mut b := s.basic &&& added
  while b != 0 do
    let i := low b
    let opts := minus (t.row i).mask pin
    if opts != 0 then
      t ← t.pivot i (t.choose {} opts)
    b := higher b
  return t

end State
end LP
end OAI.NumberTheory.RankCircuits.Tropic.X

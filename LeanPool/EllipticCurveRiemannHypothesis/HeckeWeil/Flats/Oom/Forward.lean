/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Oom.FM

/-!
Forward singleton propagation before general FM solver.
Particularly effective for costs in a hierarchical scale.

Akin to abstract interpretation with intervals and affine expressions.

Single forward pass. At each variable x, keep at most one upper, one lower
bound (affine in earlier variables). Given a clause at x, try to infer a
unit clause (such a bound) by showing each of its literals implies the desired
one. As candidates take its own literals at x, possibly with earlier bounds
substituted.

For certain hierarchical costs in "log" units we can therefore get something
like automatic calculation of the dominant monomial, despite unknown patterns
of zeros.

We may find a conflict already; otherwise add these units as input to FM.
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom.FM.Forward

theorem toHolds (b : Bool) (x : ℝ) (h : Miss b x → False) : Holds b x :=
  Classical.byContradiction (pivot b x h)

theorem lift1 (A X : Prop) (h : A → False) (a : X → A) : X → False :=
  fun x => h (a x)
theorem lift2 (A B X : Prop) (h : A → B → False) (a : X → A) (b : X → B) : X → False :=
  fun x => h (a x) (b x)
theorem lift3 (A B C X : Prop) (h : A → B → C → False)
    (a : X → A) (b : X → B) (c : X → C) : X → False :=
  fun x => h (a x) (b x) (c x)

theorem trivialImp (A : Prop) : A → A := id
theorem constImp (A B : Prop) (h : B) : A → B := fun _ => h

open Lean

meta section

/-- A single literal together with a lazily built proof of it. -/
structure UnitClause where
  /-- The single literal of the unit clause. -/
  p : Lit
  /-- The lazily built proof of the literal `p`. -/
  proof : Thunk Expr

/-- The proof term that the literal of a unit clause holds. -/
def UnitClause.holds (u : UnitClause) (v : Vars) : Expr :=
  mkApp3 (mkConst ``toHolds) (toExpr u.p.strict) (u.p.expr v) u.proof.get

/-- Optional lower and upper unit-clause bounds on a variable, with a flag `base`. -/
structure Box where
  /-- The optional unit-clause lower bound on the variable. -/
  lo : Option UnitClause := none
  /-- The optional unit-clause upper bound on the variable. -/
  hi : Option UnitClause := none
  /-- The Boolean flag `base` of the bound box, `false` by default. -/
  base : Bool := false
  deriving Inhabited

/-- The upper bound of the box if `k > 0`, and the lower bound otherwise. -/
def Box.atSign (b : Box) (k : Int) := if k > 0 then b.hi else b.lo

/-- The proof term fusing the literals `p` and `q` with coefficients `abc`, applied to `hr`. -/
def fuse (v : Vars) (p q : Lit) (abc : Int × Int × Int) (hr : Expr) : Expr :=
  let (a, b, c) := abc
  let f := fuseCert v p q a b c
  mkAppN (mkConst (if b > 0 then ``fuse_pos else ``fuse_neg))
    #[enc a, enc b, enc c, f.p, f.q, f.r, f.pf, ok, ok, ok,
      toExpr p.strict, toExpr q.strict, hr]

/-- Bounded recursion implementing `refute`; the first argument limits the depth. -/
def refuteAux (recursionLimit : Nat) (v : Vars) (bs : Array Box) (p : Lit) : Option (Thunk Expr) :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let x := p.top
    if x == 0 then
      if p.empty then return Thunk.pure p.refuteEmpty
      else none
    let u ← bs[x]!.atSign p.lead
    let (r, abc) := elim p u.p p.lead
    let pf ← refuteAux bound v bs r
    return Thunk.mk fun _ => mkApp (fuse v p u.p abc pf.get) (u.holds v)

/-- Try to refute a literal with current bounds. -/
def refute (v : Vars) (bs : Array Box) (p : Lit) : Option (Thunk Expr) :=
  refuteAux 1000000000 v bs p
/-- Try literal implication p → q. -/
def imp (v : Vars) (bs : Array Box) (p q : Lit) : Option (Thunk Expr) := do
  if p == q then return Thunk.mk fun _ => mkApp (mkConst ``trivialImp) (q.miss v)
  if p.top == q.top then
    guard (decide (p.lead > 0) == decide (q.lead > 0))
    let (r, abc) := elim p q p.lead
    let pf ← refute v bs r
    return Thunk.mk fun _ => fuse v p q abc pf.get
  let pf ← refute v bs p
  return Thunk.mk fun _ => mkApp3 (mkConst ``constImp) (q.miss v) (p.miss v) pf.get

/-- Derives the unit literal `q` from a clause of at most three literals when each of them implies
`q` under the current bounds. -/
def infer (v : Vars) (bs : Array Box) (cl : Clause) (q : Lit) : Option UnitClause := do
  if cl.lits.size == 1 && cl.lits[0]! == q then return ⟨q, cl.proof⟩
  let lift ← match cl.lits.size with
    | 1 => some ``lift1
    | 2 => some ``lift2
    | 3 => some ``lift3
    | _ => none
  let pfs ← cl.lits.mapM fun p => imp v bs p q
  return ⟨q, Thunk.mk fun _ =>
    let h := mkAppN (mkConst lift) (cl.lits.map (·.miss v))
    mkAppN (mkApp2 h (q.miss v) cl.proof.get) (pfs.map (·.get))⟩

/-- Substitute the non-base dependencies. -/
def subst (bs : Array Box) (p : Lit) : Lit := Id.run do
  let mut i := p.top
  let mut p := p
  repeat
    let some (j, k) := p.vec.find? (·.1 < i) | break
    i := j
    let b := bs[j]!
    unless b.base do
      if let some u := b.atSign k then
        p := (elim p u.p k).1
  return p

/-- A unit clause on the next variable inferred from `cl`, trying bound-substituted candidate
literals first. -/
def consequence (v : Vars) (bs : Array Box) (cl : Clause) : Option UnitClause :=
  let x := bs.size
  let ps := cl.lits.filter (·.top == x)
  ps.findSome? (fun p => infer v bs cl (subst bs p))
    <|> ps.findSome? (infer v bs cl)

/-- Computes the lower and upper bounds on the next variable implied by the clauses. -/
def box (v : Vars) (bs : Array Box) (clauses : Array Clause) : Box := Id.run do
  let mut lo := none
  let mut hi := none
  for cl in clauses do
    if let some u := consequence v bs cl then
      if u.p.lead > 0 then
        if better u lo then lo := some u
      else
        if better u hi then hi := some u
  let exact := match lo, hi with
    | some a, some b =>
      let r := (elim a.p b.p a.p.lead).1
      r.vec.isEmpty && r.const == 0
    | _, _ => false
  return ⟨lo, hi, !v[bs.size]!.pure && !exact⟩
where
  better u
    | none => true
    | some old => (imp v bs u.p old.p).isSome

/-- One forward pass over the variables, returning derived unit clauses, or a refutation as the
error value. -/
def run (v : Vars) (cs : Array Clause) : Except Expr (Array Clause) := do
  let mut buckets := Array.replicate v.size #[]
  for cl in cs do
    buckets := buckets.modify cl.top (·.push cl)
  let mut bs := #[({} : Box)]
  for x in [1:v.size] do
    let b := box v bs buckets[x]!
    bs := bs.push b
    if let some u := b.hi then
      if let some pf := refute v bs u.p then throw (mkApp u.proof.get pf.get)
  for cl in cs do
    if let some pfs := cl.lits.mapM (refute v bs) then
      throw (mkAppN cl.proof.get (pfs.map (·.get)))
  let mut extra := #[]
  for b in bs do
    for u in b.lo.toList ++ b.hi.toList do
      extra := extra.push { lits := #[u.p], proof := u.proof }
  return extra

/-- Runs forward bound propagation and then, if no refutation is found, the general `FM` solver with
the derived clauses. -/
def solve (v : Vars) (cs : Array Clause) : CoreM Result := do
  match run v cs with
  | .error pf => return .unsat pf
  | .ok extra => FM.solve v (extra ++ cs)

end
end OAI.NumberTheory.HeckeWeil.Flats.Oom.FM.Forward

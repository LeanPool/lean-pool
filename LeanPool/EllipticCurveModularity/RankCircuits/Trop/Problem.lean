/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.Trop.Steps
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Trop.Cdcl
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Trop.Tableau

/-! Shared problem representation between parser and theory solvers. -/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean

/-- A solver variable: index, expression and literals for being zero, nonnegative and nonpositive.
-/
structure Var where
  /-- The index of the variable. -/
  idx : Nat
  /-- The expression the variable represents. -/
  e : Expr
  /-- The literal saying the variable is zero. -/
  zero : Lit
  /-- The literal saying the variable is nonnegative. -/
  nn : Lit
  /-- The literal saying the variable is nonpositive. -/
  np : Lit
deriving Inhabited

/-- The literal saying the variable is nonzero. -/
def Var.nz (x : Var) : Lit := x.zero.flip
/-- The nonpositivity literal if `minus`, otherwise the nonnegativity literal. -/
def Var.weak (x : Var) (minus : Bool) : Lit := if minus then x.np else x.nn
/-- The weak sign literal if `signed`, otherwise the zero literal. -/
def Var.good (x : Var) (signed minus : Bool) : Lit :=
  if signed then x.weak minus else x.zero

/-- The sign constraint on a variable implied by the current assignment. -/
def Var.box (x : Var) (s : Cdcl.State) : Box :=
  if s.holds x.zero then .fixed
  else if s.holds x.nn then .side false (s.holds x.nz)
  else if s.holds x.np then .side true (s.holds x.nz)
  else .free

/-- A certified linear relation among variables: vanishing, equality, addition or integer scaling.
-/
inductive LinearRow where
  | zero (x : Var) (pr : Expr)
  | eq (x y : Var) (pr : Expr)
  | add (x y z : Var) (pr : Expr)
  | scale (x y : Var) (n m : Nat) (pr : Expr)
deriving Inhabited

/-- The sparse coefficient row of a linear relation. -/
def LinearRow.row : LinearRow → Row
  | .zero x _ => [(x.idx,1)]
  | .eq x y _ => [(x.idx,1),(y.idx,-1)]
  | .add x y z _ => [(x.idx,1),(y.idx,1),(z.idx,-1)]
  | .scale x y n m _ => [(x.idx,n),(y.idx,-(m:Int))]

/-- A magnitude scale: its index and the expression defining it. -/
structure Scale where
  /-- The index of the scale. -/
  idx : Nat
  /-- The expression of the scale element. -/
  g : Expr
deriving Inhabited

-- Monomial equalities activated on nonzero.
/-- A multiplicative relation: a single variable, a product, an inverse or a natural power. -/
inductive Monomial where
  | one (x : Var)
  | mul (x y z : Var) (pr : Expr)
  | inv (x y : Var) (pr : Expr)
  | pow (x y : Var) (n : Nat) (pr : Expr)
deriving Inhabited

/-- The nonvanishing literal required by a multiplicative relation, if any. -/
def Monomial.prem? : Monomial → Option Lit
  | .one _ => none
  | .mul _ _ z _ => some z.nz
  | .inv x _ _ | .pow x _ _ _ => some x.nz

/-- A valuation row: a multiplicative equation, a cost bound or a scaled magnitude comparison. -/
inductive MagRow where
  | eq (eqn : Monomial)
  | cost (g : Scale) (v : Var)
  /-- x ≼ₐ[g] y -/
  | cmp (g : Scale) (x y : Var) (cmp : Lit)
deriving Inhabited

/-- The sparse coefficient row of a magnitude constraint. -/
def MagRow.vec : MagRow → Row
  | .eq (.one x) => [(x.idx,1)]
  | .eq (.mul x y z _) => [(x.idx,1),(y.idx,1),(z.idx,-1)]
  | .eq (.inv x y _) => [(x.idx,1),(y.idx,1)]
  | .eq (.pow x y n _) => [(x.idx,n),(y.idx,-1)]
  | .cost _ v => [(v.idx,1)]
  | .cmp _ x y _ => [(y.idx,1),(x.idx,-1)]

/-- The data of a case split on a cost variable: whether it is bounded by one or by `x`. -/
structure CostSplit where
  /-- The variable whose cost is split. -/
  x : Var
  /-- The variable representing the cost of `x`. -/
  cost : Var
  /-- The literal for the cost being at most `1` in magnitude. -/
  low : Lit -- cost ≼ 1
  /-- The literal for the cost being at most `x` in magnitude. -/
  high : Lit -- cost ≼ x
deriving Inhabited

/-- A guarded case split: a guard literal and the alternative literals. -/
structure Choice where
  /-- The literal guarding the choice. -/
  guardLit : Lit
  /-- The alternative literals. -/
  options : Array Lit
deriving Inhabited

/-- The problem shared by the parser and theory solvers: variables, linear and magnitude rows,
splits and SAT state. -/
structure Problem where
  /-- The field context of the problem. -/
  f : FieldCtx
  /-- The solver variables. -/
  vars : Array Var := #[]
  /-- Boolean flags, one per variable, marking passive variables. -/
  passive : Array Bool := #[]
  /-- Number of variables used by linear theory equals vars.size,
  even when some are dummy (e.g., auxiliary scale costs). -/
  lin : Array LinearRow := #[]
  /-- The cost case splits. -/
  costs : Array CostSplit := #[]
  /-- Pairs of a literal and a variable requiring a sign split. -/
  signSplits : Array (Lit × Var) := #[]
  /-- The guarded case splits. -/
  choices : Array Choice := #[]
  /-- Variables directly involved in input magnitude bounds.
  Used as a branching heuristic. -/
  hot : Std.HashSet Nat := {}
  /-- The scale associated with each variable index. -/
  scaleMap : Std.HashMap Nat Scale := {}
  -- Dynamic (may extend during search):
  /-- The magnitude rows. -/
  mag : Array MagRow := #[]
  /-- Cache of comparison literals by scale and variable indices. -/
  cmps : Std.HashMap (Nat × Nat × Nat) Lit := {}
  /-- Cache of promotion literals by sign and variable indices. -/
  promos : Std.HashMap (Bool × Nat × Nat) Lit := {}
  /-- The SAT solver state. -/
  sat : Cdcl.State := {}
deriving Inhabited

/-- The variable representing zero, stored first. -/
def Problem.zero (p : Problem) : Var := p.vars[0]!
/-- The variable representing one, stored second. -/
def Problem.one (p : Problem) : Var := p.vars[1]!
/-- The base scale of index `0`, given by the element `two`. -/
def Problem.unitScale (p : Problem) : Scale := ⟨0,p.f.fn ``Step.two⟩
/-- The number of scales, one more than the number of cost splits. -/
def Problem.numScales (p : Problem) : Nat := p.costs.size+1

namespace Input

/-- The state monad for building a `Problem`. -/
abbrev M := StateM Problem

/-- The named constant applied to the field kit. -/
def fn (name : Name) : M Expr := return (← get).f.fn name

/-- Registers a proposition as a new SAT atom and returns its literal. -/
def atom (prop : Expr) : M Lit := modifyGet fun p =>
  let (l,sat) := p.sat.newAtom prop
  (l,{ p with sat })

/-- Adds a clause to the SAT state. -/
def clause (c : Cdcl.Clause) : M Unit :=
  modify fun p => { p with sat := p.sat.addClause c }

/-- Adds the clause that the premises imply `goal`. -/
def fact (prem : Array Lit) (goal : Lit) (pr : Expr) : M Unit :=
  clause (Cdcl.fact prem goal pr)

/-- Adds the clause that the premises are contradictory. -/
def clash (prem : Array Lit) (pr : Expr) : M Unit :=
  clause (Cdcl.clash prem pr)

/-- Asserts a single literal with its proof. -/
def unit (l : Lit) (pr : Expr) : M Unit := fact #[] l pr

/-- Adds both implications between two literals from an equivalence proof. -/
def iffRule (a b : Lit) (iffProof : Expr) : M Unit := do
  let h := mkApp3 (mkConst ``Iff.mp) ((← get).sat.prop a) ((← get).sat.prop b) iffProof
  let g := mkApp3 (mkConst ``Iff.mpr) ((← get).sat.prop a) ((← get).sat.prop b) iffProof
  fact #[a] b h
  fact #[b] a g

/-- Records a guarded case split. -/
def choice (guardLit : Lit) (options : Array Lit) : M Unit :=
  modify fun p => { p with choices := p.choices.push { guardLit, options } }

/-- Creates a variable with atoms for its zero, nonnegative and nonpositive conditions. -/
def newVar (e : Expr) : M Var := do
  let f ← fn ``Good
  let z ← atom (mkApp3 f (atomBool false) (atomBool false) e)
  let nn ← atom (mkApp3 f (atomBool true) (atomBool false) e)
  let np ← atom (mkApp3 f (atomBool true) (atomBool true) e)
  let v : Var := ⟨(← get).vars.size,e,z,nn,np⟩
  modify fun p => { p with vars := p.vars.push v }
  return v

/-- Appends a linear row to the problem. -/
def linear (r : LinearRow) : M Unit := modify fun p => { p with lin := p.lin.push r }

private def mag (r : MagRow) : M Unit := modify fun p => { p with mag := p.mag.push r }

/-- The initial problem containing the variables for zero and one with their basic facts. -/
def init (f : FieldCtx) : Problem := (go.run { f }).2
where
  go : M Unit := do
    let z ← newVar (f.fn ``Step.zero)
    let o ← newVar (f.fn ``Step.one)
    unit z.zero (f.rfl z.e)
    unit o.np.flip (f.fn ``Step.pos_one)
    mag (.eq (.one o))

/-- The cached literal for `x` being compared with `y` at scale `g`, with its basic clauses and
magnitude row. -/
def cmp (g : Scale) (x y : Var) : M Lit := do
  let key := (g.idx,x.idx,y.idx)
  if let some l := (← get).cmps[key]? then return l
  let c ← atom (mkApp3 (← fn ``Cmp) g.g x.e y.e)
  modify fun p => { p with cmps := p.cmps.insert key c }
  fact #[c.flip] x.nz (mkApp3 (← fn ``Step.cmp_z) g.g x.e y.e)
  fact #[c,x.nz] y.nz (mkApp3 (← fn ``Step.cmp_link) g.g x.e y.e)
  mag (.cmp g x y c)
  return c

/-- The comparison literal, also marking both variables as directly involved in input bounds. -/
def inputCmp (g : Scale) (x y : Var) : M Lit := do
  modify fun p => { p with hot := (p.hot.insert x.idx).insert y.idx }
  cmp g x y

/-- The cached literal for promoting `t` against the signed variable `x`, with its defining facts.
-/
def promo (minus : Bool) (t x : Var) : M Lit := do
  let key := (minus,t.idx,x.idx)
  if let some l := (← get).promos[key]? then return l
  let c ← cmp (← get).unitScale t x
  let d := (x.weak minus).flip
  let m := atomBool minus
  let l ← atom (mkApp3 (← fn ``Promo) m t.e x.e)
  modify fun p => { p with promos := p.promos.insert key l }
  fact #[l] c (mkApp3 (← fn ``Step.promo_cmp) t.e x.e m)
  fact #[l] d (mkApp3 (← fn ``Step.promo_sign) t.e x.e m)
  fact #[c,d] l (mkApp3 (← fn ``Step.promo_intro) t.e x.e m)
  return l

/-- The cached scale attached to `x`, created with a cost variable and its bounds. -/
def scaleFor (x : Var) : M Scale := do
  if let some g := (← get).scaleMap[x.idx]? then return g
  let g : Scale := ⟨(← get).numScales,x.e⟩
  let cost ← newVar (mkApp (← fn ``Step.cost) x.e)
  mag (.cost g cost)
  unit cost.np.flip (mkApp (← fn ``Step.cost_pos) x.e)
  let base := (← get).unitScale
  unit (← cmp base x cost) (mkApp (← fn ``Step.cost_lb) x.e)
  let low ← cmp base cost (← get).one
  let high ← cmp base cost x
  fact #[low.flip] high (mkApp (← fn ``Step.cost_ub) x.e)
  modify fun p => { p with scaleMap := p.scaleMap.insert x.idx g,
                           costs := p.costs.push { x,cost,low,high } }
  return g

private def signSplit (guardLit : Lit) (x : Var) : M Unit :=
  modify fun p => { p with signSplits := p.signSplits.push (guardLit,x) }

/-- Encodes the product relation `x * y = z` with its magnitude row and sign clauses. -/
def mul (x y z : Var) (pr : Expr) : M Unit := do
  mag (.eq (.mul x y z pr))
  fact #[x.zero] z.zero (mkApp4 (← fn ``Step.prod_left) x.e y.e z.e pr)
  fact #[y.zero] z.zero (mkApp4 (← fn ``Step.prod_right) x.e y.e z.e pr)
  fact #[x.nz,y.nz] z.nz (mkApp4 (← fn ``Step.prod_nz) x.e y.e z.e pr)
  if x.idx == y.idx then
    unit z.nn (mkApp3 (← fn ``Step.square) x.e z.e pr)
  else
    let thm := mkApp4 (← fn ``Step.prod_sign) x.e y.e z.e pr
    for m in [false,true] do for n in [false,true] do
      fact #[x.weak m,y.weak n] (z.weak (m ^^ n)) (mkApp2 thm (atomBool m) (atomBool n))
    signSplit z.nz x
    signSplit z.nz y

/-- Encodes the inverse relation between `x` and `y` with magnitude row, sign equivalences and
split. -/
def inv (x y : Var) (pr : Expr) : M Unit := do
  mag (.eq (.inv x y pr))
  let thm := mkApp3 (← fn ``Step.inv_good) x.e y.e pr
  for (s,m) in [(false,false),(true,false),(true,true)] do
    iffRule (y.good s m) (x.good s m) (mkApp2 thm (atomBool s) (atomBool m))
  signSplit x.nz x

-- Positive exponent.
/-- Encodes the power relation `x ^ n = y` with its magnitude row and sign clauses. -/
def pow (x y : Var) (n : Nat) (pr : Expr) : M Unit := do
  mag (.eq (.pow x y n pr))
  iffRule y.zero x.zero
    (mkApp4 (← fn ``Step.pow_zero_link) x.e y.e (mkRawNatLit (n-1)) pr)
  let d := mkRawNatLit (n/2)
  if n%2 == 0 then
    unit y.nn (mkApp4 (← fn ``Step.pow_even) x.e y.e d pr)
  else
    for m in [false,true] do
      iffRule (y.weak m) (x.weak m)
        (mkApp5 (← fn ``Step.pow_odd) x.e y.e d pr (atomBool m))
    signSplit x.nz x

private def signClauses (v : Var) : M Unit := do
  let e := v.e
  let z := v.zero
  let nn := v.nn
  let np := v.np
  fact #[nn.flip] np (mkApp (← fn ``Step.sign_cover) e)
  fact #[nn,np] z (mkApp (← fn ``Step.sign_zero) e)
  fact #[z] nn (mkApp2 (← fn ``Step.of_zero) e (atomBool false))
  fact #[z] np (mkApp2 (← fn ``Step.of_zero) e (atomBool true))

/-- Variables not serving as bridges can remain local to the linear solver. -/
def finalize (p : Problem) : Problem :=
  let idle (l : Lit) :=
    let a := p.sat.atoms[l.atom]!
    a.posOcc.isEmpty && a.negOcc.isEmpty
  let passive := p.vars.map fun x => idle x.zero && idle x.nn && idle x.np
  let init := { p with passive }
  init.vars.foldl (init := init) fun p x =>
    if passive[x.idx]! then p else ((signClauses x).run p).2

end Input

-- Helper when issuing a theory clause: turn accumulated premises into a lambda.
/-- A theory clause on the premises whose proof is built from the premise hypotheses. -/
def Problem.clause (p : Problem) (prem : Array Lit)
    (proof : Array Expr → Builder Expr) : Cdcl.Clause :=
  let types := prem.map p.sat.prop
  { prem, oriented := false, just := .theory do
      let args := Array.ofFn fun i : Fin types.size => mkBVar (types.size-1-i)
      return lam types (← proof args) }

end OAI.NumberTheory.RankCircuits.Tropic

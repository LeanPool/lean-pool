/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.WindGB

/-!
# Kron tactic from equations and disequations
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Wind

variable {R : Type*} [CommRing R]

theorem eqSum (a b : R) (ha : a = 0) (hb : b = 0) : a+b=0 := by rw [ha,hb,add_zero]
theorem eqScale (a b : R) (hb : b = 0) : a*b=0 := by rw [hb,mul_zero]

theorem eqDifference (a b : R) (h : a = b) : a-b=0 := sub_eq_zero.mpr h
theorem neDifference (a b : R) (h : a ≠ b) : a-b≠0 := sub_ne_zero.mpr h

theorem boom (a b : R) (ha : a = 0) (hb : b ≠ 0) (h : b + a = 0) : False :=
  hb (by rw [ha,add_zero] at h; exact h)

/-- The `OfNat` instance given by the natural-number cast into a commutative ring. -/
abbrev castInst (R : Type*) [CommRing R] (n : Nat) : OfNat R n := ⟨n⟩

section
variable [IsDomain R]

theorem neOne : (1:R) ≠ 0 := one_ne_zero
theorem nePow (a : R) (n : Nat) (ha : a ≠ 0) : a^n≠0 := pow_ne_zero n ha
theorem neMul (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) : a*b≠0 := mul_ne_zero ha hb
end

theorem neNat [CharZero R] (n : Nat) : (Nat.add n 1 : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.succ_ne_zero

theorem denyL (A B : Prop) (h : ¬(A ∨ B)) : ¬A := fun a => h (.inl a)
theorem denyR (A B : Prop) (h : ¬(A ∨ B)) : ¬B := fun b => h (.inr b)

meta section
open Lean Meta Kron.Meta

/-- Ring data extended with expressions for the domain instance, constants and arithmetic
operations. -/
structure Algebra extends RingData where
  /-- The expression for the `IsDomain` instance. -/
  domain : Expr
  /-- The expression for zero. -/
  zero : Expr
  /-- The expression for one. -/
  one : Expr
  /-- The expression for addition. -/
  addOp : Expr
  /-- The expression for subtraction. -/
  subOp : Expr
  /-- The expression for multiplication. -/
  mulOp : Expr
  /-- The expression for negation. -/
  negOp : Expr
  /-- The expression for the power operation. -/
  powOp : Expr

/-- Builds the `Algebra` expression data for a commutative domain `R`. -/
def make (R : Expr) : MetaM Algebra := do
  let rd ← ringData R
  let z ← mkNumeral R 0
  let binary nm b := do return (← mkAppM nm #[z,b]).appFn!.appFn!
  return {
    toRingData := rd
    domain := ← synthInstance (← mkAppOptM ``IsDomain #[R,none])
    zero := z
    one := ← mkNumeral R 1
    addOp := ← binary ``HAdd.hAdd z
    subOp := ← binary ``HSub.hSub z
    mulOp := ← binary ``HMul.hMul z
    negOp := (← mkAppM ``Neg.neg #[z]).appFn!
    powOp := ← binary ``HPow.hPow (mkRawNatLit 0)
  }

/-- An expression together with a proof of a fact about it. -/
structure FactExpr where
  /-- The expression the fact is about. -/
  e : Expr
  /-- The proof of the fact. -/
  pf : Expr
deriving Inhabited

namespace Algebra
variable (A : Algebra)

/-- The expression for the numeral `n` in the ring. -/
def num (n : Nat) : Expr := match n with
  | 0 => A.zero
  | 1 => A.one
  | _ =>
    let k := mkRawNatLit n
    mkApp3 (mkConst ``OfNat.ofNat [A.u]) A.R k (mkApp (A.app ``castInst) k)

/-- Builds the expression for a sum. -/
def add := mkApp2 A.addOp
/-- Builds the expression for a product. -/
def mul := mkApp2 A.mulOp
/-- Builds the expression for a difference. -/
def sub := mkApp2 A.subOp
/-- Builds the expression for a negation. -/
def neg := mkApp A.negOp
/-- Builds the expression for `x^n`. -/
def pow (x : Expr) (n : Nat) := mkApp2 A.powOp x (mkRawNatLit n)

/-- Builds the equality proposition `x = y` in the ring. -/
def equation (x y : Expr) := mkApp3 (mkConst ``Eq [A.u.succ]) A.R x y

/-- Adds two equation facts. -/
def sum (a b : FactExpr) : FactExpr :=
  ⟨A.add a.e b.e, mkApp4 (A.app ``eqSum) a.e b.e a.pf b.pf⟩

/-- Multiplies an equation fact by `c`. -/
def scale (c : Expr) (b : FactExpr) : FactExpr :=
  ⟨A.mul c b.e, mkApp3 (A.app ``eqScale) c b.e b.pf⟩

/-- The proof of `x = x` in the ring. -/
def refl (x : Expr) := mkApp2 (mkConst ``Eq.refl [A.u.succ]) A.R x

/-- Applies the constant `nm` to the ring data and domain instance. -/
def dom (nm : Name) := mkApp (A.app nm) A.domain

/-- The nonvanishing fact for a power of a nonzero element. -/
def power (a : FactExpr) (n : Nat) : FactExpr :=
  ⟨A.pow a.e n, mkApp3 (A.dom ``nePow) a.e (mkRawNatLit n) a.pf⟩

/-- The nonvanishing fact for a product of nonzero elements. -/
def product (a b : FactExpr) : FactExpr :=
  ⟨A.mul a.e b.e, mkApp4 (A.dom ``neMul) a.e b.e a.pf b.pf⟩

/-- The fact that one is nonzero. -/
def oneNZ : FactExpr := ⟨A.one, A.dom ``neOne⟩

/-- The nonvanishing fact for a positive numeral, using characteristic zero when `n ≠ 1`. -/
def positive (n : Nat) : MetaM FactExpr := do
  if n == 1 then return A.oneNZ
  let charZero ← synthInstance (← mkAppOptM ``CharZero #[A.R,none])
  return ⟨A.num n, mkApp2 (A.app ``neNat) charZero (mkRawNatLit (n-1))⟩

end Algebra

-- Expand polynomial inputs using same parser as the verifier.
/-- Evaluates every node of a parsed tape as a polynomial for the Gröbner search. -/
def polys (g : Gather) : GB.M (Array GB.P) := do
  let mut vals : Array GB.P := #[]
  for (_,instr) in g.nodes do
    let val ← match instr with
    | .base (.num n) =>
      GB.check n
      pure (GB.nat n)
    | .base (.atom i) => pure (GB.atom i)
    | .unary .neg i => pure (GB.neg vals[i]!)
    | .unary (.pow n) i => GB.pow vals[i]! n
    | .binary .add i j => GB.add vals[i]! vals[j]!
    | .binary .sub i j => GB.add vals[i]! (GB.neg vals[j]!)
    | .binary .mul i j => GB.mul vals[i]! vals[j]!
    | _ => throw "GB internal"
    vals := vals.push val
  return vals

/-- Parses equations and disequations and searches for a Nullstellensatz certificate. -/
def findCert (f h : Array FactExpr) :
    MetaM (Array Expr × Nat × Array GB.P) := do
  let (xs,g) ← (f.mapM (fun p => parse p.e)).run {}
  let (ys,g) ← (h.mapM (fun p => parse p.e)).run g
  let action := do
    let vals ← polys g
    GB.solve g.atoms.size (xs.map (vals[·]!)) (ys.map (vals[·]!))
  match action 1200000 with
  | .error msg => throwError "{msg}; atoms {g.atoms}"
  | .ok ((j,c),_) => return (g.atoms,j,c)

/-- Bounded recursion implementing `foldAux`; the first argument limits the depth. -/
def foldAuxAux (recursionLimit : Nat) {α : Type} [Inhabited α] (f : α → α → α)
    (xs : Array α) (i k : Nat) : α :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    if k < 2 then xs[i]!
    else f (foldAuxAux bound f xs i (k/2)) (foldAuxAux bound f xs (i+k/2) (k-k/2))

/-- Combines the entries of an array between indices `i` and `k` with `f` by recursive splitting. -/
def foldAux {α : Type} [Inhabited α] (f : α → α → α)
    (xs : Array α) (i k : Nat) : α :=
  foldAuxAux 1000000000 f xs i k
/-- Combines all entries of an array with `f`, returning `base` if it is empty. -/
def foldArray {α : Type} [Inhabited α] (f : α → α → α) (xs : Array α) (base : α) :=
  if xs.isEmpty then base else foldAux f xs 0 xs.size

/-- Computes the common coefficient denominator and the inverse-variable degrees needed to clear a
certificate. -/
def clear (n r : Nat) (cs : Array GB.P) : MetaM (Nat × Array Nat) := do
  if cs.foldl (fun s p => s+p.length) 0 > 4096 then throwError "GB certificate too big"
  let mut k := 1
  let mut d := Array.replicate r 0
  for p in cs do
    for t in p do
      k := k.lcm t.c.den
      if k ≥ GB.cap then throwError "GB denominator too big"
      for i in [:r] do d := d.modify i (max (GB.exp t.m (n+i)))
  return (k,d)

namespace Algebra
variable (A : Algebra)

/-- Builds the ring expression of a certificate coefficient after clearing denominators. -/
def coeff (vars : Array Expr) (n k : Nat) (d : Array Nat) (p : GB.P) : Expr :=
  let ts := p.map fun t =>
    let exps := (Array.range vars.size).map fun i =>
      let a := GB.exp t.m i
      if i < n then a else d[i-n]! - a
    let z := ((k : Rat)*t.c).num
    (exps, if z < 0 then A.neg (A.num z.natAbs) else A.num z.natAbs)
  let xs := (ts.mergeSort (fun a b => (compare a.1 b.1).isLE)).toArray
  if xs.isEmpty then A.zero else
  let expand (g : Array Nat) (t : Array Nat × Expr) : Expr := Id.run do
    let mut factors := if t.2 == A.one then #[] else #[t.2]
    for i in [:vars.size] do
      let e := t.1[i]! - g[i]!
      if e != 0 then
        factors := factors.push (if e == 1 then vars[i]! else A.pow vars[i]! e)
    return foldArray A.mul factors A.one
  expand (Array.replicate vars.size 0) (foldAux (fun x y =>
    let g := x.1.zipWith min y.1
    (g, A.add (expand g x) (expand g y))) xs 0 xs.size)

/-- Proves a contradiction from equations `f` and disequations `h` via a Nullstellensatz
certificate. -/
def refute (f h : Array FactExpr) : MetaM Expr := do
  let h := h.push A.oneNZ
  let (atoms,j,cs) ← findCert f h
  let n := atoms.size
  let (k,d) ← clear n h.size cs
  -- Nonzero summand
  let mut factors := #[h[j]!]
  if k > 1 then factors := factors.push (← A.positive k)
  for i in [:d.size] do
    let e := d[i]!
    if e != 0 then factors := factors.push (if e == 1 then h[i]! else A.power h[i]! e)
  let b := foldArray A.product factors A.oneNZ
  -- Vanishing summands
  let vars := atoms ++ h.map FactExpr.e
  let mut terms := #[]
  for p in cs, z in f do
    unless p.isEmpty do terms := terms.push (A.scale (A.coeff vars n k d p) z)
  let a := foldArray A.sum terms ⟨A.zero, A.refl A.zero⟩
  let pf ← Kron.Meta.run A.R (A.add b.e a.e) A.zero #[]
  return mkApp5 (A.app ``boom) a.e b.e a.pf b.pf pf

end Algebra

-- Polarity is true for an equation, false for a disequation.
/-- A raw hypothesis: an equation or disequation `x`, `y` in `R` with its proof. -/
structure Raw where
  /-- Whether the hypothesis is an equation rather than a disequation. -/
  positive : Bool
  /-- The expression for the ring. -/
  R : Expr
  /-- The left-hand side. -/
  x : Expr
  /-- The right-hand side. -/
  y : Expr
  /-- The proof of the hypothesis. -/
  pf : Expr

/-- Turns a raw hypothesis into a fact about `x - y`, or about `x` when `y` is zero. -/
def Raw.fact (t : Raw) (A : Algebra) : FactExpr :=
  let y := trim t.y
  if y == A.zero || y.isAppOfArity ``Zero.zero 2 || y.nat? == some 0 then ⟨t.x,t.pf⟩
  else
    let nm := if t.positive then ``eqDifference else ``neDifference
    ⟨A.sub t.x t.y, mkApp3 (A.app nm) t.x t.y t.pf⟩

/-- Refutes raw hypotheses by separating equations from disequations and calling `refute`. -/
def fallbackSolver (A : Algebra) (ts : Array Raw) : MetaM Expr :=
  let array (b : Bool) := (ts.filter (·.positive == b)).map (·.fact A)
  A.refute (array true) (array false)

/-- Bounded recursion implementing `collect`; the first argument limits the depth. -/
def collectAux (recursionLimit : Nat) (pos : Bool) (ty pf : Expr) (acc : Array Raw) : MetaM
    (Array Raw) :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let ty := trim ty
    if let some (R,x,y) := ty.eq? then return acc.push ⟨pos,R,x,y,pf⟩
    if !pos && ty.isConstOf ``False then return acc
    if ty.isAppOfArity (if pos then ``And else ``Or) 2 then
      let a := ty.appFn!.appArg!
      let b := ty.appArg!
      let proj nm := mkApp3 (mkConst nm) a b pf
      let acc ← collectAux bound pos a (proj (if pos then ``And.left else ``denyL)) acc
      return ← collectAux bound pos b (proj (if pos then ``And.right else ``denyR)) acc
    let inner? := if ty.isAppOfArity ``Ne 3 then
        some (mkAppN (mkConst ``Eq ty.getAppFn.constLevels!) ty.getAppArgs)
      else ty.not?
    if let some inner := inner? then
      let pf := if pos then pf else mkApp2 (mkConst ``Classical.byContradiction) inner pf
      (collectAux bound) (!pos) inner pf acc
    else throwError
        "expected equation/disequation/disjunction goal or conjunction hypothesis, got {ty}"

/-- Collects the equations or disequations contained in a hypothesis type into `acc`. -/
def collect (pos : Bool) (ty pf : Expr) (acc : Array Raw) : MetaM (Array Raw) :=
  collectAux 1000000000 pos ty pf acc
open Elab.Tactic

/-- The tactic driver: negates the goal, collects facts from it and the given terms, and calls
`solve`. -/
def go (field : Bool) (hs : Array (TSyntax `term)) (solve : Algebra → Array Raw → MetaM Expr) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let pfs ← parseArgs hs
  let pf ← withLocalDeclD `deny (mkNot t) fun deny => do
    let mut ts : Array Raw := #[]
    for pf in pfs do ts ← collect true (← instantiateMVars (← inferType pf)) pf ts
    ts ← collect false t deny ts
    let some t0 := ts[0]? | throwError "no equations"
    for e in ts do
      unless ← isDefEq t0.R e.R do throwError "multiple coefficient rings"
    let stampRaw (t : Raw) : Mark Raw := do
      return {t with x := ← stamp field t.x, y := ← stamp field t.y}
    ts ← (ts.mapM stampRaw).run' {}
    let contra ← solve (← make t0.R) ts
    return mkApp2 (mkConst ``Classical.byContradiction) t (← mkLambdaFVars #[deny] contra)
  g.assign (← mkAuxTheorem t pf)
  replaceMainGoal []

/-- `kron_ideal [h1,h2,...]` solves goals from explicit hypotheses
over domains (char zero synthesized when needed) (equations or disequations; also allows
disjunctions in goal, conjunctions in hypotheses). Same expression conventions
as `kron_eq`: no divisions; some defeq on atoms; standard homogeneous operations.

Searches for a Nullstellensatz refutation. Intended for few variables and
small scale. Heuristic; split into smaller steps as necessary.
-/
syntax "kron_ideal " "[" term,* "]" : tactic

elab_rules : tactic
| `(tactic| kron_ideal [$ts,*]) => go false ts.getElems fallbackSolver

end
end Wind
end OAI.NumberTheory.RankCircuits.XL.EC

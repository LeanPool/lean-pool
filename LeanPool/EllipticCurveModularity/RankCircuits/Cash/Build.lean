/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Poly
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Lemmas
public meta import Lean

/-! # Proof term construction for the cash tactic -/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

open Lean Proof

/-- Ambient field for certificates. -/
structure Base where
  /-- The universe level of the coefficient field. -/
  u : Level
  /-- The expression for the coefficient field type. -/
  K : Expr
  /-- The expression for the ordered field `Setup` instance on `K`. -/
  setup : Expr

/-- The application of the constant `n` to the field, its setup instance and the further arguments
`args`. -/
def Base.app (b : Base) (n : Name) (args : Array Expr := #[]) : Expr :=
  mkAppN (mkApp2 (mkConst n [b.u]) b.K b.setup) args

/-- `true = true` -/
def rflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (.const ``Bool.true [])

/-- The expression encoding a rational number as a `Q` term from its positive part, negative part
and denominator. -/
def coeffExpr (r : Rat) : Expr :=
  mkApp3 (mkConst ``Q.mk) (mkRawNatLit r.num.toNat)
    (mkRawNatLit (-r.num).toNat) (mkRawNatLit (r.den - 1))

/-- The expression for the relation kind: equality, nonnegativity or positivity. -/
def kindExpr (k : Kind) : Expr :=
  mkConst <| match k with
  | .eq => ``Kind.eq
  | .ge => ``Kind.ge
  | .gt => ``Kind.gt

/-- Result polynomial, proof of operation. -/
structure Done where
  /-- The sparse polynomial produced by the operation. -/
  v : Vec
  /-- The proof expression justifying the computed polynomial. -/
  pf : Expr
deriving Inhabited

/-- Memoized proof expressions for monomials, polynomials, monomial products, sums and products. -/
structure Cache where
  /-- Cached expressions for monomial values, indexed by monomial key. -/
  mon : Std.HashMap Nat Expr := {}
  /-- Cached expressions for polynomial values. -/
  val : Std.HashMap Vec Expr := {}
  /-- Cached results of monomial multiplications, indexed by pairs of keys. -/
  mMul : Std.HashMap (Nat × Nat) Expr := {}
  /-- Cached results of polynomial additions. -/
  add : Std.HashMap (Vec × Vec) Done := {}
  /-- Cached results of polynomial multiplications. -/
  mul : Std.HashMap (Vec × Vec) Done := {}
  /-- Cached expressions for named custom proof steps. -/
  custom : Std.HashMap Name Expr := {}

/-- The base proof-building context extended with the expressions of the atoms. -/
structure World extends Base where
  /-- The expressions of the atomic terms, indexed by atom number. -/
  atoms : Array Expr

/-- Deferred proof generation with sharing. -/
abbrev Build := ReaderT World (StateM Cache)

deriving instance Inhabited for Base, World

/-- Run a proof-building computation in the context `w` with an empty cache and return its result.
-/
def Build.finish {α : Type} (w : World) (p : Build α) : α := (p w {}).1

/-- The application of the named lemma to the field, setup instance and `args`, in the current
context. -/
@[inline] def ap (n : Name) (args : Array Expr := #[]) : Build Expr := do
  return (← read).toBase.app n args

/-- Apply a lemma about the base type that does not use its field structure. -/
@[inline] def apPlain (n : Name) (args : Array Expr) : Build Expr := do
  let base := (← read).toBase
  return mkAppN (mkConst n [base.u]) (#[base.K] ++ args)

/-- Memoize a deferred proof; callers supply distinct keys. -/
def Build.memo (k : Name) (p : Build Expr) : Build Expr := do
  if let some r := (← get).custom[k]? then return r
  let r ← p
  modify fun c => { c with custom := c.custom.insert k r }
  return r

/-- The expression of the `i`-th atom. -/
def atomVal (i : Nat) : Build Expr := do return (← read).atoms[i]!

/-- Bounded recursion implementing `monVal`; the first argument limits the depth. -/
def monValAux (recursionLimit : Nat) (k : Nat) : Build Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if let some r := (← get).mon[k]? then return r
    let r ← if k == 0 then ap ``eps else do
      let (i, n, t) := Key.split k
      if t ≥ k then return default
      ap ``pre #[← atomVal i, mkRawNatLit n, ← monValAux bound t]
    modify fun c => { c with mon := c.mon.insert k r }
    return r

/-- The expression for the value of the monomial with key `k`. -/
def monVal (k : Nat) : Build Expr :=
  monValAux 1000000000 k
/-- The cached expression representing the value of the sparse polynomial `p`. -/
def vl (p : Vec) : Build Expr := do
  if let some r := (← get).val[p]? then return r
  let r ← match p with
    | .zero => ap ``z
    | .one k c => ap ``leaf #[coeffExpr c, ← monVal k]
    | .fork  _ _ _ _ x y => ap ``node #[← vl x, ← vl y]
  modify fun s => { s with val := s.val.insert p r }
  return r

/-- Bounded recursion implementing `monMul`; the first argument limits the depth. -/
def monMulAux (recursionLimit : Nat) (k l : Nat) : Build Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let go : Build Expr := do
      if k == 0 then return ← ap ``epsL #[← monVal l]
      if l == 0 then return ← ap ``epsR #[← monVal k]
      let (i, n, a) := Key.split k
      let (j, m, b) := Key.split l
      if a ≥ k || b ≥ l then return default
      if i < j then
        ap ``preL #[← atomVal i, ← monVal a, ← monVal l, ← monVal (a+l), mkRawNatLit n,
            ← monMulAux bound a l]
      else if i == j then
        ap ``preB #[← atomVal i, ← monVal a, ← monVal b, ← monVal (a+b),
          mkRawNatLit n, mkRawNatLit m, ← monMulAux bound a b]
      else
        ap ``preR #[← atomVal j, ← monVal k, ← monVal b, ← monVal (k+b), mkRawNatLit m,
            ← monMulAux bound k b]
    if let some r := (← get).mMul[(k, l)]? then return r
    let r ← go
    modify fun s => { s with mMul := s.mMul.insert (k, l) r }
    return r

/-- The proof-building step for the product of the monomials with keys `k` and `l`. -/
def monMul (k l : Nat) : Build Expr :=
  monMulAux 1000000000 k l

/-- Join two branches at split bit `d`, returning the combined polynomial with a proof of their sum.
-/
def join (d : Nat) (x y : Vec) : Build Done := do
  if x.isZero then return ⟨y, ← ap ``azl #[← vl y]⟩
  if y.isZero then return ⟨x, ← ap ``azr #[← vl x]⟩
  return ⟨.node! d x y, ← ap ``aj #[← vl x, ← vl y]⟩

/-- Bounded recursion implementing `add`; the first argument limits the depth. -/
def addAux (recursionLimit : Nat) (p q : Vec) : Build Done :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let go : Build Done := do
      if p.isZero || q.isZero then return ← join 0 p q
      match p.step q with
      | .join d false => join d p q
      | .join d true =>
        return ⟨.node! d q p, ← ap ``ajs #[← vl p, ← vl q]⟩
      | .same k a b =>
        let args := #[← monVal k, coeffExpr a, coeffExpr b]
        let c := a+b
        if c == 0 then return ⟨.zero, ← ap ``cLeaf (args.push rflTrue)⟩
        return ⟨.one k c, ← ap ``aLeaf ((args.push (coeffExpr c)).push rflTrue)⟩
      | .both d x y u v =>
        let ⟨s, a⟩ ← addAux bound x u
        let ⟨t, b⟩ ← addAux bound y v
        let ⟨r, c⟩ ← join d s t
        return ⟨r, ← ap ``both #[← vl x, ← vl y, ← vl u, ← vl v, ← vl s, ← vl t, ← vl r, a, b, c]⟩
      | .left d x y side =>
        let n := if side then ``left1 else ``left0
        let ⟨t, a⟩ ← addAux bound (if side then y else x) q
        let ⟨r, b⟩ ← if side then join d x t else join d t y
        return ⟨r, ← ap n #[← vl x, ← vl y, ← vl q, ← vl t, ← vl r, a, b]⟩
      | .right d x y side =>
        let n := if side then ``right1 else ``right0
        let ⟨t, a⟩ ← addAux bound p (if side then y else x)
        let ⟨r, b⟩ ← if side then join d x t else join d t y
        return ⟨r, ← ap n #[← vl x, ← vl y, ← vl p, ← vl t, ← vl r, a, b]⟩
    if let some r := (← get).add[(p, q)]? then return r
    let r ← go
    modify fun s => { s with add := s.add.insert (p, q) r }
    return r

/-- The sum of two sparse polynomials together with a proof of the addition. -/
def add (p q : Vec) : Build Done :=
  addAux 1000000000 p q

/-- Bounded recursion implementing `mul`; the first argument limits the depth. -/
def mulAux (recursionLimit : Nat) (p q : Vec) : Build Done :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let go : Build Done := do
      if p.isZero then return ⟨0, ← ap ``mzl #[← vl q]⟩
      if q.isZero then return ⟨0, ← ap ``mzr #[← vl p]⟩
      let l := p.splitLeft q
      let u := if l then q else p
      if let .fork  _ _ _ _ x y := if l then p else q then
        let ⟨s, a⟩ ← if l then mulAux bound x q else mulAux bound p x
        let ⟨t, b⟩ ← if l then mulAux bound y q else mulAux bound p y
        let ⟨r, c⟩ ← add s t
        let n := if l then ``mulL else ``mulR
        return ⟨r, ← ap n #[← vl x, ← vl y, ← vl u, ← vl s, ← vl t, ← vl r, a, b, c]⟩
      let k := p.key
      let j := q.key
      let c := p.first*q.first
      return ⟨.one (k+j) c, ← ap ``mLeaf #[← monVal k, ← monVal j, ← monVal (k+j),
        coeffExpr p.first, coeffExpr q.first, coeffExpr c, ← monMul k j, rflTrue]⟩
    if let some r := (← get).mul[(p, q)]? then return r
    let r ← go
    modify fun s => { s with mul := s.mul.insert (p, q) r }
    return r

/-- The product of two sparse polynomials together with a proof of the multiplication. -/
def mul (p q : Vec) : Build Done :=
  mulAux 1000000000 p q

/-- The proof expression certifying the sum of `p` and `q`. -/
def addOk (p q : Vec) : Build Expr := do return (← add p q).pf
/-- The proof expression certifying the product of `p` and `q`. -/
def mulOk (p q : Vec) : Build Expr := do return (← mul p q).pf

/-- Lazy proof certificate. During search, deps tracks branch dependency bits. -/
structure Cert where
  /-- The deferred construction of the proof expression. -/
  pf : Build Expr
  /-- The bitset of assumption levels on which the proof depends. -/
  deps : Nat := 0
deriving Inhabited

/-- Signed polynomial constraint. -/
structure Lit where
  /-- The polynomial that is compared with zero. -/
  p : Vec
  /-- The relation to zero: equality, nonnegativity or positivity. -/
  kind : Kind
deriving Inhabited, Repr

/-- The expression for the proposition that the literal's polynomial satisfies its relation with
zero. -/
def Lit.prop (a : Lit) : Build Expr := do
  ap ``Holds #[kindExpr a.kind, ← vl a.p]

/-- Signed fact, proof of `Holds kind p`. -/
structure Fact extends Lit, Cert
deriving Inhabited

namespace Fact

/-- The fact `a` with its proof memoized under the name `k`. -/
def memo (k : Name) (a : Fact) : Fact :=
  { a with pf := a.pf.memo k }

/-- The trivial fact `0 = 0`. -/
def zero : Fact := ⟨⟨0, .eq⟩, { pf := ap ``hz }⟩

/-- Positive literal-constant assertion (r > 0). -/
def pos (r : Rat) : Fact :=
  ⟨⟨.const r, .gt⟩, { pf := ap ``hpos #[coeffExpr r, rflTrue] }⟩

/-- Weaken a fact to the nonnegativity relation `≥ 0`. -/
def weak (a : Fact) : Fact :=
  if a.kind == .ge then a
  else { a with
    kind := .ge,
    pf := do ap ``hge #[kindExpr a.kind, ← vl a.p, ← a.pf] }

/-- The sum of two facts, with the relation kinds combined by `Kind.add`. -/
def plus (a b : Fact) : Fact :=
  let r := a.p + b.p
  ⟨⟨r, a.kind.add b.kind⟩, ⟨do ap ``hadd #[kindExpr a.kind, kindExpr b.kind,
    ← vl a.p, ← vl b.p, ← vl r, ← a.pf, ← b.pf, ← addOk a.p b.p], a.deps ||| b.deps⟩⟩

/-- The product of two facts, with the relation kinds combined by `Kind.mul`. -/
def times (a b : Fact) : Fact :=
  let r := a.p * b.p
  ⟨⟨r, a.kind.mul b.kind⟩, ⟨do ap ``hmul #[kindExpr a.kind, kindExpr b.kind,
    ← vl a.p, ← vl b.p, ← vl r, ← a.pf, ← b.pf, ← mulOk a.p b.p], a.deps ||| b.deps⟩⟩

/-- Multiply an equality fact by an arbitrary polynomial `q`. -/
def timesEq (a : Fact) (q : Vec) : Fact :=
  let r := a.p * q
  ⟨⟨r, .eq⟩, ⟨do ap ``heqMul #[← vl a.p, ← vl q, ← vl r, ← a.pf, ← mulOk a.p q], a.deps⟩⟩

/-- Requires k ≥ 0 or kind=.eq. -/
def scale (k : Rat) (a : Fact) : Fact :=
  if k == 1 then a
  else if k == 0 then zero
  else if a.kind == .eq then a.timesEq (.const k)
  else a.times (pos k)

/-- The fact that the square of the polynomial `p` is nonnegative. -/
def sq (p : Vec) : Fact :=
  let r := p*p
  ⟨⟨r, .ge⟩, { pf := do ap ``hsq #[← vl p, ← vl r, ← mulOk p p] }⟩

/-- a.p = -b.p -/
def bothEq (a b : Fact) : Fact :=
  ⟨⟨a.p, .eq⟩, ⟨do ap ``heq #[← vl a.p, ← vl b.p, ← a.weak.pf, ← b.weak.pf, ← addOk a.p b.p],
    a.deps ||| b.deps⟩⟩

/-- Positive zero -/
def absurd (a : Fact) : Cert :=
  ⟨do ap ``hfalse #[← a.pf], a.deps⟩

/-- Negative coefficients only on equations. -/
def combination (fs : Nat → Fact) : Vec → Fact
  | .zero => zero
  | .one i c => scale c (fs i)
  | .fork  _ _ _ _ x y => (combination fs x).plus (combination fs y)

end Fact

end OAI.NumberTheory.RankCircuits.Cash

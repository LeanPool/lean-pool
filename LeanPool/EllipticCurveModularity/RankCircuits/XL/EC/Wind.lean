/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.WindCore

/-!
# Fast polynomial reasoning over fields; clearing denominators
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Wind.Laurent
variable {F : Type*} [Field F]

/-- Multiplies `t` by the integer power `x^i`. -/
def link (x : F) (i : Int) (t : F) : F := x ^ i * t

-- Multiplying two Laurent monomials to normal form
theorem nilL (b : F) : 1*b=b := one_mul _
theorem nilR (a : F) : a*1=a := mul_one _

theorem left (x : F) (i : Int) (a b c : F) (h : a * b = c) :
    link x i a * b = link x i c := by unfold link; rw [mul_assoc,h]

theorem right (x : F) (j : Int) (a b c : F) (h : a * b = c) :
    a * link x j b = link x j c := by unfold link; rw [mul_left_comm,h]

theorem both (x : F) (i j : Int) (a b c : F) (h : a * b = c) (hx : x ≠ 0) :
    link x i a * link x j b = link x (i+j) c := by
  unfold link
  rw [mul_mul_mul_comm,h,zpow_add₀ hx]

theorem cancel (x : F) (i : Int) (a b c : F) (h : a * b = c) (hx : x ≠ 0) :
    link x i a * link x (-i) b = c := by
  rw [both x i (-i) _ _ c h hx, add_neg_cancel]
  simp [link]

theorem bothNat (x : F) (i j : Nat) (a b c : F) (h : a * b = c) :
    link x i a * link x j b = link x (↑(i+j : ℕ)) c := by
  unfold link
  rw [mul_mul_mul_comm,h]
  simp only [zpow_natCast, pow_add]

theorem raised (x : F) (i : Int) (a b : F) (n : Nat) (h : a ^ n = b) :
    link x i a ^ n = link x (i*n) b := by
  unfold link
  rw [mul_pow,h,zpow_mul,zpow_natCast]

theorem raisedUnit (n : Nat) : (1:F)^n = 1 := one_pow _

-- Converting nonnegative monomial to polynomial expression
theorem polyMore (x : F) (i : Nat) (a p : F) (h : a = p) :
    link x i a = x^i * p := by simp [link,h]
theorem polyMoreOne (x a p : F) (h : a = p) :
    link x 1 a = x * p := by simp [link,h]
theorem polyLast (x : F) (i : Nat) :
    link x i 1 = x^i := by simp [link]
theorem polyLastOne (x : F) : link x 1 1 = x := by simp [link]

-- Normalizing expressions
theorem single (x : F) : x = link x 1 1 := by simp [link]

theorem times (x y a b c : F) (hx : x = a) (hy : y = b) (h : a * b = c) :
    x*y=c := by rw [hx,hy,h]

theorem power (x a : F) (n : Nat) (b : F) (hx : x = a) (h : a ^ n = b) :
    x^n=b := by rw [hx,h]

theorem zeroth (x : F) : x^0=1 := pow_zero _

theorem pull (x a g b p : F) (hx : x = a) (h : g * b = a) (hp : b = p) :
    x=g*p := by rw [hx, ←hp, h]

theorem plus (x y g p q c : F) (hx : x = g * p) (hy : y = g * q) (h : g * link (p + q) 1 1 = c) :
    x+y=c := by rw [hx,hy,←h, polyLastOne,mul_add]

theorem minus (x y g p q c : F) (hx : x = g * p) (hy : y = g * q) (h : g * link (p - q) 1 1 = c) :
    x-y=c := by rw [hx,hy,←h, polyLastOne,mul_sub]

theorem negate (x a c : F) (hx : x = a) (h : link (-1) 1 1 * a = c) :
    -x=c := by rw [hx,←h, polyLastOne,neg_one_mul]

theorem invert (x a c : F) (hx : x = a) (h : a⁻¹ = c) : x⁻¹=c := by rw [hx,h]
theorem invUnit : (1:F)⁻¹=1 := inv_one

theorem invSafe (x : F) (i : Int) (a b c : F) (ha : a⁻¹ = b)
    (h : link x (-i) 1 * b = c) :
    (link x i a)⁻¹ = c := by rw [←h]; simp [link,ha,mul_comm]

theorem invNew (x : F) (i : Int) (a b c : F) (ha : a⁻¹ = b)
    (h : link x⁻¹ i 1 * b = c) :
    (link x i a)⁻¹ = c := by rw [←h]; simp [link,ha,mul_comm]

theorem divide (x y a b c : F) (hx : x = a) (hy : y⁻¹ = b) (h : a * b = c) :
    x/y=c := by rw [div_eq_mul_inv,hx,hy,h]

-- Interface to polynomial system
theorem inverseA (x : F) : x*x⁻¹*x-x = 0 := by simp
theorem inverseB (x : F) : x⁻¹*x*x⁻¹-x⁻¹ = 0 := by simpa only [inv_inv] using inverseA x⁻¹

theorem advance (x c : F) (hn : x ≠ 0) (h : x = c) : c≠0 := h ▸ hn

theorem advanceTail (x : F) (i : Int) (a : F) (h : link x i a ≠ 0) :
    a ≠ 0 := right_ne_zero_of_mul h

theorem safe (x : F) (i : Nat) (a : F) (h : link x (i + 1 : Nat) a ≠ 0) :
    x ≠ 0 := by rintro rfl; rw [link,zpow_natCast] at h; simp at h

theorem safeNeg : (-1:F) ≠ 0 := neg_ne_zero.mpr one_ne_zero

-- For a vanishing equation, drop safe factors and powers
theorem skip (x : F) (i : Int) (a p : F) (hx : x ≠ 0) (h : a = 0 → p = 0) :
    link x i a = 0 → p = 0 :=
  fun ht => h ((mul_eq_zero.mp ht).resolve_left (zpow_ne_zero _ hx))

theorem keep (x : F) (i : Int) (a p : F) (h : a = 0 → p = 0) :
    link x i a = 0 → x*p = 0 := by
  by_cases hx : x=0
  · simp [hx]
  · exact fun ht => mul_eq_zero_of_right _ (skip x i a p hx h ht)

theorem stop : (1:F)=0 → (1:F)=0 := id

theorem finalEq (x a p : F) (hz : x = 0) (hx : x = a) (h : a = 0 → p = 0) :
    p=0 := h (hx.symm.trans hz)

meta section

open Lean Meta Kron.Meta

/-- The algebraic data of a commutative domain together with its field instance and inversion
expression. -/
structure Context extends Algebra where
  /-- The expression for the field instance. -/
  field : Expr
  /-- The expression for the inversion operation. -/
  invOp : Expr

/-- Applies the constant `nm` to the carrier type and field instance. -/
def Context.pf (C : Context) (nm : Name) := mkApp2 (mkConst nm [C.u]) C.R C.field

-- Exponent entries. A factor is a polynomial expression.
-- Negative powers only allowed for "safe" factors (known nonzero).
/-- A factor of a Laurent monomial: an ordering key, a base expression and an integer exponent. -/
structure Digit where
  /-- The index ordering the factors. -/
  key : Nat
  /-- The base expression. -/
  x : Expr
  /-- The integer exponent. -/
  i : Int
deriving Inhabited

/-- The expression for the integer literal `i`. -/
def lit (i : Int) : Expr :=
  match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- A monomial as a list of factors with integer exponents. -/
abbrev Mono := List Digit

/-- An expression together with its monomial normal form and the proof of equality. -/
structure Normal where
  /-- The original expression. -/
  x : Expr
  /-- The monomial normal form. -/
  powers : Mono
  /-- The expression proving that the original equals the value of the normal form. -/
  proof : Expr

/-- The normalizer state: cached normal forms, factor keys, known nonzero factors and collected
facts. -/
structure Store where
  /-- The cache of normal forms by expression. -/
  cache : Std.HashMap Expr Normal := {}
  /-- The ordering key assigned to each base expression. -/
  keys : Std.HashMap Expr Nat := {}
  /-- The factors known to be nonzero, with their proofs. -/
  safes : Std.HashMap Expr Expr := {}
  /-- The expressions whose formal inverses have been adjoined. -/
  adjoined : Std.HashSet Expr := {}
  /-- The collected equations. -/
  eqs : Array FactExpr := #[]
  /-- The collected disequations. -/
  neqs : Array FactExpr := #[]

/-- The `MetaM` monad with a `Store` state. -/
abbrev Work := StateT Store MetaM

/-- The factor `x^i`, registering a new key for `x` if needed. -/
def digit (x : Expr) (i : Int := 1) : Work Digit := do
  if let some k := (← get).keys[x]? then return ⟨k,x,i⟩
  let k := (← get).keys.size
  modify fun s => { s with keys := s.keys.insert x k }
  return ⟨k,x,i⟩

/-- Records `x` as known nonzero with proof `h`, optionally also as a disequation. -/
def registerSafe (x h : Expr) (includeNe : Bool) : Work Unit :=
  modify fun s => { s with safes := s.safes.insert x h
                           neqs := if includeNe then s.neqs.push ⟨x,h⟩ else s.neqs }

namespace Context
variable (C : Context)

/-- The expression for the value of a monomial. -/
def val (m : Mono) : Expr :=
  m.foldr (fun d v => mkApp3 (C.pf ``link) d.x (lit d.i) v) C.one

/-- Bounded recursion implementing `merge`; the first argument limits the depth. -/
def mergeAux (recursionLimit : Nat) (a b : Mono) : Work (Mono × Expr) :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let d :: as := a | return (b, mkApp (C.pf ``nilL) (C.val b))
    let e :: bs := b | return (a, mkApp (C.pf ``nilR) (C.val a))
    if d.key < e.key then
      let (cs,h) ← mergeAux bound as b
      return (d::cs, mkApp6 (C.pf ``left) d.x (lit d.i) (C.val as) (C.val b) (C.val cs) h)
    if e.key < d.key then
      let (cs,h) ← mergeAux bound a bs
      return (e::cs, mkApp6 (C.pf ``right) e.x (lit e.i) (C.val a) (C.val bs) (C.val cs) h)
    let (cs,h) ← mergeAux bound as bs
    let rest := #[C.val as, C.val bs, C.val cs, h]
    let sum := d.i+e.i
    let merged := {d with i := sum} :: cs
    if 0 ≤ d.i && 0 ≤ e.i then
      let pf := mkApp3 (C.pf ``bothNat) d.x (mkRawNatLit d.i.toNat) (mkRawNatLit e.i.toNat)
      return (merged, mkAppN pf rest)
    let some hx := (← get).safes[d.x]? | throwError "negative Laurent digit for {d.x}"
    if sum == 0 then
      let pf := mkApp2 (C.pf ``cancel) d.x (lit d.i)
      return (cs, mkAppN pf (rest.push hx))
    return (merged, mkAppN (mkApp3 (C.pf ``both) d.x (lit d.i) (lit e.i)) (rest.push hx))

/-- The product of two monomials in normal form, with a proof. -/
def merge (a b : Mono) : Work (Mono × Expr) :=
  mergeAux C 1000000000 a b
/-- Raises a monomial to the `n`-th power by scaling exponents, with a proof. -/
def raise (n : Nat) : Mono → Mono × Expr
  | [] => ([], mkApp (C.pf ``raisedUnit) (mkRawNatLit n))
  | d::as =>
    let (bs,h) := raise n as
    ({d with i := d.i*n} :: bs,
     mkApp6 (C.pf ``raised) d.x (lit d.i) (C.val as) (C.val bs) (mkRawNatLit n) h)

/-- Converts a monomial with exponents read as naturals into a product expression, with a proof. -/
def poly : Mono → Expr × Expr
  | [] => (C.one, C.refl C.one)
  | d::as =>
    let i := d.i.toNat
    if as.isEmpty then
      if i == 1 then (d.x, mkApp (C.pf ``polyLastOne) d.x)
      else (C.pow d.x i, mkApp2 (C.pf ``polyLast) d.x (mkRawNatLit i))
    else
      let (p,h) := poly as
      if i == 1 then
        (C.mul d.x p, mkApp4 (C.pf ``polyMoreOne) d.x (C.val as) p h)
      else
        (C.mul (C.pow d.x i) p,
         mkApp5 (C.pf ``polyMore) d.x (mkRawNatLit i) (C.val as) p h)

-- Split by componentwise minimum.
/-- Splits exponents `i` and `j` of one base into their common part and the two remainders. -/
def splitDigit (d : Digit) (i j : Int) (t : Mono × Mono × Mono) : Mono × Mono × Mono :=
  let ins k u := if k == 0 then u else {d with i := k} :: u
  let k := min i j
  (ins k t.1, ins (i-k) t.2.1, ins (j-k) t.2.2)

/-- Splits two monomials into their greatest common factor and the two cofactors. -/
def splitMono : Mono → Mono → Mono × Mono × Mono
  | [],[] => ([],[],[])
  | d::as, [] => splitDigit d d.i 0 (splitMono as [])
  | [], e::bs => splitDigit e 0 e.i (splitMono [] bs)
  | d::as, e::bs =>
    if d.key < e.key then splitDigit d d.i 0 (splitMono as (e::bs))
    else if e.key < d.key then splitDigit e 0 e.i (splitMono (d::as) bs)
    else splitDigit d d.i e.i (splitMono as bs)
termination_by a b => a.length + b.length

/-- Factors the monomial `g` out of a normal form, leaving a polynomial cofactor, with a proof. -/
def pullOut (x : Normal) (g m : Mono) : Work (Expr × Expr) := do
  let (_,h) ← C.merge g m
  let (p,hp) := C.poly m
  return (p, mkApp8 (C.pf ``pull) x.x (C.val x.powers) (C.val g) (C.val m) p x.proof h hp)

/-- Normalizes a sum or difference by pulling out the common monomial factor. -/
def sum (e : Expr) (x y : Normal) (sub : Bool) : Work Normal := do
  let (g,a,b) := splitMono x.powers y.powers
  let (p,hp) ← C.pullOut x g a
  let (q,hq) ← C.pullOut y g b
  let d ← digit (if sub then C.sub p q else C.add p q)
  let (m,h) ← C.merge g [d]
  let th := C.pf (if sub then ``minus else ``plus)
  return ⟨e,m,mkAppN th #[x.x,y.x,C.val g,p,q,C.val m,hp,hq,h]⟩

/-- The normal form of a product of two normal forms. -/
def product (e : Expr) (x y : Normal) : Work Normal := do
  let (m,h) ← C.merge x.powers y.powers
  return ⟨e,m,mkApp8 (C.pf ``times) x.x y.x (C.val x.powers) (C.val y.powers)
    (C.val m) x.proof y.proof h⟩

/-- The factor for a formal inverse, adding its defining equations when first adjoined. -/
def newInv (d : Digit) : Work Digit := do
  let x := d.x
  let y := mkApp C.invOp x
  unless (← get).adjoined.contains x do
    let mk p q nm : FactExpr :=
      ⟨C.sub (C.mul (C.mul p q) p) p, mkApp (C.pf nm) x⟩
    modify fun s => {
      s with adjoined := s.adjoined.insert x
             eqs := (s.eqs.push (mk x y ``inverseA)).push (mk y x ``inverseB)
    }
  digit y d.i

/-- The inverse of a monomial, negating known nonzero exponents and adjoining inverses otherwise. -/
def reciprocal : Mono → Work (Mono × Expr)
  | [] => return ([], C.pf ``invUnit)
  | d::as => do
    let (bs,h) ← reciprocal as
    let known := (← get).safes.contains d.x
    let e ← if known then pure {d with i := -d.i} else C.newInv d
    let (m,hm) ← C.merge [e] bs
    let th := C.pf (if known then ``invSafe else ``invNew)
    return (m, mkApp7 th d.x (lit d.i) (C.val as) (C.val bs) (C.val m) h hm)

/-- The normal form of the inverse of a normalized expression. -/
def invertPoly (x : Normal) : Work Normal := do
  let (m,h) ← C.reciprocal x.powers
  return ⟨mkApp C.invOp x.x, m,
    mkApp5 (C.pf ``invert) x.x (C.val x.powers) (C.val m) x.proof h⟩

/-- The normal form of a quotient, as product with the inverse. -/
def quotient (e : Expr) (x y : Normal) : Work Normal := do
  let z ← C.invertPoly y
  let (m,h) ← C.merge x.powers z.powers
  return ⟨e, m, mkApp8 (C.pf ``divide) x.x y.x (C.val x.powers) (C.val z.powers)
    (C.val m) x.proof z.proof h⟩

/-- Bounded recursion implementing `normalize`; the first argument limits the depth. -/
def normalizeAux (recursionLimit : Nat) (expr : Expr) : Work Normal :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => do
    let e := trim expr
    if let some r := (← get).cache[e]? then return r
    let v ← match ← shape e with
      | .num 1 => pure (⟨e, [], C.refl C.one⟩ : Normal)
      | .num k =>
        let x := C.num k
        if k > 0 then registerSafe x (← C.positive k).pf false
        pure ⟨e, [← digit x], mkApp (C.pf ``single) x⟩
      | .atom =>
        pure ⟨e, [← digit e], mkApp (C.pf ``single) e⟩
      | .unary .neg a =>
        let x ← normalizeAux bound a
        let y := C.neg C.one
        registerSafe y (C.pf ``safeNeg) false
        let (m,h) ← C.merge [← digit y] x.powers
        pure ⟨e, m, mkApp5 (C.pf ``negate) x.x (C.val x.powers) (C.val m) x.proof h⟩
      | .unary (.pow 0) a => pure ⟨e, [], mkApp (C.pf ``zeroth) a⟩
      | .unary (.pow k) a =>
        let x ← normalizeAux bound a
        let (m,h) := C.raise k x.powers
        pure ⟨e, m, mkApp6 (C.pf ``power) x.x (C.val x.powers) (mkRawNatLit k)
          (C.val m) x.proof h⟩
      | .binary .add a b => C.sum e (← normalizeAux bound a) (← normalizeAux bound b) false
      | .binary .sub a b => C.sum e (← normalizeAux bound a) (← normalizeAux bound b) true
      | .binary .mul a b => C.product e (← normalizeAux bound a) (← normalizeAux bound b)
      | .inv a => C.invertPoly (← normalizeAux bound a)
      | .div a b => C.quotient e (← normalizeAux bound a) (← normalizeAux bound b)
    if v.powers.length > 64 then throwError "too many factors"
    modify fun s => {s with cache := s.cache.insert e v}
    return v

/-- Computes the monomial normal form of an expression. -/
def normalize (expr : Expr) : Work Normal :=
  normalizeAux C 1000000000 expr
/-- Records every factor of a nonzero monomial as nonzero. -/
def addSafe : Mono → Expr → Work Unit
  | [], _ => pure ()
  | d::as, h => do
    unless (← get).safes.contains d.x do
      let hx := mkApp4 (C.pf ``safe) d.x (mkRawNatLit (d.i.toNat-1)) (C.val as) h
      registerSafe d.x hx true
    addSafe as (mkApp4 (C.pf ``advanceTail) d.x (lit d.i) (C.val as) h)

/-- Drops the known nonzero factors from a monomial known to vanish, returning the remaining fact.
-/
def reduce : Mono → Work FactExpr
  | [] => pure ⟨C.one,C.pf ``stop⟩
  | d::as => do
    let t ← reduce as
    if let some hx := (← get).safes[d.x]? then
      return ⟨t.e, mkApp6 (C.pf ``skip) d.x (lit d.i) (C.val as) t.e hx t.pf⟩
    return ⟨C.mul d.x t.e, mkApp5 (C.pf ``keep) d.x (lit d.i) (C.val as) t.e t.pf⟩

/-- Normalizes and reduces all hypotheses and passes the resulting equations and disequations to the
solver. -/
def run (ts : Array Raw) : Work Expr := do
  for t in ts do
    unless t.positive do
      let p := t.fact C.toAlgebra
      let n ← C.normalize p.e
      C.addSafe n.powers (mkApp4 (C.pf ``advance) p.e (C.val n.powers) p.pf n.proof)
  let mut eqs := #[]
  for t in ts do
    if t.positive then
      let p := t.fact C.toAlgebra
      let n ← C.normalize p.e
      let r ← C.reduce n.powers
      let h := mkApp6 (C.pf ``finalEq) p.e (C.val n.powers) r.e p.pf n.proof r.pf
      eqs := eqs.push ⟨r.e,h⟩
  let s ← get
  C.refute (eqs ++ s.eqs) s.neqs

end Context

/-- Builds a normalizer `Context` from algebraic data by synthesizing the field instance. -/
def setup (A : Algebra) : MetaM Context := do
  let f ← synthInstance (mkApp (mkConst ``Field [A.u]) A.R)
  return ⟨A,f,(← mkAppM ``Inv.inv #[A.one]).appFn!⟩

/-- Refutes a list of equations and disequations over a field. -/
def solve (A : Algebra) (ts : Array Raw) : MetaM Expr := do
  ((← setup A).run ts).run' {}

open Elab.Tactic

/-- `kron_field [h1,h2,...]` solves from explicit equations
and disequations over a field of characteristic zero. Valid goals:
equations or disequations, False, or disjunctions of these. Some defeq
on atoms; standard homogeneous operations, including natural number
powers (literal exponents) and division. Unsupported syntax/instances
may cause e.g. kernel errors.

For efficiency:
* Put nonzero hypotheses of denominators first, then more complicated
  nonzero hypotheses. This allows clearing denominators directly
  rather than introducing new variables.
* As in `kron_ideal` this is a heuristic meant for small scale
  and few variables; split into smaller steps as necessary.
-/
syntax "kron_field " "[" term,* "]" : tactic

elab_rules : tactic
| `(tactic| kron_field [$ts,*]) => go true ts.getElems solve

end
end Wind.Laurent
end OAI.NumberTheory.RankCircuits.XL.EC

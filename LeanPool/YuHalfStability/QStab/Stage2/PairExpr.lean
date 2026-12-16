/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

/-!
# The tuple formulas of the pair certificate ((M) Sec. 9.7.1; `induction.py`, functions `NMR` and `pair`)

This file imports only core Lean (no Mathlib), so that a kernel checker can evaluate exactly these definitions
over its own number type.

All formulas are written once, generically over an `Arith α` (constants, `+`, unary `-`, `*`, inverse, square
root, square). They are instantiated

* at `ℝ` (`QStab.Sec9.realArith` in `QStab/Stage2/PairReduction.lean`): this gives the real functions
  `Z₁, E₁, Z₂, E₂, Y₃, E₃` of (M) (9.26)-(9.28), whose positivity on three closed boxes is the pair certificate
  (`QStab.Sec9.PairBoxCert`), and
* by a certificate checker at an interval/jet type.

The definitions mirror `induction.py` (lines 74-185 of `refs/check/programs/induction.py`) operation by operation,
including the grouping of products and sums (Python evaluates `a*b*c` as `(a*b)*c`), so that the interval enclosures
of a checker built on them reproduce those of the verified program. Subtraction is `a + (-b)` and division is
`a * b⁻¹`, as in the Python classes `Jet` and `Tup`.

Soundness of a checker built on these definitions is a "structural induction": if a relation `R : ℝ → β → Prop`
(e.g. "the real number lies in the interval") is preserved by every operation of `Arith`, then it is preserved by
`NMR`, `pair1`, `pair2`, `pair3` (one unfolding of the definitions).

Notation: (M) = `refs/M/qstability_below_one_v6.txt`.
-/

@[expose] public section

namespace QStab.Sec9

/-- The arithmetic used by the tuple formulas. `ofRat n d` denotes the rational number `n / d`. -/
structure Arith (α : Type) where
  /-- the rational constant `n / d` -/
  ofRat : Int → Nat → α
  /-- addition -/
  add : α → α → α
  /-- negation -/
  neg : α → α
  /-- multiplication -/
  mul : α → α → α
  /-- inverse -/
  inv : α → α
  /-- square root -/
  sqrt : α → α
  /-- square (`**2` in `induction.py`) -/
  sq : α → α

namespace Arith

variable {α : Type} (A : Arith α)

/-- `a - b = a + (-b)` (as `__sub__` in `induction.py`). -/
def sub (a b : α) : α := A.add a (A.neg b)

/-- `a / b = a * b⁻¹` (as `__truediv__` in `induction.py`). -/
def div (a b : α) : α := A.mul a (A.inv b)

/-- The integer constant `n`. -/
def ofInt (n : Int) : α := A.ofRat n 1

/-- `L_G = 0.654` ((M) (9.3)). -/
def LG : α := A.ofRat 327 500

/-- `U_G = -0.24` ((M) (9.3)). -/
def UG : α := A.ofRat (-6) 25

/-- `V_G = 0.113` ((M) (9.3)). -/
def VG : α := A.ofRat 113 1000

/-- `g₀ = 2 L_G = 1.308` ((M) (9.3)). -/
def g0 : α := A.ofRat 327 250

/-- `g₀² = 106929/62500` (computed exactly, as `g0*g0` on `Fraction`s in `induction.py`). -/
def g0sq : α := A.ofRat 106929 62500

/-- `2 V_G = 113/500` (the `Fraction` `2*VG` in `induction.py`). -/
def twoVG : α := A.ofRat 113 500

/-- `4 L_G = 327/125` (the `Fraction` `4*LG` in `induction.py`). -/
def fourLG : α := A.ofRat 327 125

end Arith

/-- A divided-difference tuple on three nodes `a₀, a₁, a₂` ((M) l. 2599-2615): values and divided differences of a
function on all nonempty subsets of the nodes, indexed `0, 1, 2, 01, 02, 12, 012` (the list `Tup.v` of
`induction.py`). -/
structure Tup (α : Type) where
  /-- `F(a₀)` -/
  t0 : α
  /-- `F(a₁)` -/
  t1 : α
  /-- `F(a₂)` -/
  t2 : α
  /-- `F[a₀, a₁]` -/
  t01 : α
  /-- `F[a₀, a₂]` -/
  t02 : α
  /-- `F[a₁, a₂]` -/
  t12 : α
  /-- `F[a₀, a₁, a₂]` -/
  t012 : α

namespace Tup

variable {α : Type} (A : Arith α)

/-- The tuple of a constant function: `(x, x, x; 0, 0, 0; 0)`. -/
def const (x : α) : Tup α :=
  ⟨x, x, x, A.ofInt 0, A.ofInt 0, A.ofInt 0, A.ofInt 0⟩

/-- Tuples of sums are sums. -/
def add (a b : Tup α) : Tup α :=
  ⟨A.add a.t0 b.t0, A.add a.t1 b.t1, A.add a.t2 b.t2, A.add a.t01 b.t01, A.add a.t02 b.t02,
    A.add a.t12 b.t12, A.add a.t012 b.t012⟩

/-- Componentwise negation. -/
def neg (a : Tup α) : Tup α :=
  ⟨A.neg a.t0, A.neg a.t1, A.neg a.t2, A.neg a.t01, A.neg a.t02, A.neg a.t12, A.neg a.t012⟩

/-- Leibniz rule ((M) l. 2603-2604): `(ab)_p = a_p b_p`, `(ab)_{pq} = a_p b_{pq} + a_{pq} b_q`,
`(ab)_{012} = a₀ b₀₁₂ + a₀₁ b₁₂ + a₀₁₂ b₂`. -/
def mul (a b : Tup α) : Tup α :=
  ⟨A.mul a.t0 b.t0, A.mul a.t1 b.t1, A.mul a.t2 b.t2,
    A.add (A.mul a.t0 b.t01) (A.mul a.t01 b.t1),
    A.add (A.mul a.t0 b.t02) (A.mul a.t02 b.t2),
    A.add (A.mul a.t1 b.t12) (A.mul a.t12 b.t2),
    A.add (A.add (A.mul a.t0 b.t012) (A.mul a.t01 b.t12)) (A.mul a.t012 b.t2)⟩

/-- Inverse rule ((M) l. 2605-2609): `(c⁻¹)_{pq} = -c_{pq} (c⁻¹)_p (c⁻¹)_q`,
`(c⁻¹)₀₁₂ = -(c⁻¹)₀ (c₀₁ (c⁻¹)₁₂ + c₀₁₂ (c⁻¹)₂)`. -/
def inv (c : Tup α) : Tup α :=
  let v0 := A.inv c.t0
  let v1 := A.inv c.t1
  let v2 := A.inv c.t2
  let v12 := A.mul (A.mul (A.neg c.t12) v1) v2
  ⟨v0, v1, v2, A.mul (A.mul (A.neg c.t01) v0) v1, A.mul (A.mul (A.neg c.t02) v0) v2, v12,
    A.mul (A.neg v0) (A.add (A.mul c.t01 v12) (A.mul c.t012 v2))⟩

/-- Square-root rule ((M) l. 2610-2613): `(√c)_{pq} = c_{pq} / ((√c)_p + (√c)_q)`,
`(√c)₀₁₂ = (c₀₁₂ - (√c)₀₁ (√c)₁₂) / ((√c)₀ + (√c)₂)`. -/
def sqrt (c : Tup α) : Tup α :=
  let v0 := A.sqrt c.t0
  let v1 := A.sqrt c.t1
  let v2 := A.sqrt c.t2
  let v01 := A.div c.t01 (A.add v0 v1)
  let v12 := A.div c.t12 (A.add v1 v2)
  ⟨v0, v1, v2, v01, A.div c.t02 (A.add v0 v2), v12,
    A.div (A.sub c.t012 (A.mul v01 v12)) (A.add v0 v2)⟩

end Tup

/-- The tuple arithmetic over an arithmetic `A` (constants are constant tuples, as `T(x)` in `induction.py`). -/
def tupArith {α : Type} (A : Arith α) : Arith (Tup α) where
  ofRat n d := Tup.const A (A.ofRat n d)
  add := Tup.add A
  neg := Tup.neg A
  mul := Tup.mul A
  inv := Tup.inv A
  sqrt := Tup.sqrt A
  sq a := Tup.mul A a a

/-- Which of the three functions of (M) Lemma 9.2(d) to compute. -/
inductive Which where
  | N
  | M
  | R

/-- The functions `N`, `M`, `R` of (M) (9.5)-(9.7), l. 2236-2244 (`NMR` in `induction.py`, l. 128-139):
with `c = √(1 - y²)`, `h = 2yc`, `λ = L_G + U_G h + V_G h²`, `η = 1/(1 + hλ)`, `a = 1 - y/(1+c)`,
`N = 2a(y + cλ)η`, `R = 2ca(c + yλ)η`,
`M = η(-2 + 2L_G y/(1+c) - 4c²(U_G + 2V_G yc) + 2(y + cλ)/(1+c) + 4L_G cλ)`.
Generic over the arithmetic, so that it applies both to scalars and to tuples. -/
def NMR {β : Type} (B : Arith β) (y : β) (which : Which) : β :=
  let one := B.ofInt 1
  let two := B.ofInt 2
  let c := B.sqrt (B.sub one (B.mul y y))
  let h := B.mul (B.mul two y) c
  let la := B.add (B.add B.LG (B.mul B.UG h)) (B.mul (B.mul B.VG h) h)
  let eta := B.inv (B.add one (B.mul h la))
  let a := B.sub one (B.div y (B.add one c))
  match which with
  | .N => B.mul (B.mul (B.mul two a) (B.add y (B.mul c la))) eta
  | .R => B.mul (B.mul (B.mul (B.mul two c) a) (B.add c (B.mul y la))) eta
  | .M =>
    B.mul eta
      (B.add
        (B.add
          (B.sub
            (B.add (B.ofInt (-2)) (B.div (B.mul B.g0 y) (B.add one c)))
            (B.mul (B.mul (B.mul (B.ofInt 4) c) c) (B.add B.UG (B.mul (B.mul B.twoVG y) c))))
          (B.div (B.mul two (B.add y (B.mul c la))) (B.add one c)))
        (B.mul (B.mul B.fourLG c) la))

section Pair

variable {α : Type} (A : Arith α)

/-- The tuple of `b ↦ √b` on the nodes `(u², w², 1)` ((M) (9.25), l. 2621-2626):
`(u, w, 1; 1/(u+w), 1/(1+u), 1/(1+w); -1/((u+w)(1+w)(1+u)))`. -/
def sqrtTup (u w : α) : Tup α :=
  let one := A.ofInt 1
  ⟨u, w, one, A.div one (A.add u w), A.div one (A.add one u), A.div one (A.add one w),
    A.div (A.ofInt (-1)) (A.mul (A.mul (A.add u w) (A.add one w)) (A.add one u))⟩

/-- The tuple of `b ↦ b` on the nodes `(u², w², 1)`: `(u², w², 1; 1, 1, 1; 0)`. -/
def idTup (u w : α) : Tup α :=
  let one := A.ofInt 1
  ⟨A.mul u u, A.mul w w, one, one, one, one, A.ofInt 0⟩

/-- The two-node tuple of `y ↦ y` on the nodes `(y₀, y₁, y₁)` used in Case 3: `(y₀, y₁, y₁; 1, 1, 1; 0)`. -/
def idTup2 (y0 y1 : α) : Tup α :=
  let one := A.ofInt 1
  ⟨y0, y1, y1, one, one, one, A.ofInt 0⟩

/-- `s² = 4δ(1 - δ)` ((M) (9.24)). -/
def s2of (d : α) : α := A.mul (A.mul (A.ofInt 4) d) (A.sub (A.ofInt 1) d)

/-- `w⋆ = √(u² + δω)` and `t⋆ = √(1 - δω)`, `ω = 1 - u²` ((M) (9.24), l. 2594-2597). -/
def wstar (u d : α) : α := A.sqrt (A.add (A.mul u u) (A.mul d (A.sub (A.ofInt 1) (A.mul u u))))

/-- `t⋆ = √(1 - δω)`, `ω = 1 - u²` ((M) (9.24)). -/
def tstar (u d : α) : α := A.sqrt (A.sub (A.ofInt 1) (A.mul d (A.sub (A.ofInt 1) (A.mul u u))))

/-- Case 1 of (M) Sec. 9.7.1 (l. 2628-2652): `(Z₁, E₁)` at `(u, v, δ)`, for the pairs `p₀ = v²u²`, `p₁ = v²`.
The tuple of `φ(b) = b^{3/2} M(v√b)` on `(u², i², 1)` is `b · y⁽ⁱ⁾ · M(v y⁽ⁱ⁾)`;
`Z₁ = (φ[u², w⋆², 1] + φ[u², t⋆², 1])/8`, `F₁ = φ[u², 1]`,
`Σ₁ = α(g₀ - vM(v)) + (1-α)u²(g₀ - vuM(vu))`, `E₁ = Z₁Σ₁ + Λs²vω²Z₁² - (μ/g₀²)vF₁²` ((9.26)). -/
def pair1 (al la mu u v d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let s2 := s2of A d
  let omega := A.sub one (A.mul u u)
  let phiTup := fun w : α =>
    TA.mul (TA.mul (idTup A u w) (sqrtTup A u w)) (NMR TA (TA.mul (sqrtTup A u w) (Tup.const A v)) .M)
  let va := phiTup (wstar A u d)
  let vb := phiTup (tstar A u d)
  let Z := A.div (A.add va.t012 vb.t012) (A.ofInt 8)
  let Fv := va.t02
  let sig := A.add (A.mul al (A.sub A.g0 (A.mul v (NMR A v .M))))
    (A.mul (A.mul (A.mul (A.sub one al) u) u) (A.sub A.g0 (A.mul (A.mul v u) (NMR A (A.mul v u) .M))))
  let E := A.sub
    (A.add (A.mul Z sig) (A.mul (A.mul (A.mul (A.mul (A.mul (A.mul la s2) v) omega) omega) Z) Z))
    (A.div (A.mul (A.mul (A.mul mu v) Fv) Fv) A.g0sq)
  (Z, E)

/-- Case 2 of (M) Sec. 9.7.1 (l. 2654-2670): `(Z₂, E₂)` at `(u, v, δ)`, for the pairs `p₀ = 1 - v²`,
`p₁ = 1 - v²u²`. The tuple of `χ(b) = √b R(v√b)` is `y⁽ⁱ⁾ · R(v y⁽ⁱ⁾)`;
`Z₂ = -(χ[u², w⋆², 1] + χ[u², t⋆², 1])/8`, `F₂ = χ[u², 1]`, `Σ₂ = αuR(vu) + (1-α)R(v)`,
`E₂ = Z₂(Σ₂ + Λs²ω²Z₂) - μ(v + F₂/g₀)²` ((9.27)). -/
def pair2 (al la mu u v d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let s2 := s2of A d
  let omega := A.sub one (A.mul u u)
  let chiTup := fun w : α =>
    TA.mul (sqrtTup A u w) (NMR TA (TA.mul (sqrtTup A u w) (Tup.const A v)) .R)
  let va := chiTup (wstar A u d)
  let vb := chiTup (tstar A u d)
  let Z := A.div (A.neg (A.add va.t012 vb.t012)) (A.ofInt 8)
  let Fv := va.t02
  let sig := A.add (A.mul (A.mul al u) (NMR A (A.mul v u) .R)) (A.mul (A.sub one al) (NMR A v .R))
  let E := A.sub (A.mul Z (A.add sig (A.mul (A.mul (A.mul (A.mul la s2) omega) omega) Z)))
    (A.mul mu (A.sq (A.add v (A.div Fv A.g0))))
  (Z, E)

/-- Case 3 of (M) Sec. 9.7.1 (l. 2672-2698): `(Y₃, E₃)` at `(l, u, δ)`, for the pairs `p₀ = l²`, `p₁ = 1 - u²`.
With `z = 1 - l² - u²`, `l' = √(l² + δz)`, `u' = √(u² + δz)`,
`P = N(l') + l² N[l, l']/(l + l')`, `Q₃ = R(u') + u R[u, u']`, `Y₃ = P + Q₃/(u + u')`,
`K = Y₃/(8(1-δ)z)`, `Θ = 1 - (uR(u) - l²N(l))/(g₀z)`, `S = αuR(u) + (1-α)l²N(l)`,
`E₃ = K(S + Λs²z²K) - μΘ²` ((9.28)). -/
def pair3 (al la mu l u d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let s2 := s2of A d
  let z := A.sub (A.sub one (A.mul l l)) (A.mul u u)
  let lp := A.sqrt (A.add (A.mul l l) (A.mul d z))
  let up := A.sqrt (A.add (A.mul u u) (A.mul d z))
  let nt := NMR TA (idTup2 A l lp) .N
  let rt := NMR TA (idTup2 A u up) .R
  let P := A.add nt.t1 (A.div (A.mul (A.mul l l) nt.t01) (A.add l lp))
  let QQ := A.add rt.t1 (A.mul u rt.t01)
  let Y := A.add P (A.div QQ (A.add u up))
  let K := A.div Y (A.mul (A.mul (A.ofInt 8) (A.sub one d)) z)
  let theta := A.sub one (A.div (A.sub (A.mul u rt.t0) (A.mul (A.mul l l) nt.t0)) (A.mul A.g0 z))
  let S := A.add (A.mul (A.mul al u) rt.t0) (A.mul (A.mul (A.mul (A.sub one al) l) l) nt.t0)
  let E := A.sub (A.mul K (A.add S (A.mul (A.mul (A.mul (A.mul la s2) z) z) K)))
    (A.mul (A.mul mu theta) theta)
  (Y, E)

end Pair

end QStab.Sec9

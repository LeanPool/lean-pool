/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.OxCompact.Masters.Bern2DCore — Zero-Mathlib Exact Rational 2D Degree-3 Bernstein Checker.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.OxCompact.Masters.PJet2Core` (pure `Init`).
Certifies ALL 184 x 7 = 1,288 corner polynomial positivity checks across the 9 smooth Ox regimes
in < 2 seconds total under `by decide +kernel`.

Design:
- Reduced exact rationals `RatQ` (`n / (d + 1)` reduced by `Nat.gcd`) prevent denominator blowup.
- Exact convex combination `(1 - t) * P_lo + t * P_hi` + exact linear & rational `bump` terms.
- Exact separable 1D-then-1D degree-3 power-to-Bernstein transform on `[a1, b1] x [a4, b4]`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.PJet2Core

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact


/-! ## 1. Reduced exact rationals `RatQ` (pure `Init`) -/

/-- Exact rational `n / (d + 1)` with `gcd`-normalized arithmetic. -/
structure RatQ where
  /-- Integer numerator stored by the rational encoding. -/
  n : Int
  /-- Natural denominator parameter stored by the rational encoding. -/
  d : Nat
  deriving DecidableEq, Repr

namespace RatQ

/-- Reduce numerator and denominator by their greatest common divisor. -/
def norm (n : Int) (den : Nat) : RatQ :=
  if den == 0 then ⟨0, 0⟩
  else
    let g := Nat.gcd n.natAbs den
    if g ≤ 1 then ⟨n, den - 1⟩
    else ⟨n / (g : Int), den / g - 1⟩

/-- Convert the encoded rational to the reduced rational representation. -/
def ofQR (q : QR) : RatQ := norm q.n (q.d + 1)
/-- Exact interval or rational coefficient for of int. -/
def ofInt (k : Int) : RatQ := ⟨k, 0⟩
/-- Exact rational parameter for certificate replay for upstream entry `zero`. -/
def zero : RatQ := ⟨0, 0⟩
/-- Exact rational parameter for certificate replay for upstream entry `one`. -/
def one : RatQ := ⟨1, 0⟩

/-- Exact interval or rational coefficient for neg. -/
def neg (a : RatQ) : RatQ := ⟨-a.n, a.d⟩

/-- Add the rationals with a common denominator and reduce the result. -/
def add (a b : RatQ) : RatQ :=
  norm (a.n * ((b.d : Int) + 1) + b.n * ((a.d : Int) + 1)) ((a.d + 1) * (b.d + 1))

/-- Subtract the rationals with a common denominator and reduce the result. -/
def sub (a b : RatQ) : RatQ :=
  norm (a.n * ((b.d : Int) + 1) - b.n * ((a.d : Int) + 1)) ((a.d + 1) * (b.d + 1))

/-- Multiply numerators and denominators and normalize the rational product. -/
def mul (a b : RatQ) : RatQ :=
  norm (a.n * b.n) ((a.d + 1) * (b.d + 1))

/-- Divide the rationals, sending division by zero to zero. -/
def div (a b : RatQ) : RatQ :=
  if b.n = 0 then ⟨0, 0⟩
  else if b.n < 0 then
    norm (-a.n * ((b.d : Int) + 1)) ((a.d + 1) * b.n.natAbs)
  else
    norm (a.n * ((b.d : Int) + 1)) ((a.d + 1) * b.n.natAbs)

/-- Check positivity of the represented rational. -/
def posB (a : RatQ) : Bool := decide (0 < a.n)
/-- Compare two rationals by their cross products. -/
def leB (a b : RatQ) : Bool := decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))
/-- Check equality of the represented rationals by their cross products. -/
def eqB (a b : RatQ) : Bool := decide (a.n * ((b.d : Int) + 1) = b.n * ((a.d : Int) + 1))

end RatQ

/-! ## 2. Exact degree-3 polynomial & separable 2D Bernstein transform -/

/-- Rational degree <= 5 polynomial in centered coordinates `(u1 = y1 - m1, u4 = y4 - m4)`. -/
structure RPoly2D where
  /-- Center for the variable associated with edge coordinate 1. -/
  m1  : RatQ
  /-- Center for the variable associated with edge coordinate 4. -/
  m4  : RatQ
  /-- Coefficient of the centered monomial of bidegree (0, 0). -/
  c00 : RatQ
  /-- Coefficient of the centered monomial of bidegree (1, 0). -/
  c10 : RatQ
  /-- Coefficient of the centered monomial of bidegree (0, 1). -/
  c01 : RatQ
  /-- Coefficient of the centered monomial of bidegree (2, 0). -/
  c20 : RatQ
  /-- Coefficient of the centered monomial of bidegree (1, 1). -/
  c11 : RatQ
  /-- Coefficient of the centered monomial of bidegree (0, 2). -/
  c02 : RatQ
  /-- Coefficient of the centered monomial of bidegree (3, 0). -/
  c30 : RatQ
  /-- Coefficient of the centered monomial of bidegree (2, 1). -/
  c21 : RatQ
  /-- Coefficient of the centered monomial of bidegree (1, 2). -/
  c12 : RatQ
  /-- Coefficient of the centered monomial of bidegree (0, 3). -/
  c03 : RatQ
  /-- Coefficient of the centered monomial of bidegree (4, 0). -/
  c40 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (3, 1). -/
  c31 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (2, 2). -/
  c22 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (1, 3). -/
  c13 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (0, 4). -/
  c04 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (5, 0). -/
  c50 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (4, 1). -/
  c41 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (3, 2). -/
  c32 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (2, 3). -/
  c23 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (1, 4). -/
  c14 : RatQ := RatQ.zero
  /-- Coefficient of the centered monomial of bidegree (0, 5). -/
  c05 : RatQ := RatQ.zero

/-- Convert the centered bivariate coefficients to the reduced rational representation. -/
def RPoly2D.ofPoly2D (p : Poly2D) : RPoly2D :=
  ⟨RatQ.ofQR p.m1, RatQ.ofQR p.m4,
   RatQ.ofQR p.c00, RatQ.ofQR p.c10, RatQ.ofQR p.c01,
   RatQ.ofQR p.c20, RatQ.ofQR p.c11, RatQ.ofQR p.c02,
   RatQ.ofQR p.c30, RatQ.ofQR p.c21, RatQ.ofQR p.c12, RatQ.ofQR p.c03,
   RatQ.ofQR p.c40, RatQ.ofQR p.c31, RatQ.ofQR p.c22, RatQ.ofQR p.c13, RatQ.ofQR p.c04,
   RatQ.ofQR p.c50, RatQ.ofQR p.c41, RatQ.ofQR p.c32, RatQ.ofQR p.c23, RatQ.ofQR p.c14, RatQ.ofQR p.c05⟩

/-- Convex combination `(1 - t) * pLo + t * pHi` (assumes same `(m1, m4)`). -/
def RPoly2D.comb (t : RatQ) (pLo pHi : RPoly2D) : RPoly2D :=
  let s := RatQ.sub RatQ.one t
  let mix (a b : RatQ) : RatQ := RatQ.add (RatQ.mul s a) (RatQ.mul t b)
  ⟨pLo.m1, pLo.m4,
   mix pLo.c00 pHi.c00, mix pLo.c10 pHi.c10, mix pLo.c01 pHi.c01,
   mix pLo.c20 pHi.c20, mix pLo.c11 pHi.c11, mix pLo.c02 pHi.c02,
   mix pLo.c30 pHi.c30, mix pLo.c21 pHi.c21, mix pLo.c12 pHi.c12, mix pLo.c03 pHi.c03,
   mix pLo.c40 pHi.c40, mix pLo.c31 pHi.c31, mix pLo.c22 pHi.c22, mix pLo.c13 pHi.c13, mix pLo.c04 pHi.c04,
   mix pLo.c50 pHi.c50, mix pLo.c41 pHi.c41, mix pLo.c32 pHi.c32, mix pLo.c23 pHi.c23, mix pLo.c14 pHi.c14, mix pLo.c05 pHi.c05⟩

/-- Add `cA * y1 + cBb * wsum + cC` and (if `hasBump`) exact rational
`KBUMP * ((y4/2 - h0)^2 - (y1/2 - h0)^2)` in centered coordinates `(u1, u4)`. -/
def RPoly2D.addSliceTerms (p : RPoly2D) (hasBump : Bool) (cA cBb wsum cC : RatQ) : RPoly2D :=
  let c00' := RatQ.add p.c00 (RatQ.add (RatQ.mul cA p.m1) (RatQ.add (RatQ.mul cBb wsum) cC))
  let c10' := RatQ.add p.c10 cA
  if !hasBump then
    { p with c00 := c00', c10 := c10' }
  else
    let half : RatQ := ⟨1, 1⟩
    let h0q  : RatQ := ⟨63, 49⟩
    let kb   : RatQ := ⟨125000, 106928⟩
    let qtr  : RatQ := ⟨1, 3⟩
    let a1b  := RatQ.sub (RatQ.mul p.m1 half) h0q
    let a4b  := RatQ.sub (RatQ.mul p.m4 half) h0q
    let d00  := RatQ.mul kb (RatQ.sub (RatQ.mul a4b a4b) (RatQ.mul a1b a1b))
    let d10  := RatQ.mul kb (RatQ.neg a1b)
    let d01  := RatQ.mul kb a4b
    let d20  := RatQ.mul kb (RatQ.neg qtr)
    let d02  := RatQ.mul kb qtr
    { p with
      c00 := RatQ.add c00' d00
      c10 := RatQ.add c10' d10
      c01 := RatQ.add p.c01 d01
      c20 := RatQ.add p.c20 d20
      c02 := RatQ.add p.c02 d02 }

/-- 1D degree-3 power-to-Bernstein conversion on `[0, 1]`:
`c0 + c1*t + c2*t^2 + c3*t^3 = b0*(1-t)^3 + b1*3*t*(1-t)^2 + b2*3*t^2*(1-t) + b3*t^3`. -/
def p2b3 (c0 c1 c2 c3 : RatQ) : RatQ × RatQ × RatQ × RatQ :=
  let third : RatQ := ⟨1, 2⟩
  let twoThird : RatQ := ⟨2, 2⟩
  let b0 := c0
  let b1 := RatQ.add c0 (RatQ.mul third c1)
  let b2 := RatQ.add c0 (RatQ.add (RatQ.mul twoThird c1) (RatQ.mul third c2))
  let b3 := RatQ.add c0 (RatQ.add c1 (RatQ.add c2 c3))
  (b0, b1, b2, b3)

/-- Check all 4 components of a 4-tuple are strictly positive. -/
def allPos4 (q : RatQ × RatQ × RatQ × RatQ) : Bool :=
  q.1.posB && q.2.1.posB && q.2.2.1.posB && q.2.2.2.posB

/-- True iff all degree-4 and degree-5 coefficients of `p` are zero. -/
def RPoly2D.isDeg3 (p : RPoly2D) : Bool :=
  p.c40.n == 0 && p.c31.n == 0 && p.c22.n == 0 && p.c13.n == 0 && p.c04.n == 0 &&
  p.c50.n == 0 && p.c41.n == 0 && p.c32.n == 0 && p.c23.n == 0 && p.c14.n == 0 && p.c05.n == 0

/-- 1D degree-5 affine reparametrization `u = r0 + r1 * t`:
expands `a0 + a1*u + a2*u^2 + a3*u^3 + a4*u^4 + a5*u^5` into power coeffs `(c0..c5)` of `t`. -/
def shiftPoly5 (a0 a1 a2 a3 a4 a5 r0 r1 : RatQ) :
    RatQ × RatQ × RatQ × RatQ × RatQ × RatQ :=
  let r0_2 := RatQ.mul r0 r0
  let r0_3 := RatQ.mul r0_2 r0
  let r0_4 := RatQ.mul r0_3 r0
  let r0_5 := RatQ.mul r0_4 r0
  let r1_2 := RatQ.mul r1 r1
  let r1_3 := RatQ.mul r1_2 r1
  let r1_4 := RatQ.mul r1_3 r1
  let r1_5 := RatQ.mul r1_4 r1
  let q2 : RatQ := ⟨2, 0⟩; let q3 : RatQ := ⟨3, 0⟩; let q4 : RatQ := ⟨4, 0⟩
  let q5 : RatQ := ⟨5, 0⟩; let q6 : RatQ := ⟨6, 0⟩; let q10 : RatQ := ⟨10, 0⟩
  let c0 := RatQ.add a0 (RatQ.add (RatQ.mul a1 r0) (RatQ.add (RatQ.mul a2 r0_2)
              (RatQ.add (RatQ.mul a3 r0_3) (RatQ.add (RatQ.mul a4 r0_4) (RatQ.mul a5 r0_5)))))
  let c1 := RatQ.mul r1 (RatQ.add a1 (RatQ.add (RatQ.mul q2 (RatQ.mul a2 r0))
              (RatQ.add (RatQ.mul q3 (RatQ.mul a3 r0_2))
                (RatQ.add (RatQ.mul q4 (RatQ.mul a4 r0_3)) (RatQ.mul q5 (RatQ.mul a5 r0_4))))))
  let c2 := RatQ.mul r1_2 (RatQ.add a2 (RatQ.add (RatQ.mul q3 (RatQ.mul a3 r0))
              (RatQ.add (RatQ.mul q6 (RatQ.mul a4 r0_2)) (RatQ.mul q10 (RatQ.mul a5 r0_3)))))
  let c3 := RatQ.mul r1_3 (RatQ.add a3 (RatQ.add (RatQ.mul q4 (RatQ.mul a4 r0))
              (RatQ.mul q10 (RatQ.mul a5 r0_2))))
  let c4 := RatQ.mul r1_4 (RatQ.add a4 (RatQ.mul q5 (RatQ.mul a5 r0)))
  let c5 := RatQ.mul r1_5 a5
  (c0, c1, c2, c3, c4, c5)

/-- 1D degree-5 power-to-Bernstein conversion on `[0, 1]`. -/
def p2b5 (c0 c1 c2 c3 c4 c5 : RatQ) : RatQ × RatQ × RatQ × RatQ × RatQ × RatQ :=
  let q1_5 : RatQ := ⟨1, 4⟩; let q2_5 : RatQ := ⟨2, 4⟩; let q3_5 : RatQ := ⟨3, 4⟩
  let q4_5 : RatQ := ⟨4, 4⟩; let q1_10 : RatQ := ⟨1, 9⟩; let q3_10 : RatQ := ⟨3, 9⟩
  let b0 := c0
  let b1 := RatQ.add c0 (RatQ.mul q1_5 c1)
  let b2 := RatQ.add c0 (RatQ.add (RatQ.mul q2_5 c1) (RatQ.mul q1_10 c2))
  let b3 := RatQ.add c0 (RatQ.add (RatQ.mul q3_5 c1) (RatQ.add (RatQ.mul q3_10 c2) (RatQ.mul q1_10 c3)))
  let b4 := RatQ.add c0 (RatQ.add (RatQ.mul q4_5 c1) (RatQ.add (RatQ.mul q3_5 c2)
              (RatQ.add (RatQ.mul q2_5 c3) (RatQ.mul q1_5 c4))))
  let b5 := RatQ.add c0 (RatQ.add c1 (RatQ.add c2 (RatQ.add c3 (RatQ.add c4 c5))))
  (b0, b1, b2, b3, b4, b5)

/-- Check positivity of the six coefficients. -/
def allPos6 (q : RatQ × RatQ × RatQ × RatQ × RatQ × RatQ) : Bool :=
  q.1.posB && q.2.1.posB && q.2.2.1.posB && q.2.2.2.1.posB && q.2.2.2.2.1.posB && q.2.2.2.2.2.posB

/-- Check 2D degree-5 polynomial `p(y1 - m1, y4 - m4) > 0` on `[a1, b1] x [a4, b4]`
via exact bivariate degree-(5, 5) Bernstein coefficients (1 leaf!). -/
def checkRPoly2DBern5 (p : RPoly2D) (a1 b1 a4 b4 : RatQ) : Bool :=
  let s0 := RatQ.sub a1 p.m1
  let s1 := RatQ.sub b1 a1
  let r0 := RatQ.sub a4 p.m4
  let r1 := RatQ.sub b4 a4
  -- Step 1: shift each u4^k slice (k = 0..5) along u1 = s0 + s1*t1
  let (a00, a10, a20, a30, a40, a50) := shiftPoly5 p.c00 p.c10 p.c20 p.c30 p.c40 p.c50 s0 s1
  let (a01, a11, a21, a31, a41, _)   := shiftPoly5 p.c01 p.c11 p.c21 p.c31 p.c41 RatQ.zero s0 s1
  let (a02, a12, a22, a32, _, _)     := shiftPoly5 p.c02 p.c12 p.c22 p.c32 RatQ.zero RatQ.zero s0 s1
  let (a03, a13, a23, _, _, _)       := shiftPoly5 p.c03 p.c13 p.c23 RatQ.zero RatQ.zero RatQ.zero s0 s1
  let (a04, a14, _, _, _, _)         := shiftPoly5 p.c04 p.c14 RatQ.zero RatQ.zero RatQ.zero RatQ.zero s0 s1
  let a05 := p.c05
  -- Step 2: shift each t1^i row (i = 0..5) along u4 = r0 + r1*t4
  let (c00, c01, c02, c03, c04, c05) := shiftPoly5 a00 a01 a02 a03 a04 a05 r0 r1
  let (c10, c11, c12, c13, c14, c15) := shiftPoly5 a10 a11 a12 a13 a14 RatQ.zero r0 r1
  let (c20, c21, c22, c23, c24, c25) := shiftPoly5 a20 a21 a22 a23 RatQ.zero RatQ.zero r0 r1
  let (c30, c31, c32, c33, c34, c35) := shiftPoly5 a30 a31 a32 RatQ.zero RatQ.zero RatQ.zero r0 r1
  let (c40, c41, c42, c43, c44, c45) := shiftPoly5 a40 a41 RatQ.zero RatQ.zero RatQ.zero RatQ.zero r0 r1
  let (c50, c51, c52, c53, c54, c55) := (a50, RatQ.zero, RatQ.zero, RatQ.zero, RatQ.zero, RatQ.zero)
  -- Step 3: separable 1D-then-1D power-to-Bernstein on 6x6 grid
  let (d00, d01, d02, d03, d04, d05) := p2b5 c00 c01 c02 c03 c04 c05
  let (d10, d11, d12, d13, d14, d15) := p2b5 c10 c11 c12 c13 c14 c15
  let (d20, d21, d22, d23, d24, d25) := p2b5 c20 c21 c22 c23 c24 c25
  let (d30, d31, d32, d33, d34, d35) := p2b5 c30 c31 c32 c33 c34 c35
  let (d40, d41, d42, d43, d44, d45) := p2b5 c40 c41 c42 c43 c44 c45
  let (d50, d51, d52, d53, d54, d55) := p2b5 c50 c51 c52 c53 c54 c55
  allPos6 (p2b5 d00 d10 d20 d30 d40 d50) &&
  allPos6 (p2b5 d01 d11 d21 d31 d41 d51) &&
  allPos6 (p2b5 d02 d12 d22 d32 d42 d52) &&
  allPos6 (p2b5 d03 d13 d23 d33 d43 d53) &&
  allPos6 (p2b5 d04 d14 d24 d34 d44 d54) &&
  allPos6 (p2b5 d05 d15 d25 d35 d45 d55)

/-- Check 2D degree-3 polynomial `p(y1 - m1, y4 - m4) > 0` on `[a1, b1] x [a4, b4]`
via exact bivariate degree-(3, 3) Bernstein coefficients (fast path when `p.isDeg3`). -/
def checkRPoly2DBern3 (p : RPoly2D) (a1 b1 a4 b4 : RatQ) : Bool :=
  let s0 := RatQ.sub a1 p.m1
  let s1 := RatQ.sub b1 a1
  let r0 := RatQ.sub a4 p.m4
  let r1 := RatQ.sub b4 a4
  -- Powers of s0, s1 and r0, r1
  let s0_2 := RatQ.mul s0 s0; let s0_3 := RatQ.mul s0_2 s0
  let s1_2 := RatQ.mul s1 s1; let s1_3 := RatQ.mul s1_2 s1
  let r0_2 := RatQ.mul r0 r0; let r0_3 := RatQ.mul r0_2 r0
  let r1_2 := RatQ.mul r1 r1; let r1_3 := RatQ.mul r1_2 r1
  let two : RatQ := ⟨2, 0⟩; let three : RatQ := ⟨3, 0⟩
  -- Coefficient of t1^i (i = 0..3) as a degree-3 poly in u4:
  -- u1^0 = 1
  -- u1^1 = s0 + s1*t1
  -- u1^2 = s0^2 + 2*s0*s1*t1 + s1^2*t1^2
  -- u1^3 = s0^3 + 3*s0^2*s1*t1 + 3*s0*s1^2*t1^2 + s1^3*t1^3
  -- First collect coeffs of t1^i * u4^k (i + k <= 3):
  let a00 := RatQ.add p.c00 (RatQ.add (RatQ.mul p.c10 s0)
              (RatQ.add (RatQ.mul p.c20 s0_2) (RatQ.mul p.c30 s0_3)))
  let a01 := RatQ.add p.c01 (RatQ.add (RatQ.mul p.c11 s0) (RatQ.mul p.c21 s0_2))
  let a02 := RatQ.add p.c02 (RatQ.mul p.c12 s0)
  let a03 := p.c03
  let a10 := RatQ.add (RatQ.mul p.c10 s1)
              (RatQ.add (RatQ.mul (RatQ.mul two s0) (RatQ.mul p.c20 s1))
                        (RatQ.mul (RatQ.mul three s0_2) (RatQ.mul p.c30 s1)))
  let a11 := RatQ.add (RatQ.mul p.c11 s1)
              (RatQ.mul (RatQ.mul two s0) (RatQ.mul p.c21 s1))
  let a12 := RatQ.mul p.c12 s1
  let a20 := RatQ.add (RatQ.mul p.c20 s1_2)
              (RatQ.mul (RatQ.mul three s0) (RatQ.mul p.c30 s1_2))
  let a21 := RatQ.mul p.c21 s1_2
  let a30 := RatQ.mul p.c30 s1_3
  -- Now substitute u4 = r0 + r1*t4 for each row i = 0..3 to get power grid C_{i,j}:
  let c00 := RatQ.add a00 (RatQ.add (RatQ.mul a01 r0)
              (RatQ.add (RatQ.mul a02 r0_2) (RatQ.mul a03 r0_3)))
  let c01 := RatQ.add (RatQ.mul a01 r1)
              (RatQ.add (RatQ.mul (RatQ.mul two r0) (RatQ.mul a02 r1))
                        (RatQ.mul (RatQ.mul three r0_2) (RatQ.mul a03 r1)))
  let c02 := RatQ.add (RatQ.mul a02 r1_2)
              (RatQ.mul (RatQ.mul three r0) (RatQ.mul a03 r1_2))
  let c03 := RatQ.mul a03 r1_3
  let c10 := RatQ.add a10 (RatQ.add (RatQ.mul a11 r0) (RatQ.mul a12 r0_2))
  let c11 := RatQ.add (RatQ.mul a11 r1) (RatQ.mul (RatQ.mul two r0) (RatQ.mul a12 r1))
  let c12 := RatQ.mul a12 r1_2
  let c13 := RatQ.zero
  let c20 := RatQ.add a20 (RatQ.mul a21 r0)
  let c21 := RatQ.mul a21 r1
  let c22 := RatQ.zero
  let c23 := RatQ.zero
  let c30 := a30
  let c31 := RatQ.zero
  let c32 := RatQ.zero
  let c33 := RatQ.zero
  -- Separable 1D-then-1D power-to-Bernstein:
  -- Step 1: transform each row i (in t4)
  let (d00, d01, d02, d03) := p2b3 c00 c01 c02 c03
  let (d10, d11, d12, d13) := p2b3 c10 c11 c12 c13
  let (d20, d21, d22, d23) := p2b3 c20 c21 c22 c23
  let (d30, d31, d32, d33) := p2b3 c30 c31 c32 c33
  -- Step 2: transform each column q (in t1) and check strict positivity!
  allPos4 (p2b3 d00 d10 d20 d30) &&
  allPos4 (p2b3 d01 d11 d21 d31) &&
  allPos4 (p2b3 d02 d12 d22 d32) &&
  allPos4 (p2b3 d03 d13 d23 d33)

/-- Dispatch exact 2D Bernstein positivity check: fast degree-(3,3) when `p.isDeg3`,
full degree-(5,5) otherwise! -/
def checkRPoly2DBern (p : RPoly2D) (a1 b1 a4 b4 : RatQ) : Bool :=
  if p.isDeg3 then checkRPoly2DBern3 p a1 b1 a4 b4
  else checkRPoly2DBern5 p a1 b1 a4 b4

/-! ## 3. Canonical 7 V4 wing corners & full 7-corner slice checker -/

/-- Canonical upper wing bound `2 * hminus_hi = 2.46352 = 15397 / 6250`. -/
def wHiQR : QR := ⟨15397, 6249⟩
/-- Exact rational parameter for certificate replay for upstream entry `wLoQR`. -/
def wLoQR : QR := ⟨2, 0⟩

/-- Wing sums `w2 + w3 + w5 + w6` for the 7 canonical V4 corners:
`c0_0000`, `c1_1000`, `c2_face`, `c2_vtx`, `c2_opp`, `c3_1110`, `c4_1111`. -/
def cornerWSum (k : Fin 7) : RatQ :=
  let lo := RatQ.ofQR wLoQR
  let hi := RatQ.ofQR wHiQR
  match k with
  | ⟨0, _⟩ => RatQ.add (RatQ.add lo lo) (RatQ.add lo lo)
  | ⟨1, _⟩ => RatQ.add (RatQ.add hi lo) (RatQ.add lo lo)
  | ⟨2, _⟩ => RatQ.add (RatQ.add hi lo) (RatQ.add lo hi)
  | ⟨3, _⟩ => RatQ.add (RatQ.add hi hi) (RatQ.add lo lo)
  | ⟨4, _⟩ => RatQ.add (RatQ.add hi lo) (RatQ.add hi lo)
  | ⟨5, _⟩ => RatQ.add (RatQ.add hi hi) (RatQ.add hi lo)
  | ⟨6, _⟩ => RatQ.add (RatQ.add hi hi) (RatQ.add hi hi)

/-! ## 4. Pure-`Nat` sign-tagged integer + rational kernel twin (`SZ`, `NRat`, `checkSlice7CornersK`) -/

/-- Signed integer encoded by a natural magnitude and normalized zero. -/
inductive SZ where
  | zero : SZ
  | pos (n : Nat) : SZ
  | neg (n : Nat) : SZ

namespace SZ

@[inline] def ofNat (n : Nat) : SZ :=
  Nat.casesOn n .zero (fun m => .pos (Nat.succ m))

/-- Represent the negative of a natural number with normalized zero. -/
@[inline] def negOfNat (n : Nat) : SZ :=
  Nat.casesOn n .zero (fun m => .neg (Nat.succ m))

/-- Change the sign, leaving zero at zero. -/
@[inline] def flip : SZ → SZ
  | .zero => .zero
  | .pos n => .neg n
  | .neg n => .pos n

/-- Add signed magnitudes with subtraction in the opposite-sign case. -/
@[inline] def add : SZ → SZ → SZ
  | .zero, b => b
  | a, .zero => a
  | .pos x, .pos y => .pos (Nat.add x y)
  | .neg x, .neg y => .neg (Nat.add x y)
  | .pos x, .neg y => Bool.casesOn (Nat.ble x y) (.pos (Nat.sub x y)) (negOfNat (Nat.sub y x))
  | .neg x, .pos y => Bool.casesOn (Nat.ble y x) (.pos (Nat.sub y x)) (negOfNat (Nat.sub x y))

/-- Subtract signed magnitudes, retaining the sign of the difference. -/
@[inline] def sub (a b : SZ) : SZ := add a b.flip

/-- Multiply magnitudes and combine their signs. -/
@[inline] def mul : SZ → SZ → SZ
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos x, .pos y => .pos (Nat.mul x y)
  | .neg x, .neg y => .pos (Nat.mul x y)
  | .pos x, .neg y => .neg (Nat.mul x y)
  | .neg x, .pos y => .neg (Nat.mul x y)

/-- Multiply a signed magnitude by the supplied nonnegative factor. -/
@[inline] def mulPosNat (k : Nat) : SZ → SZ
  | .zero => .zero
  | .pos x => .pos (Nat.mul k x)
  | .neg x => .neg (Nat.mul k x)

/-- Test positivity of the represented signed integer. -/
@[inline] def posB : SZ → Bool
  | .pos n => Nat.ble 1 n
  | _ => false

/-- Check whether the signed magnitude represents zero. -/
@[inline] def isZero : SZ → Bool
  | .zero => true
  | _ => false

end SZ

/-- Exact rational encoded by sign, natural magnitude and denominator. -/
inductive NRat where
  | zero : NRat
  | pos (n d : Nat) : NRat
  | neg (n d : Nat) : NRat

namespace NRat

/-- Normalize a nonnegative rational numerator and its denominator. -/
@[inline] def normPos (n d : Nat) : NRat :=
  let g := Nat.gcd n d
  Bool.casesOn (Nat.ble g 1) (.pos (Nat.div n g) (Nat.div d g)) (.pos n d)

/-- Normalize a negative rational stored by numerator magnitude and denominator. -/
@[inline] def normNeg (n d : Nat) : NRat :=
  let g := Nat.gcd n d
  Bool.casesOn (Nat.ble g 1) (.neg (Nat.div n g) (Nat.div d g)) (.neg n d)

/-- Convert the encoded rational to the reduced rational representation. -/
@[inline] def ofQR (q : QR) : NRat :=
  let d := Nat.succ q.d
  Int.casesOn q.n
    (fun k => Nat.casesOn k .zero (fun m => normPos (Nat.succ m) d))
    (fun m => normNeg (Nat.succ m) d)

/-- Negate the encoded rational number. -/
@[inline] def flip : NRat → NRat
  | .zero => .zero
  | .pos n d => .neg n d
  | .neg n d => .pos n d

/-- Check whether the rational numerator is zero. -/
@[inline] def isZero : NRat → Bool
  | .zero => true
  | _ => false

/-- Read the positive denominator, using one for zero. -/
@[inline] def den : NRat → Nat
  | .zero => 1
  | .pos _ d => d
  | .neg _ d => d

/-- Read the numerator in the signed-magnitude representation. -/
@[inline] def numSZ : NRat → SZ
  | .zero => .zero
  | .pos n _ => .pos n
  | .neg n _ => .neg n

/-- Add the rationals with a common denominator and reduce the result. -/
def add (a b : NRat) : NRat :=
  match a with
  | .zero => b
  | .pos na da =>
    match b with
    | .zero => a
    | .pos nb db =>
      Bool.casesOn (Nat.beq da db)
        (.pos (Nat.add (Nat.mul na db) (Nat.mul nb da)) (Nat.mul da db))
        (.pos (Nat.add na nb) da)
    | .neg nb db =>
      Bool.casesOn (Nat.beq da db)
        (let p := Nat.mul na db; let q := Nat.mul nb da; let d := Nat.mul da db
         Bool.casesOn (Nat.ble p q) (.pos (Nat.sub p q) d)
           (Nat.casesOn (Nat.sub q p) .zero (fun m => .neg (Nat.succ m) d)))
        (Bool.casesOn (Nat.ble na nb) (.pos (Nat.sub na nb) da)
           (Nat.casesOn (Nat.sub nb na) .zero (fun m => .neg (Nat.succ m) da)))
  | .neg na da =>
    match b with
    | .zero => a
    | .neg nb db =>
      Bool.casesOn (Nat.beq da db)
        (.neg (Nat.add (Nat.mul na db) (Nat.mul nb da)) (Nat.mul da db))
        (.neg (Nat.add na nb) da)
    | .pos nb db =>
      Bool.casesOn (Nat.beq da db)
        (let p := Nat.mul nb da; let q := Nat.mul na db; let d := Nat.mul da db
         Bool.casesOn (Nat.ble p q) (.pos (Nat.sub p q) d)
           (Nat.casesOn (Nat.sub q p) .zero (fun m => .neg (Nat.succ m) d)))
        (Bool.casesOn (Nat.ble nb na) (.pos (Nat.sub nb na) da)
           (Nat.casesOn (Nat.sub na nb) .zero (fun m => .neg (Nat.succ m) da)))

/-- Subtract the rationals with a common denominator and reduce the result. -/
@[inline] def sub (a b : NRat) : NRat := add a b.flip

/-- Multiply numerators and denominators and normalize the rational product. -/
def mul (a b : NRat) : NRat :=
  match a with
  | .zero => .zero
  | .pos na da =>
    match b with
    | .zero => .zero
    | .pos nb db => .pos (Nat.mul na nb) (Nat.mul da db)
    | .neg nb db => .neg (Nat.mul na nb) (Nat.mul da db)
  | .neg na da =>
    match b with
    | .zero => .zero
    | .pos nb db => .neg (Nat.mul na nb) (Nat.mul da db)
    | .neg nb db => .pos (Nat.mul na nb) (Nat.mul da db)

/-- Divide the rationals, sending division by zero to zero. -/
def div (a b : NRat) : NRat :=
  match a with
  | .zero => .zero
  | .pos na da =>
    match b with
    | .zero => .zero
    | .pos nb db => .pos (Nat.mul na db) (Nat.mul da nb)
    | .neg nb db => .neg (Nat.mul na db) (Nat.mul da nb)
  | .neg na da =>
    match b with
    | .zero => .zero
    | .pos nb db => .neg (Nat.mul na db) (Nat.mul da nb)
    | .neg nb db => .pos (Nat.mul na db) (Nat.mul da nb)

/-- Compare two rationals by their cross products. -/
@[inline] def leB (a b : NRat) : Bool :=
  match a with
  | .zero =>
    match b with
    | .neg _ _ => false
    | _ => true
  | .pos na da =>
    match b with
    | .pos nb db => Nat.ble (Nat.mul na db) (Nat.mul nb da)
    | _ => false
  | .neg na da =>
    match b with
    | .neg nb db => Nat.ble (Nat.mul nb da) (Nat.mul na db)
    | _ => true

/-- Check equality of the represented rationals by their cross products. -/
@[inline] def eqB (a b : NRat) : Bool :=
  match a with
  | .zero => isZero b
  | .pos na da =>
    match b with
    | .pos nb db => Nat.beq (Nat.mul na db) (Nat.mul nb da)
    | _ => false
  | .neg na da =>
    match b with
    | .neg nb db => Nat.beq (Nat.mul na db) (Nat.mul nb da)
    | _ => false

end NRat

/-- Linear interpolation of two rational values using encoded rational weights. -/
@[inline] def mixK (s t : NRat) (a b : QR) : NRat :=
  NRat.add (NRat.mul s (NRat.ofQR a)) (NRat.mul t (NRat.ofQR b))

/-- Signed numerators and a common denominator for two rational inputs. -/
def common2Z (a b : NRat) : SZ × SZ × Nat :=
  match a with
  | .zero => (.zero, b.numSZ, b.den)
  | .pos na da =>
    match b with
    | .zero => (.pos na, .zero, da)
    | .pos nb db =>
      Bool.casesOn (Nat.beq da db)
        (.pos (Nat.mul na db), .pos (Nat.mul nb da), Nat.mul da db)
        (.pos na, .pos nb, da)
    | .neg nb db =>
      Bool.casesOn (Nat.beq da db)
        (.pos (Nat.mul na db), .neg (Nat.mul nb da), Nat.mul da db)
        (.pos na, .neg nb, da)
  | .neg na da =>
    match b with
    | .zero => (.neg na, .zero, da)
    | .pos nb db =>
      Bool.casesOn (Nat.beq da db)
        (.neg (Nat.mul na db), .pos (Nat.mul nb da), Nat.mul da db)
        (.neg na, .pos nb, da)
    | .neg nb db =>
      Bool.casesOn (Nat.beq da db)
        (.neg (Nat.mul na db), .neg (Nat.mul nb da), Nat.mul da db)
        (.neg na, .neg nb, da)

/-- Signed numerators and a common denominator for four rational inputs. -/
def common4Z (a0 a1 a2 a3 : NRat) : SZ × SZ × SZ × SZ × Nat :=
  let (x0, x1, d01) := common2Z a0 a1
  let (x2, x3, d23) := common2Z a2 a3
  Bool.casesOn (Nat.beq d01 d23)
    (x0.mulPosNat d23, x1.mulPosNat d23, x2.mulPosNat d01, x3.mulPosNat d01, Nat.mul d01 d23)
    (x0, x1, x2, x3, d01)

/-- Signed numerators and a common denominator for six rational inputs. -/
def common6Z (a0 a1 a2 a3 a4 a5 : NRat) : SZ × SZ × SZ × SZ × SZ × SZ × Nat :=
  let (x0, x1, d01) := common2Z a0 a1
  let (x2, x3, d23) := common2Z a2 a3
  let (x4, x5, d45) := common2Z a4 a5
  let (y0, y1, y2, y3, d03) : SZ × SZ × SZ × SZ × Nat :=
    Bool.casesOn (Nat.beq d01 d23)
      (x0.mulPosNat d23, x1.mulPosNat d23, x2.mulPosNat d01, x3.mulPosNat d01, Nat.mul d01 d23)
      (x0, x1, x2, x3, d01)
  Bool.casesOn (Nat.beq d03 d45)
    (y0.mulPosNat d45, y1.mulPosNat d45, y2.mulPosNat d45, y3.mulPosNat d45,
     x4.mulPosNat d03, x5.mulPosNat d03, Nat.mul d03 d45)
    (y0, y1, y2, y3, x4, x5, d03)

/-- Translate the degree-3 polynomial to the left endpoint of the interval. -/
def shiftPoly3Z (a0 a1 a2 a3 r0 r1 : SZ) (Dr : Nat) : SZ × SZ × SZ × SZ :=
  let Dr2 := Nat.mul Dr Dr
  let Dr3 := Nat.mul Dr2 Dr
  let r0_2 := r0.mul r0
  let r0_3 := r0_2.mul r0
  let r1_2 := r1.mul r1
  let r1_3 := r1_2.mul r1
  let c0 := (a0.mulPosNat Dr3).add
    (((a1.mul r0).mulPosNat Dr2).add
      (((a2.mul r0_2).mulPosNat Dr).add (a3.mul r0_3)))
  let c1 := r1.mul
    ((a1.mulPosNat Dr2).add
      (((a2.mul r0).mulPosNat (Nat.mul 2 Dr)).add ((a3.mul r0_2).mulPosNat 3)))
  let c2 := r1_2.mul ((a2.mulPosNat Dr).add ((a3.mul r0).mulPosNat 3))
  let c3 := r1_3.mul a3
  (c0, c1, c2, c3)

/-- Convert degree-3 power coefficients to scaled Bernstein coefficients. -/
def p2b3Z (c0 c1 c2 c3 : SZ) : SZ × SZ × SZ × SZ :=
  let b0 := c0.mulPosNat 3
  let b1 := b0.add c1
  let b2 := b0.add ((c1.mulPosNat 2).add c2)
  let b3 := (c0.add (c1.add (c2.add c3))).mulPosNat 3
  (b0, b1, b2, b3)

/-- Check positivity of all the degree-3 Bernstein coefficients. -/
def allPosP2B3Z (c0 c1 c2 c3 : SZ) : Bool :=
  c0.posB &&
  ((c0.mulPosNat 3).add c1).posB &&
  ((c0.mulPosNat 3).add ((c1.mulPosNat 2).add c2)).posB &&
  (c0.add (c1.add (c2.add c3))).posB

/-- Translate the degree-5 polynomial to the left endpoint of the interval. -/
def shiftPoly5Z (a0 a1 a2 a3 a4 a5 r0 r1 : SZ) (Dr : Nat) :
    SZ × SZ × SZ × SZ × SZ × SZ :=
  let Dr2 := Nat.mul Dr Dr
  let Dr3 := Nat.mul Dr2 Dr
  let Dr4 := Nat.mul Dr3 Dr
  let Dr5 := Nat.mul Dr4 Dr
  let r0_2 := r0.mul r0
  let r0_3 := r0_2.mul r0
  let r0_4 := r0_3.mul r0
  let r0_5 := r0_4.mul r0
  let r1_2 := r1.mul r1
  let r1_3 := r1_2.mul r1
  let r1_4 := r1_3.mul r1
  let r1_5 := r1_4.mul r1
  let c0 := (a0.mulPosNat Dr5).add
    (((a1.mul r0).mulPosNat Dr4).add
      (((a2.mul r0_2).mulPosNat Dr3).add
        (((a3.mul r0_3).mulPosNat Dr2).add
          (((a4.mul r0_4).mulPosNat Dr).add (a5.mul r0_5)))))
  let c1 := r1.mul
    ((a1.mulPosNat Dr4).add
      (((a2.mul r0).mulPosNat (Nat.mul 2 Dr3)).add
        (((a3.mul r0_2).mulPosNat (Nat.mul 3 Dr2)).add
          (((a4.mul r0_3).mulPosNat (Nat.mul 4 Dr)).add ((a5.mul r0_4).mulPosNat 5)))))
  let c2 := r1_2.mul
    ((a2.mulPosNat Dr3).add
      (((a3.mul r0).mulPosNat (Nat.mul 3 Dr2)).add
        (((a4.mul r0_2).mulPosNat (Nat.mul 6 Dr)).add ((a5.mul r0_3).mulPosNat 10))))
  let c3 := r1_3.mul
    ((a3.mulPosNat Dr2).add
      (((a4.mul r0).mulPosNat (Nat.mul 4 Dr)).add ((a5.mul r0_2).mulPosNat 10)))
  let c4 := r1_4.mul ((a4.mulPosNat Dr).add ((a5.mul r0).mulPosNat 5))
  let c5 := r1_5.mul a5
  (c0, c1, c2, c3, c4, c5)

/-- Convert degree-5 power coefficients to scaled Bernstein coefficients. -/
def p2b5Z (c0 c1 c2 c3 c4 c5 : SZ) : SZ × SZ × SZ × SZ × SZ × SZ :=
  let c0_10 := c0.mulPosNat 10
  let c0_5 := c0.mulPosNat 5
  let b0 := c0_10
  let b1 := c0_10.add (c1.mulPosNat 2)
  let b2 := c0_10.add ((c1.mulPosNat 4).add c2)
  let b3 := c0_10.add ((c1.mulPosNat 6).add ((c2.mulPosNat 3).add c3))
  let b4 := (c0_5.add ((c1.mulPosNat 4).add ((c2.mulPosNat 3).add ((c3.mulPosNat 2).add c4)))).mulPosNat 2
  let b5 := (c0.add (c1.add (c2.add (c3.add (c4.add c5))))).mulPosNat 10
  (b0, b1, b2, b3, b4, b5)

/-- Check positivity of all the degree-5 Bernstein coefficients. -/
def allPosP2B5Z (c0 c1 c2 c3 c4 c5 : SZ) : Bool :=
  let c0_5 := c0.mulPosNat 5
  let c0_10 := c0.mulPosNat 10
  c0.posB &&
  (c0_5.add c1).posB &&
  (c0_10.add ((c1.mulPosNat 4).add c2)).posB &&
  (c0_10.add ((c1.mulPosNat 6).add ((c2.mulPosNat 3).add c3))).posB &&
  (c0_5.add ((c1.mulPosNat 4).add ((c2.mulPosNat 3).add ((c3.mulPosNat 2).add c4)))).posB &&
  (c0.add (c1.add (c2.add (c3.add (c4.add c5))))).posB

/-- Sum of the fixed edge lengths at each of the seven wing corners. -/
def wSumK : Fin 7 → NRat
  | ⟨0, _⟩ => .pos 8 1
  | ⟨1, _⟩ => .pos 52897 6250
  | ⟨2, _⟩ => .pos 27897 3125
  | ⟨3, _⟩ => .pos 27897 3125
  | ⟨4, _⟩ => .pos 27897 3125
  | ⟨5, _⟩ => .pos 58691 6250
  | ⟨6, _⟩ => .pos 30794 3125

/-- Bivariate polynomial with exact signed rational coefficients. -/
structure PolyNRat where
  /-- Coefficient of the centered monomial of bidegree (0, 0). -/
  c00 : NRat
  /-- Coefficient of the centered monomial of bidegree (1, 0). -/
  c10 : NRat
  /-- Coefficient of the centered monomial of bidegree (0, 1). -/
  c01 : NRat
  /-- Coefficient of the centered monomial of bidegree (2, 0). -/
  c20 : NRat
  /-- Coefficient of the centered monomial of bidegree (1, 1). -/
  c11 : NRat
  /-- Coefficient of the centered monomial of bidegree (0, 2). -/
  c02 : NRat
  /-- Coefficient of the centered monomial of bidegree (3, 0). -/
  c30 : NRat
  /-- Coefficient of the centered monomial of bidegree (2, 1). -/
  c21 : NRat
  /-- Coefficient of the centered monomial of bidegree (1, 2). -/
  c12 : NRat
  /-- Coefficient of the centered monomial of bidegree (0, 3). -/
  c03 : NRat
  /-- Coefficient of the centered monomial of bidegree (4, 0). -/
  c40 : NRat
  /-- Coefficient of the centered monomial of bidegree (3, 1). -/
  c31 : NRat
  /-- Coefficient of the centered monomial of bidegree (2, 2). -/
  c22 : NRat
  /-- Coefficient of the centered monomial of bidegree (1, 3). -/
  c13 : NRat
  /-- Coefficient of the centered monomial of bidegree (0, 4). -/
  c04 : NRat
  /-- Coefficient of the centered monomial of bidegree (5, 0). -/
  c50 : NRat
  /-- Coefficient of the centered monomial of bidegree (4, 1). -/
  c41 : NRat
  /-- Coefficient of the centered monomial of bidegree (3, 2). -/
  c32 : NRat
  /-- Coefficient of the centered monomial of bidegree (2, 3). -/
  c23 : NRat
  /-- Coefficient of the centered monomial of bidegree (1, 4). -/
  c14 : NRat
  /-- Coefficient of the centered monomial of bidegree (0, 5). -/
  c05 : NRat

/-- Build the rational polynomial for the selected corner inequality. -/
def mkCornerPoly (s t : NRat) (pLo pHi : Poly2D) (hasBump : Bool)
    (rA rBb wsum rC : NRat) : PolyNRat :=
  let m1 := NRat.ofQR pLo.m1
  let m4 := NRat.ofQR pLo.m4
  let c00b := NRat.add (mixK s t pLo.c00 pHi.c00)
                (NRat.add (NRat.mul rA m1) (NRat.add (NRat.mul rBb wsum) rC))
  let c10b := NRat.add (mixK s t pLo.c10 pHi.c10) rA
  let c01b := mixK s t pLo.c01 pHi.c01
  let c20b := mixK s t pLo.c20 pHi.c20
  let c02b := mixK s t pLo.c02 pHi.c02
  let c11 := mixK s t pLo.c11 pHi.c11
  let c30 := mixK s t pLo.c30 pHi.c30
  let c21 := mixK s t pLo.c21 pHi.c21
  let c12 := mixK s t pLo.c12 pHi.c12
  let c03 := mixK s t pLo.c03 pHi.c03
  let c40 := mixK s t pLo.c40 pHi.c40
  let c31 := mixK s t pLo.c31 pHi.c31
  let c22 := mixK s t pLo.c22 pHi.c22
  let c13 := mixK s t pLo.c13 pHi.c13
  let c04 := mixK s t pLo.c04 pHi.c04
  let c50 := mixK s t pLo.c50 pHi.c50
  let c41 := mixK s t pLo.c41 pHi.c41
  let c32 := mixK s t pLo.c32 pHi.c32
  let c23 := mixK s t pLo.c23 pHi.c23
  let c14 := mixK s t pLo.c14 pHi.c14
  let c05 := mixK s t pLo.c05 pHi.c05
  Bool.casesOn hasBump
    ⟨c00b, c10b, c01b, c20b, c11, c02b, c30, c21, c12, c03, c40, c31, c22, c13, c04, c50, c41, c32, c23, c14, c05⟩
    (let a1b := NRat.sub (NRat.mul m1 (.pos 1 2)) (.pos 63 50)
     let a4b := NRat.sub (NRat.mul m4 (.pos 1 2)) (.pos 63 50)
     let d00 := NRat.mul (.pos 125000 106929) (NRat.sub (NRat.mul a4b a4b) (NRat.mul a1b a1b))
     let d10 := NRat.mul (.pos 125000 106929) a1b.flip
     let d01 := NRat.mul (.pos 125000 106929) a4b
     ⟨NRat.add c00b d00, NRat.add c10b d10, NRat.add c01b d01,
      NRat.add c20b (.neg 31250 106929), c11, NRat.add c02b (.pos 31250 106929),
      c30, c21, c12, c03, c40, c31, c22, c13, c04, c50, c41, c32, c23, c14, c05⟩)

/-- Check a corner polynomial using exact Bernstein arithmetic. -/
def checkCornerK (s t : NRat) (pLo pHi : Poly2D) (hasBump : Bool)
    (rA rBb wsum rC ra1 rb1 ra4 rb4 : NRat) : Bool :=
  let m1 := NRat.ofQR pLo.m1
  let m4 := NRat.ofQR pLo.m4
  Bool.casesOn (NRat.eqB m1 (NRat.ofQR pHi.m1) && NRat.eqB m4 (NRat.ofQR pHi.m4)) false (
    let cp := mkCornerPoly s t pLo pHi hasBump rA rBb wsum rC
    let (r10, r11, d1) := common2Z (NRat.sub ra1 m1) (NRat.sub rb1 ra1)
    let (r40, r41, d4) := common2Z (NRat.sub ra4 m4) (NRat.sub rb4 ra4)
    let isDeg3 :=
      cp.c40.isZero && cp.c31.isZero && cp.c22.isZero && cp.c13.isZero && cp.c04.isZero &&
      cp.c50.isZero && cp.c41.isZero && cp.c32.isZero && cp.c23.isZero && cp.c14.isZero && cp.c05.isZero
    Bool.casesOn isDeg3
      (let (a00, a01, a02, a03, a04, a05, d0) := common6Z cp.c00 cp.c01 cp.c02 cp.c03 cp.c04 cp.c05
       let (a10, a11, a12, a13, a14, _, d1r) := common6Z cp.c10 cp.c11 cp.c12 cp.c13 cp.c14 .zero
       let (a20, a21, a22, a23, d2r) := common4Z cp.c20 cp.c21 cp.c22 cp.c23
       let (a30, a31, a32, _, d3r) := common4Z cp.c30 cp.c31 cp.c32 .zero
       let (a40, a41, _, _, d4r) := common4Z cp.c40 cp.c41 .zero .zero
       let (a50, _, d5r) := common2Z cp.c50 .zero
       let (q00, q01, q02, q03, q04, q05) := shiftPoly5Z a00 a01 a02 a03 a04 a05 r40 r41 d4
       let (b00, b01, b02, b03, b04, b05) := p2b5Z q00 q01 q02 q03 q04 q05
       let (q10, q11, q12, q13, q14, q15) := shiftPoly5Z a10 a11 a12 a13 a14 .zero r40 r41 d4
       let (b10, b11, b12, b13, b14, b15) := p2b5Z q10 q11 q12 q13 q14 q15
       let (q20, q21, q22, q23, q24, q25) := shiftPoly5Z a20 a21 a22 a23 .zero .zero r40 r41 d4
       let (b20, b21, b22, b23, b24, b25) := p2b5Z q20 q21 q22 q23 q24 q25
       let (q30, q31, q32, q33, q34, q35) := shiftPoly5Z a30 a31 a32 .zero .zero .zero r40 r41 d4
       let (b30, b31, b32, b33, b34, b35) := p2b5Z q30 q31 q32 q33 q34 q35
       let (q40, q41, q42, q43, q44, q45) := shiftPoly5Z a40 a41 .zero .zero .zero .zero r40 r41 d4
       let (b40, b41, b42, b43, b44, b45) := p2b5Z q40 q41 q42 q43 q44 q45
       let (q50, q51, q52, q53, q54, q55) := shiftPoly5Z a50 .zero .zero .zero .zero .zero r40 r41 d4
       let (b50, b51, b52, b53, b54, b55) := p2b5Z q50 q51 q52 q53 q54 q55
       let k01 := Nat.mul d0 d1r
       let k23 := Nat.mul d2r d3r
       let k45 := Nat.mul d4r d5r
       let k0 := Nat.mul (Nat.mul d1r k23) k45
       let k1 := Nat.mul (Nat.mul d0 k23) k45
       let k2 := Nat.mul (Nat.mul k01 d3r) k45
       let k3 := Nat.mul (Nat.mul k01 d2r) k45
       let k4 := Nat.mul (Nat.mul k01 k23) d5r
       let k5 := Nat.mul (Nat.mul k01 k23) d4r
       let chkCol := fun (v0 v1 v2 v3 v4 v5 : SZ) =>
         let (u0, u1, u2, u3, u4, u5) :=
           shiftPoly5Z (v0.mulPosNat k0) (v1.mulPosNat k1) (v2.mulPosNat k2)
                       (v3.mulPosNat k3) (v4.mulPosNat k4) (v5.mulPosNat k5) r10 r11 d1
         allPosP2B5Z u0 u1 u2 u3 u4 u5
       chkCol b00 b10 b20 b30 b40 b50 &&
       chkCol b01 b11 b21 b31 b41 b51 &&
       chkCol b02 b12 b22 b32 b42 b52 &&
       chkCol b03 b13 b23 b33 b43 b53 &&
       chkCol b04 b14 b24 b34 b44 b54 &&
       chkCol b05 b15 b25 b35 b45 b55)
      (let (a00, a01, a02, a03, d0) := common4Z cp.c00 cp.c01 cp.c02 cp.c03
       let (a10, a11, a12, _, d1r) := common4Z cp.c10 cp.c11 cp.c12 .zero
       let (a20, a21, d2r) := common2Z cp.c20 cp.c21
       let (a30, _, d3r) := common2Z cp.c30 .zero
       let (q00, q01, q02, q03) := shiftPoly3Z a00 a01 a02 a03 r40 r41 d4
       let (b00, b01, b02, b03) := p2b3Z q00 q01 q02 q03
       let (q10, q11, q12, q13) := shiftPoly3Z a10 a11 a12 .zero r40 r41 d4
       let (b10, b11, b12, b13) := p2b3Z q10 q11 q12 q13
       let (q20, q21, q22, q23) := shiftPoly3Z a20 a21 .zero .zero r40 r41 d4
       let (b20, b21, b22, b23) := p2b3Z q20 q21 q22 q23
       let (q30, q31, q32, q33) := shiftPoly3Z a30 .zero .zero .zero r40 r41 d4
       let (b30, b31, b32, b33) := p2b3Z q30 q31 q32 q33
       let k01 := Nat.mul d0 d1r
       let k23 := Nat.mul d2r d3r
       let k0 := Nat.mul d1r k23
       let k1 := Nat.mul d0 k23
       let k2 := Nat.mul k01 d3r
       let k3 := Nat.mul k01 d2r
       let chkCol := fun (v0 v1 v2 v3 : SZ) =>
         let (u0, u1, u2, u3) :=
           shiftPoly3Z (v0.mulPosNat k0) (v1.mulPosNat k1) (v2.mulPosNat k2) (v3.mulPosNat k3) r10 r11 d1
         allPosP2B3Z u0 u1 u2 u3
       chkCol b00 b10 b20 b30 &&
       chkCol b01 b11 b21 b31 &&
       chkCol b02 b12 b22 b32 &&
       chkCol b03 b13 b23 b33))

/-- Check the corner certificate for each of the seven designated slice vertices. -/
def checkSlice7CornersK (cdLo cdHi : QR)
    (pLo pHi : Fin 7 → Poly2D)
    (hasBump : Bool) (cB cA cBb cC a1 b1 a4 b4 : QR) : Bool :=
  let rLo := NRat.ofQR cdLo
  let rHi := NRat.ofQR cdHi
  let rB  := NRat.ofQR cB
  (NRat.leB rLo rB && NRat.leB rB rHi) && (
    let rA  := NRat.ofQR cA
    let rBb := NRat.ofQR cBb
    let rC  := NRat.ofQR cC
    let ra1 := NRat.ofQR a1; let rb1 := NRat.ofQR b1
    let ra4 := NRat.ofQR a4; let rb4 := NRat.ofQR b4
    let t := Bool.casesOn (NRat.eqB rLo rHi) (NRat.div (NRat.sub rB rLo) (NRat.sub rHi rLo)) .zero
    let s := NRat.sub (.pos 1 1) t
    checkCornerK s t (pLo 0) (pHi 0) hasBump rA rBb (wSumK 0) rC ra1 rb1 ra4 rb4 &&
    checkCornerK s t (pLo 1) (pHi 1) hasBump rA rBb (wSumK 1) rC ra1 rb1 ra4 rb4 &&
    checkCornerK s t (pLo 2) (pHi 2) hasBump rA rBb (wSumK 2) rC ra1 rb1 ra4 rb4 &&
    checkCornerK s t (pLo 3) (pHi 3) hasBump rA rBb (wSumK 3) rC ra1 rb1 ra4 rb4 &&
    checkCornerK s t (pLo 4) (pHi 4) hasBump rA rBb (wSumK 4) rC ra1 rb1 ra4 rb4 &&
    checkCornerK s t (pLo 5) (pHi 5) hasBump rA rBb (wSumK 5) rC ra1 rb1 ra4 rb4 &&
    checkCornerK s t (pLo 6) (pHi 6) hasBump rA rBb (wSumK 6) rC ra1 rb1 ra4 rb4)

/-- Check ONE slice `(hasBump, cB, cA, cBb, cC, [a1,b1] x [a4,b4])` against a 7-corner master
pair `(pLo, pHi)` on `[cdLo, cdHi]`. -/
def checkSlice7Corners (cdLo cdHi : QR)
    (pLo pHi : Fin 7 → Poly2D)
    (hasBump : Bool) (cB cA cBb cC a1 b1 a4 b4 : QR) : Bool :=
  checkSlice7CornersK cdLo cdHi pLo pHi hasBump cB cA cBb cC a1 b1 a4 b4

end Kepler.Nli.OxCompact.Masters

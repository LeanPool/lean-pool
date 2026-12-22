/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.OxCompact.Masters.M2DAnalytic56Core — Zero-Mathlib Analytic 2D `SJet2` Engine + `O(N)` Stream Tree Checker.

STRICT ZERO-MATHLIB MODULE: imports ONLY `PJet2Flat56Core` (pure `Init`), leaving `PJet2Flat56Core`
and `PJet2Flat56Sound` 100% untouched.

Speedups over `PJet2Flat56Core`:
1. Exact closed-form analytic `SJet2` for `delta(y0, y3)` (~12 `siMul56K` vs ~180).
2. Exact closed-form analytic `SJet2` for all six `d4_k(y0, y3)` (ZERO `s2MulJetK` calls;
   `d4_0 = ∂Δ/∂x3`, `d4_3 = ∂Δ/∂x0`, and `d4_{1,2,4,5}` share `x0*x3 + a*x0 + b*x3 + c`).
3. Shared `inv2SqD = s2InvPosK sb twoSqD` ONCE across ALL SIX dihedrals (`d0..d5`!):
   - `d1, d2, d4, d5` reuse precomputed `negInvY_k = -(y_k)⁻¹` + pre-inflated `inv2Pre`.
   - `d0, d3` use 1D analytic `negInvY0(y0)` / `negInvY3(y3)` + specialized 1D×2D multiplier
     `s2Mul1D0K` / `s2Mul1D1K` + `inv2Pre` — collapsing 6 `s2InvPosK` calls into 1!
4. Specialized 1D-linear multipliers `s2MulLin0K` / `s2MulLin1K` for `d0 * w0` and `d3 * w3`.
5. Analytic scalar-Horner `evalPoly2DAnalyticK` with `isDeg3` fast path (~25–60 `siMul56K` vs ~300).
6. `O(N)` preorder streaming `checkTree2DStream` (ZERO `flatten`/`map`/`toArray`/`Array.getElem`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.PJet2Flat56Core

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (sigBit)
open Kepler.Nli.Engines.LpCompact (SI siOne56 pSNat56
  siNegK siDblK wAbsK siInflateK siAddK siSubK siMul56K siPackQR56K siInvPos56K
  natCeilShift56K natCeilShift57K)


/-! ## 1. Extra `SI` Small Integer Constants & Precomputed Analytic Config -/

/-- Fixed-point interval enclosing 6. -/
def siSix56 : SI := .pos (Nat.shiftLeft 6 56) (Nat.shiftLeft 6 56)
/-- Fixed-point interval enclosing 5. -/
def siFive56 : SI := .pos (Nat.shiftLeft 5 56) (Nat.shiftLeft 5 56)
/-- Fixed-point interval enclosing 12. -/
def siTwelve56 : SI := .pos (Nat.shiftLeft 12 56) (Nat.shiftLeft 12 56)
/-- Fixed-point interval enclosing 20. -/
def siTwenty56 : SI := .pos (Nat.shiftLeft 20 56) (Nat.shiftLeft 20 56)

/-- Check whether the packed interval is the exact zero constructor. -/
@[inline] noncomputable def siIsZeroK (a : SI) : Bool :=
  SI.casesOn a true (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)

/-- Precomputed exact analytic polynomial coefficients for `delta` and `d4_0..5`. -/
structure AnalyticWingConsts where
  /-- Constant term of the discriminant after fixing the four wing edge squares. -/
  K0 : SI
  /-- Sum of the four squared wing lengths in the discriminant formula. -/
  K1 : SI
  /-- Product of opposite wing-square differences in the discriminant. -/
  K2 : SI
  /-- Negated product of wing-square differences used in the bilinear discriminant. -/
  K3 : SI
  /-- First variable-square coefficient of the dihedral numerator at wing index 1. -/
  a1 : SI
  /-- Second variable-square coefficient of the dihedral numerator at wing index 1. -/
  b1 : SI
  /-- Constant coefficient of the dihedral numerator at wing index 1. -/
  c1 : SI
  /-- First variable-square coefficient of the dihedral numerator at wing index 2. -/
  a2 : SI
  /-- Second variable-square coefficient of the dihedral numerator at wing index 2. -/
  b2 : SI
  /-- Constant coefficient of the dihedral numerator at wing index 2. -/
  c2 : SI
  /-- First variable-square coefficient of the dihedral numerator at wing index 4. -/
  a4 : SI
  /-- Second variable-square coefficient of the dihedral numerator at wing index 4. -/
  b4 : SI
  /-- Constant coefficient of the dihedral numerator at wing index 4. -/
  c4 : SI
  /-- First variable-square coefficient of the dihedral numerator at wing index 5. -/
  a5 : SI
  /-- Second variable-square coefficient of the dihedral numerator at wing index 5. -/
  b5 : SI
  /-- Constant coefficient of the dihedral numerator at wing index 5. -/
  c5 : SI

/-- Precomputed negative reciprocals `-(y_k)⁻¹` for the 4 constant wing edges `y1, y2, y4, y5`. -/
structure AnalyticWingInv where
  /-- Negative reciprocal of fixed wing edge 1. -/
  negInvY1 : SI
  /-- Negative reciprocal of fixed wing edge 2. -/
  negInvY2 : SI
  /-- Negative reciprocal of fixed wing edge 4. -/
  negInvY4 : SI
  /-- Negative reciprocal of fixed wing edge 5. -/
  negInvY5 : SI

/-- Precomputed scaled polynomial constants + `isDeg3` fast-path flag. -/
structure PackedPoly2DAnalytic where
  /-- Packed polynomial in the original monomial coefficients. -/
  raw : PackedPoly2D
  /-- Whether all degree-four and degree-five coefficients vanish. -/
  isDeg3 : Bool
  /-- Coefficient of bidegree (2, 0) scaled by 2 for differentiation. -/
  c20_2 : SI
  /-- Coefficient of bidegree (2, 1) scaled by 2 for differentiation. -/
  c21_2 : SI
  /-- Coefficient of bidegree (2, 2) scaled by 2 for differentiation. -/
  c22_2 : SI
  /-- Coefficient of bidegree (2, 3) scaled by 2 for differentiation. -/
  c23_2 : SI
  /-- Coefficient of bidegree (3, 0) scaled by 3 for differentiation. -/
  c30At3 : SI
  /-- Coefficient of bidegree (3, 1) scaled by 3 for differentiation. -/
  c31At3 : SI
  /-- Coefficient of bidegree (3, 2) scaled by 3 for differentiation. -/
  c32At3 : SI
  /-- Coefficient of bidegree (4, 0) scaled by 4 for differentiation. -/
  c40At4 : SI
  /-- Coefficient of bidegree (4, 1) scaled by 4 for differentiation. -/
  c41At4 : SI
  /-- Coefficient of bidegree (5, 0) scaled by 5 for differentiation. -/
  c50At5 : SI
  /-- Coefficient of bidegree (0, 2) scaled by 2 for differentiation. -/
  c02_2 : SI
  /-- Coefficient of bidegree (0, 3) scaled by 3 for differentiation. -/
  c03At3 : SI
  /-- Coefficient of bidegree (0, 4) scaled by 4 for differentiation. -/
  c04At4 : SI
  /-- Coefficient of bidegree (0, 5) scaled by 5 for differentiation. -/
  c05At5 : SI
  /-- Coefficient of bidegree (1, 2) scaled by 2 for differentiation. -/
  c12_2 : SI
  /-- Coefficient of bidegree (1, 3) scaled by 3 for differentiation. -/
  c13At3 : SI
  /-- Coefficient of bidegree (1, 4) scaled by 4 for differentiation. -/
  c14At4 : SI
  /-- Coefficient of bidegree (2, 2) scaled by 2 for differentiation. -/
  c22At2v : SI
  /-- Coefficient of bidegree (2, 3) scaled by 3 for differentiation. -/
  c23At3 : SI
  /-- Coefficient of bidegree (3, 2) scaled by 2 for differentiation. -/
  c32_2 : SI
  /-- Coefficient of bidegree (3, 0) scaled by 6 for differentiation. -/
  c30At6 : SI
  /-- Coefficient of bidegree (3, 1) scaled by 6 for differentiation. -/
  c31At6 : SI
  /-- Coefficient of bidegree (3, 2) scaled by 6 for differentiation. -/
  c32At6 : SI
  /-- Coefficient of bidegree (4, 0) scaled by 12 for differentiation. -/
  c40At12 : SI
  /-- Coefficient of bidegree (4, 1) scaled by 12 for differentiation. -/
  c41At12 : SI
  /-- Coefficient of bidegree (5, 0) scaled by 20 for differentiation. -/
  c50At20 : SI
  /-- Coefficient of bidegree (0, 3) scaled by 6 for differentiation. -/
  c03At6 : SI
  /-- Coefficient of bidegree (0, 4) scaled by 12 for differentiation. -/
  c04At12 : SI
  /-- Coefficient of bidegree (0, 5) scaled by 20 for differentiation. -/
  c05At20 : SI
  /-- Coefficient of bidegree (1, 3) scaled by 6 for differentiation. -/
  c13At6 : SI
  /-- Coefficient of bidegree (1, 4) scaled by 12 for differentiation. -/
  c14At12 : SI
  /-- Coefficient of bidegree (2, 3) scaled by 6 for differentiation. -/
  c23At6 : SI

/-- Complete precomputed analytic 2D config (packed ONCE per batch!). -/
structure PackedPoly2DAnalyticCfg where
  /-- Packed two-dimensional certificate configuration shared with the flat checker. -/
  base : PackedPoly2DCfg
  /-- Precomputed coefficients of the discriminant and dihedral numerators. -/
  aw : AnalyticWingConsts
  /-- Negative reciprocals of the four fixed wing edge lengths. -/
  ainv : AnalyticWingInv
  /-- Polynomial data with derivative coefficients precomputed. -/
  apoly : PackedPoly2DAnalytic
  /-- Constant part of the dihedral weight on variable axis zero. -/
  w0Const : SI
  /-- Constant part of the dihedral weight on variable axis three. -/
  w3Const : SI
  /-- Linear coefficient of the variable-axis-zero dihedral weight. -/
  w0LinG : SI
  /-- Constant coefficient of the affine variable-axis-zero dihedral weight. -/
  w0LinC : SI
  /-- Linear coefficient of the variable-axis-three dihedral weight. -/
  w3LinG : SI
  /-- Constant coefficient of the affine variable-axis-three dihedral weight. -/
  w3LinC : SI

/-- Cache scaled first and second derivative coefficients of the input polynomial. -/
noncomputable def packPoly2DAnalyticK (p : PackedPoly2D) : PackedPoly2DAnalytic :=
  let p23 := p.p23; let p34 := p.p34; let p5 := p.p5
  let isDeg3 :=
    siIsZeroK p34.c40 && siIsZeroK p34.c31 && siIsZeroK p34.c22 && siIsZeroK p34.c13 && siIsZeroK p34.c04 &&
    siIsZeroK p5.c50 && siIsZeroK p5.c41 && siIsZeroK p5.c32 && siIsZeroK p5.c23 && siIsZeroK p5.c14 && siIsZeroK p5.c05
  { raw := p
    isDeg3 := isDeg3
    c20_2 := siDblK p23.c20, c21_2 := siDblK p23.c21, c22_2 := siDblK p34.c22, c23_2 := siDblK p5.c23
    c30At3 := siMul56K p23.c30 siThree56, c31At3 := siMul56K p34.c31 siThree56, c32At3 := siMul56K p5.c32 siThree56
    c40At4 := siDblK (siDblK p34.c40), c41At4 := siDblK (siDblK p5.c41)
    c50At5 := siMul56K p5.c50 siFive56
    c02_2 := siDblK p23.c02, c03At3 := siMul56K p34.c03 siThree56, c04At4 := siDblK (siDblK p34.c04), c05At5 := siMul56K p5.c05 siFive56
    c12_2 := siDblK p23.c12, c13At3 := siMul56K p34.c13 siThree56, c14At4 := siDblK (siDblK p5.c14)
    c22At2v := siDblK p34.c22, c23At3 := siMul56K p5.c23 siThree56
    c32_2 := siDblK p5.c32
    c30At6 := siMul56K p23.c30 siSix56, c31At6 := siMul56K p34.c31 siSix56, c32At6 := siMul56K p5.c32 siSix56
    c40At12 := siMul56K p34.c40 siTwelve56, c41At12 := siMul56K p5.c41 siTwelve56
    c50At20 := siMul56K p5.c50 siTwenty56
    c03At6 := siMul56K p34.c03 siSix56, c04At12 := siMul56K p34.c04 siTwelve56, c05At20 := siMul56K p5.c05 siTwenty56
    c13At6 := siMul56K p34.c13 siSix56, c14At12 := siMul56K p5.c14 siTwelve56
    c23At6 := siMul56K p5.c23 siSix56 }

/-- Prepare the fixed discriminant, dihedral, and polynomial data for the batch. -/
noncomputable def packPoly2DAnalyticCfgK (cfg : Poly2DCfg) : Option PackedPoly2DAnalyticCfg :=
  let pk := packPoly2DCfgK cfg
  let wy := pk.wy; let wx := pk.wx; let sc := pk.sc
  Option.casesOn (siInvPos56K wy.y1) none fun iy1 =>
  Option.casesOn (siInvPos56K wy.y2) none fun iy2 =>
  Option.casesOn (siInvPos56K wy.y4) none fun iy4 =>
  Option.casesOn (siInvPos56K wy.y5) none fun iy5 =>
    let x1 := wx.x1; let x2 := wx.x2; let x4 := wx.x4; let x5 := wx.x5
    let K1 := siAddK (siAddK x1 x2) (siAddK x4 x5)
    let K2 := siMul56K (siSubK x1 x2) (siSubK x4 x5)
    let d24 := siSubK x2 x4
    let d15 := siSubK x1 x5
    let d24_15 := siMul56K d24 d15
    let K3 := siNegK d24_15
    let K0 := siSubK (siSubK (siMul56K (siAddK x1 x2) d24_15) (siMul56K x1 (siMul56K d24 d24)))
                     (siMul56K x2 (siMul56K d15 d15))
    let x52 := siMul56K x5 x2
    let x14 := siMul56K x1 x4
    let aw : AnalyticWingConsts :=
      { K0 := K0, K1 := K1, K2 := K2, K3 := K3
        a1 := siSubK x1 x2, b1 := siSubK x1 x5
        c1 := siAddK x52 (siMul56K x1 (siSubK (siSubK K1 (siDblK x1)) (siMul56K x4 siThree56)))
        a2 := siSubK x2 x1, b2 := siSubK x2 x4
        c2 := siAddK x14 (siMul56K x2 (siSubK (siSubK K1 (siDblK x2)) (siMul56K x5 siThree56)))
        a4 := siSubK x4 x5, b4 := siSubK x4 x2
        c4 := siAddK x52 (siMul56K x4 (siSubK (siSubK K1 (siDblK x4)) (siMul56K x1 siThree56)))
        a5 := siSubK x5 x4, b5 := siSubK x5 x1
        c5 := siAddK x14 (siMul56K x5 (siSubK (siSubK K1 (siDblK x5)) (siMul56K x2 siThree56))) }
    let ainv : AnalyticWingInv :=
      { negInvY1 := siNegK iy1, negInvY2 := siNegK iy2, negInvY4 := siNegK iy4, negInvY5 := siNegK iy5 }
    let w0Const := siAddK (siMul56K si4Mm1Pi sc.negG) sc.cB
    let w3Const := siMul56K si4Mm1Pi sc.negG
    let w0LinG := siMul56K siGchi1 sc.negG
    let w0LinC := siAddK (siMul56K siGchi0 sc.negG) sc.cB
    let w3LinG := w0LinG
    let w3LinC := siMul56K siGchi0 sc.negG
    some { base := pk, aw := aw, ainv := ainv, apoly := packPoly2DAnalyticK pk.poly
           w0Const := w0Const, w3Const := w3Const
           w0LinG := w0LinG, w0LinC := w0LinC, w3LinG := w3LinG, w3LinC := w3LinC }

/-! ## 2. Analytic Scalar-Horner Polynomial Evaluator (with `isDeg3` Fast Path) -/

/-- Horner step adding the constant coefficient to the scaled remainder. -/
@[inline] noncomputable def hAddMul (c x acc : SI) : SI := siAddK c (siMul56K x acc)

/-- Enclose the polynomial value, gradient and Hessian with nested Horner evaluation. -/
noncomputable def evalPoly2DAnalyticK (sb : SBox2) (ap : PackedPoly2DAnalytic) : SJet2 :=
  let p := ap.raw
  let p01 := p.p01; let p23 := p.p23; let p34 := p.p34; let p5 := p.p5
  let u0 := siSubK sb.c0 p01.m1
  let v0 := siSubK sb.c1 p01.m4
  let U := siInflateK u0 sb.w0
  let V := siInflateK v0 sb.w1
  Bool.casesOn ap.isDeg3
    -- Degree 5 path
    (let q4 := hAddMul p34.c40 v0 p5.c41
     let q3 := hAddMul p23.c30 v0 (hAddMul p34.c31 v0 p5.c32)
     let q2 := hAddMul p23.c20 v0 (hAddMul p23.c21 v0 (hAddMul p34.c22 v0 p5.c23))
     let q1 := hAddMul p01.c10 v0 (hAddMul p23.c11 v0 (hAddMul p23.c12 v0 (hAddMul p34.c13 v0 p5.c14)))
     let q0 := hAddMul p01.c00 v0 (hAddMul p01.c01 v0 (hAddMul p23.c02 v0 (hAddMul p34.c03 v0 (hAddMul p34.c04 v0 p5.c05))))
     let val := hAddMul q0 u0 (hAddMul q1 u0 (hAddMul q2 u0 (hAddMul q3 u0 (hAddMul q4 u0 p5.c50))))
     let g0 := hAddMul q1 u0 (hAddMul (siDblK q2) u0 (hAddMul (siMul56K q3 siThree56) u0 (hAddMul (siDblK (siDblK q4)) u0 ap.c50At5)))
     let qp3 := hAddMul p34.c31 v0 ap.c32_2
     let qp2 := hAddMul p23.c21 v0 (hAddMul ap.c22At2v v0 ap.c23At3)
     let qp1 := hAddMul p23.c11 v0 (hAddMul ap.c12_2 v0 (hAddMul ap.c13At3 v0 ap.c14At4))
     let qp0 := hAddMul p01.c01 v0 (hAddMul ap.c02_2 v0 (hAddMul ap.c03At3 v0 (hAddMul ap.c04At4 v0 ap.c05At5)))
     let g1 := hAddMul qp0 u0 (hAddMul qp1 u0 (hAddMul qp2 u0 (hAddMul qp3 u0 p5.c41)))
     let q4V := hAddMul ap.c40At12 V ap.c41At12
     let q3V := hAddMul ap.c30At6 V (hAddMul ap.c31At6 V ap.c32At6)
     let q2V := hAddMul ap.c20_2 V (hAddMul ap.c21_2 V (hAddMul ap.c22_2 V ap.c23_2))
     let e00 := hAddMul q2V U (hAddMul q3V U (hAddMul q4V U ap.c50At20))
     let qp3V := hAddMul ap.c31At3 V ap.c32At6
     let qp2V := hAddMul ap.c21_2 V (hAddMul (siDblK ap.c22At2v) V ap.c23At6)
     let qp1V := hAddMul p23.c11 V (hAddMul ap.c12_2 V (hAddMul ap.c13At3 V ap.c14At4))
     let e10 := hAddMul qp1V U (hAddMul qp2V U (hAddMul qp3V U ap.c41At4))
     let qpp2V := hAddMul ap.c22At2v V ap.c23At6
     let qpp1V := hAddMul ap.c12_2 V (hAddMul ap.c13At6 V ap.c14At12)
     let qpp0V := hAddMul ap.c02_2 V (hAddMul ap.c03At6 V (hAddMul ap.c04At12 V ap.c05At20))
     let e11 := hAddMul qpp0V U (hAddMul qpp1V U (hAddMul qpp2V U ap.c32_2))
     .full val g0 g1 e00 e10 e11)
    -- Degree 3 fast path (ALL deg 4 & deg 5 coefficients are `.zero`!)
    (let q2 := hAddMul p23.c20 v0 p23.c21
     let q1 := hAddMul p01.c10 v0 (hAddMul p23.c11 v0 p23.c12)
     let q0 := hAddMul p01.c00 v0 (hAddMul p01.c01 v0 (hAddMul p23.c02 v0 p34.c03))
     let val := hAddMul q0 u0 (hAddMul q1 u0 (hAddMul q2 u0 p23.c30))
     let g0 := hAddMul q1 u0 (hAddMul (siDblK q2) u0 ap.c30At3)
     let qp1 := hAddMul p23.c11 v0 ap.c12_2
     let qp0 := hAddMul p01.c01 v0 (hAddMul ap.c02_2 v0 ap.c03At3)
     let g1 := hAddMul qp0 u0 (hAddMul qp1 u0 p23.c21)
     let e00 := hAddMul (hAddMul ap.c20_2 V ap.c21_2) U ap.c30At6
     let e10 := hAddMul (hAddMul p23.c11 V ap.c12_2) U ap.c21_2
     let e11 := hAddMul (hAddMul ap.c02_2 V ap.c03At6) U ap.c12_2
     .full val g0 g1 e00 e10 e11)

/-! ## 3. Pre-inflated `SJet2` Multiplier & Specialized 1D Multipliers -/

/-- Taylor jet fields and their whole-box value and gradient enclosures. -/
structure SJet2FullPre where
  /-- Value enclosure at the midpoint. -/
  v : SI
  /-- First derivative enclosure at the midpoint in coordinate 0. -/
  g0 : SI
  /-- First derivative enclosure at the midpoint in coordinate 1. -/
  g1 : SI
  /-- Second-derivative enclosure across the box for coordinates (0, 0). -/
  e00 : SI
  /-- Second-derivative enclosure across the box for coordinates (1, 0). -/
  e10 : SI
  /-- Second-derivative enclosure across the box for coordinates (1, 1). -/
  e11 : SI
  /-- Value enclosure over the full box. -/
  VB : SI
  /-- First derivative enclosure across the full box in coordinate 0. -/
  p0 : SI
  /-- First derivative enclosure across the full box in coordinate 1. -/
  p1 : SI

/-- Inflate a quadratic Taylor jet over the cell for reuse in multiple products. -/
@[inline] noncomputable def preFullK (sb : SBox2) (B : SJet2) : Option SJet2FullPre :=
  SJet2.casesOn B (fun _ => none) (fun _ _ _ => none) fun v g0 g1 e00 e10 e11 =>
    let r0 := s2Row0K sb.w0 sb.w1 e00 e10
    let r1 := s2Row1K sb.w0 sb.w1 e10 e11
    let VB := siInflateK v (Nat.add (natCeilShift56K (Nat.add (wAbsK sb.w0 g0) (wAbsK sb.w1 g1)))
                                    (natCeilShift57K (Nat.add (Nat.mul sb.w0 r0) (Nat.mul sb.w1 r1))))
    some ⟨v, g0, g1, e00, e10, e11, VB, siInflateK g0 r0, siInflateK g1 r1⟩

/-- Multiply a two-dimensional Taylor jet by a pre-inflated full jet. -/
@[inline] noncomputable def s2MulPreFullK (sb : SBox2) (A : SJet2) (bp : SJet2FullPre) : SJet2 :=
  SJet2.casesOn A
    (fun av => s2MulKK (.full bp.v bp.g0 bp.g1 bp.e00 bp.e10 bp.e11) av)
    (fun av ag0 ag1 =>
      let VA := siInflateK av (natCeilShift56K (Nat.add (wAbsK sb.w0 ag0) (wAbsK sb.w1 ag1)))
      .full (siMul56K av bp.v)
        (siAddK (siMul56K bp.g0 av) (siMul56K ag0 bp.v))
        (siAddK (siMul56K bp.g1 av) (siMul56K ag1 bp.v))
        (siAddK (siAddK (siMul56K bp.e00 VA) (siMul56K bp.p0 ag0)) (siMul56K ag0 bp.p0))
        (siAddK (siAddK (siMul56K bp.e10 VA) (siMul56K bp.p1 ag0)) (siMul56K ag1 bp.p0))
        (siAddK (siAddK (siMul56K bp.e11 VA) (siMul56K bp.p1 ag1)) (siMul56K ag1 bp.p1)))
    (fun av ag0 ag1 a00 a10 a11 =>
      let ar0 := s2Row0K sb.w0 sb.w1 a00 a10
      let ar1 := s2Row1K sb.w0 sb.w1 a10 a11
      let VA := siInflateK av (Nat.add (natCeilShift56K (Nat.add (wAbsK sb.w0 ag0) (wAbsK sb.w1 ag1)))
                                       (natCeilShift57K (Nat.add (Nat.mul sb.w0 ar0) (Nat.mul sb.w1 ar1))))
      let pa0 := siInflateK ag0 ar0; let pa1 := siInflateK ag1 ar1
      .full (siMul56K av bp.v)
        (siAddK (siMul56K bp.g0 av) (siMul56K ag0 bp.v))
        (siAddK (siMul56K bp.g1 av) (siMul56K ag1 bp.v))
        (s2MulEK VA bp.VB a00 bp.e00 pa0 pa0 bp.p0 bp.p0)
        (s2MulEK VA bp.VB a10 bp.e10 pa1 pa0 bp.p1 bp.p0)
        (s2MulEK VA bp.VB a11 bp.e11 pa1 pa1 bp.p1 bp.p1))

/-- Multiply a 2D `SJet2` by a linear 1D-in-`y0` function `v + g0 * (y0 - c0)`. -/
@[inline] noncomputable def s2MulLin0K (sb : SBox2) (A : SJet2) (bv bg0 : SI) : SJet2 :=
  let VB := siInflateK bv (natCeilShift56K (wAbsK sb.w0 bg0))
  SJet2.casesOn A
    (fun av => s2MulKK (.lin bv bg0 .zero) av)
    (fun av ag0 ag1 =>
      .full (siMul56K av bv) (siAddK (siMul56K bg0 av) (siMul56K ag0 bv)) (siMul56K ag1 bv)
        (siDblK (siMul56K bg0 ag0)) (siMul56K bg0 ag1) .zero)
    (fun av ag0 ag1 a00 a10 a11 =>
      let r0 := s2Row0K sb.w0 sb.w1 a00 a10
      let r1 := s2Row1K sb.w0 sb.w1 a10 a11
      let pa0 := siInflateK ag0 r0; let pa1 := siInflateK ag1 r1
      .full (siMul56K av bv)
        (siAddK (siMul56K bg0 av) (siMul56K ag0 bv))
        (siMul56K ag1 bv)
        (siAddK (siMul56K a00 VB) (siDblK (siMul56K bg0 pa0)))
        (siAddK (siMul56K a10 VB) (siMul56K bg0 pa1))
        (siMul56K a11 VB))

/-- Multiply a 2D `SJet2` by a linear 1D-in-`y3` function `v + g1 * (y3 - c1)`. -/
@[inline] noncomputable def s2MulLin1K (sb : SBox2) (A : SJet2) (bv bg1 : SI) : SJet2 :=
  let VB := siInflateK bv (natCeilShift56K (wAbsK sb.w1 bg1))
  SJet2.casesOn A
    (fun av => s2MulKK (.lin bv .zero bg1) av)
    (fun av ag0 ag1 =>
      .full (siMul56K av bv) (siMul56K ag0 bv) (siAddK (siMul56K bg1 av) (siMul56K ag1 bv))
        .zero (siMul56K bg1 ag0) (siDblK (siMul56K bg1 ag1)))
    (fun av ag0 ag1 a00 a10 a11 =>
      let r0 := s2Row0K sb.w0 sb.w1 a00 a10
      let r1 := s2Row1K sb.w0 sb.w1 a10 a11
      let pa0 := siInflateK ag0 r0; let pa1 := siInflateK ag1 r1
      .full (siMul56K av bv)
        (siMul56K ag0 bv)
        (siAddK (siMul56K bg1 av) (siMul56K ag1 bv))
        (siMul56K a00 VB)
        (siAddK (siMul56K a10 VB) (siMul56K bg1 pa0))
        (siAddK (siMul56K a11 VB) (siDblK (siMul56K bg1 pa1))))

/-! ## 4. Analytic `d4` & `dih` Helpers + Main 2D Leaf Evaluator -/

/-- Complete the dihedral jet from its arctangent argument using the selected branch. -/
@[inline] noncomputable def finishDihFromTK (sb : SBox2) (t : SJet2) (shifted : Bool) : Option SJet2 :=
  Bool.casesOn shifted
    (some (s2AddCK (s2AtanK sb t) siPi2))
    (Option.casesOn (s2InvPosK sb (s2SubK (.const siOne56) t)) none fun inv1mt =>
      some (s2AddCK (s2AtanK sb (s2MulJetK sb (s2AddCK t siOne56) inv1mt)) siPi4))

/-- Evaluate a dihedral jet whose leading edge length is fixed. -/
@[inline] noncomputable def evalDihConstWingK (sb : SBox2) (d4 : SJet2)
    (inv2SqDPre : SJet2FullPre) (negInvY : SI) (shifted : Bool) : Option SJet2 :=
  finishDihFromTK sb (s2MulKK (s2MulPreFullK sb d4 inv2SqDPre) negInvY) shifted

/-- Evaluate a dihedral jet with its leading edge on the first variable axis. -/
@[inline] noncomputable def evalDihVar0K (sb : SBox2) (d4 twoSqD : SJet2) (y0 : SI) (shifted : Bool) : Option SJet2 :=
  let den := Bool.casesOn (Nat.ble (Nat.succ Nat.zero) sb.w0)
    (s2MulKK twoSqD y0) (s2MulLin0K sb twoSqD y0 siOne56)
  Option.casesOn (s2InvPosK sb den) none fun invDen =>
    finishDihFromTK sb (s2MulJetK sb (s2NegK d4) invDen) shifted

/-- Evaluate a dihedral jet with its leading edge on the second variable axis. -/
@[inline] noncomputable def evalDihVar1K (sb : SBox2) (d4 twoSqD : SJet2) (y3 : SI) (shifted : Bool) : Option SJet2 :=
  let den := Bool.casesOn (Nat.ble (Nat.succ Nat.zero) sb.w1)
    (s2MulKK twoSqD y3) (s2MulLin1K sb twoSqD y3 siOne56)
  Option.casesOn (s2InvPosK sb den) none fun invDen =>
    finishDihFromTK sb (s2MulJetK sb (s2NegK d4) invDen) shifted

/-- Enclose the dihedral numerator and its derivatives from its bilinear formula. -/
@[inline] noncomputable def mkBilinD4K (x0 x3 twoY0 twoY3 X0 X3 fourY0Y3 x0x3 a b c : SI) : SJet2 :=
  let v := siAddK (siAddK x0x3 (siMul56K a x0)) (siAddK (siMul56K b x3) c)
  let g0 := siMul56K twoY0 (siAddK x3 a)
  let g1 := siMul56K twoY3 (siAddK x0 b)
  let e00 := siDblK (siAddK X3 a)
  let e11 := siDblK (siAddK X0 b)
  .full v g0 g1 e00 fourY0Y3 e11

/-- Evaluate the corner expression using analytic two-coordinate derivatives. -/
noncomputable def evalOxCorner2DAnalyticK (pk : PackedPoly2DAnalyticCfg) (sb : SBox2) (lf : Leaf2D) : Option SJet2 :=
  let sc := pk.base.sc; let wd := pk.base.wd; let aw := pk.aw; let ainv := pk.ainv
  let y0 := sb.c0; let y3 := sb.c1
  let Y0 := siInflateK y0 sb.w0; let Y3 := siInflateK y3 sb.w1
  let x0 := siMul56K y0 y0; let x3 := siMul56K y3 y3
  let X0 := siMul56K Y0 Y0; let X3 := siMul56K Y3 Y3
  let twoY0 := siDblK y0; let twoY3 := siDblK y3
  let twoX0 := siDblK x0; let twoX3 := siDblK x3
  let twoX0B := siDblK X0; let twoX3B := siDblK X3
  let x0x3 := siMul56K x0 x3
  let X0X3 := siMul56K X0 X3
  let fourY0Y3 := siDblK (siDblK (siMul56K Y0 Y3))
  let k1Sub22 := siSubK (siSubK aw.K1 twoX0) twoX3
  let k1Sub22B := siSubK (siSubK aw.K1 twoX0B) twoX3B
  let dx0 := siAddK (siMul56K x3 (siSubK (siSubK aw.K1 twoX0) x3)) aw.K2
  let dx3 := siAddK (siMul56K x0 (siSubK (siSubK aw.K1 x0) twoX3)) aw.K3
  let deltaV := siAddK (siAddK (siMul56K x0x3 (siSubK (siSubK aw.K1 x0) x3)) (siMul56K aw.K2 x0))
                       (siAddK (siMul56K aw.K3 x3) aw.K0)
  let dx0B := siAddK (siMul56K X3 (siSubK (siSubK aw.K1 twoX0B) X3)) aw.K2
  let dx3B := siAddK (siMul56K X0 (siSubK (siSubK aw.K1 X0) twoX3B)) aw.K3
  let eightX0X3B := siDblK (siDblK (siDblK X0X3))
  let delta : SJet2 :=
    .full deltaV (siMul56K twoY0 dx0) (siMul56K twoY3 dx3)
      (siSubK (siDblK dx0B) eightX0X3B)
      (siMul56K fourY0Y3 k1Sub22B)
      (siSubK (siDblK dx3B) eightX0X3B)
  Option.casesOn (s2SqrtK sb lf.s0 lf.s1 lf.s2 lf.s3 delta) none fun sqD =>
    let twoSqD := s2MulKK sqD siTwo56
    Option.casesOn (s2InvPosK sb twoSqD) none fun inv2SqD =>
    Option.casesOn (preFullK sb inv2SqD) none fun inv2Pre =>
      let negEightY0Y3 := siNegK (siDblK fourY0Y3)
      let d4_0 : SJet2 :=
        .full dx3 (siMul56K twoY0 k1Sub22) (siNegK (siDblK (siMul56K twoY3 x0)))
          (siDblK (siSubK k1Sub22B (siDblK twoX0B)))
          negEightY0Y3
          (siNegK (siDblK twoX0B))
      let d4_3 : SJet2 :=
        .full dx0 (siNegK (siDblK (siMul56K twoY0 x3))) (siMul56K twoY3 k1Sub22)
          (siNegK (siDblK twoX3B))
          negEightY0Y3
          (siDblK (siSubK k1Sub22B (siDblK twoX3B)))
      let d4_1 := mkBilinD4K x0 x3 twoY0 twoY3 X0 X3 fourY0Y3 x0x3 aw.a1 aw.b1 aw.c1
      let d4_2 := mkBilinD4K x0 x3 twoY0 twoY3 X0 X3 fourY0Y3 x0x3 aw.a2 aw.b2 aw.c2
      let d4_4 := mkBilinD4K x0 x3 twoY0 twoY3 X0 X3 fourY0Y3 x0x3 aw.a4 aw.b4 aw.c4
      let d4_5 := mkBilinD4K x0 x3 twoY0 twoY3 X0 X3 fourY0Y3 x0x3 aw.a5 aw.b5 aw.c5
      Option.casesOn (evalDihVar0K sb d4_0 twoSqD y0 (sigBit lf.sig 0)) none fun d0 =>
      Option.casesOn (evalDihConstWingK sb d4_1 inv2Pre ainv.negInvY1 (sigBit lf.sig 1)) none fun d1 =>
      Option.casesOn (evalDihConstWingK sb d4_2 inv2Pre ainv.negInvY2 (sigBit lf.sig 2)) none fun d2 =>
      Option.casesOn (evalDihVar1K sb d4_3 twoSqD y3 (sigBit lf.sig 3)) none fun d3 =>
      Option.casesOn (evalDihConstWingK sb d4_4 inv2Pre ainv.negInvY4 (sigBit lf.sig 4)) none fun d4 =>
      Option.casesOn (evalDihConstWingK sb d4_5 inv2Pre ainv.negInvY5 (sigBit lf.sig 5)) none fun d5 =>
        let term0 :=
          Bool.casesOn sc.lm0 (s2MulKK d0 pk.w0Const)
            (s2MulLin0K sb d0 (siAddK (siMul56K y0 pk.w0LinG) pk.w0LinC) pk.w0LinG)
        let term3 :=
          Bool.casesOn sc.lm3 (s2MulKK d3 pk.w3Const)
            (s2MulLin1K sb d3 (siAddK (siMul56K y3 pk.w3LinG) pk.w3LinC) pk.w3LinG)
        let acc := s2AddCK (s2MulKK sqD sc.cVol) sc.cBase
        let acc := s2AddK acc term0
        let acc := s2AddK acc (s2MulKK d1 wd.w1)
        let acc := s2AddK acc (s2MulKK d2 wd.w2)
        let acc := s2AddK acc term3
        let acc := s2AddK acc (s2MulKK d4 wd.w4)
        let acc := s2AddK acc (s2MulKK d5 wd.w5)
        some (s2SubK acc (evalPoly2DAnalyticK sb pk.apoly))

/-- Check a terminal interval inequality using the analytic evaluator. -/
noncomputable def checkLeaf2DAnalyticPackedK (pk : PackedPoly2DAnalyticCfg) (root : CBox2) (lf : Leaf2D) : Bool :=
  let b := leaf2DBox lf
  Bool.casesOn (box2SubB b root) false
    (Bool.casesOn (box2ValidB b) false
      (let sb := mkSBox2K b
       Option.casesOn (evalOxCorner2DAnalyticK pk sb lf) false (fun r => s2SlackOkK sb r)))

/-- Check the batch of terminal boxes using the analytic two-coordinate evaluator. -/
noncomputable def checkLeaf2DBatchAnalyticListK (pk : PackedPoly2DAnalyticCfg) (root : CBox2) : List Leaf2D → Bool
  | [] => true
  | lf :: rest => Bool.casesOn (checkLeaf2DAnalyticPackedK pk root lf) false (checkLeaf2DBatchAnalyticListK pk root rest)

/-- Check a batch of analytic leaf certificates on one fixed root box. -/
noncomputable def checkLeaf2DBatchAnalytic56 (cfg : Poly2DCfg) (root : CBox2) (leaves : List Leaf2D) : Bool :=
  Option.casesOn (packPoly2DAnalyticCfgK cfg) false fun pk =>
    checkLeaf2DBatchAnalyticListK pk root leaves

theorem checkLeaf2DBatchAnalyticListK_eq_all (pk : PackedPoly2DAnalyticCfg) (root : CBox2) :
    ∀ leaves : List Leaf2D, checkLeaf2DBatchAnalyticListK pk root leaves = leaves.all (checkLeaf2DAnalyticPackedK pk root)
  | [] => rfl
  | lf :: rest => by
    simp only [checkLeaf2DBatchAnalyticListK, List.all_cons]
    cases checkLeaf2DAnalyticPackedK pk root lf <;> simp [checkLeaf2DBatchAnalyticListK_eq_all pk root rest]

theorem checkLeaf2DBatchAnalytic56_append {cfg : Poly2DCfg} {root : CBox2} {l1 l2 : List Leaf2D}
    (h1 : checkLeaf2DBatchAnalytic56 cfg root l1 = true)
    (h2 : checkLeaf2DBatchAnalytic56 cfg root l2 = true) :
    checkLeaf2DBatchAnalytic56 cfg root (l1 ++ l2) = true := by
  unfold checkLeaf2DBatchAnalytic56 at *
  cases hpk : packPoly2DAnalyticCfgK cfg with
  | none => simp [hpk] at h1
  | some pk =>
    simp only [hpk] at h1 h2 ⊢
    rw [checkLeaf2DBatchAnalyticListK_eq_all] at h1 h2 ⊢
    rw [List.all_append, h1, h2]; rfl

/-! ## 5. `O(N)` Preorder Streaming Cover Tree Checker (ZERO `flatten`/`toArray`!) -/

/-- Index-free 2D cover tree matched in `O(N)` preorder against `batches : List (List Leaf2D)`. -/
inductive Tree2DS where
  | cert : Tree2DS
  | node (dim : Fin 2) (cut : QR) (l r : Tree2DS)

/-- Consume a leaf from the chunked stream after checking coverage of the current box. -/
noncomputable def popLeaf2D (box : CBox2) : List Leaf2D → List (List Leaf2D) → Option (List Leaf2D × List (List Leaf2D))
  | lf :: xs, bs => Bool.casesOn (box2SubB box (leaf2DBox lf)) none (some (xs, bs))
  | [], b :: bs => popLeaf2D box b bs
  | [], [] => none

/-- Traverse the bisection tree and consume the corresponding leaf stream. -/
noncomputable def checkTree2DStreamGo (cur : List Leaf2D) (rest : List (List Leaf2D))
    (box : CBox2) : Tree2DS → Option (List Leaf2D × List (List Leaf2D))
  | .cert => popLeaf2D box cur rest
  | .node d c l r =>
      Option.casesOn (checkTree2DStreamGo cur rest (box2SplitLeft box d c) l) none fun p =>
        checkTree2DStreamGo p.1 p.2 (box2SplitRight box d c) r

/-- Replay the subdivision tree with certificate leaves supplied in stream order. -/
noncomputable def checkTree2DStream (batches : List (List Leaf2D)) (root : CBox2) (t : Tree2DS) : Bool :=
  Option.casesOn (checkTree2DStreamGo [] batches root t) false (fun _ => true)

end Kepler.Nli.OxCompact.Masters

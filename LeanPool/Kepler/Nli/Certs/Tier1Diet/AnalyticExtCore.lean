/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore — Zero-Mathlib Analytic `SJet56` Extensions
reusing `Kepler.Nli.Engines.LpCompact.AnalyticLpCore` directly (no parallel engine fork).

Covers:
1. `evalEulerTaumAJ (aDih c0 cy)`: `eulerTaumTarget` for arbitrary `aDih` (incl. `aDih ≠ 0`).
2. `evalCleanDerivAJ (slot negate aDih)`: pure `SI` `num1` (0 `sqrt`, 0 `atan`).
3. `evalDirtyDerivAJ (kDirty negate aDih)`: 1-`sqrt`/1-`atan` `dirtyDerivTarget`.
4. `evalD1AlgQuadAJ (aDih c0 c1 c2 cSlope)`: pure `SI` algebraic `d1` (0 `sqrt`, 0 `atan`).
5. `evalD234LtAJ (thresh)` & `evalDeltaLtAJ (thresh)`: pure `SI` quadratic guards.
6. `checkLpTreeExt` & `checkSimTreeExt` reusing `FlatCore`'s leaf/mono/concave validators.

Trust: zero Mathlib imports; no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpCore
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtCore

@[expose] public section

namespace Kepler.Nli.Tier1Diet.AnalyticExt

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Tier1Diet.W64b5b (SimTreeL2Plus)


/-! ## 1. Compact `AJ` Building Blocks (Coordinate, `xrr`, `ups`, `rho`, `y_a / y_b`) -/

/-- Build the analytic jet of a constant with zero derivatives. -/
@[inline] noncomputable def aConst (v : SI) : AJ :=
  ⟨v, ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩,
   ⟨.zero, .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero, .zero⟩⟩

/-- Build the gradient with one selected coordinate entry and zeros elsewhere. -/
@[inline] noncomputable def afgSet (i : Nat) (v : SI) : AFG :=
  ⟨if i == 0 then v else .zero, if i == 1 then v else .zero, if i == 2 then v else .zero,
   if i == 3 then v else .zero, if i == 4 then v else .zero, if i == 5 then v else .zero⟩

/-- Build a Hessian with one selected diagonal entry and zeros elsewhere. -/
@[inline] noncomputable def afhDiag (i : Nat) (v : SI) : AFH :=
  ⟨if i == 0 then v else .zero, .zero, if i == 1 then v else .zero,
   .zero, .zero, if i == 2 then v else .zero,
   .zero, .zero, .zero, if i == 3 then v else .zero,
   .zero, .zero, .zero, .zero, if i == 4 then v else .zero,
   .zero, .zero, .zero, .zero, .zero, if i == 5 then v else .zero⟩

/-- Build the value and derivative enclosures for an edge coordinate. -/
@[inline] noncomputable def mkCoordAJ (i : Nat) (yi : SI) : AJ :=
  ⟨yi, afgSet i lOne,
   ⟨.zero, .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero, .zero⟩⟩

/-- Build the analytic jet of a squared edge coordinate. -/
@[inline] noncomputable def mkSqCoordAJ (i : Nat) (yi xi : SI) : AJ :=
  ⟨xi, afgSet i (siDblK yi), afhDiag i lTwo⟩

/-- Build the jet for the affine radial score weight with an extra constant term. -/
@[inline] noncomputable def mkRhoAJ (i : Nat) (yi aS : SI) : AJ :=
  ⟨siAddK (siAddK lOne (siMul56K (siSubK yi lTwo) lRhoSlope)) aS,
   afgSet i lRhoSlope,
   ⟨.zero, .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero, .zero⟩⟩

/-- Build the jet enclosing the reciprocal of an edge coordinate. -/
@[inline] noncomputable def mkInvCoordAJ (i : Nat) (yi Yi : SI) : Option AJ :=
  Option.casesOn (siInvPos56K yi) none fun iv =>
  Option.casesOn (siInvPos56K Yi) none fun ib =>
  let ib2 := siMul56K ib ib
  some ⟨iv, afgSet i (siNegK (siMul56K iv iv)), afhDiag i (siDblK (siMul56K ib2 ib))⟩

/-- Multiply analytic jets using inflated value and gradient enclosures over the working box. -/
@[inline] noncomputable def aMulExt (box : SBox56) (A B : AJ) : AJ :=
  let (va, pa) := aCalcVBPBL box A
  let (vb, pb) := aCalcVBPBL box B
  aMulWithL A B va pa vb pb

/-- Add a constant to the value of a jet while retaining its derivative enclosures. -/
@[inline] noncomputable def aAddConst (A : AJ) (c : SI) : AJ :=
  ⟨siAddK A.v c, A.g, A.h⟩

/-- Fixed-point interval used in exact bound arithmetic for upstream entry `eFour`. -/
noncomputable def eFour : SI := siPackQR56K ⟨4, 0⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `eEight`. -/
noncomputable def eEight : SI := siPackQR56K ⟨8, 0⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `eSixteen`. -/
noncomputable def eSixteen : SI := siPackQR56K ⟨16, 0⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `e3969_625`. -/
noncomputable def e3969At625 : SI := siPackQR56K ⟨3969, 624⟩

/-- Exact analytic `upsX(x_a, x_b, x_c)` for distinct indices `(i0, i1, i2)`. -/
noncomputable def mkUpsAJ (i0 i1 i2 : Nat) (y0 y1 y2 Y0 Y1 Y2 x0 x1 x2 X0 X1 X2 : SI) : AJ :=
  let s012 := siSubK (siAddK x1 x2) x0
  let s102 := siSubK (siAddK x0 x2) x1
  let s201 := siSubK (siAddK x0 x1) x2
  let v := siSubK (siDblK (siAddK (siAddK (siMul56K x0 x1) (siMul56K x0 x2)) (siMul56K x1 x2)))
                  (siAddK (siAddK (siMul56K x0 x0) (siMul56K x1 x1)) (siMul56K x2 x2))
  let g0 := siDblK (siDblK (siMul56K y0 s012))
  let g1 := siDblK (siDblK (siMul56K y1 s102))
  let g2 := siDblK (siDblK (siMul56K y2 s201))
  let d00 := siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK (siDblK X0) X0)))
  let d11 := siDblK (siDblK (siSubK (siAddK X0 X2) (siAddK (siDblK X1) X1)))
  let d22 := siDblK (siDblK (siSubK (siAddK X0 X1) (siAddK (siDblK X2) X2)))
  let h10 := siDblK (siDblK (siDblK (siMul56K Y0 Y1)))
  let h20 := siDblK (siDblK (siDblK (siMul56K Y0 Y2)))
  let h21 := siDblK (siDblK (siDblK (siMul56K Y1 Y2)))
  let getG (i : Nat) := if i == i0 then g0 else if i == i1 then g1 else if i == i2 then g2 else .zero
  let getH (i j : Nat) :=
    if i == i0 && j == i0 then d00 else if i == i1 && j == i1 then d11 else if i == i2 && j == i2 then d22
    else if (i == i0 && j == i1) || (i == i1 && j == i0) then h10
    else if (i == i0 && j == i2) || (i == i2 && j == i0) then h20
    else if (i == i1 && j == i2) || (i == i2 && j == i1) then h21
    else .zero
  ⟨v, ⟨getG 0, getG 1, getG 2, getG 3, getG 4, getG 5⟩,
   ⟨getH 0 0, getH 1 0, getH 1 1, getH 2 0, getH 2 1, getH 2 2,
    getH 3 0, getH 3 1, getH 3 2, getH 3 3,
    getH 4 0, getH 4 1, getH 4 2, getH 4 3, getH 4 4,
    getH 5 0, getH 5 1, getH 5 2, getH 5 3, getH 5 4, getH 5 5⟩⟩

/-- Exact analytic `xrr(y_a, y_b, y_c) = 4 * (x_c - (y_a - y_b)^2) / (y_a * y_b)`. -/
noncomputable def mkXrrAJ (box : SBox56) (ia ib ic : Nat) (ya yb yc Ya Yb xc : SI) : Option AJ :=
  let aJ := mkCoordAJ ia ya
  let bJ := mkCoordAJ ib yb
  let d := aSubL aJ bJ
  let num := aMulKL (aSubL (mkSqCoordAJ ic yc xc) (aMulExt box d d)) eFour
  Option.casesOn (mkInvCoordAJ ia ya Ya) none fun invA =>
  Option.casesOn (mkInvCoordAJ ib yb Yb) none fun invB =>
  some (aMulExt box num (aMulExt box invA invB))

/-- `deltaX(x0..x5)` with arbitrary `x_i` `AJ` (used for `d234Lt`). -/
noncomputable def evalD234LtAJ (thresh : QR) (box : SBox56) : AJ :=
  let y1 := box.c.c1; let y2 := box.c.c2; let y3 := box.c.c3
  let w1 := box.w.w1; let w2 := box.w.w2; let w3 := box.w.w3
  let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2; let Y3 := ziInfL y3 w3
  let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2; let x3 := siMul56K y3 y3
  let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2; let X3 := siMul56K Y3 Y3
  let a0 := e3969At625
  let c4 := eFour
  let a1 := siSubK (siAddK x1 x2) x3
  let a2 := siSubK (siAddK a0 x2) c4
  let a3 := siSubK (siAddK a0 x1) c4
  let dv := siAddK (siSubK (siSubK (siSubK (siDblK (siDblK (siMul56K a0 (siMul56K x1 x2))))
    (siMul56K a0 (siMul56K a1 a1))) (siMul56K x1 (siMul56K a2 a2))) (siMul56K x2 (siMul56K a3 a3)))
    (siMul56K (siMul56K a1 a2) a3)
  let d1 := siSubK (siAddK (siAddK (siMul56K (siSubK a0 x2) x3) (siDblK (siDblK (siDblK x2)))) (siDblK (siDblK x3))) (siDblK (siDblK (siDblK x1)))
  let d2 := siSubK (siAddK (siAddK (siMul56K (siSubK a0 x1) x3) (siDblK (siDblK (siDblK x1)))) (siDblK (siDblK x3))) (siDblK (siDblK (siDblK x2)))
  let d3 := siSubK (siSubK (siAddK (siMul56K a0 (siSubK (siSubK (siAddK (siAddK eEight x1) x2) a0) (siDblK x3))) (siDblK (siDblK (siAddK x1 x2)))) (siMul56K x1 x2)) eSixteen
  let g1 := siDblK (siMul56K y1 d1)
  let g2 := siDblK (siMul56K y2 d2)
  let g3 := siDblK (siMul56K y3 d3)
  let D1 := siSubK (siAddK (siAddK (siMul56K (siSubK a0 X2) X3) (siDblK (siDblK (siDblK X2)))) (siDblK (siDblK X3))) (siDblK (siDblK (siDblK X1)))
  let D2 := siSubK (siAddK (siAddK (siMul56K (siSubK a0 X1) X3) (siDblK (siDblK (siDblK X1)))) (siDblK (siDblK X3))) (siDblK (siDblK (siDblK X2)))
  let D3 := siSubK (siSubK (siAddK (siMul56K a0 (siSubK (siSubK (siAddK (siAddK eEight X1) X2) a0) (siDblK X3))) (siDblK (siDblK (siAddK X1 X2)))) (siMul56K X1 X2)) eSixteen
  let h11 := siSubK (siDblK D1) (siDblK (siDblK (siDblK (siDblK (siDblK X1)))))
  let h22 := siSubK (siDblK D2) (siDblK (siDblK (siDblK (siDblK (siDblK X2)))))
  let h33 := siSubK (siDblK D3) (siDblK (siDblK (siDblK (siMul56K a0 X3))))
  let h21 := siMul56K (siDblK (siDblK (siMul56K Y2 Y1))) (siSubK (siAddK c4 c4) X3)
  let h31 := siMul56K (siDblK (siDblK (siMul56K Y3 Y1))) (siSubK (siAddK a0 c4) X2)
  let h32 := siMul56K (siDblK (siDblK (siMul56K Y3 Y2))) (siSubK (siAddK a0 c4) X1)
  aAddConst (aNegL ⟨dv, ⟨.zero, g1, g2, g3, .zero, .zero⟩,
    ⟨.zero, .zero, h11, .zero, h21, h22,
     .zero, h31, h32, h33,
     .zero, .zero, .zero, .zero, .zero,
     .zero, .zero, .zero, .zero, .zero, .zero⟩⟩) (siPackQR56K thresh)

/-- Evaluate the jet for the upper bound on the tetrahedral discriminant. -/
noncomputable def evalDeltaLtAJ (thresh : QR) (box : SBox56) : AJ :=
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
  let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
  let Y0 := ziInfL y0 box.w.w0; let Y1 := ziInfL y1 box.w.w1; let Y2 := ziInfL y2 box.w.w2
  let Y3 := ziInfL y3 box.w.w3; let Y4 := ziInfL y4 box.w.w4; let Y5 := ziInfL y5 box.w.w5
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
  aAddConst (aNegL (mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5))
    (siPackQR56K thresh)

/-! ## 2. Exact Analytic Evaluators for `EulerTaum`, `CleanDeriv`, `DirtyDeriv`, `D1AlgQuad` -/

/-- Analytic evaluator for `eulerTaumTarget aDih c0 cy` (supports arbitrary `aDih`). -/
noncomputable def evalEulerTaumAJ (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (sq : List QR) (box : SBox56) :
    Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let Y0 := ziInfL y0 box.w.w0; let Y1 := ziInfL y1 box.w.w1; let Y2 := ziInfL y2 box.w.w2
    let Y3 := ziInfL y3 box.w.w3; let Y4 := ziInfL y4 box.w.w4; let Y5 := ziInfL y5 box.w.w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    let D := mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    Option.casesOn (aSqrtL box s0 s1 s2 s3 D) none fun sD =>
    let (sDV, sDP) := aCalcVBPBL box sD
    let ea := mkTwoEulerAAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5
    Option.casesOn (aInvPosL box ea) none fun iEA =>
    let (iEAV, iEAP) := aCalcVBPBL box iEA
    let sol := aDblL (aAtanL box (aMulWithL sD iEA sDV sDP iEAV iEAP))
    let dx0 := mkD4SlotAJ 0 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    let dx1 := mkD4SlotAJ 1 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    let dx2 := mkD4SlotAJ 2 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    Option.casesOn (evalDihMobiusL box 0 y0 Y0 sD sDV sDP dx0 (sig % 4)) none fun d0 =>
    Option.casesOn (evalDihMobiusL box 1 y1 Y1 sD sDV sDP dx1 ((sig / 4) % 4)) none fun d1 =>
    Option.casesOn (evalDihMobiusL box 2 y2 Y2 sD sDV sDP dx2 ((sig / 16) % 4)) none fun d2 =>
    let wt (k : Nat) (yk Yk : SI) (dk : AJ) (aS : SI) :=
      let (dV, dP) := aCalcVBPBL box dk
      let bv := siAddK (siMul56K (siSubK yk lTwo) lRhoSlope) aS
      let bVB := siAddK (siMul56K (siSubK Yk lTwo) lRhoSlope) aS
      aMulByLin1 dk dV dP k bv lRhoSlope bVB
    let acc := aAddL (aAddL sol (wt 0 y0 Y0 d0 (siPackQR56K aDih)))
                     (aAddL (wt 1 y1 Y1 d1 .zero) (wt 2 y2 Y2 d2 .zero))
    let c0s := siPackQR56K c0
    let k0 := siPackQR56K (cy 0); let k1 := siPackQR56K (cy 1); let k2 := siPackQR56K (cy 2)
    let k3 := siPackQR56K (cy 3); let k4 := siPackQR56K (cy 4); let k5 := siPackQR56K (cy 5)
    let affV := siAddK (siSubK c0s lSol0)
      (siAddK (siAddK (siAddK (siMul56K y0 k0) (siMul56K y1 k1)) (siMul56K y2 k2))
              (siAddK (siAddK (siMul56K y3 k3) (siMul56K y4 k4)) (siMul56K y5 k5)))
    let g := acc.g
    some ⟨siAddK acc.v affV,
      ⟨siAddK g.g0 k0, siAddK g.g1 k1, siAddK g.g2 k2, siAddK g.g3 k3, siAddK g.g4 k4, siAddK g.g5
          k5⟩,
      acc.h⟩
  | _ => none

/-- Pure-`SI` analytic evaluator for `cleanDerivTarget slot negate aDih` (0 `sqrt`, 0 `atan`). -/
noncomputable def evalCleanDerivAJ (slot : Fin 3) (negate : Bool) (aDih : QR) (box : SBox56) : Option AJ :=
  let pb := permCycBox slot box
  let y0 := pb.c.c0; let y1 := pb.c.c1; let y2 := pb.c.c2
  let y3 := pb.c.c3; let y4 := pb.c.c4; let y5 := pb.c.c5
  let Y0 := ziInfL y0 pb.w.w0; let Y1 := ziInfL y1 pb.w.w1; let Y2 := ziInfL y2 pb.w.w2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  Option.casesOn (mkXrrAJ pb 1 2 3 y1 y2 y3 Y1 Y2 x3) none fun xr4 =>
  Option.casesOn (mkXrrAJ pb 0 2 4 y0 y2 y4 Y0 Y2 x4) none fun xr5 =>
  Option.casesOn (mkXrrAJ pb 0 1 5 y0 y1 y5 Y0 Y1 x5) none fun xr6 =>
  let aS := siPackQR56K aDih
  let e1 := mkRhoAJ 0 y0 (if slot.val == 0 then aS else .zero)
  let e2 := mkRhoAJ 1 y1 (if slot.val == 2 then aS else .zero)
  let e3 := mkRhoAJ 2 y2 (if slot.val == 1 then aS else .zero)
  let mul := aMulExt pb
  let eEightA := aConst eEight
  let e16A := aConst eSixteen
  let t1 := mul (mul xr4 xr4) e1
  let t2 := aMulKL (mul (aSubL xr5 xr6) (aSubL e2 e3)) eEight
  let lin := aAddL (aAddL (mul e16A e1) (mul (aSubL xr5 eEightA) e2)) (mul (aSubL xr6 eEightA) e3)
  let raw := aMulKL (aSubL (aAddL t1 t2) (mul xr4 lin)) (siNegK eFour)
  some (unpermCycAJ slot (if negate then aNegL raw else raw))

/-- Analytic core `g1, g2, g3` shared by `evalDirtyDerivAJ` and `evalD1AlgQuadAJ`. -/
noncomputable def mkDirtyG123AJ (box : SBox56) (y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 : SI) :
    Option (AJ × AJ × AJ × AJ) :=
  let u126 := mkUpsAJ 0 1 5 y0 y1 y5 Y0 Y1 Y5 x0 x1 x5 X0 X1 X5
  let u135 := mkUpsAJ 0 2 4 y0 y2 y4 Y0 Y2 Y4 x0 x2 x4 X0 X2 X4
  Option.casesOn (aInvPosL box u126) none fun inv1 =>
  Option.casesOn (aInvPosL box u135) none fun inv2 =>
  Option.casesOn (mkInvCoordAJ 1 y1 Y1) none fun invY1 =>
  Option.casesOn (mkInvCoordAJ 2 y2 Y2) none fun invY2 =>
  let mul := aMulExt box
  let d41 := mkD4SlotAJ 0 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  let d42 := mkD4SlotAJ 1 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  let d43 := mkD4SlotAJ 2 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  let x1A := mkSqCoordAJ 0 y0 x0; let x2A := mkSqCoordAJ 1 y1 x1; let x3A := mkSqCoordAJ 2 y2 x2
  let x4A := mkSqCoordAJ 3 y3 x3; let x5A := mkSqCoordAJ 4 y4 x4; let x6A := mkSqCoordAJ 5 y5 x5
  let t126 := mul (aSubL (aAddL x2A x6A) x1A) inv1
  let t135 := mul (aSubL (aAddL x3A x5A) x1A) inv2
  let g1a := aNegL (aSubL (aSubL (aAddL (aAddL (aAddL x2A x3A) x5A) x6A) (aDblL x1A)) (aDblL x4A))
  let g1 := aAddL g1a (mul d41 (aAddL t126 t135))
  let y0A := mkCoordAJ 0 y0
  let g2 := mul (mul y0A invY1) (aAddL (aNegL (aAddL (aSubL x2A x3A) x4A)) (mul d42 t126))
  let g3 := mul (mul y0A invY2) (aAddL (aNegL (aAddL (aSubL x3A x2A) x4A)) (mul d43 t135))
  some (d41, g1, g2, g3)

/-- Analytic evaluator for `dirtyDerivTarget kDirty negate aDih` (1 `sqrt`, 1 `atan`). -/
noncomputable def evalDirtyDerivAJ (kDirty : Fin 3) (negate : Bool) (aDih : QR) (sig : Nat) (sq : List QR) (box : SBox56) :
    Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let pb := permCycBox kDirty box
    let y0 := pb.c.c0; let y1 := pb.c.c1; let y2 := pb.c.c2
    let y3 := pb.c.c3; let y4 := pb.c.c4; let y5 := pb.c.c5
    let Y0 := ziInfL y0 pb.w.w0; let Y1 := ziInfL y1 pb.w.w1; let Y2 := ziInfL y2 pb.w.w2
    let Y3 := ziInfL y3 pb.w.w3; let Y4 := ziInfL y4 pb.w.w4; let Y5 := ziInfL y5 pb.w.w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    let D := mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    Option.casesOn (aSqrtL pb s0 s1 s2 s3 D) none fun sD =>
    let (sDV, sDP) := aCalcVBPBL pb sD
    Option.casesOn (aInvPosL pb sD) none fun invSD =>
    Option.casesOn (mkDirtyG123AJ pb y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5) none fun (d41, g1, g2, g3) =>
    Option.casesOn (evalDihMobiusL pb 0 y0 Y0 sD sDV sDP d41 (sig % 4)) none fun d0 =>
    let aS := siPackQR56K aDih
    let e1 := mkRhoAJ 0 y0 (if kDirty.val == 0 then aS else .zero)
    let e2 := mkRhoAJ 1 y1 (if kDirty.val == 2 then aS else .zero)
    let e3 := mkRhoAJ 2 y2 (if kDirty.val == 1 then aS else .zero)
    let mul := aMulExt pb
    let raw := aAddL (aMulKL d0 lRhoSlope) (mul (aAddL (aAddL (mul e1 g1) (mul e2 g2)) (mul e3 g3)) invSD)
    some (unpermCycAJ kDirty (if negate then aNegL raw else raw))
  | _ => none

/-- Pure-`SI` analytic evaluator for `mkD1AlgQuadNodes` (0 `sqrt`, 0 `atan`!). -/
noncomputable def evalD1AlgQuadAJ (aDih c0 c1 c2 cSlope : QR) (box : SBox56) : Option AJ :=
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
  let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
  let Y0 := ziInfL y0 box.w.w0; let Y1 := ziInfL y1 box.w.w1; let Y2 := ziInfL y2 box.w.w2
  let Y3 := ziInfL y3 box.w.w3; let Y4 := ziInfL y4 box.w.w4; let Y5 := ziInfL y5 box.w.w5
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
  Option.casesOn (mkDirtyG123AJ box y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5) none fun (d41, g1, g2, g3) =>
  Option.casesOn (mkInvCoordAJ 0 y0 Y0) none fun invY0 =>
  let D := mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  let e1 := mkRhoAJ 0 y0 (siPackQR56K aDih)
  let e2 := mkRhoAJ 1 y1 .zero
  let e3 := mkRhoAJ 2 y2 .zero
  let mul := aMulExt box
  let alg := aAddL (aAddL (mul e1 g1) (mul e2 g2)) (mul e3 g3)
  let quad := aAddConst (mul D (aAddConst (aMulKL (aNegL D) (siPackQR56K c2)) (siPackQR56K c1))) (siPackQR56K c0)
  let slope := siMul56K (siMul56K lRhoSlope (siPackQR56K cSlope)) (siPackQR56K ⟨1, 1⟩)
  let term := mul (aMulKL (aNegL d41) slope) invY0
  some (aAddL (aAddL alg quad) term)

/-- Evaluate the analytic jet of the selected cyclic μ₀ expression. -/
noncomputable def evalMu0AJ (slot : Fin 3) (box : SBox56) : Option AJ :=
  let pb := permCycBox slot box
  let (_, (M, Mp, u, up, _)) := mkMMp0 pb
  let mul := aMulExt pb
  some (unpermCycAJ slot (aSubL (mul M up) (mul Mp u)))

/-! ## 3. Spec Descriptor & Drop-In `checkLpTreeExt` / `checkSimTreeExt` -/

/-- Formula parameters for the extended checker covering Euler scores and their related analytic
bounds. -/
inductive ExtAnalyticSpec where
  | eulerTaum (aDih c0 : QR) (cy : Fin 6 → QR)
  | cleanDeriv (slot : Fin 3) (negate : Bool) (aDih : QR)
  | dirtyDeriv (kDirty : Fin 3) (negate : Bool) (aDih : QR)
  | d1AlgQuad (aDih c0 c1 c2 cSlope : QR)
  | d234Lt (thresh : QR)
  | deltaLt (thresh : QR)
  | mu0 (slot : Fin 3)
  | base (sp : LpAnalyticSpec)

/-- Evaluate the requested extended formula as an interval jet using the supplied tags and root
witnesses. -/
noncomputable def ExtAnalyticSpec.eval (sp : ExtAnalyticSpec) (tags : Nat) (sqrts : List QR) (box : SBox56) :
    Option SJet56 :=
  match sp with
  | .eulerTaum aDih c0 cy => Option.map (ajToSJet box) (evalEulerTaumAJ aDih c0 cy tags sqrts box)
  | .cleanDeriv slot negate aDih => Option.map (ajToSJet box) (evalCleanDerivAJ slot negate aDih box)
  | .dirtyDeriv kDirty negate aDih => Option.map (ajToSJet box) (evalDirtyDerivAJ kDirty negate aDih tags sqrts box)
  | .d1AlgQuad aDih c0 c1 c2 cSlope => Option.map (ajToSJet box) (evalD1AlgQuadAJ aDih c0 c1 c2 cSlope box)
  | .d234Lt thresh => some (ajToSJet box (evalD234LtAJ thresh box))
  | .deltaLt thresh => some (ajToSJet box (evalDeltaLtAJ thresh box))
  | .mu0 slot => Option.map (ajToSJet box) (evalMu0AJ slot box)
  | .base b => b.eval tags sqrts box

/-- Check a terminal interval box against the selected formula and certificate leaf. -/
noncomputable def checkLeafExt (sp : ExtAnalyticSpec) (cur : CBox6) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sSlackOk56 box root
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sCheckQuadCert56 box root
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sCheckDualChol56 box root lam
         | none => false)
  | _ => false

/-- Check the derivative sign in the specified coordinate and direction. -/
noncomputable def checkMonoStepExt (sp : ExtAnalyticSpec)
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match sp.eval tags sqrts box with
     | some root => sCheckMonoDir56 box root dim toHi
     | none => false)

/-- Check that the selected second derivative gives a concave bound in the specified coordinate. -/
noncomputable def checkConcaveStepExt (sp : ExtAnalyticSpec)
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match sp.eval tags sqrts box with
     | some root => sCheckConcave56 box root dim
     | none => false)

/-- Check the same monotonicity direction for all listed formulas with their own witnesses. -/
noncomputable def checkSimMonoAllExt :
    List ExtAnalyticSpec → List Nat → List (List QR) → CBox6 → Fin 6 → Bool → Bool
  | [], [], [], _, _, _ => true
  | sp :: sps, t :: ts, sq :: sqs, cur, dim, toHi =>
      checkMonoStepExt sp cur dim toHi t sq && checkSimMonoAllExt sps ts sqs cur dim toHi
  | _, _, _, _, _, _ => false

/-- Verify the extended interval certificate including splits, reductions and terminal
inequalities. -/
noncomputable def checkLpTreeExt
    (specs : List ExtAnalyticSpec) (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t tags sqrts =>
      match specs[0]? with | some sp => checkLeafExt sp cur (.k2t tags sqrts) | none => false
  | cur, .quad tags sqrts =>
      match specs[0]? with | some sp => checkLeafExt sp cur (.quad tags sqrts) | none => false
  | cur, .dualChol tags sqrts lam =>
      match specs[0]? with | some sp => checkLeafExt sp cur (.dualChol tags sqrts lam) | none => false
  | cur, .disj dagIdx leaf =>
      match specs[dagIdx]? with | some sp => checkLeafExt sp cur leaf | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkLpTreeExt specs guard symPairs (boxSplitLeft cur dim cut) l &&
      checkLpTreeExt specs guard symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match specs with
      | [sp] =>
          if guardMonoSafeB guard cur dim toHi && checkMonoStepExt sp cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkLpTreeExt [sp] guard nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match specs with
      | [sp] =>
          if guardConcSafeB guard cur dim && checkConcaveStepExt sp cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkLpTreeExt [sp] guard nspLo (boxPinFace cur dim false) loChild &&
            checkLpTreeExt [sp] guard nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .guardPrune =>
      match guard with
      | some g => boxValidB cur.lo cur.hi && guardPrunedB g cur
      | none => false

/-- Verify a shared subdivision for the extended simultaneous interval inequalities. -/
noncomputable def checkSimTreeExt
    (specs : List ExtAnalyticSpec) (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → SimTreeL2Plus → Bool
  | cur, .k2t tags sqrts =>
      match specs[0]? with | some sp => checkLeafExt sp cur (.k2t tags sqrts) | none => false
  | cur, .quad tags sqrts =>
      match specs[0]? with | some sp => checkLeafExt sp cur (.quad tags sqrts) | none => false
  | cur, .dualChol tags sqrts lam =>
      match specs[0]? with | some sp => checkLeafExt sp cur (.dualChol tags sqrts lam) | none => false
  | cur, .disj dagIdx leaf =>
      match specs[dagIdx]? with | some sp => checkLeafExt sp cur leaf | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkSimTreeExt specs guard symPairs (boxSplitLeft cur dim cut) l &&
      checkSimTreeExt specs guard symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match specs with
      | [sp] =>
          if guardMonoSafeB guard cur dim toHi && checkMonoStepExt sp cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkSimTreeExt [sp] guard nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .simMonoPin dim toHi tags sqrts child =>
      if guardMonoSafeB guard cur dim toHi && checkSimMonoAllExt specs tags sqrts cur dim toHi then
        let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        checkSimTreeExt specs guard nsp (boxPinFace cur dim toHi) child
      else false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match specs with
      | [sp] =>
          if guardConcSafeB guard cur dim && checkConcaveStepExt sp cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkSimTreeExt [sp] guard nspLo (boxPinFace cur dim false) loChild &&
            checkSimTreeExt [sp] guard nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .guardPrune =>
      match guard with
      | some g => boxValidB cur.lo cur.hi && guardPrunedB g cur
      | none => false

theorem checkLpTreeExt_bisect_eq
    {specs : List ExtAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6) (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkLpTreeExt specs guard symPairs bL l = true)
    (hr : checkLpTreeExt specs guard symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeExt specs guard symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR; simp only [checkLpTreeExt, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc, hl⟩, hr⟩

theorem checkLpTreeExt_monoPin_eq
    {sp : ExtAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkMonoStepExt sp cur dim toHi tags sqrts) = true)
    (hch : checkLpTreeExt [sp] guard (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeExt [sp] guard symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC; unfold checkLpTreeExt; dsimp only; rw [ite_eq_left hstep]; exact hch

theorem checkLpTreeExt_concaveSplit_eq
    {sp : ExtAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : (guardConcSafeB guard cur dim && checkConcaveStepExt sp cur dim tags sqrts) = true)
    (hlo : checkLpTreeExt [sp] guard (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkLpTreeExt [sp] guard (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeExt [sp] guard symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi; unfold checkLpTreeExt; dsimp only; rw [ite_eq_left hstep]
  simp only [Bool.and_eq_true]; exact ⟨hlo, hhi⟩

theorem checkSimTreeExt_bisect_eq
    {specs : List ExtAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : SimTreeL2Plus}
    (bL bR : CBox6) (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkSimTreeExt specs guard symPairs bL l = true)
    (hr : checkSimTreeExt specs guard symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeExt specs guard symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR; simp only [checkSimTreeExt, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc, hl⟩, hr⟩

theorem checkSimTreeExt_monoPin_eq
    {sp : ExtAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {tags : Nat} {sqrts : List QR} {child : SimTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkMonoStepExt sp cur dim toHi tags sqrts) = true)
    (hch : checkSimTreeExt [sp] guard (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeExt [sp] guard symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC; unfold checkSimTreeExt; dsimp only; rw [ite_eq_left hstep]; exact hch

theorem checkSimTreeExt_simMonoPin_eq
    {specs : List ExtAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {tags : List Nat} {sqrts : List (List QR)} {child : SimTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkSimMonoAllExt specs tags sqrts cur dim toHi) = true)
    (hch : checkSimTreeExt specs guard (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeExt specs guard symPairs cur (.simMonoPin dim toHi tags sqrts child) = true := by
  subst hbC; unfold checkSimTreeExt; dsimp only; rw [ite_eq_left hstep]; exact hch

theorem checkSimTreeExt_concaveSplit_eq
    {sp : ExtAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {tags : Nat} {sqrts : List QR} {loChild hiChild : SimTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : (guardConcSafeB guard cur dim && checkConcaveStepExt sp cur dim tags sqrts) = true)
    (hlo : checkSimTreeExt [sp] guard (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkSimTreeExt [sp] guard (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeExt [sp] guard symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi; unfold checkSimTreeExt; dsimp only; rw [ite_eq_left hstep]
  simp only [Bool.and_eq_true]; exact ⟨hlo, hhi⟩

end Kepler.Nli.Tier1Diet.AnalyticExt

/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Zero-Mathlib micro-batched `Flat56` certificates replacing `ineq93` (`7931207804`)
inside `Kepler.Text.Tame.Tight.pent_base_of_2B`.

Proves the 4 joint `taum + a_k * dih1 + c0 + cy · y > 0` inequalities on
`[2, 2.52]^3 × [2.52, s8Hi]^2 × [2, 2.52]` using pure `cleanDeriv` / `dirtyDeriv`
monotonicity pins and `checkLpTreeFlat56_bisect_eq` micro-batching (≤ 6 heavy evals/leaf).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; pure `Init` via `FlatCore`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpCore

@[expose] public section

namespace Kepler.Text.Tame.Tight.Pent2BCert

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact (LpTreeL2Plus checkLpTreeFlat56 checkLpTreeFlat56_bisect_eq cbox_ext
  mkCleanDerivAdapter boxPinFace
  AFG AFH AJ SBox56 mkSBox56 ajToSJet ziInfL
  sSlackOk56 sCheckQuadCert56 sCheckMonoDir56
  lOne lTwo lSol0 lRhoSlope
  aNegL aAddL aSubL aDblL aMulKL aMulWithL aMulByLin1 aCalcVBPBL aInvPosL aSqrtL aAtanL
  mkDeltaAJ mkTwoEulerAAJ mkD4SlotAJ evalDihMobiusL permCycBox unpermCycAJ mkMMp0 mkY12
  SI siNegK siAddK siSubK siDblK siMul56K siInvPos56K siPackQR56K)


/-- Six-coordinate rational domain for upstream entry `boxFull`. -/
def boxFull : CBox6 := ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩,
  vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2828427124747, 999999999999⟩ ⟨2828427124747, 999999999999⟩ ⟨63, 24⟩⟩
/-- Six-coordinate rational domain for upstream entry `boxPin3`. -/
def boxPin3 : CBox6 := ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩,
  vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2828427124747, 999999999999⟩ ⟨63, 24⟩⟩
/-- Six-coordinate rational domain for upstream entry `boxPin35`. -/
def boxPin35 : CBox6 := ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩,
  vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2828427124747, 999999999999⟩ ⟨2, 0⟩⟩
/-- Six-coordinate rational domain for upstream entry `boxPin035`. -/
def boxPin035 : CBox6 := ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩,
  vec6 ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2828427124747, 999999999999⟩ ⟨2, 0⟩⟩
/-- Six-coordinate rational domain for upstream entry `boxPin345`. -/
def boxPin345 : CBox6 := ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩,
  vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩⟩
/-- Six-coordinate rational domain for upstream entry `boxPin0345`. -/
def boxPin0345 : CBox6 := ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩,
  vec6 ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩⟩

/-- Exact rational parameter for certificate replay for upstream entry `aB1`. -/
def aB1 : QR := ⟨107, 249⟩
/-- Exact rational parameter for certificate replay for upstream entry `cB1d`. -/
def cB1d : QR := ⟨-698157, 1249999⟩
/-- Rational coefficient vector in edge-coordinate order for upstream entry `cyB1d`. -/
def cyB1d : Fin 6 → QR := vec6 ⟨0, 0⟩ ⟨57, 999⟩ ⟨-4457, 124999⟩ ⟨0, 0⟩ ⟨-3689, 31249⟩ ⟨0, 0⟩

/-- Exact rational parameter for certificate replay for upstream entry `aB2`. -/
def aB2 : QR := ⟨143, 499⟩
/-- Exact rational parameter for certificate replay for upstream entry `cB2d`. -/
def cB2d : QR := ⟨-8093369, 24999999⟩
/-- Rational coefficient vector in edge-coordinate order for upstream entry `cyB2d`. -/
def cyB2d : Fin 6 → QR := vec6 ⟨-19593, 249999⟩ ⟨0, 0⟩ ⟨1791, 124999⟩ ⟨0, 0⟩ ⟨-1843, 31249⟩ ⟨0, 0⟩

/-- Exact rational parameter for certificate replay for upstream entry `aB3`. -/
def aB3 : QR := ⟨313, 499⟩
/-- Exact rational parameter for certificate replay for upstream entry `cB3`. -/
def cB3 : QR := ⟨-14361729, 24999999⟩
/-- Rational coefficient vector in edge-coordinate order for upstream entry `cyB3`. -/
def cyB3 : Fin 6 → QR := vec6 ⟨59737, 249999⟩ ⟨0, 0⟩ ⟨-13169, 124999⟩ ⟨0, 0⟩ ⟨-6263, 31249⟩ ⟨0, 0⟩

/-- Exact rational parameter for certificate replay for upstream entry `aB4`. -/
def aB4 : QR := ⟨39, 249⟩
/-- Exact rational parameter for certificate replay for upstream entry `cB4d`. -/
def cB4d : QR := ⟨-483583, 999999⟩
/-- Rational coefficient vector in edge-coordinate order for upstream entry `cyZero`. -/
def cyZero : Fin 6 → QR := vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩

/-! ### Local Analytic `SJet56` Evaluators (`aDih ≠ 0`) -/

/-- Build the triangular discriminant jet on edge coordinates zero, one and five. -/
def mkUps015AJ (y0 y1 y5 Y0 Y1 Y5 x0 x1 x5 : SI) : AJ :=
  let a := siSubK (siAddK x1 x5) x0
  let b := siSubK (siAddK x0 x5) x1
  let c := siSubK (siAddK x0 x1) x5
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X5 := siMul56K Y5 Y5
  let h00 := siDblK (siDblK (siSubK (siAddK X1 X5) (siAddK (siDblK X0) X0)))
  let h11 := siDblK (siDblK (siSubK (siAddK X0 X5) (siAddK (siDblK X1) X1)))
  let h55 := siDblK (siDblK (siSubK (siAddK X0 X1) (siAddK (siDblK X5) X5)))
  let h10 := siDblK (siDblK (siDblK (siMul56K Y0 Y1)))
  let h50 := siDblK (siDblK (siDblK (siMul56K Y0 Y5)))
  let h51 := siDblK (siDblK (siDblK (siMul56K Y1 Y5)))
  ⟨siSubK (siDblK (siDblK (siMul56K x0 x1))) (siMul56K (siSubK (siAddK x0 x1) x5) (siSubK (siAddK x0
      x1) x5)),
   ⟨siDblK (siDblK (siMul56K y0 a)), siDblK (siDblK (siMul56K y1 b)), .zero, .zero, .zero, siDblK
       (siDblK (siMul56K y5 c))⟩,
   ⟨h00, h10, h11, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero, h50, h51, .zero, .zero, .zero, h55⟩⟩

/-- Build the triangular discriminant jet on edge coordinates zero, two and four. -/
def mkUps024AJ (y0 y2 y4 Y0 Y2 Y4 x0 x2 x4 : SI) : AJ :=
  let a := siSubK (siAddK x2 x4) x0
  let b := siSubK (siAddK x0 x4) x2
  let c := siSubK (siAddK x0 x2) x4
  let X0 := siMul56K Y0 Y0; let X2 := siMul56K Y2 Y2; let X4 := siMul56K Y4 Y4
  let h00 := siDblK (siDblK (siSubK (siAddK X2 X4) (siAddK (siDblK X0) X0)))
  let h22 := siDblK (siDblK (siSubK (siAddK X0 X4) (siAddK (siDblK X2) X2)))
  let h44 := siDblK (siDblK (siSubK (siAddK X0 X2) (siAddK (siDblK X4) X4)))
  let h20 := siDblK (siDblK (siDblK (siMul56K Y0 Y2)))
  let h40 := siDblK (siDblK (siDblK (siMul56K Y0 Y4)))
  let h42 := siDblK (siDblK (siDblK (siMul56K Y2 Y4)))
  ⟨siSubK (siDblK (siDblK (siMul56K x0 x2))) (siMul56K (siSubK (siAddK x0 x2) x4) (siSubK (siAddK x0
      x2) x4)),
   ⟨siDblK (siDblK (siMul56K y0 a)), .zero, siDblK (siDblK (siMul56K y2 b)), .zero, siDblK (siDblK
       (siMul56K y4 c)), .zero⟩,
   ⟨h00, .zero, .zero, h20, .zero, h22, .zero, .zero, .zero, .zero,
    h40, .zero, h42, .zero, h44, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩

/-- Build a reciprocal jet for the selected edge from its point and box enclosures. -/
def mkInvCoordAJ (k : Nat) (yk Yk : SI) : Option AJ :=
  Option.casesOn (siInvPos56K yk) none fun iv =>
  Option.casesOn (siInvPos56K Yk) none fun iB =>
  let g := siNegK (siMul56K iv iv)
  let h := siDblK (siMul56K (siMul56K iB iB) iB)
  let zv : SI := .zero
  some (match k with
    | 1 => ⟨iv, ⟨zv, g, zv, zv, zv, zv⟩, ⟨zv, zv, h, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv⟩⟩
    | _ => ⟨iv, ⟨zv, zv, g, zv, zv, zv⟩, ⟨zv, zv, zv, zv, zv, h, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv, zv⟩⟩)

/-- Evaluate the Euler tau expression with an extra dihedral coefficient and affine edge terms. -/
def evalEulerTaumAAJ (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (sq : List QR) (box : SBox56) :
    Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
    let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
    let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
    let Y3 := ziInfL y3 w3; let Y4 := ziInfL y4 w4; let Y5 := ziInfL y5 w5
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
    let wt0 (dk : AJ) :=
      let (dV, dP) := aCalcVBPBL box dk
      let aS := siPackQR56K aDih
      let bv := siAddK (siMul56K (siSubK y0 lTwo) lRhoSlope) aS
      let bVB := siAddK (siMul56K (siSubK Y0 lTwo) lRhoSlope) aS
      aMulByLin1 dk dV dP 0 bv lRhoSlope bVB
    let wt (k : Nat) (yk Yk : SI) (dk : AJ) :=
      let (dV, dP) := aCalcVBPBL box dk
      let bv := siMul56K (siSubK yk lTwo) lRhoSlope
      let bVB := siMul56K (siSubK Yk lTwo) lRhoSlope
      aMulByLin1 dk dV dP k bv lRhoSlope bVB
    let acc := aAddL (aAddL sol (wt0 d0)) (aAddL (wt 1 y1 Y1 d1) (wt 2 y2 Y2 d2))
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

/-- Assemble the jet of the weighted sum of squared edge coordinates. -/
def mkQuadDiagAJ (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : SI) (k0 k1 k2 k3 k4 k5 : SI) : AJ :=
  let d0 := siDblK k0; let d1 := siDblK k1; let d2 := siDblK k2
  let d3 := siDblK k3; let d4 := siDblK k4; let d5 := siDblK k5
  ⟨siAddK (siAddK (siAddK (siMul56K k0 x0) (siMul56K k1 x1)) (siMul56K k2 x2))
          (siAddK (siAddK (siMul56K k3 x3) (siMul56K k4 x4)) (siMul56K k5 x5)),
   ⟨siMul56K d0 y0, siMul56K d1 y1, siMul56K d2 y2, siMul56K d3 y3, siMul56K d4 y4, siMul56K d5 y5⟩,
   ⟨d0, .zero, d1, .zero, .zero, d2, .zero, .zero, .zero, d3,
    .zero, .zero, .zero, .zero, d4, .zero, .zero, .zero, .zero, .zero, d5⟩⟩

/-- Evaluate the first-coordinate derivative formula with its remaining dihedral contribution. -/
def evalDirtyDeriv0AJ (aDih : QR) (sig : Nat) (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
    let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
    let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
    let Y3 := ziInfL y3 w3; let Y4 := ziInfL y4 w4; let Y5 := ziInfL y5 w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    let D := mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    Option.casesOn (aSqrtL box s0 s1 s2 s3 D) none fun sD =>
    let (sDV, sDP) := aCalcVBPBL box sD
    let d41 := mkD4SlotAJ 0 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    let d42 := mkD4SlotAJ 1 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    let d43 := mkD4SlotAJ 2 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    Option.casesOn (evalDihMobiusL box 0 y0 Y0 sD sDV sDP d41 (sig % 4)) none fun dih0 =>
    let u126 := mkUps015AJ y0 y1 y5 Y0 Y1 Y5 x0 x1 x5
    let u135 := mkUps024AJ y0 y2 y4 Y0 Y2 Y4 x0 x2 x4
    Option.casesOn (aInvPosL box u126) none fun invU126 =>
    Option.casesOn (aInvPosL box u135) none fun invU135 =>
    Option.casesOn (aInvPosL box sD) none fun invSD =>
    Option.casesOn (mkInvCoordAJ 1 y1 Y1) none fun iy1 =>
    Option.casesOn (mkInvCoordAJ 2 y2 Y2) none fun iy2 =>
    let mul (A B : AJ) := let (va, pa) := aCalcVBPBL box A; let (vb, pb) := aCalcVBPBL box B; aMulWithL A B va pa vb pb
    let nOne := siNegK lOne
    let q12 := mul (mkQuadDiagAJ x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 nOne lOne .zero .zero .zero lOne) invU126
    let q13 := mul (mkQuadDiagAJ x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 nOne .zero lOne .zero lOne .zero) invU135
    let dd1 := mkQuadDiagAJ x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 lTwo nOne nOne lTwo nOne nOne
    let dd2 := mkQuadDiagAJ x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 .zero nOne lOne nOne .zero .zero
    let dd3 := mkQuadDiagAJ x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 .zero lOne nOne nOne .zero .zero
    let g1 := aAddL dd1 (mul d41 (aAddL q12 q13))
    let (iy1V, iy1P) := aCalcVBPBL box iy1
    let y0iy1 := aMulByLin1 iy1 iy1V iy1P 0 y0 lOne Y0
    let g2 := mul y0iy1 (aAddL dd2 (mul d42 q12))
    let (iy2V, iy2P) := aCalcVBPBL box iy2
    let y0iy2 := aMulByLin1 iy2 iy2V iy2P 0 y0 lOne Y0
    let g3 := mul y0iy2 (aAddL dd3 (mul d43 q13))
    let aS := siPackQR56K aDih
    let rho0v := siAddK (siAddK lOne (siMul56K (siSubK y0 lTwo) lRhoSlope)) aS
    let rho0B := siAddK (siAddK lOne (siMul56K (siSubK Y0 lTwo) lRhoSlope)) aS
    let rho1v := siAddK lOne (siMul56K (siSubK y1 lTwo) lRhoSlope)
    let rho1B := siAddK lOne (siMul56K (siSubK Y1 lTwo) lRhoSlope)
    let rho2v := siAddK lOne (siMul56K (siSubK y2 lTwo) lRhoSlope)
    let rho2B := siAddK lOne (siMul56K (siSubK Y2 lTwo) lRhoSlope)
    let (g1V, g1P) := aCalcVBPBL box g1
    let (g2V, g2P) := aCalcVBPBL box g2
    let (g3V, g3P) := aCalcVBPBL box g3
    let e1g1 := aMulByLin1 g1 g1V g1P 0 rho0v lRhoSlope rho0B
    let e2g2 := aMulByLin1 g2 g2V g2P 1 rho1v lRhoSlope rho1B
    let e3g3 := aMulByLin1 g3 g3V g3P 2 rho2v lRhoSlope rho2B
    let alg := mul (aAddL (aAddL e1g1 e2g2) e3g3) invSD
    some (aAddL (aMulKL dih0 lRhoSlope) alg)
  | _ => none

/-- Evaluate the second-index derivative formula with an extra linear coefficient. -/
def evalCleanDerivLin2AJ (cLin aDih : QR) (_sig : Nat) (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let pb := permCycBox 2 box
    let ((y0, y1, y2, y3, y4, y5, Y0, Y1, Y2, Y3, Y4, Y5, x0, x1, x2, x3, x4, x5, X0, X1, X2, X3, X4, X5), (M0, _, u, _, D)) := mkMMp0 pb
    Option.casesOn (aSqrtL pb s0 s1 s2 s3 D) none fun sD =>
    let mul (A B : AJ) := let (va, pa) := aCalcVBPBL pb A; let (vb, pb') := aCalcVBPBL pb B; aMulWithL A B va pa vb pb'
    let a1 : AJ := ⟨siSubK (siAddK x1 x2) x3, ⟨.zero, siDblK y1, siDblK y2, siNegK (siDblK y3), .zero, .zero⟩,
      ⟨.zero, .zero, lTwo, .zero, .zero, lTwo, .zero, .zero, .zero, siNegK lTwo,
       .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
    let a3 : AJ := ⟨siSubK (siAddK x0 x1) x5, ⟨siDblK y0, siDblK y1, .zero, .zero, .zero, siNegK (siDblK y5)⟩,
      ⟨lTwo, .zero, lTwo, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
       .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, siNegK lTwo⟩⟩
    let d42 := mkD4SlotAJ 1 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    let t := aSubL (mul d42 a1) (mul a3 u)
    let (tV, tP) := aCalcVBPBL pb t
    let y2t := aMulByLin1 t tV tP 2 y2 lOne Y2
    let M := aAddL M0 (aMulKL y2t (siPackQR56K aDih))
    let (MV, MP) := aCalcVBPBL pb M
    let y3M := aMulByLin1 M MV MP 3 y3 lOne Y3
    let y12 := mkY12 y1 y2 Y1 Y2
    let ct := aMulKL (mul (mul y12 u) sD) (siPackQR56K cLin)
    some (unpermCycAJ 2 (aAddL y3M ct))
  | _ => none

/-- Verify one pentagonal case 2B interval leaf against the supplied analytic evaluator. -/
def checkLeaf2B (ev : Nat → List QR → SBox56 → Option AJ) (cur : CBox6) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match ev tags sqrts box with
         | some r => sSlackOk56 box (ajToSJet box r)
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match ev tags sqrts box with
         | some r => sCheckQuadCert56 box (ajToSJet box r)
         | none => false)
  | _ => false

/-- Verify the terminal bounds and subdivisions in a pentagonal case 2B certificate. -/
def checkTree2B (ev : Nat → List QR → SBox56 → Option AJ) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t tags sqrts => checkLeaf2B ev cur (.k2t tags sqrts)
  | cur, .quad tags sqrts => checkLeaf2B ev cur (.quad tags sqrts)
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkTree2B ev (boxSplitLeft cur dim cut) l &&
      checkTree2B ev (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match ev tags sqrts box with
         | some r =>
             if sCheckMonoDir56 box (ajToSJet box r) dim toHi then
               checkTree2B ev (boxPinFace cur dim toHi) child
             else false
         | none => false)
  | _, _ => false

theorem checkTree2B_bisect_eq
    {ev : Nat → List QR → SBox56 → Option AJ}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkTree2B ev bL l = true)
    (hr : checkTree2B ev bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkTree2B ev cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkTree2B, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

/-! ### b1_d3 (5 evals, batch ≤ 20) -/
/-- Compiled formulas evaluated at each interval leaf for upstream entry `dag_b1_d3`. -/
noncomputable def dag_b1_d3 : List (Nat → List QR → List (NNode 6)) := [mkCleanDerivAdapter 0 false aB1]
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d3_t0`. -/
noncomputable def b1_d3_t0 : LpTreeL2Plus :=
  .bisect 2 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 0 ⟨(9 : Int), 3⟩ (.k2t 0 []) (.k2t 0
    [])) (.quad 0 [])) (.bisect 1 ⟨(9 : Int), 3⟩ (.quad 0 []) (.k2t 0 []))
theorem cert_b1_d3 : checkLpTreeFlat56 dag_b1_d3 none [] boxFull b1_d3_t0 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b1_d3`. -/
noncomputable abbrev tree_b1_d3 : LpTreeL2Plus := b1_d3_t0

/-! ### b1_d5 (13 evals, batch ≤ 20) -/
/-- Compiled formulas evaluated at each interval leaf for upstream entry `dag_b1_d5`. -/
noncomputable def dag_b1_d5 : List (Nat → List QR → List (NNode 6)) := [mkCleanDerivAdapter 2 false aB1]
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d5_t0`. -/
noncomputable def b1_d5_t0 : LpTreeL2Plus :=
  .bisect 0 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0 [] (.bisect 2 ⟨(9 : Int),
    3⟩ (.k2t 0 []) (.k2t 0 []))) (.bisect 2 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0 [] (.k2t 0 []))
    (.monoPin 4 false 0 [] (.k2t 0 [])))) (.bisect 1 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0 [] (.bisect
    2 ⟨(9 : Int), 3⟩ (.k2t 0 []) (.k2t 0 []))) (.monoPin 4 false 0 [] (.bisect 2 ⟨(9 : Int), 3⟩
    (.k2t 0 []) (.k2t 0 []))))
theorem cert_b1_d5 : checkLpTreeFlat56 dag_b1_d5 none [] boxPin3 b1_d5_t0 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b1_d5`. -/
noncomputable abbrev tree_b1_d5 : LpTreeL2Plus := b1_d5_t0

/-! ### b1_d0 (81 evals, batch ≤ 6) -/
/-- Six-coordinate rational domain for upstream entry `b1_d0_x0`. -/
noncomputable def b1_d0_x0 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t0`. -/
noncomputable def b1_d0_t0 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(14312707 : Int), 999999⟩, ⟨(14312764 : Int), 999999⟩, ⟨(13203685 : Int), 999999⟩, ⟨(15341830
    : Int), 999999⟩]) (.k2t 0 [⟨(14392401 : Int), 999999⟩, ⟨(14392458 : Int), 999999⟩, ⟨(13270549 :
    Int), 999999⟩, ⟨(15432979 : Int), 999999⟩])) (.k2t 0 [⟨(14369915 : Int), 999999⟩, ⟨(14369972 :
    Int), 999999⟩, ⟨(13238656 : Int), 999999⟩, ⟨(15418456 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(14733614 : Int), 999999⟩, ⟨(14733673 : Int), 999999⟩, ⟨(13475448 : Int), 999999⟩,
    ⟨(15892548 : Int), 999999⟩]) (.k2t 0 [⟨(14660265 : Int), 999999⟩, ⟨(14660323 : Int), 999999⟩,
    ⟨(13502726 : Int), 999999⟩, ⟨(15732930 : Int), 999999⟩]))
private theorem b1_d0_h0 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x0 b1_d0_t0 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x1`. -/
noncomputable def b1_d0_x1 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t1`. -/
noncomputable def b1_d0_t1 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15003042 : Int), 999999⟩,
    ⟨(15003103 : Int), 999999⟩, ⟨(13699530 : Int), 999999⟩, ⟨(16202085 : Int), 999999⟩]) (.k2t 0
    [⟨(15062933 : Int), 999999⟩, ⟨(15062993 : Int), 999999⟩, ⟨(13976699 : Int), 999999⟩, ⟨(16076002
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15394660 : Int), 999999⟩, ⟨(15394722 :
    Int), 999999⟩, ⟨(14117520 : Int), 999999⟩, ⟨(16573743 : Int), 999999⟩]) (.k2t 0 [⟨(15390034 :
    Int), 999999⟩, ⟨(15390096 : Int), 999999⟩, ⟨(14279508 : Int), 999999⟩, ⟨(16425715 : Int),
    999999⟩]))
private theorem b1_d0_h1 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x1 b1_d0_t1 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x2`. -/
noncomputable def b1_d0_x2 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t2`. -/
noncomputable def b1_d0_t2 : LpTreeL2Plus := .bisect 2 ⟨(17 : Int), 7⟩ b1_d0_t0 b1_d0_t1
private theorem b1_d0_h2 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x2 b1_d0_t2 = true :=
  checkTree2B_bisect_eq b1_d0_x0 b1_d0_x1 (by decide +kernel) b1_d0_h0 b1_d0_h1
/-- Six-coordinate rational domain for upstream entry `b1_d0_x3`. -/
noncomputable def b1_d0_x3 : CBox6 := ⟨vec6 ⟨(17 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t3`. -/
noncomputable def b1_d0_t3 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(14838248 : Int), 999999⟩,
    ⟨(14838307 : Int), 999999⟩, ⟨(13495381 : Int), 999999⟩, ⟨(16069347 : Int), 999999⟩]) (.k2t 0
    [⟨(14933812 : Int), 999999⟩, ⟨(14933872 : Int), 999999⟩, ⟨(13850580 : Int), 999999⟩, ⟨(15943680
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15277583 : Int), 999999⟩, ⟨(15277644 :
    Int), 999999⟩, ⟨(13964242 : Int), 999999⟩, ⟨(16486698 : Int), 999999⟩]) (.k2t 0 [⟨(15307077 :
    Int), 999999⟩, ⟨(15307139 : Int), 999999⟩, ⟨(14200080 : Int), 999999⟩, ⟨(16339311 : Int),
    999999⟩]))
private theorem b1_d0_h3 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x3 b1_d0_t3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x4`. -/
noncomputable def b1_d0_x4 : CBox6 := ⟨vec6 ⟨(17 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t4`. -/
noncomputable def b1_d0_t4 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15484029 : Int), 999999⟩,
    ⟨(15484091 : Int), 999999⟩, ⟨(14137643 : Int), 999999⟩, ⟨(16722428 : Int), 999999⟩]) (.k2t 0
    [⟨(15625036 : Int), 999999⟩, ⟨(15625099 : Int), 999999⟩, ⟨(14553371 : Int), 999999⟩, ⟨(16627841
    : Int), 999999⟩])) (.k2t 0 [⟨(15986719 : Int), 999999⟩, ⟨(15986783 : Int), 999999⟩, ⟨(14520951 :
    Int), 999999⟩, ⟨(17329014 : Int), 999999⟩])
private theorem b1_d0_h4 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x4 b1_d0_t4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x5`. -/
noncomputable def b1_d0_x5 : CBox6 := ⟨vec6 ⟨(17 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t5`. -/
noncomputable def b1_d0_t5 : LpTreeL2Plus := .bisect 2 ⟨(17 : Int), 7⟩ b1_d0_t3 b1_d0_t4
private theorem b1_d0_h5 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x5 b1_d0_t5 = true :=
  checkTree2B_bisect_eq b1_d0_x3 b1_d0_x4 (by decide +kernel) b1_d0_h3 b1_d0_h4
/-- Six-coordinate rational domain for upstream entry `b1_d0_x6`. -/
noncomputable def b1_d0_x6 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t6`. -/
noncomputable def b1_d0_t6 : LpTreeL2Plus := .bisect 0 ⟨(17 : Int), 7⟩ b1_d0_t2 b1_d0_t5
private theorem b1_d0_h6 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x6 b1_d0_t6 = true :=
  checkTree2B_bisect_eq b1_d0_x2 b1_d0_x5 (by decide +kernel) b1_d0_h2 b1_d0_h5
/-- Six-coordinate rational domain for upstream entry `b1_d0_x7`. -/
noncomputable def b1_d0_x7 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t7`. -/
noncomputable def b1_d0_t7 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15567454 : Int), 999999⟩,
    ⟨(15567516 : Int), 999999⟩, ⟨(14249638 : Int), 999999⟩, ⟨(16782172 : Int), 999999⟩]) (.k2t 0
    [⟨(15685292 : Int), 999999⟩, ⟨(15685355 : Int), 999999⟩, ⟨(14627484 : Int), 999999⟩, ⟨(16676202
    : Int), 999999⟩])) (.quad 0 [⟨(16023217 : Int), 999999⟩, ⟨(16023281 : Int), 999999⟩, ⟨(14589919
    : Int), 999999⟩, ⟨(17338501 : Int), 999999⟩])
private theorem b1_d0_h7 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x7 b1_d0_t7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x8`. -/
noncomputable def b1_d0_x8 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t8`. -/
noncomputable def b1_d0_t8 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16092215 : Int), 999999⟩,
    ⟨(16092280 : Int), 999999⟩, ⟨(14683273 : Int), 999999⟩, ⟨(17387430 : Int), 999999⟩]) (.k2t 0
    [⟨(16272439 : Int), 999999⟩, ⟨(16272504 : Int), 999999⟩, ⟨(15150596 : Int), 999999⟩, ⟨(17321846
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16547025 : Int), 999999⟩, ⟨(16547091 :
    Int), 999999⟩, ⟨(15146490 : Int), 999999⟩, ⟨(17838006 : Int), 999999⟩]) (.k2t 0 [⟨(16680208 :
    Int), 999999⟩, ⟨(16680275 : Int), 999999⟩, ⟨(15564142 : Int), 999999⟩, ⟨(17726214 : Int),
    999999⟩]))
private theorem b1_d0_h8 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x8 b1_d0_t8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x9`. -/
noncomputable def b1_d0_x9 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t9`. -/
noncomputable def b1_d0_t9 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b1_d0_t7 b1_d0_t8
private theorem b1_d0_h9 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x9 b1_d0_t9 = true :=
  checkTree2B_bisect_eq b1_d0_x7 b1_d0_x8 (by decide +kernel) b1_d0_h7 b1_d0_h8
/-- Six-coordinate rational domain for upstream entry `b1_d0_x10`. -/
noncomputable def b1_d0_x10 : CBox6 := ⟨vec6 ⟨(17 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t10`. -/
noncomputable def b1_d0_t10 : LpTreeL2Plus :=
  .bisect 2 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16127060 : Int), 999999⟩,
    ⟨(16127125 : Int), 999999⟩, ⟨(14620315 : Int), 999999⟩, ⟨(17504656 : Int), 999999⟩]) (.k2t 0
    [⟨(16603872 : Int), 999999⟩, ⟨(16603938 : Int), 999999⟩, ⟨(15115926 : Int), 999999⟩, ⟨(17969098
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16683017 : Int), 999999⟩, ⟨(16683084 :
    Int), 999999⟩, ⟨(15078818 : Int), 999999⟩, ⟨(18146019 : Int), 999999⟩]) (.k2t 0 [⟨(17192106 :
    Int), 999999⟩, ⟨(17192175 : Int), 999999⟩, ⟨(15593898 : Int), 999999⟩, ⟨(18653958 : Int),
    999999⟩]))
private theorem b1_d0_h10 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x10 b1_d0_t10 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x11`. -/
noncomputable def b1_d0_x11 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t11`. -/
noncomputable def b1_d0_t11 : LpTreeL2Plus := .bisect 0 ⟨(17 : Int), 7⟩ b1_d0_t9 b1_d0_t10
private theorem b1_d0_h11 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x11 b1_d0_t11 = true :=
  checkTree2B_bisect_eq b1_d0_x9 b1_d0_x10 (by decide +kernel) b1_d0_h9 b1_d0_h10
/-- Six-coordinate rational domain for upstream entry `b1_d0_x12`. -/
noncomputable def b1_d0_x12 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t12`. -/
noncomputable def b1_d0_t12 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b1_d0_t6 b1_d0_t11
private theorem b1_d0_h12 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x12 b1_d0_t12 = true :=
  checkTree2B_bisect_eq b1_d0_x6 b1_d0_x11 (by decide +kernel) b1_d0_h6 b1_d0_h11
/-- Six-coordinate rational domain for upstream entry `b1_d0_x13`. -/
noncomputable def b1_d0_x13 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t13`. -/
noncomputable def b1_d0_t13 : LpTreeL2Plus :=
  .bisect 4 ⟨(11 : Int), 3⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(14967957 : Int), 999999⟩,
    ⟨(14968017 : Int), 999999⟩, ⟨(13687468 : Int), 999999⟩, ⟨(16147284 : Int), 999999⟩]) (.k2t 0
    [⟨(15053720 : Int), 999999⟩, ⟨(15053780 : Int), 999999⟩, ⟨(13588939 : Int), 999999⟩, ⟨(16388162
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(14800735 : Int), 999999⟩, ⟨(14800794 :
    Int), 999999⟩, ⟨(13607494 : Int), 999999⟩, ⟨(15904768 : Int), 999999⟩]) (.k2t 0 [⟨(14756859 :
    Int), 999999⟩, ⟨(14756918 : Int), 999999⟩, ⟨(13295929 : Int), 999999⟩, ⟨(16085712 : Int),
    999999⟩]))
private theorem b1_d0_h13 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x13 b1_d0_t13 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x14`. -/
noncomputable def b1_d0_x14 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t14`. -/
noncomputable def b1_d0_t14 : LpTreeL2Plus :=
  .bisect 4 ⟨(11 : Int), 3⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(15662962 : Int), 999999⟩,
    ⟨(15663025 : Int), 999999⟩, ⟨(14420820 : Int), 999999⟩, ⟨(16813655 : Int), 999999⟩]) (.k2t 0
    [⟨(15794652 : Int), 999999⟩, ⟨(15794715 : Int), 999999⟩, ⟨(14443572 : Int), 999999⟩, ⟨(17039002
    : Int), 999999⟩])) (.k2t 0 [⟨(15611188 : Int), 999999⟩, ⟨(15611251 : Int), 999999⟩, ⟨(14085375 :
    Int), 999999⟩, ⟨(17000674 : Int), 999999⟩])
private theorem b1_d0_h14 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x14 b1_d0_t14 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x15`. -/
noncomputable def b1_d0_x15 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t15`. -/
noncomputable def b1_d0_t15 : LpTreeL2Plus := .bisect 2 ⟨(17 : Int), 7⟩ b1_d0_t13 b1_d0_t14
private theorem b1_d0_h15 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x15 b1_d0_t15 = true :=
  checkTree2B_bisect_eq b1_d0_x13 b1_d0_x14 (by decide +kernel) b1_d0_h13 b1_d0_h14
/-- Six-coordinate rational domain for upstream entry `b1_d0_x16`. -/
noncomputable def b1_d0_x16 : CBox6 := ⟨vec6 ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t16`. -/
noncomputable def b1_d0_t16 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0
    [⟨(15593015 : Int), 999999⟩, ⟨(15593077 : Int), 999999⟩, ⟨(14317086 : Int), 999999⟩, ⟨(16772225
    : Int), 999999⟩]) (.k2t 0 [⟨(15776232 : Int), 999999⟩, ⟨(15776295 : Int), 999999⟩, ⟨(14440951 :
    Int), 999999⟩, ⟨(17007065 : Int), 999999⟩])) (.k2t 0 [⟨(15601855 : Int), 999999⟩, ⟨(15601918 :
    Int), 999999⟩, ⟨(14050290 : Int), 999999⟩, ⟨(17012567 : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int),
    7⟩ (.k2t 0 [⟨(16315049 : Int), 999999⟩, ⟨(16315115 : Int), 999999⟩, ⟨(14887813 : Int), 999999⟩,
    ⟨(17627172 : Int), 999999⟩]) (.quad 0 [⟨(16515409 : Int), 999999⟩, ⟨(16515475 : Int), 999999⟩,
    ⟨(15022768 : Int), 999999⟩, ⟨(17883972 : Int), 999999⟩]))
private theorem b1_d0_h16 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x16 b1_d0_t16 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x17`. -/
noncomputable def b1_d0_x17 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t17`. -/
noncomputable def b1_d0_t17 : LpTreeL2Plus := .bisect 0 ⟨(17 : Int), 7⟩ b1_d0_t15 b1_d0_t16
private theorem b1_d0_h17 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x17 b1_d0_t17 = true :=
  checkTree2B_bisect_eq b1_d0_x15 b1_d0_x16 (by decide +kernel) b1_d0_h15 b1_d0_h16
/-- Six-coordinate rational domain for upstream entry `b1_d0_x18`. -/
noncomputable def b1_d0_x18 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t18`. -/
noncomputable def b1_d0_t18 : LpTreeL2Plus :=
  .bisect 2 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.quad 0 [⟨(16310390 : Int), 999999⟩,
    ⟨(16310455 : Int), 999999⟩, ⟨(14913077 : Int), 999999⟩, ⟨(17597166 : Int), 999999⟩]) (.bisect 4
    ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16468489 : Int), 999999⟩, ⟨(16468555 : Int), 999999⟩, ⟨(15182778 :
    Int), 999999⟩, ⟨(17660918 : Int), 999999⟩]) (.k2t 0 [⟨(16358783 : Int), 999999⟩, ⟨(16358848 :
    Int), 999999⟩, ⟨(15159125 : Int), 999999⟩, ⟨(17476353 : Int), 999999⟩]))) (.bisect 1 ⟨(19 :
    Int), 7⟩ (.quad 0 [⟨(16927849 : Int), 999999⟩, ⟨(16927917 : Int), 999999⟩, ⟨(15394898 : Int),
    999999⟩, ⟨(18333139 : Int), 999999⟩]) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(17115767 : Int),
    999999⟩, ⟨(17115835 : Int), 999999⟩, ⟨(15695522 : Int), 999999⟩, ⟨(18426944 : Int), 999999⟩])
    (.k2t 0 [⟨(17100629 : Int), 999999⟩, ⟨(17100698 : Int), 999999⟩, ⟨(15884322 : Int), 999999⟩,
    ⟨(18236064 : Int), 999999⟩])))
private theorem b1_d0_h18 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x18 b1_d0_t18 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x19`. -/
noncomputable def b1_d0_x19 : CBox6 := ⟨vec6 ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t19`. -/
noncomputable def b1_d0_t19 : LpTreeL2Plus :=
  .bisect 2 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16965061 : Int), 999999⟩,
    ⟨(16965129 : Int), 999999⟩, ⟨(15506409 : Int), 999999⟩, ⟨(18307936 : Int), 999999⟩]) (.k2t 0
    [⟨(17208328 : Int), 999999⟩, ⟨(17208397 : Int), 999999⟩, ⟨(15726350 : Int), 999999⟩, ⟨(18572501
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17590583 : Int), 999999⟩, ⟨(17590654 :
    Int), 999999⟩, ⟨(16007966 : Int), 999999⟩, ⟨(19042195 : Int), 999999⟩]) (.k2t 0 [⟨(17880839 :
    Int), 999999⟩, ⟨(17880910 : Int), 999999⟩, ⟨(16252168 : Int), 999999⟩, ⟨(19373147 : Int),
    999999⟩]))
private theorem b1_d0_h19 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x19 b1_d0_t19 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x20`. -/
noncomputable def b1_d0_x20 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t20`. -/
noncomputable def b1_d0_t20 : LpTreeL2Plus := .bisect 0 ⟨(17 : Int), 7⟩ b1_d0_t18 b1_d0_t19
private theorem b1_d0_h20 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x20 b1_d0_t20 = true :=
  checkTree2B_bisect_eq b1_d0_x18 b1_d0_x19 (by decide +kernel) b1_d0_h18 b1_d0_h19
/-- Six-coordinate rational domain for upstream entry `b1_d0_x21`. -/
noncomputable def b1_d0_x21 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t21`. -/
noncomputable def b1_d0_t21 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b1_d0_t17 b1_d0_t20
private theorem b1_d0_h21 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x21 b1_d0_t21 = true :=
  checkTree2B_bisect_eq b1_d0_x17 b1_d0_x20 (by decide +kernel) b1_d0_h17 b1_d0_h20
/-- Six-coordinate rational domain for upstream entry `b1_d0_x22`. -/
noncomputable def b1_d0_x22 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t22`. -/
noncomputable def b1_d0_t22 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b1_d0_t12 b1_d0_t21
private theorem b1_d0_h22 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x22 b1_d0_t22 = true :=
  checkTree2B_bisect_eq b1_d0_x12 b1_d0_x21 (by decide +kernel) b1_d0_h12 b1_d0_h21
/-- Six-coordinate rational domain for upstream entry `b1_d0_x23`. -/
noncomputable def b1_d0_x23 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t23`. -/
noncomputable def b1_d0_t23 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.quad 0 [⟨(15257233 : Int), 999999⟩,
    ⟨(15257294 : Int), 999999⟩, ⟨(13696058 : Int), 999999⟩, ⟨(16672928 : Int), 999999⟩]) (.k2t 0
    [⟨(15761960 : Int), 999999⟩, ⟨(15762024 : Int), 999999⟩, ⟨(14233974 : Int), 999999⟩, ⟨(17154450
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15928098 : Int), 999999⟩, ⟨(15928162 :
    Int), 999999⟩, ⟨(14369750 : Int), 999999⟩, ⟨(17347084 : Int), 999999⟩]) (.k2t 0 [⟨(16453435 :
    Int), 999999⟩, ⟨(16453501 : Int), 999999⟩, ⟨(14918127 : Int), 999999⟩, ⟨(17857298 : Int),
    999999⟩]))
private theorem b1_d0_h23 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x23 b1_d0_t23 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x24`. -/
noncomputable def b1_d0_x24 : CBox6 := ⟨vec6 ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t24`. -/
noncomputable def b1_d0_t24 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15518569 : Int), 999999⟩,
    ⟨(15518631 : Int), 999999⟩, ⟨(13802568 : Int), 999999⟩, ⟨(17062926 : Int), 999999⟩]) (.k2t 0
    [⟨(16116015 : Int), 999999⟩, ⟨(16116080 : Int), 999999⟩, ⟨(14421840 : Int), 999999⟩, ⟨(17648369
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16212317 : Int), 999999⟩, ⟨(16212382 :
    Int), 999999⟩, ⟨(14512914 : Int), 999999⟩, ⟨(17749825 : Int), 999999⟩]) (.k2t 0 [⟨(16825402 :
    Int), 999999⟩, ⟨(16825469 : Int), 999999⟩, ⟨(15137328 : Int), 999999⟩, ⟨(18358984 : Int),
    999999⟩]))
private theorem b1_d0_h24 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x24 b1_d0_t24 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x25`. -/
noncomputable def b1_d0_x25 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t25`. -/
noncomputable def b1_d0_t25 : LpTreeL2Plus := .bisect 0 ⟨(19 : Int), 7⟩ b1_d0_t23 b1_d0_t24
private theorem b1_d0_h25 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x25 b1_d0_t25 = true :=
  checkTree2B_bisect_eq b1_d0_x23 b1_d0_x24 (by decide +kernel) b1_d0_h23 b1_d0_h24
/-- Six-coordinate rational domain for upstream entry `b1_d0_x26`. -/
noncomputable def b1_d0_x26 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t26`. -/
noncomputable def b1_d0_t26 : LpTreeL2Plus :=
  .bisect 2 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16534667 : Int), 999999⟩,
    ⟨(16534733 : Int), 999999⟩, ⟨(14974468 : Int), 999999⟩, ⟨(17959908 : Int), 999999⟩]) (.k2t 0
    [⟨(17083357 : Int), 999999⟩, ⟨(17083425 : Int), 999999⟩, ⟨(15536945 : Int), 999999⟩, ⟨(18501034
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17111180 : Int), 999999⟩, ⟨(17111249 :
    Int), 999999⟩, ⟨(15463879 : Int), 999999⟩, ⟨(18613334 : Int), 999999⟩]) (.k2t 0 [⟨(17688339 :
    Int), 999999⟩, ⟨(17688410 : Int), 999999⟩, ⟨(16042237 : Int), 999999⟩, ⟨(19193860 : Int),
    999999⟩]))
private theorem b1_d0_h26 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x26 b1_d0_t26 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x27`. -/
noncomputable def b1_d0_x27 : CBox6 := ⟨vec6 ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t27`. -/
noncomputable def b1_d0_t27 : LpTreeL2Plus :=
  .bisect 2 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16842993 : Int), 999999⟩,
    ⟨(16843060 : Int), 999999⟩, ⟨(15154188 : Int), 999999⟩, ⟨(18377326 : Int), 999999⟩]) (.k2t 0
    [⟨(17475011 : Int), 999999⟩, ⟨(17475081 : Int), 999999⟩, ⟨(15788070 : Int), 999999⟩, ⟨(19012937
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17447196 : Int), 999999⟩, ⟨(17447266 :
    Int), 999999⟩, ⟨(15678148 : Int), 999999⟩, ⟨(19052766 : Int), 999999⟩]) (.k2t 0 [⟨(18103404 :
    Int), 999999⟩, ⟨(18103477 : Int), 999999⟩, ⟨(16323938 : Int), 999999⟩, ⟨(19723049 : Int),
    999999⟩]))
private theorem b1_d0_h27 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x27 b1_d0_t27 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x28`. -/
noncomputable def b1_d0_x28 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t28`. -/
noncomputable def b1_d0_t28 : LpTreeL2Plus := .bisect 0 ⟨(19 : Int), 7⟩ b1_d0_t26 b1_d0_t27
private theorem b1_d0_h28 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x28 b1_d0_t28 = true :=
  checkTree2B_bisect_eq b1_d0_x26 b1_d0_x27 (by decide +kernel) b1_d0_h26 b1_d0_h27
/-- Six-coordinate rational domain for upstream entry `b1_d0_x29`. -/
noncomputable def b1_d0_x29 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t29`. -/
noncomputable def b1_d0_t29 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b1_d0_t25 b1_d0_t28
private theorem b1_d0_h29 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x29 b1_d0_t29 = true :=
  checkTree2B_bisect_eq b1_d0_x25 b1_d0_x28 (by decide +kernel) b1_d0_h25 b1_d0_h28
/-- Six-coordinate rational domain for upstream entry `b1_d0_x30`. -/
noncomputable def b1_d0_x30 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t30`. -/
noncomputable def b1_d0_t30 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16143631 : Int), 999999⟩,
    ⟨(16143695 : Int), 999999⟩, ⟨(14658338 : Int), 999999⟩, ⟨(17503405 : Int), 999999⟩]) (.k2t 0
    [⟨(16400923 : Int), 999999⟩, ⟨(16400988 : Int), 999999⟩, ⟨(14903172 : Int), 999999⟩, ⟨(17772971
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16862017 : Int), 999999⟩, ⟨(16862084 :
    Int), 999999⟩, ⟨(15359414 : Int), 999999⟩, ⟨(18241334 : Int), 999999⟩]) (.k2t 0 [⟨(17156341 :
    Int), 999999⟩, ⟨(17156410 : Int), 999999⟩, ⟨(15628747 : Int), 999999⟩, ⟨(18558693 : Int),
    999999⟩]))
private theorem b1_d0_h30 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x30 b1_d0_t30 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x31`. -/
noncomputable def b1_d0_x31 : CBox6 := ⟨vec6 ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t31`. -/
noncomputable def b1_d0_t31 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16593309 : Int), 999999⟩,
    ⟨(16593375 : Int), 999999⟩, ⟨(14928376 : Int), 999999⟩, ⟨(18105856 : Int), 999999⟩]) (.k2t 0
    [⟨(16959805 : Int), 999999⟩, ⟨(16959872 : Int), 999999⟩, ⟨(15252636 : Int), 999999⟩, ⟨(18510262
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17324571 : Int), 999999⟩, ⟨(17324641 :
    Int), 999999⟩, ⟨(15655810 : Int), 999999⟩, ⟨(18846219 : Int), 999999⟩]) (.k2t 0 [⟨(17722212 :
    Int), 999999⟩, ⟨(17722283 : Int), 999999⟩, ⟨(15999761 : Int), 999999⟩, ⟨(19291559 : Int),
    999999⟩]))
private theorem b1_d0_h31 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x31 b1_d0_t31 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x32`. -/
noncomputable def b1_d0_x32 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t32`. -/
noncomputable def b1_d0_t32 : LpTreeL2Plus := .bisect 0 ⟨(19 : Int), 7⟩ b1_d0_t30 b1_d0_t31
private theorem b1_d0_h32 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x32 b1_d0_t32 = true :=
  checkTree2B_bisect_eq b1_d0_x30 b1_d0_x31 (by decide +kernel) b1_d0_h30 b1_d0_h31
/-- Six-coordinate rational domain for upstream entry `b1_d0_x33`. -/
noncomputable def b1_d0_x33 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t33`. -/
noncomputable def b1_d0_t33 : LpTreeL2Plus :=
  .bisect 2 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17520623 : Int), 999999⟩,
    ⟨(17520693 : Int), 999999⟩, ⟨(15997693 : Int), 999999⟩, ⟨(18921447 : Int), 999999⟩]) (.k2t 0
    [⟨(17852732 : Int), 999999⟩, ⟨(17852803 : Int), 999999⟩, ⟨(16292674 : Int), 999999⟩, ⟨(19287090
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(18158851 : Int), 999999⟩, ⟨(18158924 :
    Int), 999999⟩, ⟨(16522991 : Int), 999999⟩, ⟨(19659136 : Int), 999999⟩]) (.k2t 0 [⟨(18533056 :
    Int), 999999⟩, ⟨(18533131 : Int), 999999⟩, ⟨(16838519 : Int), 999999⟩, ⟨(20085215 : Int),
    999999⟩]))
private theorem b1_d0_h33 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x33 b1_d0_t33 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x34`. -/
noncomputable def b1_d0_x34 : CBox6 := ⟨vec6 ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t34`. -/
noncomputable def b1_d0_t34 : LpTreeL2Plus :=
  .bisect 2 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17998380 : Int), 999999⟩,
    ⟨(17998452 : Int), 999999⟩, ⟨(16321637 : Int), 999999⟩, ⟨(19531784 : Int), 999999⟩]) (.k2t 0
    [⟨(18428595 : Int), 999999⟩, ⟨(18428669 : Int), 999999⟩, ⟨(16686987 : Int), 999999⟩, ⟨(20019339
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(18655678 : Int), 999999⟩, ⟨(18655752 :
    Int), 999999⟩, ⟨(16873731 : Int), 999999⟩, ⟨(20281743 : Int), 999999⟩]) (.k2t 0 [⟨(19122977 :
    Int), 999999⟩, ⟨(19123053 : Int), 999999⟩, ⟨(17255730 : Int), 999999⟩, ⟨(20823537 : Int),
    999999⟩]))
private theorem b1_d0_h34 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x34 b1_d0_t34 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_d0_x35`. -/
noncomputable def b1_d0_x35 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t35`. -/
noncomputable def b1_d0_t35 : LpTreeL2Plus := .bisect 0 ⟨(19 : Int), 7⟩ b1_d0_t33 b1_d0_t34
private theorem b1_d0_h35 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x35 b1_d0_t35 = true :=
  checkTree2B_bisect_eq b1_d0_x33 b1_d0_x34 (by decide +kernel) b1_d0_h33 b1_d0_h34
/-- Six-coordinate rational domain for upstream entry `b1_d0_x36`. -/
noncomputable def b1_d0_x36 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t36`. -/
noncomputable def b1_d0_t36 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b1_d0_t32 b1_d0_t35
private theorem b1_d0_h36 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x36 b1_d0_t36 = true :=
  checkTree2B_bisect_eq b1_d0_x32 b1_d0_x35 (by decide +kernel) b1_d0_h32 b1_d0_h35
/-- Six-coordinate rational domain for upstream entry `b1_d0_x37`. -/
noncomputable def b1_d0_x37 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t37`. -/
noncomputable def b1_d0_t37 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b1_d0_t29 b1_d0_t36
private theorem b1_d0_h37 : checkTree2B (evalDirtyDeriv0AJ aB1) b1_d0_x37 b1_d0_t37 = true :=
  checkTree2B_bisect_eq b1_d0_x29 b1_d0_x36 (by decide +kernel) b1_d0_h29 b1_d0_h36
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_d0_t38`. -/
noncomputable def b1_d0_t38 : LpTreeL2Plus := .bisect 0 ⟨(9 : Int), 3⟩ b1_d0_t22 b1_d0_t37
theorem cert_b1_d0 : checkTree2B (evalDirtyDeriv0AJ aB1) boxPin35 b1_d0_t38 = true :=
  checkTree2B_bisect_eq b1_d0_x22 b1_d0_x37 (by decide +kernel) b1_d0_h22 b1_d0_h37
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b1_d0`. -/
noncomputable abbrev tree_b1_d0 : LpTreeL2Plus := b1_d0_t38

/-! ### b1_main (36 evals, batch ≤ 6) -/
/-- Six-coordinate rational domain for upstream entry `b1_main_x0`. -/
noncomputable def b1_main_x0 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t0`. -/
noncomputable def b1_main_t0 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(14094554 : Int), 999999⟩,
    ⟨(14094610 : Int), 999999⟩, ⟨(13304237 : Int), 999999⟩, ⟨(14842909 : Int), 999999⟩]) (.k2t 0
    [⟨(14047449 : Int), 999999⟩, ⟨(14047506 : Int), 999999⟩, ⟨(13373563 : Int), 999999⟩, ⟨(14690514
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(14724701 : Int), 999999⟩, ⟨(14724760 :
    Int), 999999⟩, ⟨(13917023 : Int), 999999⟩, ⟨(15490385 : Int), 999999⟩]) (.k2t 0 [⟨(14743866 :
    Int), 999999⟩, ⟨(14743925 : Int), 999999⟩, ⟨(14109853 : Int), 999999⟩, ⟨(15351779 : Int),
    999999⟩]))
private theorem b1_main_h0 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x0 b1_main_t0 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_main_x1`. -/
noncomputable def b1_main_x1 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t1`. -/
noncomputable def b1_main_t1 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(14422583 : Int), 999999⟩,
    ⟨(14422641 : Int), 999999⟩, ⟨(13697107 : Int), 999999⟩, ⟨(15113335 : Int), 999999⟩]) (.k2t 0
    [⟨(14296619 : Int), 999999⟩, ⟨(14296676 : Int), 999999⟩, ⟨(13643096 : Int), 999999⟩, ⟨(14921607
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15082026 : Int), 999999⟩, ⟨(15082087 :
    Int), 999999⟩, ⟨(14343229 : Int), 999999⟩, ⟨(15786348 : Int), 999999⟩]) (.k2t 0 [⟨(15032510 :
    Int), 999999⟩, ⟨(15032570 : Int), 999999⟩, ⟨(14417666 : Int), 999999⟩, ⟨(15623238 : Int),
    999999⟩]))
private theorem b1_main_h1 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x1 b1_main_t1 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_main_x2`. -/
noncomputable def b1_main_x2 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t2`. -/
noncomputable def b1_main_t2 : LpTreeL2Plus := .bisect 1 ⟨(17 : Int), 7⟩ b1_main_t0 b1_main_t1
private theorem b1_main_h2 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x2 b1_main_t2 =
    true :=

  checkTree2B_bisect_eq b1_main_x0 b1_main_x1 (by decide +kernel) b1_main_h0 b1_main_h1
/-- Six-coordinate rational domain for upstream entry `b1_main_x3`. -/
noncomputable def b1_main_x3 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t3`. -/
noncomputable def b1_main_t3 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(15197937 : Int), 999999⟩, ⟨(15197998 : Int), 999999⟩, ⟨(14528156 : Int), 999999⟩, ⟨(15839484
    : Int), 999999⟩]) (.k2t 0 [⟨(15333101 : Int), 999999⟩, ⟨(15333162 : Int), 999999⟩, ⟨(14675304 :
    Int), 999999⟩, ⟨(15963880 : Int), 999999⟩])) (.k2t 0 [⟨(15367201 : Int), 999999⟩, ⟨(15367262 :
    Int), 999999⟩, ⟨(14772561 : Int), 999999⟩, ⟨(15939736 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(15671876 : Int), 999999⟩, ⟨(15671938 : Int), 999999⟩, ⟨(14906903 : Int), 999999⟩,
    ⟨(16401273 : Int), 999999⟩]) (.k2t 0 [⟨(15696116 : Int), 999999⟩, ⟨(15696179 : Int), 999999⟩,
    ⟨(15119529 : Int), 999999⟩, ⟨(16252325 : Int), 999999⟩]))
private theorem b1_main_h3 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x3 b1_main_t3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_main_x4`. -/
noncomputable def b1_main_x4 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t4`. -/
noncomputable def b1_main_t4 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(15689024 : Int), 999999⟩, ⟨(15689087 : Int), 999999⟩, ⟨(14976735 : Int), 999999⟩, ⟨(16370415
    : Int), 999999⟩]) (.quad 0 [⟨(15872167 : Int), 999999⟩, ⟨(15872231 : Int), 999999⟩, ⟨(15158466 :
    Int), 999999⟩, ⟨(16555195 : Int), 999999⟩])) (.bisect 2 ⟨(24 : Int), 9⟩ (.k2t 0 [⟨(15704229 :
    Int), 999999⟩, ⟨(15704291 : Int), 999999⟩, ⟨(15391385 : Int), 999999⟩, ⟨(16011025 : Int),
    999999⟩]) (.k2t 0 [⟨(16002305 : Int), 999999⟩, ⟨(16002369 : Int), 999999⟩, ⟨(15432801 : Int),
    999999⟩, ⟨(16552292 : Int), 999999⟩]))) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16224471 : Int),
    999999⟩, ⟨(16224536 : Int), 999999⟩, ⟨(15371046 : Int), 999999⟩, ⟨(17035263 : Int), 999999⟩])
    (.k2t 0 [⟨(16326848 : Int), 999999⟩, ⟨(16326913 : Int), 999999⟩, ⟨(15732030 : Int), 999999⟩,
    ⟨(16900811 : Int), 999999⟩]))
private theorem b1_main_h4 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x4 b1_main_t4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_main_x5`. -/
noncomputable def b1_main_x5 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t5`. -/
noncomputable def b1_main_t5 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b1_main_t3 b1_main_t4
private theorem b1_main_h5 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x5 b1_main_t5 =
    true :=

  checkTree2B_bisect_eq b1_main_x3 b1_main_x4 (by decide +kernel) b1_main_h3 b1_main_h4
/-- Six-coordinate rational domain for upstream entry `b1_main_x6`. -/
noncomputable def b1_main_x6 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t6`. -/
noncomputable def b1_main_t6 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b1_main_t2 b1_main_t5
private theorem b1_main_h6 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x6 b1_main_t6 =
    true :=

  checkTree2B_bisect_eq b1_main_x2 b1_main_x5 (by decide +kernel) b1_main_h2 b1_main_h5
/-- Six-coordinate rational domain for upstream entry `b1_main_x7`. -/
noncomputable def b1_main_x7 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t7`. -/
noncomputable def b1_main_t7 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(14616564 : Int), 999999⟩,
    ⟨(14616623 : Int), 999999⟩, ⟨(13852733 : Int), 999999⟩, ⟨(15342476 : Int), 999999⟩]) (.k2t 0
    [⟨(14390445 : Int), 999999⟩, ⟨(14390503 : Int), 999999⟩, ⟨(13754999 : Int), 999999⟩, ⟨(14999055
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15312512 : Int), 999999⟩, ⟨(15312573 :
    Int), 999999⟩, ⟨(14634851 : Int), 999999⟩, ⟨(15961491 : Int), 999999⟩]) (.k2t 0 [⟨(15175321 :
    Int), 999999⟩, ⟨(15175382 : Int), 999999⟩, ⟨(14578245 : Int), 999999⟩, ⟨(15749841 : Int),
    999999⟩]))
private theorem b1_main_h7 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x7 b1_main_t7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_main_x8`. -/
noncomputable def b1_main_x8 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t8`. -/
noncomputable def b1_main_t8 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(14715587 : Int), 999999⟩, ⟨(14715646 : Int), 999999⟩, ⟨(14141646 : Int), 999999⟩, ⟨(15268030
    : Int), 999999⟩]) (.k2t 0 [⟨(14563818 : Int), 999999⟩, ⟨(14563876 : Int), 999999⟩, ⟨(13761744 :
    Int), 999999⟩, ⟨(15324029 : Int), 999999⟩])) (.k2t 0 [⟨(14287590 : Int), 999999⟩, ⟨(14287647 :
    Int), 999999⟩, ⟨(13409082 : Int), 999999⟩, ⟨(15115185 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(15398029 : Int), 999999⟩, ⟨(15398091 : Int), 999999⟩, ⟨(14627999 : Int), 999999⟩,
    ⟨(16131408 : Int), 999999⟩]) (.k2t 0 [⟨(15139160 : Int), 999999⟩, ⟨(15139220 : Int), 999999⟩,
    ⟨(14381952 : Int), 999999⟩, ⟨(15860321 : Int), 999999⟩]))
private theorem b1_main_h8 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x8 b1_main_t8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_main_x9`. -/
noncomputable def b1_main_x9 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t9`. -/
noncomputable def b1_main_t9 : LpTreeL2Plus := .bisect 1 ⟨(19 : Int), 7⟩ b1_main_t7 b1_main_t8
private theorem b1_main_h9 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x9 b1_main_t9 =
    true :=

  checkTree2B_bisect_eq b1_main_x7 b1_main_x8 (by decide +kernel) b1_main_h7 b1_main_h8
/-- Six-coordinate rational domain for upstream entry `b1_main_x10`. -/
noncomputable def b1_main_x10 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t10`. -/
noncomputable def b1_main_t10 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15939460 : Int), 999999⟩,
    ⟨(15939524 : Int), 999999⟩, ⟨(15247410 : Int), 999999⟩, ⟨(16602755 : Int), 999999⟩]) (.k2t 0
    [⟨(15887100 : Int), 999999⟩, ⟨(15887163 : Int), 999999⟩, ⟨(15327856 : Int), 999999⟩, ⟨(16427381
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16073357 : Int), 999999⟩, ⟨(16073421 :
    Int), 999999⟩, ⟨(15401550 : Int), 999999⟩, ⟨(16718257 : Int), 999999⟩]) (.k2t 0 [⟨(15914339 :
    Int), 999999⟩, ⟨(15914403 : Int), 999999⟩, ⟨(15270633 : Int), 999999⟩, ⟨(16533069 : Int),
    999999⟩]))
private theorem b1_main_h10 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x10 b1_main_t10 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_main_x11`. -/
noncomputable def b1_main_x11 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t11`. -/
noncomputable def b1_main_t11 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16533368 : Int), 999999⟩,
    ⟨(16533435 : Int), 999999⟩, ⟨(15738897 : Int), 999999⟩, ⟨(17291444 : Int), 999999⟩]) (.k2t 0
    [⟨(16569862 : Int), 999999⟩, ⟨(16569928 : Int), 999999⟩, ⟨(15987293 : Int), 999999⟩, ⟨(17132702
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16719307 : Int), 999999⟩, ⟨(16719374 :
    Int), 999999⟩, ⟨(15964264 : Int), 999999⟩, ⟨(17441765 : Int), 999999⟩]) (.k2t 0 [⟨(16663389 :
    Int), 999999⟩, ⟨(16663455 : Int), 999999⟩, ⟨(16064814 : Int), 999999⟩, ⟨(17241264 : Int),
    999999⟩]))
private theorem b1_main_h11 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x11 b1_main_t11 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b1_main_x12`. -/
noncomputable def b1_main_x12 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t12`. -/
noncomputable def b1_main_t12 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b1_main_t10 b1_main_t11
private theorem b1_main_h12 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x12 b1_main_t12
    = true :=

  checkTree2B_bisect_eq b1_main_x10 b1_main_x11 (by decide +kernel) b1_main_h10 b1_main_h11
/-- Six-coordinate rational domain for upstream entry `b1_main_x13`. -/
noncomputable def b1_main_x13 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t13`. -/
noncomputable def b1_main_t13 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b1_main_t9 b1_main_t12
private theorem b1_main_h13 : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) b1_main_x13 b1_main_t13
    = true :=

  checkTree2B_bisect_eq b1_main_x9 b1_main_x12 (by decide +kernel) b1_main_h9 b1_main_h12
/-- Interval proof tree for the linear-programming inequality for upstream entry `b1_main_t14`. -/
noncomputable def b1_main_t14 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b1_main_t6 b1_main_t13
theorem cert_b1_main : checkTree2B (evalEulerTaumAAJ aB1 cB1d cyB1d) boxPin035 b1_main_t14 = true :=
  checkTree2B_bisect_eq b1_main_x6 b1_main_x13 (by decide +kernel) b1_main_h6 b1_main_h13
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b1_main`. -/
noncomputable abbrev tree_b1_main : LpTreeL2Plus := b1_main_t14

/-! ### b2_d3 (8 evals, batch ≤ 20) -/
/-- Compiled formulas evaluated at each interval leaf for upstream entry `dag_b2_d3`. -/
noncomputable def dag_b2_d3 : List (Nat → List QR → List (NNode 6)) := [mkCleanDerivAdapter 0 false aB2]
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d3_t0`. -/
noncomputable def b2_d3_t0 : LpTreeL2Plus :=
  .bisect 2 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 0 ⟨(9 : Int), 3⟩ (.k2t 0 []) (.k2t 0
    [])) (.bisect 0 ⟨(9 : Int), 3⟩ (.k2t 0 []) (.k2t 0 []))) (.bisect 1 ⟨(9 : Int), 3⟩ (.monoPin 4
    false 0 [] (.quad 0 [])) (.bisect 0 ⟨(9 : Int), 3⟩ (.k2t 0 []) (.k2t 0 [])))
theorem cert_b2_d3 : checkLpTreeFlat56 dag_b2_d3 none [] boxFull b2_d3_t0 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b2_d3`. -/
noncomputable abbrev tree_b2_d3 : LpTreeL2Plus := b2_d3_t0

/-! ### b2_d5 (59 evals, batch ≤ 6) -/
/-- Six-coordinate rational domain for upstream entry `b2_d5_x0`. -/
noncomputable def b2_d5_x0 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t0`. -/
noncomputable def b2_d5_t0 : LpTreeL2Plus :=
  .bisect 5 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15592792 : Int), 999999⟩,
    ⟨(15592855 : Int), 999999⟩, ⟨(11469306 : Int), 999999⟩, ⟨(18834230 : Int), 999999⟩]) (.quad 0
    [⟨(16038015 : Int), 999999⟩, ⟨(16038079 : Int), 999999⟩, ⟨(11815991 : Int), 999999⟩, ⟨(19360300
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.quad 0 [⟨(16632579 : Int), 999999⟩, ⟨(16632645 :
    Int), 999999⟩, ⟨(12445473 : Int), 999999⟩, ⟨(19959928 : Int), 999999⟩]) (.k2t 0 [⟨(17180814 :
    Int), 999999⟩, ⟨(17180882 : Int), 999999⟩, ⟨(12895349 : Int), 999999⟩, ⟨(20593059 : Int),
    999999⟩]))
private theorem b2_d5_h0 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x0 b2_d5_t0 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x1`. -/
noncomputable def b2_d5_x1 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(9 : Int), 3⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t1`. -/
noncomputable def b2_d5_t1 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16525156 : Int), 999999⟩,
    ⟨(16525222 : Int), 999999⟩, ⟨(13221715 : Int), 999999⟩, ⟨(19270463 : Int), 999999⟩]) (.k2t 0
    [⟨(17089628 : Int), 999999⟩, ⟨(17089697 : Int), 999999⟩, ⟨(13696126 : Int), 999999⟩, ⟨(19913063
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17006648 : Int), 999999⟩, ⟨(17006716 :
    Int), 999999⟩, ⟨(13618274 : Int), 999999⟩, ⟨(19824174 : Int), 999999⟩]) (.k2t 0 [⟨(17627729 :
    Int), 999999⟩, ⟨(17627799 : Int), 999999⟩, ⟨(14160377 : Int), 999999⟩, ⟨(20517328 : Int),
    999999⟩]))
private theorem b2_d5_h1 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x1 b2_d5_t1 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x2`. -/
noncomputable def b2_d5_x2 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t2`. -/
noncomputable def b2_d5_t2 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.monoPin 4 false 0 [⟨(17859074 : Int), 999999⟩, ⟨(17859145 : Int),
    999999⟩, ⟨(13499154 : Int), 999999⟩, ⟨(21346417 : Int), 999999⟩] (.k2t 0 [⟨(17443627 : Int),
    999999⟩, ⟨(17443697 : Int), 999999⟩, ⟨(14305916 : Int), 999999⟩, ⟨(20097370 : Int), 999999⟩]))
    (.monoPin 4 false 0 [⟨(18480439 : Int), 999999⟩, ⟨(18480513 : Int), 999999⟩, ⟨(14014336 : Int),
    999999⟩, ⟨(22060270 : Int), 999999⟩] (.k2t 0 [⟨(18082788 : Int), 999999⟩, ⟨(18082860 : Int),
    999999⟩, ⟨(14869758 : Int), 999999⟩, ⟨(20805485 : Int), 999999⟩]))
private theorem b2_d5_h2 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x2 b2_d5_t2 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x3`. -/
noncomputable def b2_d5_x3 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t3`. -/
noncomputable def b2_d5_t3 : LpTreeL2Plus := .bisect 5 ⟨(9 : Int), 3⟩ b2_d5_t1 b2_d5_t2
private theorem b2_d5_h3 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x3 b2_d5_t3 = true
    :=

  checkTree2B_bisect_eq b2_d5_x1 b2_d5_x2 (by decide +kernel) b2_d5_h1 b2_d5_h2
/-- Six-coordinate rational domain for upstream entry `b2_d5_x4`. -/
noncomputable def b2_d5_x4 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t4`. -/
noncomputable def b2_d5_t4 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b2_d5_t0 b2_d5_t3
private theorem b2_d5_h4 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x4 b2_d5_t4 = true
    :=

  checkTree2B_bisect_eq b2_d5_x0 b2_d5_x3 (by decide +kernel) b2_d5_h0 b2_d5_h3
/-- Six-coordinate rational domain for upstream entry `b2_d5_x5`. -/
noncomputable def b2_d5_x5 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(9 : Int), 3⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t5`. -/
noncomputable def b2_d5_t5 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16015655 : Int), 999999⟩,
    ⟨(16015719 : Int), 999999⟩, ⟨(12683523 : Int), 999999⟩, ⟨(18765219 : Int), 999999⟩]) (.k2t 0
    [⟨(16684822 : Int), 999999⟩, ⟨(16684889 : Int), 999999⟩, ⟨(13312168 : Int), 999999⟩, ⟨(19482192
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16169727 : Int), 999999⟩, ⟨(16169792 :
    Int), 999999⟩, ⟨(12388727 : Int), 999999⟩, ⟨(19220889 : Int), 999999⟩]) (.k2t 0 [⟨(16923649 :
    Int), 999999⟩, ⟨(16923716 : Int), 999999⟩, ⟨(13351763 : Int), 999999⟩, ⟨(19863367 : Int),
    999999⟩]))
private theorem b2_d5_h5 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x5 b2_d5_t5 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x6`. -/
noncomputable def b2_d5_x6 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t6`. -/
noncomputable def b2_d5_t6 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.quad 0 [⟨(17618419 : Int), 999999⟩, ⟨(17618490 : Int), 999999⟩,
    ⟨(13219082 : Int), 999999⟩, ⟨(21120531 : Int), 999999⟩]) (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0
    [⟨(17550835 : Int), 999999⟩, ⟨(17550905 : Int), 999999⟩, ⟨(13969946 : Int), 999999⟩, ⟨(20516033
    : Int), 999999⟩]) (.k2t 0 [⟨(18330819 : Int), 999999⟩, ⟨(18330892 : Int), 999999⟩, ⟨(14683689 :
    Int), 999999⟩, ⟨(21364241 : Int), 999999⟩]))
private theorem b2_d5_h6 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x6 b2_d5_t6 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x7`. -/
noncomputable def b2_d5_x7 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t7`. -/
noncomputable def b2_d5_t7 : LpTreeL2Plus := .bisect 5 ⟨(9 : Int), 3⟩ b2_d5_t5 b2_d5_t6
private theorem b2_d5_h7 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x7 b2_d5_t7 = true
    :=

  checkTree2B_bisect_eq b2_d5_x5 b2_d5_x6 (by decide +kernel) b2_d5_h5 b2_d5_h6
/-- Six-coordinate rational domain for upstream entry `b2_d5_x8`. -/
noncomputable def b2_d5_x8 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(9 : Int), 3⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t8`. -/
noncomputable def b2_d5_t8 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17375883 : Int), 999999⟩,
    ⟨(17375953 : Int), 999999⟩, ⟨(13896003 : Int), 999999⟩, ⟨(20266894 : Int), 999999⟩]) (.k2t 0
    [⟨(18058721 : Int), 999999⟩, ⟨(18058793 : Int), 999999⟩, ⟨(14511580 : Int), 999999⟩, ⟨(21015526
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17631969 : Int), 999999⟩, ⟨(17632040 :
    Int), 999999⟩, ⟨(13917428 : Int), 999999⟩, ⟨(20690126 : Int), 999999⟩]) (.k2t 0 [⟨(18388859 :
    Int), 999999⟩, ⟨(18388932 : Int), 999999⟩, ⟨(14617710 : Int), 999999⟩, ⟨(21508754 : Int),
    999999⟩]))
private theorem b2_d5_h8 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x8 b2_d5_t8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x9`. -/
noncomputable def b2_d5_x9 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t9`. -/
noncomputable def b2_d5_t9 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(18617564 : Int), 999999⟩,
    ⟨(18617638 : Int), 999999⟩, ⟨(15086831 : Int), 999999⟩, ⟨(21578198 : Int), 999999⟩]) (.k2t 0
    [⟨(19364345 : Int), 999999⟩, ⟨(19364422 : Int), 999999⟩, ⟨(15763308 : Int), 999999⟩, ⟨(22393701
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(19027563 : Int), 999999⟩, ⟨(19027639 :
    Int), 999999⟩, ⟨(15242849 : Int), 999999⟩, ⟨(22175568 : Int), 999999⟩]) (.k2t 0 [⟨(19826238 :
    Int), 999999⟩, ⟨(19826317 : Int), 999999⟩, ⟨(15981366 : Int), 999999⟩, ⟨(23038221 : Int),
    999999⟩]))
private theorem b2_d5_h9 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x9 b2_d5_t9 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x10`. -/
noncomputable def b2_d5_x10 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t10`. -/
noncomputable def b2_d5_t10 : LpTreeL2Plus := .bisect 5 ⟨(9 : Int), 3⟩ b2_d5_t8 b2_d5_t9
private theorem b2_d5_h10 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x10 b2_d5_t10 =
    true :=

  checkTree2B_bisect_eq b2_d5_x8 b2_d5_x9 (by decide +kernel) b2_d5_h8 b2_d5_h9
/-- Six-coordinate rational domain for upstream entry `b2_d5_x11`. -/
noncomputable def b2_d5_x11 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t11`. -/
noncomputable def b2_d5_t11 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b2_d5_t7 b2_d5_t10
private theorem b2_d5_h11 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x11 b2_d5_t11 =
    true :=

  checkTree2B_bisect_eq b2_d5_x7 b2_d5_x10 (by decide +kernel) b2_d5_h7 b2_d5_h10
/-- Six-coordinate rational domain for upstream entry `b2_d5_x12`. -/
noncomputable def b2_d5_x12 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t12`. -/
noncomputable def b2_d5_t12 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b2_d5_t4 b2_d5_t11
private theorem b2_d5_h12 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x12 b2_d5_t12 =
    true :=

  checkTree2B_bisect_eq b2_d5_x4 b2_d5_x11 (by decide +kernel) b2_d5_h4 b2_d5_h11
/-- Six-coordinate rational domain for upstream entry `b2_d5_x13`. -/
noncomputable def b2_d5_x13 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(9 : Int), 3⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t13`. -/
noncomputable def b2_d5_t13 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16274942 : Int), 999999⟩,
    ⟨(16275008 : Int), 999999⟩, ⟨(12871952 : Int), 999999⟩, ⟨(19080442 : Int), 999999⟩]) (.k2t 0
    [⟨(16820480 : Int), 999999⟩, ⟨(16820547 : Int), 999999⟩, ⟨(13386881 : Int), 999999⟩, ⟨(19663459
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16602573 : Int), 999999⟩, ⟨(16602640 :
    Int), 999999⟩, ⟨(12923237 : Int), 999999⟩, ⟨(19603160 : Int), 999999⟩]) (.k2t 0 [⟨(17226954 :
    Int), 999999⟩, ⟨(17227023 : Int), 999999⟩, ⟨(13527416 : Int), 999999⟩, ⟨(20261988 : Int),
    999999⟩]))
private theorem b2_d5_h13 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x13 b2_d5_t13 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x14`. -/
noncomputable def b2_d5_x14 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t14`. -/
noncomputable def b2_d5_t14 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17459447 : Int), 999999⟩,
    ⟨(17459516 : Int), 999999⟩, ⟨(14027048 : Int), 999999⟩, ⟨(20320182 : Int), 999999⟩]) (.k2t 0
    [⟨(18078265 : Int), 999999⟩, ⟨(18078338 : Int), 999999⟩, ⟨(14594359 : Int), 999999⟩, ⟨(20991797
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17904923 : Int), 999999⟩, ⟨(17904994 :
    Int), 999999⟩, ⟨(14204302 : Int), 999999⟩, ⟨(20962200 : Int), 999999⟩]) (.k2t 0 [⟨(18580771 :
    Int), 999999⟩, ⟨(18580846 : Int), 999999⟩, ⟨(14837572 : Int), 999999⟩, ⟨(21687331 : Int),
    999999⟩]))
private theorem b2_d5_h14 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x14 b2_d5_t14 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x15`. -/
noncomputable def b2_d5_x15 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t15`. -/
noncomputable def b2_d5_t15 : LpTreeL2Plus := .bisect 5 ⟨(9 : Int), 3⟩ b2_d5_t13 b2_d5_t14
private theorem b2_d5_h15 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x15 b2_d5_t15 =
    true :=

  checkTree2B_bisect_eq b2_d5_x13 b2_d5_x14 (by decide +kernel) b2_d5_h13 b2_d5_h14
/-- Six-coordinate rational domain for upstream entry `b2_d5_x16`. -/
noncomputable def b2_d5_x16 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(9 : Int), 3⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t16`. -/
noncomputable def b2_d5_t16 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17556743 : Int), 999999⟩,
    ⟨(17556813 : Int), 999999⟩, ⟨(14052732 : Int), 999999⟩, ⟨(20469551 : Int), 999999⟩]) (.k2t 0
    [⟨(18155053 : Int), 999999⟩, ⟨(18155126 : Int), 999999⟩, ⟨(14589064 : Int), 999999⟩, ⟨(21127582
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17939060 : Int), 999999⟩, ⟨(17939132 :
    Int), 999999⟩, ⟨(14171852 : Int), 999999⟩, ⟨(21042384 : Int), 999999⟩]) (.k2t 0 [⟨(18607642 :
    Int), 999999⟩, ⟨(18607716 : Int), 999999⟩, ⟨(14786814 : Int), 999999⟩, ⟨(21767926 : Int),
    999999⟩]))
private theorem b2_d5_h16 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x16 b2_d5_t16 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x17`. -/
noncomputable def b2_d5_x17 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t17`. -/
noncomputable def b2_d5_t17 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(18759111 : Int), 999999⟩,
    ⟨(18759186 : Int), 999999⟩, ⟨(15235443 : Int), 999999⟩, ⟨(21718507 : Int), 999999⟩]) (.k2t 0
    [⟨(19440629 : Int), 999999⟩, ⟨(19440707 : Int), 999999⟩, ⟨(15838284 : Int), 999999⟩, ⟨(22472849
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(19270205 : Int), 999999⟩, ⟨(19270282 :
    Int), 999999⟩, ⟨(15475266 : Int), 999999⟩, ⟨(22432159 : Int), 999999⟩]) (.k2t 0 [⟨(20001050 :
    Int), 999999⟩, ⟨(20001130 : Int), 999999⟩, ⟨(16144039 : Int), 999999⟩, ⟨(23226243 : Int),
    999999⟩]))
private theorem b2_d5_h17 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x17 b2_d5_t17 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x18`. -/
noncomputable def b2_d5_x18 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t18`. -/
noncomputable def b2_d5_t18 : LpTreeL2Plus := .bisect 5 ⟨(9 : Int), 3⟩ b2_d5_t16 b2_d5_t17
private theorem b2_d5_h18 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x18 b2_d5_t18 =
    true :=

  checkTree2B_bisect_eq b2_d5_x16 b2_d5_x17 (by decide +kernel) b2_d5_h16 b2_d5_h17
/-- Six-coordinate rational domain for upstream entry `b2_d5_x19`. -/
noncomputable def b2_d5_x19 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t19`. -/
noncomputable def b2_d5_t19 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b2_d5_t15 b2_d5_t18
private theorem b2_d5_h19 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x19 b2_d5_t19 =
    true :=

  checkTree2B_bisect_eq b2_d5_x15 b2_d5_x18 (by decide +kernel) b2_d5_h15 b2_d5_h18
/-- Six-coordinate rational domain for upstream entry `b2_d5_x20`. -/
noncomputable def b2_d5_x20 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(9 : Int), 3⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t20`. -/
noncomputable def b2_d5_t20 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17252409 : Int), 999999⟩,
    ⟨(17252478 : Int), 999999⟩, ⟨(13780319 : Int), 999999⟩, ⟨(20134480 : Int), 999999⟩]) (.k2t 0
    [⟨(17576130 : Int), 999999⟩, ⟨(17576201 : Int), 999999⟩, ⟨(13930157 : Int), 999999⟩, ⟨(20586277
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17740720 : Int), 999999⟩, ⟨(17740791 :
    Int), 999999⟩, ⟨(14010397 : Int), 999999⟩, ⟨(20812942 : Int), 999999⟩]) (.quad 0 [⟨(18158155 :
    Int), 999999⟩, ⟨(18158228 : Int), 999999⟩, ⟨(14246591 : Int), 999999⟩, ⟨(21365287 : Int),
    999999⟩]))
private theorem b2_d5_h20 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x20 b2_d5_t20 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x21`. -/
noncomputable def b2_d5_x21 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t21`. -/
noncomputable def b2_d5_t21 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(18593249 : Int), 999999⟩,
    ⟨(18593323 : Int), 999999⟩, ⟨(15052145 : Int), 999999⟩, ⟨(21560484 : Int), 999999⟩]) (.k2t 0
    [⟨(19019605 : Int), 999999⟩, ⟨(19019681 : Int), 999999⟩, ⟨(15285021 : Int), 999999⟩, ⟨(22132845
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(19156059 : Int), 999999⟩, ⟨(19156136 :
    Int), 999999⟩, ⟨(15362707 : Int), 999999⟩, ⟨(22313682 : Int), 999999⟩]) (.quad 0 [⟨(19652419 :
    Int), 999999⟩, ⟨(19652497 : Int), 999999⟩, ⟨(15661113 : Int), 999999⟩, ⟨(22960159 : Int),
    999999⟩]))
private theorem b2_d5_h21 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x21 b2_d5_t21 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x22`. -/
noncomputable def b2_d5_x22 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t22`. -/
noncomputable def b2_d5_t22 : LpTreeL2Plus := .bisect 5 ⟨(9 : Int), 3⟩ b2_d5_t20 b2_d5_t21
private theorem b2_d5_h22 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x22 b2_d5_t22 =
    true :=

  checkTree2B_bisect_eq b2_d5_x20 b2_d5_x21 (by decide +kernel) b2_d5_h20 b2_d5_h21
/-- Six-coordinate rational domain for upstream entry `b2_d5_x23`. -/
noncomputable def b2_d5_x23 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(9 : Int), 3⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t23`. -/
noncomputable def b2_d5_t23 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(18650196 : Int), 999999⟩,
    ⟨(18650270 : Int), 999999⟩, ⟨(15016239 : Int), 999999⟩, ⟨(21683540 : Int), 999999⟩]) (.k2t 0
    [⟨(19175931 : Int), 999999⟩, ⟨(19176008 : Int), 999999⟩, ⟨(15293635 : Int), 999999⟩, ⟨(22395120
    : Int), 999999⟩])) (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(19055463 : Int), 999999⟩, ⟨(19055540 :
    Int), 999999⟩, ⟨(15206257 : Int), 999999⟩, ⟨(22248485 : Int), 999999⟩]) (.k2t 0 [⟨(19664891 :
    Int), 999999⟩, ⟨(19664969 : Int), 999999⟩, ⟨(15560145 : Int), 999999⟩, ⟨(23049989 : Int),
    999999⟩]))
private theorem b2_d5_h23 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x23 b2_d5_t23 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x24`. -/
noncomputable def b2_d5_x24 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t24`. -/
noncomputable def b2_d5_t24 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.monoPin 4 false 0 [⟨(20370772 : Int), 999999⟩, ⟨(20370853 : Int),
    999999⟩, ⟨(15500336 : Int), 999999⟩, ⟨(24283348 : Int), 999999⟩] (.k2t 0 [⟨(19884953 : Int),
    999999⟩, ⟨(19885032 : Int), 999999⟩, ⟨(16388559 : Int), 999999⟩, ⟨(22852615 : Int), 999999⟩]))
    (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(20543361 : Int), 999999⟩, ⟨(20543443 : Int), 999999⟩,
    ⟨(16619957 : Int), 999999⟩, ⟨(23829414 : Int), 999999⟩]) (.k2t 0 [⟨(21217550 : Int), 999999⟩,
    ⟨(21217635 : Int), 999999⟩, ⟨(17041925 : Int), 999999⟩, ⟨(24697096 : Int), 999999⟩]))
private theorem b2_d5_h24 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x24 b2_d5_t24 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_d5_x25`. -/
noncomputable def b2_d5_x25 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t25`. -/
noncomputable def b2_d5_t25 : LpTreeL2Plus := .bisect 5 ⟨(9 : Int), 3⟩ b2_d5_t23 b2_d5_t24
private theorem b2_d5_h25 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x25 b2_d5_t25 =
    true :=

  checkTree2B_bisect_eq b2_d5_x23 b2_d5_x24 (by decide +kernel) b2_d5_h23 b2_d5_h24
/-- Six-coordinate rational domain for upstream entry `b2_d5_x26`. -/
noncomputable def b2_d5_x26 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t26`. -/
noncomputable def b2_d5_t26 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b2_d5_t22 b2_d5_t25
private theorem b2_d5_h26 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x26 b2_d5_t26 =
    true :=

  checkTree2B_bisect_eq b2_d5_x22 b2_d5_x25 (by decide +kernel) b2_d5_h22 b2_d5_h25
/-- Six-coordinate rational domain for upstream entry `b2_d5_x27`. -/
noncomputable def b2_d5_x27 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(63 : Int), 24⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t27`. -/
noncomputable def b2_d5_t27 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b2_d5_t19 b2_d5_t26
private theorem b2_d5_h27 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) b2_d5_x27 b2_d5_t27 =
    true :=

  checkTree2B_bisect_eq b2_d5_x19 b2_d5_x26 (by decide +kernel) b2_d5_h19 b2_d5_h26
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_d5_t28`. -/
noncomputable def b2_d5_t28 : LpTreeL2Plus := .bisect 0 ⟨(9 : Int), 3⟩ b2_d5_t12 b2_d5_t27
theorem cert_b2_d5 : checkTree2B (evalCleanDerivLin2AJ ⟨-3, 39⟩ aB2) boxPin3 b2_d5_t28 = true :=
  checkTree2B_bisect_eq b2_d5_x12 b2_d5_x27 (by decide +kernel) b2_d5_h12 b2_d5_h27
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b2_d5`. -/
noncomputable abbrev tree_b2_d5 : LpTreeL2Plus := b2_d5_t28

/-! ### b2_main (118 evals, batch ≤ 6) -/
/-- Six-coordinate rational domain for upstream entry `b2_main_x0`. -/
noncomputable def b2_main_x0 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t0`. -/
noncomputable def b2_main_t0 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(14312707 : Int), 999999⟩, ⟨(14312764 : Int), 999999⟩, ⟨(13203685 : Int), 999999⟩, ⟨(15341830
    : Int), 999999⟩]) (.k2t 0 [⟨(14392401 : Int), 999999⟩, ⟨(14392458 : Int), 999999⟩, ⟨(13270549 :
    Int), 999999⟩, ⟨(15432979 : Int), 999999⟩])) (.k2t 0 [⟨(14369915 : Int), 999999⟩, ⟨(14369972 :
    Int), 999999⟩, ⟨(13238656 : Int), 999999⟩, ⟨(15418456 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0 [⟨(14746452 : Int), 999999⟩, ⟨(14746511 : Int), 999999⟩,
    ⟨(13618567 : Int), 999999⟩, ⟨(15794059 : Int), 999999⟩]) (.k2t 0 [⟨(14892487 : Int), 999999⟩,
    ⟨(14892547 : Int), 999999⟩, ⟨(13747887 : Int), 999999⟩, ⟨(15955249 : Int), 999999⟩])) (.k2t 0
    [⟨(14933812 : Int), 999999⟩, ⟨(14933872 : Int), 999999⟩, ⟨(13850580 : Int), 999999⟩, ⟨(15943680
    : Int), 999999⟩]))
private theorem b2_main_h0 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x0 b2_main_t0 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x1`. -/
noncomputable def b2_main_x1 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t1`. -/
noncomputable def b2_main_t1 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(14700633 : Int), 999999⟩, ⟨(14700692 : Int), 999999⟩, ⟨(13610843 : Int), 999999⟩, ⟨(15715093
    : Int), 999999⟩]) (.k2t 0 [⟨(14734449 : Int), 999999⟩, ⟨(14734508 : Int), 999999⟩, ⟨(13607813 :
    Int), 999999⟩, ⟨(15780919 : Int), 999999⟩])) (.k2t 0 [⟨(14660265 : Int), 999999⟩, ⟨(14660323 :
    Int), 999999⟩, ⟨(13502726 : Int), 999999⟩, ⟨(15732930 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(15277583 : Int), 999999⟩, ⟨(15277644 : Int), 999999⟩, ⟨(13964242 : Int), 999999⟩,
    ⟨(16486698 : Int), 999999⟩]) (.k2t 0 [⟨(15307077 : Int), 999999⟩, ⟨(15307139 : Int), 999999⟩,
    ⟨(14200080 : Int), 999999⟩, ⟨(16339311 : Int), 999999⟩]))
private theorem b2_main_h1 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x1 b2_main_t1 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x2`. -/
noncomputable def b2_main_x2 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t2`. -/
noncomputable def b2_main_t2 : LpTreeL2Plus := .bisect 1 ⟨(17 : Int), 7⟩ b2_main_t0 b2_main_t1
private theorem b2_main_h2 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x2 b2_main_t2 =
    true :=

  checkTree2B_bisect_eq b2_main_x0 b2_main_x1 (by decide +kernel) b2_main_h0 b2_main_h1
/-- Six-coordinate rational domain for upstream entry `b2_main_x3`. -/
noncomputable def b2_main_x3 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t3`. -/
noncomputable def b2_main_t3 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(14925881 : Int), 999999⟩, ⟨(14925941 : Int), 999999⟩, ⟨(13820051 : Int), 999999⟩, ⟨(15955315
    : Int), 999999⟩]) (.k2t 0 [⟨(15045098 : Int), 999999⟩, ⟨(15045158 : Int), 999999⟩, ⟨(13924181 :
    Int), 999999⟩, ⟨(16088169 : Int), 999999⟩])) (.k2t 0 [⟨(15062933 : Int), 999999⟩, ⟨(15062993 :
    Int), 999999⟩, ⟨(13976699 : Int), 999999⟩, ⟨(16076002 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(15484029 : Int), 999999⟩, ⟨(15484091 : Int), 999999⟩, ⟨(14137643 : Int), 999999⟩,
    ⟨(16722428 : Int), 999999⟩]) (.k2t 0 [⟨(15625036 : Int), 999999⟩, ⟨(15625099 : Int), 999999⟩,
    ⟨(14553371 : Int), 999999⟩, ⟨(16627841 : Int), 999999⟩]))
private theorem b2_main_h3 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x3 b2_main_t3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x4`. -/
noncomputable def b2_main_x4 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t4`. -/
noncomputable def b2_main_t4 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(15337579 : Int), 999999⟩, ⟨(15337640 : Int), 999999⟩, ⟨(14246404 : Int), 999999⟩, ⟨(16356184
    : Int), 999999⟩]) (.k2t 0 [⟨(15417290 : Int), 999999⟩, ⟨(15417352 : Int), 999999⟩, ⟨(14317040 :
    Int), 999999⟩, ⟨(16444154 : Int), 999999⟩])) (.k2t 0 [⟨(15390034 : Int), 999999⟩, ⟨(15390096 :
    Int), 999999⟩, ⟨(14279508 : Int), 999999⟩, ⟨(16425715 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(15946232 : Int), 999999⟩, ⟨(15946296 : Int), 999999⟩, ⟨(14621532 : Int), 999999⟩,
    ⟨(17169094 : Int), 999999⟩]) (.k2t 0 [⟨(16030032 : Int), 999999⟩, ⟨(16030096 : Int), 999999⟩,
    ⟨(14961160 : Int), 999999⟩, ⟨(17032024 : Int), 999999⟩]))
private theorem b2_main_h4 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x4 b2_main_t4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x5`. -/
noncomputable def b2_main_x5 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t5`. -/
noncomputable def b2_main_t5 : LpTreeL2Plus := .bisect 1 ⟨(17 : Int), 7⟩ b2_main_t3 b2_main_t4
private theorem b2_main_h5 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x5 b2_main_t5 =
    true :=

  checkTree2B_bisect_eq b2_main_x3 b2_main_x4 (by decide +kernel) b2_main_h3 b2_main_h4
/-- Six-coordinate rational domain for upstream entry `b2_main_x6`. -/
noncomputable def b2_main_x6 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t6`. -/
noncomputable def b2_main_t6 : LpTreeL2Plus := .bisect 2 ⟨(17 : Int), 7⟩ b2_main_t2 b2_main_t5
private theorem b2_main_h6 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x6 b2_main_t6 =
    true :=

  checkTree2B_bisect_eq b2_main_x2 b2_main_x5 (by decide +kernel) b2_main_h2 b2_main_h5
/-- Six-coordinate rational domain for upstream entry `b2_main_x7`. -/
noncomputable def b2_main_x7 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t7`. -/
noncomputable def b2_main_t7 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(15469452 : Int), 999999⟩, ⟨(15469514 : Int), 999999⟩, ⟨(14364730 : Int), 999999⟩, ⟨(16500443
    : Int), 999999⟩]) (.k2t 0 [⟨(15628116 : Int), 999999⟩, ⟨(15628179 : Int), 999999⟩, ⟨(14505924 :
    Int), 999999⟩, ⟨(16675024 : Int), 999999⟩])) (.k2t 0 [⟨(15685292 : Int), 999999⟩, ⟨(15685355 :
    Int), 999999⟩, ⟨(14627484 : Int), 999999⟩, ⟨(16676202 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(16063239 : Int), 999999⟩, ⟨(16063303 : Int), 999999⟩, ⟨(14710048 : Int), 999999⟩,
    ⟨(17311042 : Int), 999999⟩]) (.k2t 0 [⟨(16249504 : Int), 999999⟩, ⟨(16249569 : Int), 999999⟩,
    ⟨(15185021 : Int), 999999⟩, ⟨(17248486 : Int), 999999⟩]))
private theorem b2_main_h7 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x7 b2_main_t7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x8`. -/
noncomputable def b2_main_x8 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t8`. -/
noncomputable def b2_main_t8 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15988194 : Int), 999999⟩,
    ⟨(15988258 : Int), 999999⟩, ⟨(14689636 : Int), 999999⟩, ⟨(17188998 : Int), 999999⟩]) (.k2t 0
    [⟨(16050296 : Int), 999999⟩, ⟨(16050360 : Int), 999999⟩, ⟨(14982477 : Int), 999999⟩, ⟨(17051443
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16550748 : Int), 999999⟩, ⟨(16550815 :
    Int), 999999⟩, ⟨(15212087 : Int), 999999⟩, ⟨(17789027 : Int), 999999⟩]) (.k2t 0 [⟨(16687989 :
    Int), 999999⟩, ⟨(16688055 : Int), 999999⟩, ⟨(15634101 : Int), 999999⟩, ⟨(17679234 : Int),
    999999⟩]))
private theorem b2_main_h8 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x8 b2_main_t8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x9`. -/
noncomputable def b2_main_x9 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t9`. -/
noncomputable def b2_main_t9 : LpTreeL2Plus := .bisect 1 ⟨(17 : Int), 7⟩ b2_main_t7 b2_main_t8
private theorem b2_main_h9 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x9 b2_main_t9 =
    true :=

  checkTree2B_bisect_eq b2_main_x7 b2_main_x8 (by decide +kernel) b2_main_h7 b2_main_h8
/-- Six-coordinate rational domain for upstream entry `b2_main_x10`. -/
noncomputable def b2_main_x10 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t10`. -/
noncomputable def b2_main_t10 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(15971260 : Int), 999999⟩, ⟨(15971324 : Int), 999999⟩, ⟨(14801447 : Int), 999999⟩, ⟨(17061120
    : Int), 999999⟩]) (.k2t 0 [⟨(16173127 : Int), 999999⟩, ⟨(16173192 : Int), 999999⟩, ⟨(14979238 :
    Int), 999999⟩, ⟨(17284817 : Int), 999999⟩])) (.k2t 0 [⟨(16272439 : Int), 999999⟩, ⟨(16272504 :
    Int), 999999⟩, ⟨(15150596 : Int), 999999⟩, ⟨(17321846 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(16607365 : Int), 999999⟩, ⟨(16607431 : Int), 999999⟩, ⟨(15169747 : Int), 999999⟩,
    ⟨(17930155 : Int), 999999⟩]) (.k2t 0 [⟨(16843035 : Int), 999999⟩, ⟨(16843102 : Int), 999999⟩,
    ⟨(15715023 : Int), 999999⟩, ⟨(17900175 : Int), 999999⟩]))
private theorem b2_main_h10 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x10 b2_main_t10 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x11`. -/
noncomputable def b2_main_x11 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t11`. -/
noncomputable def b2_main_t11 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16547025 : Int), 999999⟩,
    ⟨(16547091 : Int), 999999⟩, ⟨(15146490 : Int), 999999⟩, ⟨(17838006 : Int), 999999⟩]) (.k2t 0
    [⟨(16680208 : Int), 999999⟩, ⟨(16680275 : Int), 999999⟩, ⟨(15564142 : Int), 999999⟩, ⟨(17726214
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(17125189 : Int), 999999⟩, ⟨(17125257 :
    Int), 999999⟩, ⟨(15691600 : Int), 999999⟩, ⟨(18447780 : Int), 999999⟩]) (.k2t 0 [⟨(17320043 :
    Int), 999999⟩, ⟨(17320112 : Int), 999999⟩, ⟨(16195087 : Int), 999999⟩, ⟨(18376333 : Int),
    999999⟩]))
private theorem b2_main_h11 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x11 b2_main_t11 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x12`. -/
noncomputable def b2_main_x12 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t12`. -/
noncomputable def b2_main_t12 : LpTreeL2Plus := .bisect 1 ⟨(17 : Int), 7⟩ b2_main_t10 b2_main_t11
private theorem b2_main_h12 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x12 b2_main_t12
    = true :=

  checkTree2B_bisect_eq b2_main_x10 b2_main_x11 (by decide +kernel) b2_main_h10 b2_main_h11
/-- Six-coordinate rational domain for upstream entry `b2_main_x13`. -/
noncomputable def b2_main_x13 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t13`. -/
noncomputable def b2_main_t13 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b2_main_t9 b2_main_t12
private theorem b2_main_h13 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x13 b2_main_t13
    = true :=

  checkTree2B_bisect_eq b2_main_x9 b2_main_x12 (by decide +kernel) b2_main_h9 b2_main_h12
/-- Six-coordinate rational domain for upstream entry `b2_main_x14`. -/
noncomputable def b2_main_x14 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t14`. -/
noncomputable def b2_main_t14 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b2_main_t6 b2_main_t13
private theorem b2_main_h14 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x14 b2_main_t14
    = true :=

  checkTree2B_bisect_eq b2_main_x6 b2_main_x13 (by decide +kernel) b2_main_h6 b2_main_h13
/-- Six-coordinate rational domain for upstream entry `b2_main_x15`. -/
noncomputable def b2_main_x15 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t15`. -/
noncomputable def b2_main_t15 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(14965101 : Int), 999999⟩, ⟨(14965161 : Int), 999999⟩, ⟨(13898039 : Int), 999999⟩, ⟨(15961049
    : Int), 999999⟩]) (.k2t 0 [⟨(14940189 : Int), 999999⟩, ⟨(14940248 : Int), 999999⟩, ⟨(13766751 :
    Int), 999999⟩, ⟨(16028010 : Int), 999999⟩])) (.k2t 0 [⟨(14800735 : Int), 999999⟩, ⟨(14800794 :
    Int), 999999⟩, ⟨(13607494 : Int), 999999⟩, ⟨(15904768 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(15593015 : Int), 999999⟩, ⟨(15593077 : Int), 999999⟩, ⟨(14317086 : Int), 999999⟩,
    ⟨(16772225 : Int), 999999⟩]) (.k2t 0 [⟨(15539375 : Int), 999999⟩, ⟨(15539437 : Int), 999999⟩,
    ⟨(14401087 : Int), 999999⟩, ⟨(16599857 : Int), 999999⟩]))
private theorem b2_main_h15 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x15 b2_main_t15 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x16`. -/
noncomputable def b2_main_x16 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t16`. -/
noncomputable def b2_main_t16 : LpTreeL2Plus :=
  .bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0 [⟨(15092792 : Int), 999999⟩,
    ⟨(15092852 : Int), 999999⟩, ⟨(13981516 : Int), 999999⟩, ⟨(16127741 : Int), 999999⟩]) (.bisect 1
    ⟨(24 : Int), 9⟩ (.k2t 0 [⟨(14990184 : Int), 999999⟩, ⟨(14990244 : Int), 999999⟩, ⟨(13956253 :
    Int), 999999⟩, ⟨(15957327 : Int), 999999⟩]) (.k2t 0 [⟨(14980343 : Int), 999999⟩, ⟨(14980402 :
    Int), 999999⟩, ⟨(13668386 : Int), 999999⟩, ⟨(16186372 : Int), 999999⟩]))) (.bisect 1 ⟨(24 :
    Int), 9⟩ (.k2t 0 [⟨(14803578 : Int), 999999⟩, ⟨(14803637 : Int), 999999⟩, ⟨(13702391 : Int),
    999999⟩, ⟨(15828402 : Int), 999999⟩]) (.k2t 0 [⟨(14741274 : Int), 999999⟩, ⟨(14741333 : Int),
    999999⟩, ⟨(13320187 : Int), 999999⟩, ⟨(16036988 : Int), 999999⟩]))
private theorem b2_main_h16 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x16 b2_main_t16 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x17`. -/
noncomputable def b2_main_x17 : CBox6 := ⟨vec6 ⟨(17 : Int), 7⟩ ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t17`. -/
noncomputable def b2_main_t17 : LpTreeL2Plus :=
  .bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0 [⟨(15769247 : Int), 999999⟩,
    ⟨(15769310 : Int), 999999⟩, ⟨(14654930 : Int), 999999⟩, ⟨(16809926 : Int), 999999⟩]) (.k2t 0
    [⟨(15750116 : Int), 999999⟩, ⟨(15750179 : Int), 999999⟩, ⟨(14538480 : Int), 999999⟩, ⟨(16875046
    : Int), 999999⟩])) (.k2t 0 [⟨(15608764 : Int), 999999⟩, ⟨(15608827 : Int), 999999⟩, ⟨(14347913 :
    Int), 999999⟩, ⟨(16775180 : Int), 999999⟩])
private theorem b2_main_h17 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x17 b2_main_t17 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x18`. -/
noncomputable def b2_main_x18 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t18`. -/
noncomputable def b2_main_t18 : LpTreeL2Plus := .bisect 0 ⟨(17 : Int), 7⟩ b2_main_t16 b2_main_t17
private theorem b2_main_h18 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x18 b2_main_t18
    = true :=

  checkTree2B_bisect_eq b2_main_x16 b2_main_x17 (by decide +kernel) b2_main_h16 b2_main_h17
/-- Six-coordinate rational domain for upstream entry `b2_main_x19`. -/
noncomputable def b2_main_x19 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t19`. -/
noncomputable def b2_main_t19 : LpTreeL2Plus := .bisect 1 ⟨(19 : Int), 7⟩ b2_main_t15 b2_main_t18
private theorem b2_main_h19 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x19 b2_main_t19
    = true :=

  checkTree2B_bisect_eq b2_main_x15 b2_main_x18 (by decide +kernel) b2_main_h15 b2_main_h18
/-- Six-coordinate rational domain for upstream entry `b2_main_x20`. -/
noncomputable def b2_main_x20 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t20`. -/
noncomputable def b2_main_t20 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(15632088 : Int), 999999⟩, ⟨(15632150 : Int), 999999⟩, ⟨(14559290 : Int), 999999⟩, ⟨(16635914
    : Int), 999999⟩]) (.k2t 0 [⟨(15660589 : Int), 999999⟩, ⟨(15660651 : Int), 999999⟩, ⟨(14545467 :
    Int), 999999⟩, ⟨(16701488 : Int), 999999⟩])) (.k2t 0 [⟨(15576070 : Int), 999999⟩, ⟨(15576133 :
    Int), 999999⟩, ⟨(14433646 : Int), 999999⟩, ⟨(16640313 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(16290867 : Int), 999999⟩, ⟨(16290932 : Int), 999999⟩, ⟨(14995775 : Int), 999999⟩,
    ⟨(17490393 : Int), 999999⟩]) (.k2t 0 [⟨(16301837 : Int), 999999⟩, ⟨(16301902 : Int), 999999⟩,
    ⟨(15204298 : Int), 999999⟩, ⟨(17330075 : Int), 999999⟩]))
private theorem b2_main_h20 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x20 b2_main_t20 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x21`. -/
noncomputable def b2_main_x21 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t21`. -/
noncomputable def b2_main_t21 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(15800540 : Int), 999999⟩, ⟨(15800603 : Int), 999999⟩, ⟨(14708254 : Int), 999999⟩, ⟨(16822119
    : Int), 999999⟩]) (.k2t 0 [⟨(15757499 : Int), 999999⟩, ⟨(15757562 : Int), 999999⟩, ⟨(14541122 :
    Int), 999999⟩, ⟨(16886551 : Int), 999999⟩])) (.k2t 0 [⟨(15593927 : Int), 999999⟩, ⟨(15593990 :
    Int), 999999⟩, ⟨(14270143 : Int), 999999⟩, ⟨(16813876 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(16513862 : Int), 999999⟩, ⟨(16513928 : Int), 999999⟩, ⟨(15201822 : Int), 999999⟩,
    ⟨(17729139 : Int), 999999⟩]) (.k2t 0 [⟨(16424515 : Int), 999999⟩, ⟨(16424581 : Int), 999999⟩,
    ⟨(15246066 : Int), 999999⟩, ⟨(17523965 : Int), 999999⟩]))
private theorem b2_main_h21 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x21 b2_main_t21 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x22`. -/
noncomputable def b2_main_x22 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t22`. -/
noncomputable def b2_main_t22 : LpTreeL2Plus := .bisect 1 ⟨(19 : Int), 7⟩ b2_main_t20 b2_main_t21
private theorem b2_main_h22 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x22 b2_main_t22
    = true :=

  checkTree2B_bisect_eq b2_main_x20 b2_main_x21 (by decide +kernel) b2_main_h20 b2_main_h21
/-- Six-coordinate rational domain for upstream entry `b2_main_x23`. -/
noncomputable def b2_main_x23 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t23`. -/
noncomputable def b2_main_t23 : LpTreeL2Plus := .bisect 2 ⟨(17 : Int), 7⟩ b2_main_t19 b2_main_t22
private theorem b2_main_h23 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x23 b2_main_t23
    = true :=

  checkTree2B_bisect_eq b2_main_x19 b2_main_x22 (by decide +kernel) b2_main_h19 b2_main_h22
/-- Six-coordinate rational domain for upstream entry `b2_main_x24`. -/
noncomputable def b2_main_x24 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t24`. -/
noncomputable def b2_main_t24 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16291359 : Int), 999999⟩,
    ⟨(16291424 : Int), 999999⟩, ⟨(15020473 : Int), 999999⟩, ⟨(17470105 : Int), 999999⟩]) (.k2t 0
    [⟨(16281606 : Int), 999999⟩, ⟨(16281671 : Int), 999999⟩, ⟨(15184943 : Int), 999999⟩, ⟨(17308994
    : Int), 999999⟩])) (.k2t 0 [⟨(16965061 : Int), 999999⟩, ⟨(16965129 : Int), 999999⟩, ⟨(15506409 :
    Int), 999999⟩, ⟨(18307936 : Int), 999999⟩])
private theorem b2_main_h24 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x24 b2_main_t24 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x25`. -/
noncomputable def b2_main_x25 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t25`. -/
noncomputable def b2_main_t25 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.bisect 4 ⟨(21 : Int), 7⟩ (.k2t 0
    [⟨(16442232 : Int), 999999⟩, ⟨(16442298 : Int), 999999⟩, ⟨(15335547 : Int), 999999⟩, ⟨(17479058
    : Int), 999999⟩]) (.k2t 0 [⟨(16460271 : Int), 999999⟩, ⟨(16460337 : Int), 999999⟩, ⟨(15301108 :
    Int), 999999⟩, ⟨(17543078 : Int), 999999⟩])) (.k2t 0 [⟨(16358783 : Int), 999999⟩, ⟨(16358848 :
    Int), 999999⟩, ⟨(15159125 : Int), 999999⟩, ⟨(17476353 : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int),
    3⟩ (.k2t 0 [⟨(17189122 : Int), 999999⟩, ⟨(17189190 : Int), 999999⟩, ⟨(15845350 : Int), 999999⟩,
    ⟨(18435276 : Int), 999999⟩]) (.k2t 0 [⟨(17174752 : Int), 999999⟩, ⟨(17174820 : Int), 999999⟩,
    ⟨(16033982 : Int), 999999⟩, ⟨(18244404 : Int), 999999⟩]))
private theorem b2_main_h25 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x25 b2_main_t25 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x26`. -/
noncomputable def b2_main_x26 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t26`. -/
noncomputable def b2_main_t26 : LpTreeL2Plus := .bisect 1 ⟨(19 : Int), 7⟩ b2_main_t24 b2_main_t25
private theorem b2_main_h26 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x26 b2_main_t26
    = true :=

  checkTree2B_bisect_eq b2_main_x24 b2_main_x25 (by decide +kernel) b2_main_h24 b2_main_h25
/-- Six-coordinate rational domain for upstream entry `b2_main_x27`. -/
noncomputable def b2_main_x27 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t27`. -/
noncomputable def b2_main_t27 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16889351 : Int), 999999⟩,
    ⟨(16889419 : Int), 999999⟩, ⟨(15504756 : Int), 999999⟩, ⟨(18168807 : Int), 999999⟩]) (.k2t 0
    [⟨(16960852 : Int), 999999⟩, ⟨(16960920 : Int), 999999⟩, ⟨(15831723 : Int), 999999⟩, ⟨(18019438
    : Int), 999999⟩])) (.k2t 0 [⟨(17590583 : Int), 999999⟩, ⟨(17590654 : Int), 999999⟩, ⟨(16007966 :
    Int), 999999⟩, ⟨(19042195 : Int), 999999⟩])
private theorem b2_main_h27 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x27 b2_main_t27 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x28`. -/
noncomputable def b2_main_x28 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t28`. -/
noncomputable def b2_main_t28 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(17115767 : Int), 999999⟩,
    ⟨(17115835 : Int), 999999⟩, ⟨(15695522 : Int), 999999⟩, ⟨(18426944 : Int), 999999⟩]) (.k2t 0
    [⟨(17100629 : Int), 999999⟩, ⟨(17100698 : Int), 999999⟩, ⟨(15884322 : Int), 999999⟩, ⟨(18236064
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(17842852 : Int), 999999⟩, ⟨(17842924 :
    Int), 999999⟩, ⟨(16373372 : Int), 999999⟩, ⟨(19200270 : Int), 999999⟩]) (.k2t 0 [⟨(17907301 :
    Int), 999999⟩, ⟨(17907373 : Int), 999999⟩, ⟨(16717533 : Int), 999999⟩, ⟨(19022877 : Int),
    999999⟩]))
private theorem b2_main_h28 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x28 b2_main_t28 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x29`. -/
noncomputable def b2_main_x29 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t29`. -/
noncomputable def b2_main_t29 : LpTreeL2Plus := .bisect 1 ⟨(19 : Int), 7⟩ b2_main_t27 b2_main_t28
private theorem b2_main_h29 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x29 b2_main_t29
    = true :=

  checkTree2B_bisect_eq b2_main_x27 b2_main_x28 (by decide +kernel) b2_main_h27 b2_main_h28
/-- Six-coordinate rational domain for upstream entry `b2_main_x30`. -/
noncomputable def b2_main_x30 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t30`. -/
noncomputable def b2_main_t30 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b2_main_t26 b2_main_t29
private theorem b2_main_h30 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x30 b2_main_t30
    = true :=

  checkTree2B_bisect_eq b2_main_x26 b2_main_x29 (by decide +kernel) b2_main_h26 b2_main_h29
/-- Six-coordinate rational domain for upstream entry `b2_main_x31`. -/
noncomputable def b2_main_x31 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t31`. -/
noncomputable def b2_main_t31 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b2_main_t23 b2_main_t30
private theorem b2_main_h31 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x31 b2_main_t31
    = true :=

  checkTree2B_bisect_eq b2_main_x23 b2_main_x30 (by decide +kernel) b2_main_h23 b2_main_h30
/-- Six-coordinate rational domain for upstream entry `b2_main_x32`. -/
noncomputable def b2_main_x32 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t32`. -/
noncomputable def b2_main_t32 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b2_main_t14 b2_main_t31
private theorem b2_main_h32 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x32 b2_main_t32
    = true :=

  checkTree2B_bisect_eq b2_main_x14 b2_main_x31 (by decide +kernel) b2_main_h14 b2_main_h31
/-- Six-coordinate rational domain for upstream entry `b2_main_x33`. -/
noncomputable def b2_main_x33 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t33`. -/
noncomputable def b2_main_t33 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15191278 : Int), 999999⟩,
    ⟨(15191338 : Int), 999999⟩, ⟨(13793159 : Int), 999999⟩, ⟨(16471211 : Int), 999999⟩]) (.k2t 0
    [⟨(15382070 : Int), 999999⟩, ⟨(15382131 : Int), 999999⟩, ⟨(14291370 : Int), 999999⟩, ⟨(16400459
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15709330 : Int), 999999⟩, ⟨(15709393 :
    Int), 999999⟩, ⟨(14337194 : Int), 999999⟩, ⟨(16970954 : Int), 999999⟩]) (.k2t 0 [⟨(15840552 :
    Int), 999999⟩, ⟨(15840616 : Int), 999999⟩, ⟨(14766037 : Int), 999999⟩, ⟨(16846739 : Int),
    999999⟩]))
private theorem b2_main_h33 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x33 b2_main_t33 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x34`. -/
noncomputable def b2_main_x34 : CBox6 := ⟨vec6 ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t34`. -/
noncomputable def b2_main_t34 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15426216 : Int), 999999⟩,
    ⟨(15426278 : Int), 999999⟩, ⟨(13905912 : Int), 999999⟩, ⟨(16809645 : Int), 999999⟩]) (.k2t 0
    [⟨(15723066 : Int), 999999⟩, ⟨(15723129 : Int), 999999⟩, ⟨(14565468 : Int), 999999⟩, ⟨(16801161
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16035865 : Int), 999999⟩, ⟨(16035929 :
    Int), 999999⟩, ⟨(14531163 : Int), 999999⟩, ⟨(17411078 : Int), 999999⟩]) (.k2t 0 [⟨(16278454 :
    Int), 999999⟩, ⟨(16278519 : Int), 999999⟩, ⟨(15126715 : Int), 999999⟩, ⟨(17353991 : Int),
    999999⟩]))
private theorem b2_main_h34 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x34 b2_main_t34 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x35`. -/
noncomputable def b2_main_x35 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t35`. -/
noncomputable def b2_main_t35 : LpTreeL2Plus := .bisect 0 ⟨(19 : Int), 7⟩ b2_main_t33 b2_main_t34
private theorem b2_main_h35 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x35 b2_main_t35
    = true :=

  checkTree2B_bisect_eq b2_main_x33 b2_main_x34 (by decide +kernel) b2_main_h33 b2_main_h34
/-- Six-coordinate rational domain for upstream entry `b2_main_x36`. -/
noncomputable def b2_main_x36 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t36`. -/
noncomputable def b2_main_t36 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0
    [⟨(15854798 : Int), 999999⟩, ⟨(15854862 : Int), 999999⟩, ⟨(14461547 : Int), 999999⟩, ⟨(17135205
    : Int), 999999⟩]) (.k2t 0 [⟨(16077912 : Int), 999999⟩, ⟨(16077977 : Int), 999999⟩, ⟨(14997355 :
    Int), 999999⟩, ⟨(17090355 : Int), 999999⟩])) (.k2t 0 [⟨(16453435 : Int), 999999⟩, ⟨(16453501 :
    Int), 999999⟩, ⟨(14918127 : Int), 999999⟩, ⟨(17857298 : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int),
    7⟩ (.k2t 0 [⟨(16212317 : Int), 999999⟩, ⟨(16212382 : Int), 999999⟩, ⟨(14512914 : Int), 999999⟩,
    ⟨(17749825 : Int), 999999⟩]) (.k2t 0 [⟨(16825402 : Int), 999999⟩, ⟨(16825469 : Int), 999999⟩,
    ⟨(15137328 : Int), 999999⟩, ⟨(18358984 : Int), 999999⟩]))
private theorem b2_main_h36 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x36 b2_main_t36 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x37`. -/
noncomputable def b2_main_x37 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t37`. -/
noncomputable def b2_main_t37 : LpTreeL2Plus := .bisect 2 ⟨(17 : Int), 7⟩ b2_main_t35 b2_main_t36
private theorem b2_main_h37 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x37 b2_main_t37
    = true :=

  checkTree2B_bisect_eq b2_main_x35 b2_main_x36 (by decide +kernel) b2_main_h35 b2_main_h36
/-- Six-coordinate rational domain for upstream entry `b2_main_x38`. -/
noncomputable def b2_main_x38 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t38`. -/
noncomputable def b2_main_t38 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16534667 : Int), 999999⟩,
    ⟨(16534733 : Int), 999999⟩, ⟨(14974468 : Int), 999999⟩, ⟨(17959908 : Int), 999999⟩]) (.k2t 0
    [⟨(17083357 : Int), 999999⟩, ⟨(17083425 : Int), 999999⟩, ⟨(15536945 : Int), 999999⟩, ⟨(18501034
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16842993 : Int), 999999⟩, ⟨(16843060 :
    Int), 999999⟩, ⟨(15154188 : Int), 999999⟩, ⟨(18377326 : Int), 999999⟩]) (.k2t 0 [⟨(17475011 :
    Int), 999999⟩, ⟨(17475081 : Int), 999999⟩, ⟨(15788070 : Int), 999999⟩, ⟨(19012937 : Int),
    999999⟩]))
private theorem b2_main_h38 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x38 b2_main_t38 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x39`. -/
noncomputable def b2_main_x39 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t39`. -/
noncomputable def b2_main_t39 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17111180 : Int), 999999⟩,
    ⟨(17111249 : Int), 999999⟩, ⟨(15463879 : Int), 999999⟩, ⟨(18613334 : Int), 999999⟩]) (.k2t 0
    [⟨(17688339 : Int), 999999⟩, ⟨(17688410 : Int), 999999⟩, ⟨(16042237 : Int), 999999⟩, ⟨(19193860
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17447196 : Int), 999999⟩, ⟨(17447266 :
    Int), 999999⟩, ⟨(15678148 : Int), 999999⟩, ⟨(19052766 : Int), 999999⟩]) (.k2t 0 [⟨(18103404 :
    Int), 999999⟩, ⟨(18103477 : Int), 999999⟩, ⟨(16323938 : Int), 999999⟩, ⟨(19723049 : Int),
    999999⟩]))
private theorem b2_main_h39 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x39 b2_main_t39 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x40`. -/
noncomputable def b2_main_x40 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t40`. -/
noncomputable def b2_main_t40 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b2_main_t38 b2_main_t39
private theorem b2_main_h40 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x40 b2_main_t40
    = true :=

  checkTree2B_bisect_eq b2_main_x38 b2_main_x39 (by decide +kernel) b2_main_h38 b2_main_h39
/-- Six-coordinate rational domain for upstream entry `b2_main_x41`. -/
noncomputable def b2_main_x41 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t41`. -/
noncomputable def b2_main_t41 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b2_main_t37 b2_main_t40
private theorem b2_main_h41 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x41 b2_main_t41
    = true :=

  checkTree2B_bisect_eq b2_main_x37 b2_main_x40 (by decide +kernel) b2_main_h37 b2_main_h40
/-- Six-coordinate rational domain for upstream entry `b2_main_x42`. -/
noncomputable def b2_main_x42 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(19 : Int), 7⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t42`. -/
noncomputable def b2_main_t42 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16107798 : Int), 999999⟩,
    ⟨(16107863 : Int), 999999⟩, ⟨(14768586 : Int), 999999⟩, ⟨(17343979 : Int), 999999⟩]) (.k2t 0
    [⟨(16164587 : Int), 999999⟩, ⟨(16164651 : Int), 999999⟩, ⟨(15075963 : Int), 999999⟩, ⟨(17184453
    : Int), 999999⟩])) (.k2t 0 [⟨(16593309 : Int), 999999⟩, ⟨(16593375 : Int), 999999⟩, ⟨(14928376 :
    Int), 999999⟩, ⟨(18105856 : Int), 999999⟩])
private theorem b2_main_h42 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x42 b2_main_t42 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x43`. -/
noncomputable def b2_main_x43 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t43`. -/
noncomputable def b2_main_t43 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16388039 : Int), 999999⟩,
    ⟨(16388105 : Int), 999999⟩, ⟨(15029370 : Int), 999999⟩, ⟨(17642454 : Int), 999999⟩]) (.k2t 0
    [⟨(16343710 : Int), 999999⟩, ⟨(16343775 : Int), 999999⟩, ⟨(15170234 : Int), 999999⟩, ⟨(17438467
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16915397 : Int), 999999⟩, ⟨(16915465 :
    Int), 999999⟩, ⟨(15384852 : Int), 999999⟩, ⟨(18318579 : Int), 999999⟩]) (.k2t 0 [⟨(17000780 :
    Int), 999999⟩, ⟨(17000848 : Int), 999999⟩, ⟨(15788547 : Int), 999999⟩, ⟨(18132221 : Int),
    999999⟩]))
private theorem b2_main_h43 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x43 b2_main_t43 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x44`. -/
noncomputable def b2_main_x44 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t44`. -/
noncomputable def b2_main_t44 : LpTreeL2Plus := .bisect 1 ⟨(19 : Int), 7⟩ b2_main_t42 b2_main_t43
private theorem b2_main_h44 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x44 b2_main_t44
    = true :=

  checkTree2B_bisect_eq b2_main_x42 b2_main_x43 (by decide +kernel) b2_main_h42 b2_main_h43
/-- Six-coordinate rational domain for upstream entry `b2_main_x45`. -/
noncomputable def b2_main_x45 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t45`. -/
noncomputable def b2_main_t45 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16862017 : Int), 999999⟩,
    ⟨(16862084 : Int), 999999⟩, ⟨(15359414 : Int), 999999⟩, ⟨(18241334 : Int), 999999⟩]) (.k2t 0
    [⟨(17324571 : Int), 999999⟩, ⟨(17324641 : Int), 999999⟩, ⟨(15655810 : Int), 999999⟩, ⟨(18846219
    : Int), 999999⟩])) (.bisect 0 ⟨(19 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(17129043 :
    Int), 999999⟩, ⟨(17129112 : Int), 999999⟩, ⟨(15748953 : Int), 999999⟩, ⟨(18406016 : Int),
    999999⟩]) (.k2t 0 [⟨(17146902 : Int), 999999⟩, ⟨(17146970 : Int), 999999⟩, ⟨(16006452 : Int),
    999999⟩, ⟨(18216164 : Int), 999999⟩])) (.k2t 0 [⟨(17722212 : Int), 999999⟩, ⟨(17722283 : Int),
    999999⟩, ⟨(15999761 : Int), 999999⟩, ⟨(19291559 : Int), 999999⟩]))
private theorem b2_main_h45 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x45 b2_main_t45 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x46`. -/
noncomputable def b2_main_x46 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t46`. -/
noncomputable def b2_main_t46 : LpTreeL2Plus := .bisect 2 ⟨(17 : Int), 7⟩ b2_main_t44 b2_main_t45
private theorem b2_main_h46 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x46 b2_main_t46
    = true :=

  checkTree2B_bisect_eq b2_main_x44 b2_main_x45 (by decide +kernel) b2_main_h44 b2_main_h45
/-- Six-coordinate rational domain for upstream entry `b2_main_x47`. -/
noncomputable def b2_main_x47 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t47`. -/
noncomputable def b2_main_t47 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17520623 : Int), 999999⟩,
    ⟨(17520693 : Int), 999999⟩, ⟨(15997693 : Int), 999999⟩, ⟨(18921447 : Int), 999999⟩]) (.k2t 0
    [⟨(17998380 : Int), 999999⟩, ⟨(17998452 : Int), 999999⟩, ⟨(16321637 : Int), 999999⟩, ⟨(19531784
    : Int), 999999⟩])) (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17852732 : Int), 999999⟩, ⟨(17852803 :
    Int), 999999⟩, ⟨(16292674 : Int), 999999⟩, ⟨(19287090 : Int), 999999⟩]) (.k2t 0 [⟨(18428595 :
    Int), 999999⟩, ⟨(18428669 : Int), 999999⟩, ⟨(16686987 : Int), 999999⟩, ⟨(20019339 : Int),
    999999⟩]))
private theorem b2_main_h47 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x47 b2_main_t47 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x48`. -/
noncomputable def b2_main_x48 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t48`. -/
noncomputable def b2_main_t48 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(18158851 : Int), 999999⟩,
    ⟨(18158924 : Int), 999999⟩, ⟨(16522991 : Int), 999999⟩, ⟨(19659136 : Int), 999999⟩]) (.k2t 0
    [⟨(18655678 : Int), 999999⟩, ⟨(18655752 : Int), 999999⟩, ⟨(16873731 : Int), 999999⟩, ⟨(20281743
    : Int), 999999⟩])) (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(18533056 : Int), 999999⟩, ⟨(18533131 :
    Int), 999999⟩, ⟨(16838519 : Int), 999999⟩, ⟨(20085215 : Int), 999999⟩]) (.k2t 0 [⟨(19122977 :
    Int), 999999⟩, ⟨(19123053 : Int), 999999⟩, ⟨(17255730 : Int), 999999⟩, ⟨(20823537 : Int),
    999999⟩]))
private theorem b2_main_h48 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x48 b2_main_t48 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b2_main_x49`. -/
noncomputable def b2_main_x49 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t49`. -/
noncomputable def b2_main_t49 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b2_main_t47 b2_main_t48
private theorem b2_main_h49 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x49 b2_main_t49
    = true :=

  checkTree2B_bisect_eq b2_main_x47 b2_main_x48 (by decide +kernel) b2_main_h47 b2_main_h48
/-- Six-coordinate rational domain for upstream entry `b2_main_x50`. -/
noncomputable def b2_main_x50 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t50`. -/
noncomputable def b2_main_t50 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b2_main_t46 b2_main_t49
private theorem b2_main_h50 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x50 b2_main_t50
    = true :=

  checkTree2B_bisect_eq b2_main_x46 b2_main_x49 (by decide +kernel) b2_main_h46 b2_main_h49
/-- Six-coordinate rational domain for upstream entry `b2_main_x51`. -/
noncomputable def b2_main_x51 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t51`. -/
noncomputable def b2_main_t51 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b2_main_t41 b2_main_t50
private theorem b2_main_h51 : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) b2_main_x51 b2_main_t51
    = true :=

  checkTree2B_bisect_eq b2_main_x41 b2_main_x50 (by decide +kernel) b2_main_h41 b2_main_h50
/-- Interval proof tree for the linear-programming inequality for upstream entry `b2_main_t52`. -/
noncomputable def b2_main_t52 : LpTreeL2Plus := .bisect 0 ⟨(9 : Int), 3⟩ b2_main_t32 b2_main_t51
theorem cert_b2_main : checkTree2B (evalEulerTaumAAJ aB2 cB2d cyB2d) boxPin35 b2_main_t52 = true :=
  checkTree2B_bisect_eq b2_main_x32 b2_main_x51 (by decide +kernel) b2_main_h32 b2_main_h51
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b2_main`. -/
noncomputable abbrev tree_b2_main : LpTreeL2Plus := b2_main_t52

/-! ### b3_d3 (4 evals, batch ≤ 20) -/
/-- Compiled formulas evaluated at each interval leaf for upstream entry `dag_b3_d3`. -/
noncomputable def dag_b3_d3 : List (Nat → List QR → List (NNode 6)) := [mkCleanDerivAdapter 0 false aB3]
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_d3_t0`. -/
noncomputable def b3_d3_t0 : LpTreeL2Plus :=
  .bisect 2 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(9 : Int), 3⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 1 ⟨(9 : Int),
    3⟩ (.k2t 0 []) (.k2t 0 []))
theorem cert_b3_d3 : checkLpTreeFlat56 dag_b3_d3 none [] boxFull b3_d3_t0 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b3_d3`. -/
noncomputable abbrev tree_b3_d3 : LpTreeL2Plus := b3_d3_t0

/-! ### b3_d5 (15 evals, batch ≤ 20) -/
/-- Compiled formulas evaluated at each interval leaf for upstream entry `dag_b3_d5`. -/
noncomputable def dag_b3_d5 : List (Nat → List QR → List (NNode 6)) := [mkCleanDerivAdapter 2 false aB3]
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_d5_t0`. -/
noncomputable def b3_d5_t0 : LpTreeL2Plus :=
  .bisect 1 ⟨(9 : Int), 3⟩ (.bisect 0 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0 [] (.bisect 2 ⟨(9 : Int),
    3⟩ (.k2t 0 []) (.k2t 0 []))) (.monoPin 4 false 0 [] (.bisect 2 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(17 :
    Int), 7⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 []) (.k2t 0 [])))))
    (.bisect 0 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0 [] (.bisect 2 ⟨(9 : Int), 3⟩ (.k2t 0 []) (.k2t 0
    []))) (.monoPin 4 false 0 [] (.bisect 2 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [])
    (.k2t 0 [])) (.quad 0 []))))
theorem cert_b3_d5 : checkLpTreeFlat56 dag_b3_d5 none [] boxPin3 b3_d5_t0 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b3_d5`. -/
noncomputable abbrev tree_b3_d5 : LpTreeL2Plus := b3_d5_t0

/-! ### b3_main (70 evals, batch ≤ 6) -/
/-- Six-coordinate rational domain for upstream entry `b3_main_x0`. -/
noncomputable def b3_main_x0 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t0`. -/
noncomputable def b3_main_t0 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(14388659 : Int), 999999⟩,
    ⟨(14388717 : Int), 999999⟩, ⟨(12974331 : Int), 999999⟩, ⟨(15675960 : Int), 999999⟩]) (.k2t 0
    [⟨(14736644 : Int), 999999⟩, ⟨(14736703 : Int), 999999⟩, ⟨(13330881 : Int), 999999⟩, ⟨(16019583
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(14880798 : Int), 999999⟩, ⟨(14880858 :
    Int), 999999⟩, ⟨(13396198 : Int), 999999⟩, ⟨(16230227 : Int), 999999⟩]) (.k2t 0 [⟨(15305391 :
    Int), 999999⟩, ⟨(15305452 : Int), 999999⟩, ⟨(13858481 : Int), 999999⟩, ⟨(16626927 : Int),
    999999⟩]))
private theorem b3_main_h0 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x0 b3_main_t0 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x1`. -/
noncomputable def b3_main_x1 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t1`. -/
noncomputable def b3_main_t1 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15036485 : Int), 999999⟩,
    ⟨(15036545 : Int), 999999⟩, ⟨(13602377 : Int), 999999⟩, ⟨(16345313 : Int), 999999⟩]) (.k2t 0
    [⟨(15537161 : Int), 999999⟩, ⟨(15537223 : Int), 999999⟩, ⟨(14043565 : Int), 999999⟩, ⟨(16899329
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15413826 : Int), 999999⟩, ⟨(15413888 :
    Int), 999999⟩, ⟨(14013442 : Int), 999999⟩, ⟨(16697238 : Int), 999999⟩]) (.k2t 0 [⟨(15986719 :
    Int), 999999⟩, ⟨(15986783 : Int), 999999⟩, ⟨(14520951 : Int), 999999⟩, ⟨(17329014 : Int),
    999999⟩]))
private theorem b3_main_h1 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x1 b3_main_t1 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x2`. -/
noncomputable def b3_main_x2 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t2`. -/
noncomputable def b3_main_t2 : LpTreeL2Plus := .bisect 2 ⟨(17 : Int), 7⟩ b3_main_t0 b3_main_t1
private theorem b3_main_h2 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x2 b3_main_t2 =
    true :=

  checkTree2B_bisect_eq b3_main_x0 b3_main_x1 (by decide +kernel) b3_main_h0 b3_main_h1
/-- Six-coordinate rational domain for upstream entry `b3_main_x3`. -/
noncomputable def b3_main_x3 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t3`. -/
noncomputable def b3_main_t3 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15614694 : Int), 999999⟩,
    ⟨(15614756 : Int), 999999⟩, ⟨(14156710 : Int), 999999⟩, ⟨(16947778 : Int), 999999⟩]) (.k2t 0
    [⟨(16127060 : Int), 999999⟩, ⟨(16127125 : Int), 999999⟩, ⟨(14620315 : Int), 999999⟩, ⟨(17504656
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16023217 : Int), 999999⟩, ⟨(16023281 :
    Int), 999999⟩, ⟨(14589919 : Int), 999999⟩, ⟨(17338501 : Int), 999999⟩]) (.k2t 0 [⟨(16603872 :
    Int), 999999⟩, ⟨(16603938 : Int), 999999⟩, ⟨(15115926 : Int), 999999⟩, ⟨(17969098 : Int),
    999999⟩]))
private theorem b3_main_h3 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x3 b3_main_t3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x4`. -/
noncomputable def b3_main_x4 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t4`. -/
noncomputable def b3_main_t4 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16154491 : Int), 999999⟩,
    ⟨(16154555 : Int), 999999⟩, ⟨(14588472 : Int), 999999⟩, ⟨(17581641 : Int), 999999⟩]) (.k2t 0
    [⟨(16683017 : Int), 999999⟩, ⟨(16683084 : Int), 999999⟩, ⟨(15078818 : Int), 999999⟩, ⟨(18146019
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16599138 : Int), 999999⟩, ⟨(16599204 :
    Int), 999999⟩, ⟨(15044585 : Int), 999999⟩, ⟨(18020150 : Int), 999999⟩]) (.k2t 0 [⟨(17192106 :
    Int), 999999⟩, ⟨(17192175 : Int), 999999⟩, ⟨(15593898 : Int), 999999⟩, ⟨(18653958 : Int),
    999999⟩]))
private theorem b3_main_h4 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x4 b3_main_t4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x5`. -/
noncomputable def b3_main_x5 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t5`. -/
noncomputable def b3_main_t5 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b3_main_t3 b3_main_t4
private theorem b3_main_h5 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x5 b3_main_t5 =
    true :=

  checkTree2B_bisect_eq b3_main_x3 b3_main_x4 (by decide +kernel) b3_main_h3 b3_main_h4
/-- Six-coordinate rational domain for upstream entry `b3_main_x6`. -/
noncomputable def b3_main_x6 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t6`. -/
noncomputable def b3_main_t6 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b3_main_t2 b3_main_t5
private theorem b3_main_h6 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x6 b3_main_t6 =
    true :=

  checkTree2B_bisect_eq b3_main_x2 b3_main_x5 (by decide +kernel) b3_main_h2 b3_main_h5
/-- Six-coordinate rational domain for upstream entry `b3_main_x7`. -/
noncomputable def b3_main_x7 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t7`. -/
noncomputable def b3_main_t7 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 2 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0
    [⟨(14967957 : Int), 999999⟩, ⟨(14968017 : Int), 999999⟩, ⟨(13687468 : Int), 999999⟩, ⟨(16147284
    : Int), 999999⟩]) (.k2t 0 [⟨(14800735 : Int), 999999⟩, ⟨(14800794 : Int), 999999⟩, ⟨(13607494 :
    Int), 999999⟩, ⟨(15904768 : Int), 999999⟩])) (.k2t 0 [⟨(15663726 : Int), 999999⟩, ⟨(15663788 :
    Int), 999999⟩, ⟨(14251135 : Int), 999999⟩, ⟨(16959129 : Int), 999999⟩])) (.bisect 2 ⟨(17 : Int),
    7⟩ (.k2t 0 [⟨(15602115 : Int), 999999⟩, ⟨(15602177 : Int), 999999⟩, ⟨(14203735 : Int), 999999⟩,
    ⟨(16885146 : Int), 999999⟩]) (.k2t 0 [⟨(16315049 : Int), 999999⟩, ⟨(16315115 : Int), 999999⟩,
    ⟨(14887813 : Int), 999999⟩, ⟨(17627172 : Int), 999999⟩]))
private theorem b3_main_h7 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x7 b3_main_t7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x8`. -/
noncomputable def b3_main_x8 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(17 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t8`. -/
noncomputable def b3_main_t8 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15053720 : Int), 999999⟩,
    ⟨(15053780 : Int), 999999⟩, ⟨(13588939 : Int), 999999⟩, ⟨(16388162 : Int), 999999⟩]) (.k2t 0
    [⟨(14756859 : Int), 999999⟩, ⟨(14756918 : Int), 999999⟩, ⟨(13295929 : Int), 999999⟩, ⟨(16085712
    : Int), 999999⟩])) (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15794652 : Int), 999999⟩, ⟨(15794715 :
    Int), 999999⟩, ⟨(14443572 : Int), 999999⟩, ⟨(17039002 : Int), 999999⟩]) (.k2t 0 [⟨(15593927 :
    Int), 999999⟩, ⟨(15593990 : Int), 999999⟩, ⟨(14270143 : Int), 999999⟩, ⟨(16813876 : Int),
    999999⟩]))
private theorem b3_main_h8 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x8 b3_main_t8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x9`. -/
noncomputable def b3_main_x9 : CBox6 := ⟨vec6 ⟨(17 : Int), 7⟩ ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t9`. -/
noncomputable def b3_main_t9 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(15776232 : Int), 999999⟩,
    ⟨(15776295 : Int), 999999⟩, ⟨(14440951 : Int), 999999⟩, ⟨(17007065 : Int), 999999⟩]) (.k2t 0
    [⟨(15608764 : Int), 999999⟩, ⟨(15608827 : Int), 999999⟩, ⟨(14347913 : Int), 999999⟩, ⟨(16775180
    : Int), 999999⟩])) (.k2t 0 [⟨(16515409 : Int), 999999⟩, ⟨(16515475 : Int), 999999⟩, ⟨(15022768 :
    Int), 999999⟩, ⟨(17883972 : Int), 999999⟩])
private theorem b3_main_h9 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x9 b3_main_t9 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x10`. -/
noncomputable def b3_main_x10 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t10`. -/
noncomputable def b3_main_t10 : LpTreeL2Plus := .bisect 0 ⟨(17 : Int), 7⟩ b3_main_t8 b3_main_t9
private theorem b3_main_h10 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x10 b3_main_t10 =
    true :=

  checkTree2B_bisect_eq b3_main_x8 b3_main_x9 (by decide +kernel) b3_main_h8 b3_main_h9
/-- Six-coordinate rational domain for upstream entry `b3_main_x11`. -/
noncomputable def b3_main_x11 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t11`. -/
noncomputable def b3_main_t11 : LpTreeL2Plus := .bisect 1 ⟨(19 : Int), 7⟩ b3_main_t7 b3_main_t10
private theorem b3_main_h11 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x11 b3_main_t11 =
    true :=

  checkTree2B_bisect_eq b3_main_x7 b3_main_x10 (by decide +kernel) b3_main_h7 b3_main_h10
/-- Six-coordinate rational domain for upstream entry `b3_main_x12`. -/
noncomputable def b3_main_x12 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t12`. -/
noncomputable def b3_main_t12 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16310390 : Int), 999999⟩,
    ⟨(16310455 : Int), 999999⟩, ⟨(14913077 : Int), 999999⟩, ⟨(17597166 : Int), 999999⟩]) (.k2t 0
    [⟨(16965061 : Int), 999999⟩, ⟨(16965129 : Int), 999999⟩, ⟨(15506409 : Int), 999999⟩, ⟨(18307936
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(16468489 :
    Int), 999999⟩, ⟨(16468555 : Int), 999999⟩, ⟨(15182778 : Int), 999999⟩, ⟨(17660918 : Int),
    999999⟩]) (.k2t 0 [⟨(16358783 : Int), 999999⟩, ⟨(16358848 : Int), 999999⟩, ⟨(15159125 : Int),
    999999⟩, ⟨(17476353 : Int), 999999⟩])) (.k2t 0 [⟨(17208328 : Int), 999999⟩, ⟨(17208397 : Int),
    999999⟩, ⟨(15726350 : Int), 999999⟩, ⟨(18572501 : Int), 999999⟩]))
private theorem b3_main_h12 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x12 b3_main_t12 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x13`. -/
noncomputable def b3_main_x13 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t13`. -/
noncomputable def b3_main_t13 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16927849 : Int), 999999⟩,
    ⟨(16927917 : Int), 999999⟩, ⟨(15394898 : Int), 999999⟩, ⟨(18333139 : Int), 999999⟩]) (.k2t 0
    [⟨(17590583 : Int), 999999⟩, ⟨(17590654 : Int), 999999⟩, ⟨(16007966 : Int), 999999⟩, ⟨(19042195
    : Int), 999999⟩])) (.bisect 0 ⟨(17 : Int), 7⟩ (.bisect 4 ⟨(11 : Int), 3⟩ (.k2t 0 [⟨(17115767 :
    Int), 999999⟩, ⟨(17115835 : Int), 999999⟩, ⟨(15695522 : Int), 999999⟩, ⟨(18426944 : Int),
    999999⟩]) (.k2t 0 [⟨(17100629 : Int), 999999⟩, ⟨(17100698 : Int), 999999⟩, ⟨(15884322 : Int),
    999999⟩, ⟨(18236064 : Int), 999999⟩])) (.k2t 0 [⟨(17880839 : Int), 999999⟩, ⟨(17880910 : Int),
    999999⟩, ⟨(16252168 : Int), 999999⟩, ⟨(19373147 : Int), 999999⟩]))
private theorem b3_main_h13 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x13 b3_main_t13 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x14`. -/
noncomputable def b3_main_x14 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t14`. -/
noncomputable def b3_main_t14 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b3_main_t12 b3_main_t13
private theorem b3_main_h14 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x14 b3_main_t14 =
    true :=

  checkTree2B_bisect_eq b3_main_x12 b3_main_x13 (by decide +kernel) b3_main_h12 b3_main_h13
/-- Six-coordinate rational domain for upstream entry `b3_main_x15`. -/
noncomputable def b3_main_x15 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t15`. -/
noncomputable def b3_main_t15 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b3_main_t11 b3_main_t14
private theorem b3_main_h15 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x15 b3_main_t15 =
    true :=

  checkTree2B_bisect_eq b3_main_x11 b3_main_x14 (by decide +kernel) b3_main_h11 b3_main_h14
/-- Six-coordinate rational domain for upstream entry `b3_main_x16`. -/
noncomputable def b3_main_x16 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t16`. -/
noncomputable def b3_main_t16 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b3_main_t6 b3_main_t15
private theorem b3_main_h16 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x16 b3_main_t16 =
    true :=

  checkTree2B_bisect_eq b3_main_x6 b3_main_x15 (by decide +kernel) b3_main_h6 b3_main_h15
/-- Six-coordinate rational domain for upstream entry `b3_main_x17`. -/
noncomputable def b3_main_x17 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t17`. -/
noncomputable def b3_main_t17 : LpTreeL2Plus :=
  .bisect 1 ⟨(17 : Int), 7⟩ (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15257233 : Int), 999999⟩,
    ⟨(15257294 : Int), 999999⟩, ⟨(13696058 : Int), 999999⟩, ⟨(16672928 : Int), 999999⟩]) (.k2t 0
    [⟨(15928098 : Int), 999999⟩, ⟨(15928162 : Int), 999999⟩, ⟨(14369750 : Int), 999999⟩, ⟨(17347084
    : Int), 999999⟩])) (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15761960 : Int), 999999⟩, ⟨(15762024 :
    Int), 999999⟩, ⟨(14233974 : Int), 999999⟩, ⟨(17154450 : Int), 999999⟩]) (.k2t 0 [⟨(16453435 :
    Int), 999999⟩, ⟨(16453501 : Int), 999999⟩, ⟨(14918127 : Int), 999999⟩, ⟨(17857298 : Int),
    999999⟩]))
private theorem b3_main_h17 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x17 b3_main_t17 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x18`. -/
noncomputable def b3_main_x18 : CBox6 := ⟨vec6 ⟨(19 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t18`. -/
noncomputable def b3_main_t18 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15518569 : Int), 999999⟩,
    ⟨(15518631 : Int), 999999⟩, ⟨(13802568 : Int), 999999⟩, ⟨(17062926 : Int), 999999⟩]) (.k2t 0
    [⟨(16116015 : Int), 999999⟩, ⟨(16116080 : Int), 999999⟩, ⟨(14421840 : Int), 999999⟩, ⟨(17648369
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16212317 : Int), 999999⟩, ⟨(16212382 :
    Int), 999999⟩, ⟨(14512914 : Int), 999999⟩, ⟨(17749825 : Int), 999999⟩]) (.k2t 0 [⟨(16825402 :
    Int), 999999⟩, ⟨(16825469 : Int), 999999⟩, ⟨(15137328 : Int), 999999⟩, ⟨(18358984 : Int),
    999999⟩]))
private theorem b3_main_h18 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x18 b3_main_t18 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x19`. -/
noncomputable def b3_main_x19 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t19`. -/
noncomputable def b3_main_t19 : LpTreeL2Plus := .bisect 0 ⟨(19 : Int), 7⟩ b3_main_t17 b3_main_t18
private theorem b3_main_h19 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x19 b3_main_t19 =
    true :=

  checkTree2B_bisect_eq b3_main_x17 b3_main_x18 (by decide +kernel) b3_main_h17 b3_main_h18
/-- Six-coordinate rational domain for upstream entry `b3_main_x20`. -/
noncomputable def b3_main_x20 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t20`. -/
noncomputable def b3_main_t20 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16534667 : Int), 999999⟩,
    ⟨(16534733 : Int), 999999⟩, ⟨(14974468 : Int), 999999⟩, ⟨(17959908 : Int), 999999⟩]) (.k2t 0
    [⟨(17083357 : Int), 999999⟩, ⟨(17083425 : Int), 999999⟩, ⟨(15536945 : Int), 999999⟩, ⟨(18501034
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16842993 : Int), 999999⟩, ⟨(16843060 :
    Int), 999999⟩, ⟨(15154188 : Int), 999999⟩, ⟨(18377326 : Int), 999999⟩]) (.k2t 0 [⟨(17475011 :
    Int), 999999⟩, ⟨(17475081 : Int), 999999⟩, ⟨(15788070 : Int), 999999⟩, ⟨(19012937 : Int),
    999999⟩]))
private theorem b3_main_h20 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x20 b3_main_t20 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x21`. -/
noncomputable def b3_main_x21 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t21`. -/
noncomputable def b3_main_t21 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17111180 : Int), 999999⟩,
    ⟨(17111249 : Int), 999999⟩, ⟨(15463879 : Int), 999999⟩, ⟨(18613334 : Int), 999999⟩]) (.k2t 0
    [⟨(17688339 : Int), 999999⟩, ⟨(17688410 : Int), 999999⟩, ⟨(16042237 : Int), 999999⟩, ⟨(19193860
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(17447196 : Int), 999999⟩, ⟨(17447266 :
    Int), 999999⟩, ⟨(15678148 : Int), 999999⟩, ⟨(19052766 : Int), 999999⟩]) (.k2t 0 [⟨(18103404 :
    Int), 999999⟩, ⟨(18103477 : Int), 999999⟩, ⟨(16323938 : Int), 999999⟩, ⟨(19723049 : Int),
    999999⟩]))
private theorem b3_main_h21 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x21 b3_main_t21 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x22`. -/
noncomputable def b3_main_x22 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t22`. -/
noncomputable def b3_main_t22 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b3_main_t20 b3_main_t21
private theorem b3_main_h22 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x22 b3_main_t22 =
    true :=

  checkTree2B_bisect_eq b3_main_x20 b3_main_x21 (by decide +kernel) b3_main_h20 b3_main_h21
/-- Six-coordinate rational domain for upstream entry `b3_main_x23`. -/
noncomputable def b3_main_x23 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t23`. -/
noncomputable def b3_main_t23 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b3_main_t19 b3_main_t22
private theorem b3_main_h23 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x23 b3_main_t23 =
    true :=

  checkTree2B_bisect_eq b3_main_x19 b3_main_x22 (by decide +kernel) b3_main_h19 b3_main_h22
/-- Six-coordinate rational domain for upstream entry `b3_main_x24`. -/
noncomputable def b3_main_x24 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t24`. -/
noncomputable def b3_main_t24 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16143631 : Int), 999999⟩,
    ⟨(16143695 : Int), 999999⟩, ⟨(14658338 : Int), 999999⟩, ⟨(17503405 : Int), 999999⟩]) (.k2t 0
    [⟨(16862017 : Int), 999999⟩, ⟨(16862084 : Int), 999999⟩, ⟨(15359414 : Int), 999999⟩, ⟨(18241334
    : Int), 999999⟩])) (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16400923 : Int), 999999⟩, ⟨(16400988 :
    Int), 999999⟩, ⟨(14903172 : Int), 999999⟩, ⟨(17772971 : Int), 999999⟩]) (.k2t 0 [⟨(17156341 :
    Int), 999999⟩, ⟨(17156410 : Int), 999999⟩, ⟨(15628747 : Int), 999999⟩, ⟨(18558693 : Int),
    999999⟩]))
private theorem b3_main_h24 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x24 b3_main_t24 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x25`. -/
noncomputable def b3_main_x25 : CBox6 := ⟨vec6 ⟨(19 : Int), 7⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t25`. -/
noncomputable def b3_main_t25 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16593309 : Int), 999999⟩,
    ⟨(16593375 : Int), 999999⟩, ⟨(14928376 : Int), 999999⟩, ⟨(18105856 : Int), 999999⟩]) (.k2t 0
    [⟨(17324571 : Int), 999999⟩, ⟨(17324641 : Int), 999999⟩, ⟨(15655810 : Int), 999999⟩, ⟨(18846219
    : Int), 999999⟩])) (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(16959805 : Int), 999999⟩, ⟨(16959872 :
    Int), 999999⟩, ⟨(15252636 : Int), 999999⟩, ⟨(18510262 : Int), 999999⟩]) (.k2t 0 [⟨(17722212 :
    Int), 999999⟩, ⟨(17722283 : Int), 999999⟩, ⟨(15999761 : Int), 999999⟩, ⟨(19291559 : Int),
    999999⟩]))
private theorem b3_main_h25 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x25 b3_main_t25 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x26`. -/
noncomputable def b3_main_x26 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t26`. -/
noncomputable def b3_main_t26 : LpTreeL2Plus := .bisect 0 ⟨(19 : Int), 7⟩ b3_main_t24 b3_main_t25
private theorem b3_main_h26 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x26 b3_main_t26 =
    true :=

  checkTree2B_bisect_eq b3_main_x24 b3_main_x25 (by decide +kernel) b3_main_h24 b3_main_h25
/-- Six-coordinate rational domain for upstream entry `b3_main_x27`. -/
noncomputable def b3_main_x27 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t27`. -/
noncomputable def b3_main_t27 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17520623 : Int), 999999⟩,
    ⟨(17520693 : Int), 999999⟩, ⟨(15997693 : Int), 999999⟩, ⟨(18921447 : Int), 999999⟩]) (.k2t 0
    [⟨(17852732 : Int), 999999⟩, ⟨(17852803 : Int), 999999⟩, ⟨(16292674 : Int), 999999⟩, ⟨(19287090
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17998380 : Int), 999999⟩, ⟨(17998452 :
    Int), 999999⟩, ⟨(16321637 : Int), 999999⟩, ⟨(19531784 : Int), 999999⟩]) (.k2t 0 [⟨(18428595 :
    Int), 999999⟩, ⟨(18428669 : Int), 999999⟩, ⟨(16686987 : Int), 999999⟩, ⟨(20019339 : Int),
    999999⟩]))
private theorem b3_main_h27 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x27 b3_main_t27 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x28`. -/
noncomputable def b3_main_x28 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(19 : Int), 7⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t28`. -/
noncomputable def b3_main_t28 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(18158851 : Int), 999999⟩,
    ⟨(18158924 : Int), 999999⟩, ⟨(16522991 : Int), 999999⟩, ⟨(19659136 : Int), 999999⟩]) (.k2t 0
    [⟨(18655678 : Int), 999999⟩, ⟨(18655752 : Int), 999999⟩, ⟨(16873731 : Int), 999999⟩, ⟨(20281743
    : Int), 999999⟩])) (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(18533056 : Int), 999999⟩, ⟨(18533131 :
    Int), 999999⟩, ⟨(16838519 : Int), 999999⟩, ⟨(20085215 : Int), 999999⟩]) (.k2t 0 [⟨(19122977 :
    Int), 999999⟩, ⟨(19123053 : Int), 999999⟩, ⟨(17255730 : Int), 999999⟩, ⟨(20823537 : Int),
    999999⟩]))
private theorem b3_main_h28 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x28 b3_main_t28 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b3_main_x29`. -/
noncomputable def b3_main_x29 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t29`. -/
noncomputable def b3_main_t29 : LpTreeL2Plus := .bisect 2 ⟨(19 : Int), 7⟩ b3_main_t27 b3_main_t28
private theorem b3_main_h29 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x29 b3_main_t29 =
    true :=

  checkTree2B_bisect_eq b3_main_x27 b3_main_x28 (by decide +kernel) b3_main_h27 b3_main_h28
/-- Six-coordinate rational domain for upstream entry `b3_main_x30`. -/
noncomputable def b3_main_x30 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t30`. -/
noncomputable def b3_main_t30 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b3_main_t26 b3_main_t29
private theorem b3_main_h30 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x30 b3_main_t30 =
    true :=

  checkTree2B_bisect_eq b3_main_x26 b3_main_x29 (by decide +kernel) b3_main_h26 b3_main_h29
/-- Six-coordinate rational domain for upstream entry `b3_main_x31`. -/
noncomputable def b3_main_x31 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t31`. -/
noncomputable def b3_main_t31 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b3_main_t23 b3_main_t30
private theorem b3_main_h31 : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) b3_main_x31 b3_main_t31 =
    true :=

  checkTree2B_bisect_eq b3_main_x23 b3_main_x30 (by decide +kernel) b3_main_h23 b3_main_h30
/-- Interval proof tree for the linear-programming inequality for upstream entry `b3_main_t32`. -/
noncomputable def b3_main_t32 : LpTreeL2Plus := .bisect 0 ⟨(9 : Int), 3⟩ b3_main_t16 b3_main_t31
theorem cert_b3_main : checkTree2B (evalEulerTaumAAJ aB3 cB3 cyB3) boxPin35 b3_main_t32 = true :=
  checkTree2B_bisect_eq b3_main_x16 b3_main_x31 (by decide +kernel) b3_main_h16 b3_main_h31
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b3_main`. -/
noncomputable abbrev tree_b3_main : LpTreeL2Plus := b3_main_t32

/-! ### b4_d3 (13 evals, batch ≤ 20) -/
/-- Compiled formulas evaluated at each interval leaf for upstream entry `dag_b4_d3`. -/
noncomputable def dag_b4_d3 : List (Nat → List QR → List (NNode 6)) := [mkCleanDerivAdapter 0 false aB4]
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d3_t0`. -/
noncomputable def b4_d3_t0 : LpTreeL2Plus :=
  .bisect 2 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 0 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0
    [] (.k2t 0 [])) (.monoPin 4 false 0 [] (.k2t 0 []))) (.bisect 0 ⟨(9 : Int), 3⟩ (.monoPin 4 false
    0 [] (.k2t 0 [])) (.quad 0 []))) (.bisect 1 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0 [] (.bisect 0 ⟨(9
    : Int), 3⟩ (.k2t 0 []) (.k2t 0 []))) (.bisect 0 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0 [] (.k2t 0
    [])) (.k2t 0 [])))
theorem cert_b4_d3 : checkLpTreeFlat56 dag_b4_d3 none [] boxFull b4_d3_t0 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b4_d3`. -/
noncomputable abbrev tree_b4_d3 : LpTreeL2Plus := b4_d3_t0

/-! ### b4_d5 (11 evals, batch ≤ 20) -/
/-- Compiled formulas evaluated at each interval leaf for upstream entry `dag_b4_d5`. -/
noncomputable def dag_b4_d5 : List (Nat → List QR → List (NNode 6)) := [mkCleanDerivAdapter 2 false aB4]
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d5_t0`. -/
noncomputable def b4_d5_t0 : LpTreeL2Plus :=
  .bisect 0 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 5 ⟨(9 : Int), 3⟩ (.quad 0 [])
    (.monoPin 4 false 0 [] (.k2t 0 []))) (.bisect 5 ⟨(9 : Int), 3⟩ (.quad 0 []) (.bisect 2 ⟨(9 :
    Int), 3⟩ (.k2t 0 []) (.k2t 0 [])))) (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 2 ⟨(9 : Int), 3⟩ (.quad 0
    []) (.k2t 0 [])) (.bisect 2 ⟨(9 : Int), 3⟩ (.monoPin 4 false 0 [] (.k2t 0 [])) (.k2t 0 [])))
theorem cert_b4_d5 : checkLpTreeFlat56 dag_b4_d5 none [] boxPin3 b4_d5_t0 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b4_d5`. -/
noncomputable abbrev tree_b4_d5 : LpTreeL2Plus := b4_d5_t0

/-! ### b4_d4 (25 evals, batch ≤ 20) -/
/-- Compiled formulas evaluated at each interval leaf for upstream entry `dag_b4_d4`. -/
noncomputable def dag_b4_d4 : List (Nat → List QR → List (NNode 6)) := [mkCleanDerivAdapter 1 false aB4]
/-- Six-coordinate rational domain for upstream entry `b4_d4_x0`. -/
noncomputable def b4_d4_x0 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d4_t0`. -/
noncomputable def b4_d4_t0 : LpTreeL2Plus :=
  .bisect 0 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 0 ⟨(17 : Int), 7⟩ (.k2t 0 []) (.k2t 0
    [])) (.bisect 0 ⟨(17 : Int), 7⟩ (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 2
    ⟨(17 : Int), 7⟩ (.k2t 0 []) (.k2t 0 [])))) (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 0 ⟨(19 : Int), 7⟩
    (.k2t 0 []) (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 []) (.k2t 0 []))) (.bisect 0 ⟨(19 : Int), 7⟩
    (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 []) (.k2t
    0 []))))
private theorem b4_d4_h0 : checkLpTreeFlat56 dag_b4_d4 none [] b4_d4_x0 b4_d4_t0 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_d4_x1`. -/
noncomputable def b4_d4_x1 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2828427124747 : Int), 999999999999⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d4_t1`. -/
noncomputable def b4_d4_t1 : LpTreeL2Plus :=
  .bisect 0 ⟨(9 : Int), 3⟩ (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 2 ⟨(19 : Int), 7⟩ (.k2t 0 []) (.k2t 0
    [])) (.bisect 2 ⟨(19 : Int), 7⟩ (.k2t 0 []) (.k2t 0 []))) (.bisect 1 ⟨(9 : Int), 3⟩ (.bisect 2
    ⟨(19 : Int), 7⟩ (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 0 ⟨(19 : Int), 7⟩
    (.k2t 0 []) (.monoPin 0 true 0 [] (.k2t 0 [])))) (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 []) (.bisect
    2 ⟨(19 : Int), 7⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem b4_d4_h1 : checkLpTreeFlat56 dag_b4_d4 none [] b4_d4_x1 b4_d4_t1 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d4_t2`. -/
noncomputable def b4_d4_t2 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b4_d4_t0 b4_d4_t1
theorem cert_b4_d4 : checkLpTreeFlat56 dag_b4_d4 none [] boxPin35 b4_d4_t2 = true :=
  checkLpTreeFlat56_bisect_eq b4_d4_x0 b4_d4_x1 (by decide +kernel) b4_d4_h0 b4_d4_h1
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b4_d4`. -/
noncomputable abbrev tree_b4_d4 : LpTreeL2Plus := b4_d4_t2

/-! ### b4_d0 (29 evals, batch ≤ 6) -/
/-- Six-coordinate rational domain for upstream entry `b4_d0_x0`. -/
noncomputable def b4_d0_x0 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t0`. -/
noncomputable def b4_d0_t0 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(14459029 : Int), 999999⟩,
    ⟨(14459087 : Int), 999999⟩, ⟨(13087037 : Int), 999999⟩, ⟨(15711731 : Int), 999999⟩]) (.k2t 0
    [⟨(15065852 : Int), 999999⟩, ⟨(15065912 : Int), 999999⟩, ⟨(13697185 : Int), 999999⟩, ⟨(16320204
    : Int), 999999⟩])) (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(14898844 : Int), 999999⟩, ⟨(14898904 :
    Int), 999999⟩, ⟨(13493221 : Int), 999999⟩, ⟨(16182899 : Int), 999999⟩]) (.k2t 0 [⟨(15524846 :
    Int), 999999⟩, ⟨(15524908 : Int), 999999⟩, ⟨(14122800 : Int), 999999⟩, ⟨(16810427 : Int),
    999999⟩]))
private theorem b4_d0_h0 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x0 b4_d0_t0 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_d0_x1`. -/
noncomputable def b4_d0_x1 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t1`. -/
noncomputable def b4_d0_t1 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 2 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(15604142 : Int), 999999⟩,
    ⟨(15604204 : Int), 999999⟩, ⟨(14234964 : Int), 999999⟩, ⟨(16862579 : Int), 999999⟩]) (.k2t 0
    [⟨(16101303 : Int), 999999⟩, ⟨(16101367 : Int), 999999⟩, ⟨(14649748 : Int), 999999⟩, ⟨(17432476
    : Int), 999999⟩])) (.bisect 2 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16084946 : Int), 999999⟩, ⟨(16085011 :
    Int), 999999⟩, ⟨(14682746 : Int), 999999⟩, ⟨(17374417 : Int), 999999⟩]) (.k2t 0 [⟨(16608845 :
    Int), 999999⟩, ⟨(16608911 : Int), 999999⟩, ⟨(15121726 : Int), 999999⟩, ⟨(17973409 : Int),
    999999⟩]))
private theorem b4_d0_h1 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x1 b4_d0_t1 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_d0_x2`. -/
noncomputable def b4_d0_x2 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t2`. -/
noncomputable def b4_d0_t2 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b4_d0_t0 b4_d0_t1
private theorem b4_d0_h2 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x2 b4_d0_t2 = true :=
  checkTree2B_bisect_eq b4_d0_x0 b4_d0_x1 (by decide +kernel) b4_d0_h0 b4_d0_h1
/-- Six-coordinate rational domain for upstream entry `b4_d0_x3`. -/
noncomputable def b4_d0_x3 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t3`. -/
noncomputable def b4_d0_t3 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(15264865 : Int), 999999⟩,
    ⟨(15264926 : Int), 999999⟩, ⟨(13800251 : Int), 999999⟩, ⟨(16600828 : Int), 999999⟩]) (.k2t 0
    [⟨(15442244 : Int), 999999⟩, ⟨(15442305 : Int), 999999⟩, ⟨(13898829 : Int), 999999⟩, ⟨(16844898
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(15821826 : Int), 999999⟩, ⟨(15821889 :
    Int), 999999⟩, ⟨(14352821 : Int), 999999⟩, ⟨(17165641 : Int), 999999⟩]) (.k2t 0 [⟨(16085622 :
    Int), 999999⟩, ⟨(16085686 : Int), 999999⟩, ⟨(14533706 : Int), 999999⟩, ⟨(17500524 : Int),
    999999⟩]))
private theorem b4_d0_h3 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x3 b4_d0_t3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_d0_x4`. -/
noncomputable def b4_d0_x4 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t4`. -/
noncomputable def b4_d0_t4 : LpTreeL2Plus :=
  .bisect 0 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16462114 : Int), 999999⟩,
    ⟨(16462180 : Int), 999999⟩, ⟨(14998060 : Int), 999999⟩, ⟨(17806268 : Int), 999999⟩]) (.k2t 0
    [⟨(16717118 : Int), 999999⟩, ⟨(16717185 : Int), 999999⟩, ⟨(15156648 : Int), 999999⟩, ⟨(18143944
    : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17053066 : Int), 999999⟩, ⟨(17053134 :
    Int), 999999⟩, ⟨(15574639 : Int), 999999⟩, ⟨(18413241 : Int), 999999⟩]) (.k2t 0 [⟨(17384998 :
    Int), 999999⟩, ⟨(17385067 : Int), 999999⟩, ⟨(15806127 : Int), 999999⟩, ⟨(18832034 : Int),
    999999⟩]))
private theorem b4_d0_h4 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x4 b4_d0_t4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_d0_x5`. -/
noncomputable def b4_d0_x5 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t5`. -/
noncomputable def b4_d0_t5 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b4_d0_t3 b4_d0_t4
private theorem b4_d0_h5 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x5 b4_d0_t5 = true :=
  checkTree2B_bisect_eq b4_d0_x3 b4_d0_x4 (by decide +kernel) b4_d0_h3 b4_d0_h4
/-- Six-coordinate rational domain for upstream entry `b4_d0_x6`. -/
noncomputable def b4_d0_x6 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t6`. -/
noncomputable def b4_d0_t6 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b4_d0_t2 b4_d0_t5
private theorem b4_d0_h6 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x6 b4_d0_t6 = true :=
  checkTree2B_bisect_eq b4_d0_x2 b4_d0_x5 (by decide +kernel) b4_d0_h2 b4_d0_h5
/-- Six-coordinate rational domain for upstream entry `b4_d0_x7`. -/
noncomputable def b4_d0_x7 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t7`. -/
noncomputable def b4_d0_t7 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15264865 : Int), 999999⟩,
    ⟨(15264926 : Int), 999999⟩, ⟨(13800242 : Int), 999999⟩, ⟨(16600835 : Int), 999999⟩]) (.k2t 0
    [⟨(15821826 : Int), 999999⟩, ⟨(15821889 : Int), 999999⟩, ⟨(14352817 : Int), 999999⟩, ⟨(17165644
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15442244 : Int), 999999⟩, ⟨(15442305 :
    Int), 999999⟩, ⟨(13898827 : Int), 999999⟩, ⟨(16844900 : Int), 999999⟩]) (.k2t 0 [⟨(16085622 :
    Int), 999999⟩, ⟨(16085686 : Int), 999999⟩, ⟨(14533709 : Int), 999999⟩, ⟨(17500521 : Int),
    999999⟩]))
private theorem b4_d0_h7 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x7 b4_d0_t7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_d0_x8`. -/
noncomputable def b4_d0_x8 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t8`. -/
noncomputable def b4_d0_t8 : LpTreeL2Plus :=
  .bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16769212 : Int), 999999⟩, ⟨(16769279 : Int), 999999⟩,
    ⟨(14608639 : Int), 999999⟩, ⟨(18681632 : Int), 999999⟩]) (.bisect 2 ⟨(19 : Int), 7⟩ (.k2t 0
    [⟨(16733193 : Int), 999999⟩, ⟨(16733260 : Int), 999999⟩, ⟨(15182276 : Int), 999999⟩, ⟨(18152152
    : Int), 999999⟩]) (.k2t 0 [⟨(17327018 : Int), 999999⟩, ⟨(17327087 : Int), 999999⟩, ⟨(15677802 :
    Int), 999999⟩, ⟨(18832431 : Int), 999999⟩]))
private theorem b4_d0_h8 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x8 b4_d0_t8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_d0_x9`. -/
noncomputable def b4_d0_x9 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t9`. -/
noncomputable def b4_d0_t9 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b4_d0_t7 b4_d0_t8
private theorem b4_d0_h9 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x9 b4_d0_t9 = true :=
  checkTree2B_bisect_eq b4_d0_x7 b4_d0_x8 (by decide +kernel) b4_d0_h7 b4_d0_h8
/-- Six-coordinate rational domain for upstream entry `b4_d0_x10`. -/
noncomputable def b4_d0_x10 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t10`. -/
noncomputable def b4_d0_t10 : LpTreeL2Plus :=
  .bisect 2 ⟨(9 : Int), 3⟩ (.bisect 0 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16271317
    : Int), 999999⟩, ⟨(16271382 : Int), 999999⟩, ⟨(14792896 : Int), 999999⟩, ⟨(17626237 : Int),
    999999⟩]) (.k2t 0 [⟨(16622810 : Int), 999999⟩, ⟨(16622877 : Int), 999999⟩, ⟨(15056684 : Int),
    999999⟩, ⟨(18053657 : Int), 999999⟩])) (.bisect 1 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(16622810 : Int),
    999999⟩, ⟨(16622877 : Int), 999999⟩, ⟨(15056693 : Int), 999999⟩, ⟨(18053649 : Int), 999999⟩])
    (.k2t 0 [⟨(17072573 : Int), 999999⟩, ⟨(17072641 : Int), 999999⟩, ⟨(15399608 : Int), 999999⟩,
    ⟨(18595706 : Int), 999999⟩]))) (.bisect 0 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(17783400 : Int), 999999⟩,
    ⟨(17783471 : Int), 999999⟩, ⟨(15558308 : Int), 999999⟩, ⟨(19759575 : Int), 999999⟩]) (.k2t 0
    [⟨(18240876 : Int), 999999⟩, ⟨(18240949 : Int), 999999⟩, ⟨(15806826 : Int), 999999⟩, ⟨(20386435
    : Int), 999999⟩]))
private theorem b4_d0_h10 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x10 b4_d0_t10 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_d0_x11`. -/
noncomputable def b4_d0_x11 : CBox6 := ⟨vec6 ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t11`. -/
noncomputable def b4_d0_t11 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b4_d0_t9 b4_d0_t10
private theorem b4_d0_h11 : checkTree2B (evalDirtyDeriv0AJ aB4) b4_d0_x11 b4_d0_t11 = true :=
  checkTree2B_bisect_eq b4_d0_x9 b4_d0_x10 (by decide +kernel) b4_d0_h9 b4_d0_h10
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_d0_t12`. -/
noncomputable def b4_d0_t12 : LpTreeL2Plus := .bisect 0 ⟨(9 : Int), 3⟩ b4_d0_t6 b4_d0_t11
theorem cert_b4_d0 : checkTree2B (evalDirtyDeriv0AJ aB4) boxPin345 b4_d0_t12 = true :=
  checkTree2B_bisect_eq b4_d0_x6 b4_d0_x11 (by decide +kernel) b4_d0_h6 b4_d0_h11
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b4_d0`. -/
noncomputable abbrev tree_b4_d0 : LpTreeL2Plus := b4_d0_t12

/-! ### b4_main (13 evals, batch ≤ 6) -/
/-- Six-coordinate rational domain for upstream entry `b4_main_x0`. -/
noncomputable def b4_main_x0 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_main_t0`. -/
noncomputable def b4_main_t0 : LpTreeL2Plus :=
  .bisect 2 ⟨(17 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(13999695 : Int), 999999⟩,
    ⟨(13999751 : Int), 999999⟩, ⟨(13414137 : Int), 999999⟩, ⟨(14561784 : Int), 999999⟩]) (.k2t 0
    [⟨(14370808 : Int), 999999⟩, ⟨(14370866 : Int), 999999⟩, ⟨(13829819 : Int), 999999⟩, ⟨(14892217
    : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(14588082 : Int), 999999⟩, ⟨(14588140 :
    Int), 999999⟩, ⟨(14026259 : Int), 999999⟩, ⟨(15129116 : Int), 999999⟩]) (.k2t 0 [⟨(14982313 :
    Int), 999999⟩, ⟨(14982373 : Int), 999999⟩, ⟨(14460952 : Int), 999999⟩, ⟨(15486194 : Int),
    999999⟩]))
private theorem b4_main_h0 : checkTree2B (evalEulerTaumAAJ aB4 cB4d cyZero) b4_main_x0 b4_main_t0 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_main_x1`. -/
noncomputable def b4_main_x1 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_main_t1`. -/
noncomputable def b4_main_t1 : LpTreeL2Plus :=
  .bisect 1 ⟨(19 : Int), 7⟩ (.bisect 2 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(14620574 : Int), 999999⟩,
    ⟨(14620632 : Int), 999999⟩, ⟨(14127546 : Int), 999999⟩, ⟨(15097569 : Int), 999999⟩]) (.k2t 0
    [⟨(15261260 : Int), 999999⟩, ⟨(15261321 : Int), 999999⟩, ⟨(14783961 : Int), 999999⟩, ⟨(15724140
    : Int), 999999⟩])) (.k2t 0 [⟨(15083175 : Int), 999999⟩, ⟨(15083236 : Int), 999999⟩, ⟨(14168895 :
    Int), 999999⟩, ⟨(15945181 : Int), 999999⟩])
private theorem b4_main_h1 : checkTree2B (evalEulerTaumAAJ aB4 cB4d cyZero) b4_main_x1 b4_main_t1 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `b4_main_x2`. -/
noncomputable def b4_main_x2 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_main_t2`. -/
noncomputable def b4_main_t2 : LpTreeL2Plus := .bisect 1 ⟨(9 : Int), 3⟩ b4_main_t0 b4_main_t1
private theorem b4_main_h2 : checkTree2B (evalEulerTaumAAJ aB4 cB4d cyZero) b4_main_x2 b4_main_t2 =
    true :=

  checkTree2B_bisect_eq b4_main_x0 b4_main_x1 (by decide +kernel) b4_main_h0 b4_main_h1
/-- Six-coordinate rational domain for upstream entry `b4_main_x3`. -/
noncomputable def b4_main_x3 : CBox6 := ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩, vec6 ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩⟩
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_main_t3`. -/
noncomputable def b4_main_t3 : LpTreeL2Plus :=
  .bisect 1 ⟨(9 : Int), 3⟩ (.bisect 2 ⟨(19 : Int), 7⟩ (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15105010
    : Int), 999999⟩, ⟨(15105071 : Int), 999999⟩, ⟨(14568082 : Int), 999999⟩, ⟨(15623559 : Int),
    999999⟩]) (.k2t 0 [⟨(15524633 : Int), 999999⟩, ⟨(15524695 : Int), 999999⟩, ⟨(15024478 : Int),
    999999⟩, ⟨(16009233 : Int), 999999⟩])) (.bisect 1 ⟨(17 : Int), 7⟩ (.k2t 0 [⟨(15575580 : Int),
    999999⟩, ⟨(15575642 : Int), 999999⟩, ⟨(15022835 : Int), 999999⟩, ⟨(16109434 : Int), 999999⟩])
    (.k2t 0 [⟨(16025513 : Int), 999999⟩, ⟨(16025578 : Int), 999999⟩, ⟨(15503389 : Int), 999999⟩,
    ⟨(16531222 : Int), 999999⟩]))) (.bisect 2 ⟨(19 : Int), 7⟩ (.k2t 0 [⟨(15957355 : Int), 999999⟩,
    ⟨(15957419 : Int), 999999⟩, ⟨(15259512 : Int), 999999⟩, ⟨(16626001 : Int), 999999⟩]) (.k2t 0
    [⟨(16515487 : Int), 999999⟩, ⟨(16515553 : Int), 999999⟩, ⟨(15744735 : Int), 999999⟩, ⟨(17251907
    : Int), 999999⟩]))
private theorem b4_main_h3 : checkTree2B (evalEulerTaumAAJ aB4 cB4d cyZero) b4_main_x3 b4_main_t3 = true := by decide +kernel
/-- Interval proof tree for the linear-programming inequality for upstream entry `b4_main_t4`. -/
noncomputable def b4_main_t4 : LpTreeL2Plus := .bisect 2 ⟨(9 : Int), 3⟩ b4_main_t2 b4_main_t3
theorem cert_b4_main : checkTree2B (evalEulerTaumAAJ aB4 cB4d cyZero) boxPin0345 b4_main_t4 = true
    :=

  checkTree2B_bisect_eq b4_main_x2 b4_main_x3 (by decide +kernel) b4_main_h2 b4_main_h3
/-- Interval proof tree for the linear-programming inequality for upstream entry `tree_b4_main`. -/
noncomputable abbrev tree_b4_main : LpTreeL2Plus := b4_main_t4

end Kepler.Text.Tame.Tight.Pent2BCert

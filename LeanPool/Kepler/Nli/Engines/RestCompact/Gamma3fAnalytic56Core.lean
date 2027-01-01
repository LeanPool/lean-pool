/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Core — Zero-Mathlib 3-Var Analytic `SJet56` Engine
for `gamma3f` / `g3Fun` (`SH_GAMMA3F_0090`, `SH_GAMMA23_KIT`, `nliRestPEMKWU`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `RestCompact.Analytic56Core` (pure `Init`, zero Mathlib).

Replaces ~190-node generic `mkGamma3fNodes` DAG interpretation (`6×6` Hessians + 6 `aAtan` Hessian
evaluations) with an exact 3-variable `(y0, y1, y5)` Schläfli-collapsed evaluator:
1. `Δ = 2 * upsX(x0, x1, x5) - x0 * x1 * x5`, `dD_a = 4*(xb+xc-xa) - xb*xc`.
2. Value `v`: 6 point-`SI` `siAtanValue56K` calls + 1 `siSqrtBr56K` (0 `aAtan` Hessians!).
3. Gradient `(g0, g1, g5)`: 0 `atan`s in `alg_a / √Δ`, reusing point `d3, d4, d5`.
4. Hessian `(h00, h10, h11, h50, h51, h55)`: 0 `atan`s, computed via tiny 4-`SI` 3-var 1-jet `G1`!
5. Exact `(c_b * y_a - c_a * y_b)` cancellation of `gchi1 * y_a * y_b` when `lm_a ∧ lm_b`,
   and exact `x_a` cancellation in `2 * r * dcR_a * (xb+xc-xa) / (8 - xa)`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Core

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact (SBox56 SJet56 SI
  siAddK siSubK siNegK siDblK siMul56K siInvPos56K siPackQR56K
  siAtanValue56K siSqrtBr56K
  sSlackOk56 sCheckQuadCert56 sCheckDualChol56 mkSBox56)


/-! ## 1. Verified 56-bit Constants -/

/-- Exact `2^56` bracket for `√2`. -/
noncomputable def g3Sqrt2 : SI := .pos 101904826760412361 101904826760412362
/-- Exact `2^56` bracket for `1 / (2 * √2)`. -/
noncomputable def g3Inv2s2 : SI := .pos 25476206690103090 25476206690103091
/-- Exact `2^56` bracket for `1 / 12`. -/
noncomputable def g3C1At12 : SI := .pos 6004799503160661 6004799503160662
/-- Exact `2^56` bracket for `6 * mm1 = (3/4) * (8 * mm1)`. -/
noncomputable def g3C6Mm1 : SI := .pos 437568658138773288 437568684382149037
/-- Exact `2^56` bracket for `2 * mm1 / π = (1/2) * (4 * mm1 / π)`. -/
noncomputable def g3C2Mm1Pi : SI := .pos 46427476588681842 46427479377310732
/-- Exact `2^56` point `8`. -/
noncomputable def g3CEight : SI := .pos 576460752303423488 576460752303423488
/-- Exact `2^56` point `1 / 2`. -/
noncomputable def g3CHalf : SI := .pos 36028797018963968 36028797018963968
/-- Exact `2^56` point `3`. -/
noncomputable def g3CThree : SI := .pos 216172782113783808 216172782113783808

/-! ## 2. Tiny 4-`SI` 3-Variable 1-Jet (`G1` on `(y0, y1, y5)`) -/

/-- Value and three first-derivative interval enclosures for the gamma-three expression. -/
structure G1 where
  /-- Interval enclosure for the expression's value. -/
  v : SI
  /-- First-derivative enclosure in the first active edge coordinate. -/
  p0 : SI
  /-- First-derivative enclosure in the second active edge coordinate. -/
  p1 : SI
  /-- First-derivative enclosure in the third active edge coordinate. -/
  p2 : SI

/-- Build a first-order jet for a constant with all derivatives zero. -/
@[inline] noncomputable def g1Const (c : SI) : G1 := ⟨c, .zero, .zero, .zero⟩
/-- Negate the value and first-derivative enclosures. -/
@[inline] noncomputable def g1Neg (A : G1) : G1 := ⟨siNegK A.v, siNegK A.p0, siNegK A.p1, siNegK A.p2⟩
/-- Double the value and first-derivative enclosures. -/
@[inline] noncomputable def g1Dbl (A : G1) : G1 := ⟨siDblK A.v, siDblK A.p0, siDblK A.p1, siDblK A.p2⟩
/-- Add the value and first-derivative enclosures of two jets. -/
@[inline] noncomputable def g1Add (A B : G1) : G1 :=
  ⟨siAddK A.v B.v, siAddK A.p0 B.p0, siAddK A.p1 B.p1, siAddK A.p2 B.p2⟩
/-- Subtract the value and first-derivative enclosures of two jets. -/
@[inline] noncomputable def g1Sub (A B : G1) : G1 :=
  ⟨siSubK A.v B.v, siSubK A.p0 B.p0, siSubK A.p1 B.p1, siSubK A.p2 B.p2⟩
/-- Multiply every enclosure of the jet by a constant interval. -/
@[inline] noncomputable def g1MulK (A : G1) (k : SI) : G1 :=
  ⟨siMul56K A.v k, siMul56K A.p0 k, siMul56K A.p1 k, siMul56K A.p2 k⟩
/-- Multiply two first-order jets using the product rule. -/
@[inline] noncomputable def g1Mul (A B : G1) : G1 :=
  ⟨siMul56K A.v B.v,
   siAddK (siMul56K A.p0 B.v) (siMul56K A.v B.p0),
   siAddK (siMul56K A.p1 B.v) (siMul56K A.v B.p1),
   siAddK (siMul56K A.p2 B.v) (siMul56K A.v B.p2)⟩
/-- Read the selected first derivative, using the third component for the final branch. -/
@[inline] noncomputable def g1Get (A : G1) (j : Nat) : SI :=
  match j with | 0 => A.p0 | 1 => A.p1 | _ => A.p2

/-- Centered-form box value enclosure from midpoint `vm` and box partials `G1`. -/
@[inline] noncomputable def g1BoxOf (vm : SI) (p0 p1 p2 : SI) (w0 w1 w2 : Nat) : SI :=
  ziInfA vm (Nat.add (Nat.add (ztMulA (ziAbsA p0) w0) (ztMulA (ziAbsA p1) w1)) (ztMulA (ziAbsA p2) w2))

/-- Exact `G1` reciprocal `1 / A` using centered box enclosure `vB` (or `A.v`). -/
@[inline] noncomputable def g1InvWith (A : G1) (vB : SI) : Option G1 :=
  Option.casesOn (siInvPos56K vB) none fun iv =>
  let niv2 := siNegK (siMul56K iv iv)
  some ⟨iv, siMul56K A.p0 niv2, siMul56K A.p1 niv2, siMul56K A.p2 niv2⟩

/-- Point-`SI` evaluation of `alg_a` (only 1 scalar chain, zero `G1` overhead). -/
noncomputable def g3AlgPt (lmY1 : Bool) (cSub : SI) (a : Nat)
    (y0 y1 y2 x0 x1 x2 dD0 dD1 dD2 uInv i80 i81 i82 : SI) : SI :=
  let c0 := siNegK g3C2Mm1Pi
  let w0 := if lmY1 then siSubK (siNegK (siAddK aGchi0 (siMul56K y0 aGchi1))) cSub
            else siSubK (siNegK a4Mm1Pi) cSub
  let w1 := siNegK (siAddK aGchi0 (siMul56K y1 aGchi1))
  let w2 := siNegK (siAddK aGchi0 (siMul56K y2 aGchi1))
  let (ya, yb, yc, xa, xb, xc, wa, dDa, i8a, lma) :=
    match a with
    | 0 => (y0, y1, y2, x0, x1, x2, w0, dD0, i80, lmY1)
    | 1 => (y1, y0, y2, x1, x0, x2, w1, dD1, i81, true)
    | _ => (y2, y0, y1, x2, x0, x1, w2, dD2, i82, true)
  let dc (wb : SI) (cb : SI) (ca : SI) (yb_ : SI) (lmb : Bool) : SI :=
    if lma && lmb then
      siAddK (siMul56K (siSubK (siNegK aGchi0) cb) ya) (siMul56K (siAddK aGchi0 ca) yb_)
    else
      siSubK (siMul56K wb ya) (siMul56K wa yb_)
  let (dcb, dcc) :=
    match a with
    | 0 => (dc w1 .zero cSub y1 true, dc w2 .zero cSub y2 true)
    | 1 => (dc w0 cSub .zero y0 lmY1, dc w2 .zero .zero y2 true)
    | _ => (dc w0 cSub .zero y0 lmY1, dc w1 .zero .zero y1 true)
  let dcR := siSubK (siMul56K c0 ya) (siMul56K wa g3Sqrt2)
  let t1 := siMul56K (siMul56K ya dDa) g3C1At12
  let t2 := siMul56K (siDblK g3Sqrt2) (siMul56K (siMul56K dcR (siSubK (siAddK xb xc) xa)) i8a)
  let fB := siMul56K (siMul56K dcb yb) (siMul56K xc (siSubK (siAddK xa xb) xc))
  let fC := siMul56K (siMul56K dcc yc) (siMul56K xb (siSubK (siAddK xa xc) xb))
  let t3 := siNegK (siDblK (siMul56K (siAddK fB fC) uInv))
  siAddK (siAddK t1 t2) t3

/-- Box `G1` evaluation of `alg_a` (exact cancellation for `lm_a ∧ lm_b`!). -/
noncomputable def g3AlgG1 (lmY1 : Bool) (cSub : SI) (a : Nat)
    (Y0 Y1 Y2 X0 X1 X2 dD0 dD1 dD2 uInvG i80G i81G i82G : G1) : G1 :=
  let c0 := g1Const (siNegK g3C2Mm1Pi)
  let w0 := if lmY1 then g1Sub (g1Neg (g1Add (g1Const aGchi0) (g1MulK Y0 aGchi1))) (g1Const cSub)
            else g1Const (siSubK (siNegK a4Mm1Pi) cSub)
  let w1 := g1Neg (g1Add (g1Const aGchi0) (g1MulK Y1 aGchi1))
  let w2 := g1Neg (g1Add (g1Const aGchi0) (g1MulK Y2 aGchi1))
  let (ya, yb, yc, xa, xb, xc, wa, dDa, i8a, lma) :=
    match a with
    | 0 => (Y0, Y1, Y2, X0, X1, X2, w0, dD0, i80G, lmY1)
    | 1 => (Y1, Y0, Y2, X1, X0, X2, w1, dD1, i81G, true)
    | _ => (Y2, Y0, Y1, X2, X0, X1, w2, dD2, i82G, true)
  let dc (wb : G1) (cb : SI) (ca : SI) (yb_ : G1) (lmb : Bool) : G1 :=
    if lma && lmb then
      g1Add (g1MulK ya (siSubK (siNegK aGchi0) cb)) (g1MulK yb_ (siAddK aGchi0 ca))
    else
      g1Sub (g1Mul wb ya) (g1Mul wa yb_)
  let (dcb, dcc) :=
    match a with
    | 0 => (dc w1 .zero cSub Y1 true, dc w2 .zero cSub Y2 true)
    | 1 => (dc w0 cSub .zero Y0 lmY1, dc w2 .zero .zero Y2 true)
    | _ => (dc w0 cSub .zero Y0 lmY1, dc w1 .zero .zero Y1 true)
  let dcR := g1Sub (g1Mul c0 ya) (g1MulK wa g3Sqrt2)
  let t1 := g1MulK (g1Mul ya dDa) g3C1At12
  let t2 := g1MulK (g1Mul (g1Mul dcR (g1Sub (g1Add xb xc) xa)) i8a) (siDblK g3Sqrt2)
  let fB := g1Mul (g1Mul dcb yb) (g1Mul xc (g1Sub (g1Add xa xb) xc))
  let fC := g1Mul (g1Mul dcc yc) (g1Mul xb (g1Sub (g1Add xa xc) xb))
  let t3 := g1Neg (g1Dbl (g1Mul (g1Add fB fC) uInvG))
  g1Add (g1Add t1 t2) t3

/-- Exact 3-var analytic `gamma3f` evaluator returning a sparse `SJet56` on coords `(0, 1, 5)`. -/
noncomputable def evalGamma3fAJ (lmY1 : Bool) (cSubDih cC : QR) (sq : List QR) (box : SBox56) : Option SJet56 :=
  let (s0, s1, s2, s3) := unpackSqrt4 sq
  let cSub := siPackQR56K cSubDih
  let cc := siPackQR56K cC
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c5
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w5
  let Y0 := ziInfA y0 w0; let Y1 := ziInfA y1 w1; let Y2 := ziInfA y2 w2
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  -- Midpoint face `ups` and `Delta3`:
  let uMid := siSubK (siDblK (siAddK (siAddK (siMul56K x0 x1) (siMul56K x0 x2)) (siMul56K x1 x2)))
                     (siAddK (siAddK (siMul56K x0 x0) (siMul56K x1 x1)) (siMul56K x2 x2))
  let dMid := siSubK (siDblK uMid) (siMul56K (siMul56K x0 x1) x2)
  let s01 := siSubK (siAddK x1 x2) x0
  let s12 := siSubK (siAddK x0 x2) x1
  let s23 := siSubK (siAddK x0 x1) x2
  let dD0m := siSubK (siDblK (siDblK s01)) (siMul56K x1 x2)
  let dD1m := siSubK (siDblK (siDblK s12)) (siMul56K x0 x2)
  let dD2m := siSubK (siDblK (siDblK s23)) (siMul56K x0 x1)
  -- Box `G1` for `Y, X, ups, D, dD`:
  let Y0G : G1 := ⟨Y0, aOne, .zero, .zero⟩
  let Y1G : G1 := ⟨Y1, .zero, aOne, .zero⟩
  let Y2G : G1 := ⟨Y2, .zero, .zero, aOne⟩
  let X0G : G1 := ⟨X0, siDblK Y0, .zero, .zero⟩
  let X1G : G1 := ⟨X1, .zero, siDblK Y1, .zero⟩
  let X2G : G1 := ⟨X2, .zero, .zero, siDblK Y2⟩
  let s01G := g1Sub (g1Add X1G X2G) X0G
  let s12G := g1Sub (g1Add X0G X2G) X1G
  let s23G := g1Sub (g1Add X0G X1G) X2G
  let up0B := siDblK (siDblK (siMul56K Y0 s01G.v))
  let up1B := siDblK (siDblK (siMul56K Y1 s12G.v))
  let up2B := siDblK (siDblK (siMul56K Y2 s23G.v))
  let uBox := g1BoxOf uMid up0B up1B up2B w0 w1 w2
  let uG : G1 := ⟨uBox, up0B, up1B, up2B⟩
  let dD0G := g1Sub (g1Dbl (g1Dbl s01G)) (g1Mul X1G X2G)
  let dD1G := g1Sub (g1Dbl (g1Dbl s12G)) (g1Mul X0G X2G)
  let dD2G := g1Sub (g1Dbl (g1Dbl s23G)) (g1Mul X0G X1G)
  let Dp0B := siDblK (siMul56K Y0 dD0G.v)
  let Dp1B := siDblK (siMul56K Y1 dD1G.v)
  let Dp2B := siDblK (siMul56K Y2 dD2G.v)
  let dBox := g1BoxOf dMid Dp0B Dp1B Dp2B w0 w1 w2
  -- Square roots & reciprocals (using the exact 4 hints [s0, s1, s2, s3]!):
  Option.casesOn (siSqrtBr56K dMid s0 s1) none fun sD =>
  Option.casesOn (siSqrtBr56K dBox s2 s3) none fun sDB =>
  Option.casesOn (siInvPos56K sD) none fun iSD =>
  Option.casesOn (siInvPos56K sDB) none fun iSDB =>
  Option.casesOn (siInvPos56K dBox) none fun iDB =>
  Option.casesOn (siInvPos56K uMid) none fun iUm =>
  Option.casesOn (g1InvWith uG uBox) none fun iUG =>
  let e80m := siSubK g3CEight x0; let e81m := siSubK g3CEight x1; let e82m := siSubK g3CEight x2
  Option.casesOn (siInvPos56K e80m) none fun i80m =>
  Option.casesOn (siInvPos56K e81m) none fun i81m =>
  Option.casesOn (siInvPos56K e82m) none fun i82m =>
  let e80G := g1Sub (g1Const g3CEight) X0G
  let e81G := g1Sub (g1Const g3CEight) X1G
  let e82G := g1Sub (g1Const g3CEight) X2G
  Option.casesOn (g1InvWith e80G e80G.v) none fun i80G =>
  Option.casesOn (g1InvWith e81G e81G.v) none fun i81G =>
  Option.casesOn (g1InvWith e82G e82G.v) none fun i82G =>
  -- Value `v`: 6 point-`SI` `atan`s!
  let i2sD := siMul56K g3CHalf iSD
  let i8sD := siMul56K g3Inv2s2 iSD
  let d0 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD0m) i8sD))
  let d1 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD1m) i8sD))
  let d2 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD2m) i8sD))
  let d3 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y0 s01)) i2sD))
  let d4 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y1 s12)) i2sD))
  let d5 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y2 s23)) i2sD))
  let w0m := if lmY1 then siSubK (siNegK (siAddK aGchi0 (siMul56K y0 aGchi1))) cSub
             else siSubK (siNegK a4Mm1Pi) cSub
  let w1m := siNegK (siAddK aGchi0 (siMul56K y1 aGchi1))
  let w2m := siNegK (siAddK aGchi0 (siMul56K y2 aGchi1))
  let val := siAddK (siAddK (siAddK (siMul56K sD g3C1At12) g3C6Mm1)
                            (siMul56K (siAddK (siAddK d0 d1) d2) (siNegK g3C2Mm1Pi)))
                    (siAddK (siAddK (siAddK (siMul56K d3 w0m) (siMul56K d4 w1m)) (siMul56K d5 w2m)) cc)
  -- Gradient `(g0, g1, g2)` (0 `atan`s in `alg`, reuses `d3, d4, d5`!):
  let ng1 := siNegK aGchi1
  let alg0m := g3AlgPt lmY1 cSub 0 y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m iUm i80m i81m i82m
  let alg1m := g3AlgPt lmY1 cSub 1 y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m iUm i80m i81m i82m
  let alg2m := g3AlgPt lmY1 cSub 2 y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m iUm i80m i81m i82m
  let g0 := siAddK (siMul56K alg0m iSD) (if lmY1 then siMul56K d3 ng1 else .zero)
  let g1 := siAddK (siMul56K alg1m iSD) (siMul56K d4 ng1)
  let g2 := siAddK (siMul56K alg2m iSD) (siMul56K d5 ng1)
  -- Hessian `(h00, h10, h11, h20, h21, h22)` (0 `atan`s!):
  let kInv := siNegK (siMul56K (siMul56K g3CHalf iDB) iSDB)
  let iSDG : G1 := ⟨iSDB, siMul56K Dp0B kInv, siMul56K Dp1B kInv, siMul56K Dp2B kInv⟩
  let alg0G := g3AlgG1 lmY1 cSub 0 Y0G Y1G Y2G X0G X1G X2G dD0G dD1G dD2G iUG i80G i81G i82G
  let alg1G := g3AlgG1 lmY1 cSub 1 Y0G Y1G Y2G X0G X1G X2G dD0G dD1G dD2G iUG i80G i81G i82G
  let alg2G := g3AlgG1 lmY1 cSub 2 Y0G Y1G Y2G X0G X1G X2G dD0G dD1G dD2G iUG i80G i81G i82G
  let t0G := g1Mul alg0G iSDG
  let t1G := g1Mul alg1G iSDG
  let t2G := g1Mul alg2G iSDG
  let twoD := siDblK dBox
  let ddDiag (xa xb xc s_a dDa i8a : SI) : SI :=
    let den := siMul56K i8a iUG.v
    let num := siSubK (siMul56K (siSubK (siSubK (siAddK xb xc) (siDblK xa)) xa) dBox)
                      (siMul56K (siMul56K xa s_a) dDa)
    siMul56K (siNegK (siDblK (siMul56K num den))) iSDB
  let ddOff (ya yj s_a dDj i8a : SI) : SI :=
    let den := siMul56K i8a iUG.v
    let num := siSubK twoD (siMul56K s_a dDj)
    siMul56K (siNegK (siDblK (siMul56K (siMul56K (siMul56K ya yj) num) den))) iSDB
  let h00 := siAddK t0G.p0 (if lmY1 then siMul56K ng1 (ddDiag X0 X1 X2 s01G.v dD0G.v i80G.v) else .zero)
  let h10 := siAddK t1G.p0 (siMul56K ng1 (ddOff Y1 Y0 s12G.v dD0G.v i81G.v))
  let h11 := siAddK t1G.p1 (siMul56K ng1 (ddDiag X1 X0 X2 s12G.v dD1G.v i81G.v))
  let h20 := siAddK t2G.p0 (siMul56K ng1 (ddOff Y2 Y0 s23G.v dD0G.v i82G.v))
  let h21 := siAddK t2G.p1 (siMul56K ng1 (ddOff Y2 Y1 s23G.v dD1G.v i82G.v))
  let h22 := siAddK t2G.p2 (siMul56K ng1 (ddDiag X2 X0 X1 s23G.v dD2G.v i82G.v))
  some (ajToSJet box ⟨val, ⟨g0, g1, .zero, .zero, .zero, g2⟩,
    ⟨h00, h10, h11, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
     .zero, .zero, .zero, .zero, .zero, h20, h21, .zero, .zero, .zero, h22⟩⟩)

/-! ## 3. Standalone `checkGamma3fTree` (Zero Touch to `Analytic56Core`/`Flat56Core`) -/

/-- Check the gamma-three inequality at a terminal box by interval slack, quadratic or dual
Cholesky bounds. -/
noncomputable def checkGamma3fLeaf (lmY1 : Bool) (cSubDih cC : QR) (cur : CBox6) : RestTree → Bool
  | .k2t _ sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match evalGamma3fAJ lmY1 cSubDih cC sqrts box with
         | some root => sSlackOk56 box root
         | none => false)
  | .quad _ sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match evalGamma3fAJ lmY1 cSubDih cC sqrts box with
         | some root => sCheckQuadCert56 box root
         | none => false)
  | .dualChol _ sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match evalGamma3fAJ lmY1 cSubDih cC sqrts box with
         | some root => sCheckDualChol56 box root lam
         | none => false)
  | _ => false

/-- Verify the subdivisions, symmetry reductions, permitted guards and terminal boxes of the
gamma-three certificate. -/
noncomputable def checkGamma3fTree (lmY1 : Bool) (cSubDih cC : QR)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind) : CBox6 → RestTree → Bool
  | cur, .k2t tags sqrts => checkGamma3fLeaf lmY1 cSubDih cC cur (.k2t tags sqrts)
  | cur, .quad tags sqrts => checkGamma3fLeaf lmY1 cSubDih cC cur (.quad tags sqrts)
  | cur, .dualChol tags sqrts lam => checkGamma3fLeaf lmY1 cSubDih cC cur (.dualChol tags sqrts lam)
  | cur, .corner cg =>
      memCornerGuard cgs cg && boxValidB cur.lo cur.hi && checkCornerGuardB cg cur
  | cur, .ord a b =>
      memOrdGuard ords a b && checkOrdGuardB a b cur
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitLeft cur dim cut) l &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitRight cur dim cut) r
  | cur, .v4Split t0000 t0001 t0011 t0101 t0110 t0111 t1111 =>
      (symGrp == .v4) && boxValidB cur.lo cur.hi && boxV4SymB cur &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitV4 cur false false false false) t0000 &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitV4 cur false false false true)  t0001 &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitV4 cur false false true  true)  t0011 &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitV4 cur false true  false true)  t0101 &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitV4 cur false true  true  false) t0110 &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitV4 cur false true  true  true)  t0111 &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitV4 cur true  true  true  true)  t1111
  | cur, .z2Split mode t00 t01 t11 =>
      let (ia, ib) := mode.pair
      mode.allowedIn symGrp && boxValidB cur.lo cur.hi && boxPermSymB mode.perm cur &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitPair cur ia ib false false) t00 &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitPair cur ia ib false true)  t01 &&
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitPair cur ia ib true  true)  t11
  | _, _ => false

theorem checkGamma3fTree_bisect_eq {lmY1 : Bool} {cSubDih cC : QR}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : RestTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp bL l = true)
    (hr : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkGamma3fTree, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkGamma3fTree_z2Split_eq {lmY1 : Bool} {cSubDih cC : QR}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {mode : Z2SplitMode} {t00 t01 t11 : RestTree}
    (b00 b01 b11 : CBox6)
    (hpre : (mode.allowedIn symGrp && boxValidB cur.lo cur.hi && boxPermSymB mode.perm cur) = true)
    (h00 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b00 t00 = true)
    (h01 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b01 t01 = true)
    (h11 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b11 t11 = true)
    (hb00 : b00 = boxSplitPair cur mode.pair.1 mode.pair.2 false false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb01 : b01 = boxSplitPair cur mode.pair.1 mode.pair.2 false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb11 : b11 = boxSplitPair cur mode.pair.1 mode.pair.2 true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp cur (.z2Split mode t00 t01 t11) = true := by
  subst hb00; subst hb01; subst hb11
  simp only [checkGamma3fTree, Bool.and_eq_true] at hpre ⊢
  exact ⟨⟨⟨hpre, h00⟩, h01⟩, h11⟩

theorem checkGamma3fTree_v4Split_eq {lmY1 : Bool} {cSubDih cC : QR}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {t0 t1 t2 t3 t4 t5 t6 : RestTree}
    (b0 b1 b2 b3 b4 b5 b6 : CBox6)
    (hpre : ((symGrp == .v4) && boxValidB cur.lo cur.hi && boxV4SymB cur) = true)
    (h0 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b0 t0 = true)
    (h1 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b1 t1 = true)
    (h2 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b2 t2 = true)
    (h3 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b3 t3 = true)
    (h4 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b4 t4 = true)
    (h5 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b5 t5 = true)
    (h6 : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp b6 t6 = true)
    (hb0 : b0 = boxSplitV4 cur false false false false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb1 : b1 = boxSplitV4 cur false false false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb2 : b2 = boxSplitV4 cur false false true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb3 : b3 = boxSplitV4 cur false true  false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb4 : b4 = boxSplitV4 cur false true  true  false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb5 : b5 = boxSplitV4 cur false true  true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb6 : b6 = boxSplitV4 cur true  true  true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp cur (.v4Split t0 t1 t2 t3 t4 t5 t6) = true := by
  subst hb0; subst hb1; subst hb2; subst hb3; subst hb4; subst hb5; subst hb6
  simp only [checkGamma3fTree, Bool.and_eq_true] at hpre ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨hpre, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

end Kepler.Nli.Engines.RestCompact

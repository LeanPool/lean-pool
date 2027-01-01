/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.AnalyticLpCore — Zero-Mathlib Analytic `SJet56` Engine for `LpCompact`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCore`.

Replaces 47+ node generic `NNode 6` DAG interpretation (`sFuseNodes56B16K`) with exact closed-form
`2^56` `SJet56` evaluation using flat zero-`Option` structures (`FG`, `FH`, `AJ`, `J3`):
1. Analytic `negSinPoly11`, `cosPoly10`, `sinPoly9` via scalar Horner chain rule (~15 scalar muls
   instead of 6–10 full 6-var Hessian multiplications!).
2. 3-var `J3` `sqrt(u126)` and `sqrt(u135)` + sparse 5-var product `su` (zero `x4` work!).
3. Analytic `d4` (`deltaX4`) and `Delta` + `dx0..dx5` sharing `(y_i, Y_i, x_i, X_i, 4*Y_i*Y_j)`.
4. Coordinate-permutation wrapper (`permBox` / `unpermAJ`) so all cyclic-slot targets (`CosElim`,
   `RhazimCos`, `CleanDerivLin`, `Mu`, `Uy2`) share a single canonical `slot = 0` evaluator.
5. Reuses `FlatCore`'s `sSlackOk56`, `sCheckQuadCert56`, `sCheckDualChol56`, `sCheckMonoDir56`,
   `sCheckConcave56` untouched!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCore
public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.Core

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)


/-! ## 1. Flat Zero-`Option` Jet Structures (`FG`, `FH`, `AJ`, `J3`) — Re-exported from `AnalyticBase56.Core` -/

/-- Flat first-derivative enclosures in the six edge coordinates. -/
abbrev AFG := AnalyticBase56.FG
/-- Flat lower-triangular second-derivative enclosures in the six edge coordinates. -/
abbrev AFH := AnalyticBase56.FH
/-- Value, first derivatives and second derivatives of an analytic jet. -/
abbrev AJ := AnalyticBase56.AJ
/-- Value and derivatives for three active coordinates in the tetrahedral computation. -/
abbrev J3 := AnalyticBase56.J3

/-- Read a first-derivative enclosure by its coordinate index. -/
@[inline] noncomputable def afgGet (g : AFG) (i : Fin 6) : SI :=
  match i.val with | 0 => g.g0 | 1 => g.g1 | 2 => g.g2 | 3 => g.g3 | 4 => g.g4 | _ => g.g5

/-- Read a second-derivative enclosure using the symmetry of its indices. -/
@[inline] noncomputable def afhGet (h : AFH) (i j : Fin 6) : SI :=
  match i.val, j.val with
  | 0, 0 => h.h00
  | 1, 0 | 0, 1 => h.h10 | 1, 1 => h.h11
  | 2, 0 | 0, 2 => h.h20 | 2, 1 | 1, 2 => h.h21 | 2, 2 => h.h22
  | 3, 0 | 0, 3 => h.h30 | 3, 1 | 1, 3 => h.h31 | 3, 2 | 2, 3 => h.h32 | 3, 3 => h.h33
  | 4, 0 | 0, 4 => h.h40 | 4, 1 | 1, 4 => h.h41 | 4, 2 | 2, 4 => h.h42 | 4, 3 | 3, 4 => h.h43 | 4, 4 => h.h44
  | 5, 0 | 0, 5 => h.h50 | 5, 1 | 1, 5 => h.h51 | 5, 2 | 2, 5 => h.h52 | 5, 3 | 3, 5 => h.h53 | 5, 4 | 4, 5 => h.h54 | _, _ => h.h55
/-- Convert the analytic jet to the representation used by the flat interval checker. -/
abbrev ajToSJet := AnalyticBase56.ajToSJet

/-! ## 2. Zero-Skipping Inflation & Core `AJ` Combinators — Re-exported from `AnalyticBase56.Core` -/

/-- Bound the absolute value of a signed interval, preserving exact zero. -/
abbrev ziAbsL := AnalyticBase56.ziAbs
/-- Inflate an interval by a symmetric radius with a fast path for zero radius. -/
abbrev ziInfL := AnalyticBase56.ziInf
/-- Multiply two fixed-point intervals with a fast path for exact zero. -/
abbrev ztMulL := AnalyticBase56.ztMul
/-- Negate the intervals of a flat gradient. -/
abbrev afgNeg := AnalyticBase56.fgNeg
/-- Negate the intervals of a flat Hessian. -/
abbrev afhNeg := AnalyticBase56.fhNeg
/-- Negate a jet including its value and derivative enclosures. -/
abbrev aNegL := AnalyticBase56.aNeg
/-- Add the value and derivative enclosures of two jets. -/
abbrev aAddL := AnalyticBase56.aAdd
/-- Double the value and derivative enclosures of a jet. -/
abbrev aDblL := AnalyticBase56.aDbl
/-- Multiply every enclosure of the jet by a fixed-point constant interval. -/
abbrev aMulKL := AnalyticBase56.aMulK
/-- Subtract the value and derivative enclosures of two jets. -/
abbrev aSubL := AnalyticBase56.aSub
/-- Inflate the value and gradient enclosures using the box widths and Hessian bounds. -/
abbrev aCalcVBPBL := AnalyticBase56.aCalcVBPB
/-- Accumulate Hessian error contributions with the corresponding coordinate widths. -/
abbrev meFL := AnalyticBase56.meF
/-- Apply the product rule with precomputed box-wide value and gradient enclosures. -/
abbrev aMulWithL := AnalyticBase56.aMulWith
/-- Apply the chain rule using enclosures for a unary function and its first two derivatives. -/
abbrev aUnaryL := AnalyticBase56.aUnary
/-- Evaluate a reciprocal jet subject to positivity checks. -/
abbrev aInvPosL := AnalyticBase56.aInvPos
/-- Evaluate a square-root jet with fixed-point bounds supplied for its argument. -/
abbrev aSqrtL := AnalyticBase56.aSqrt
/-- Evaluate an arctangent jet using fixed-point function and derivative bounds. -/
abbrev aAtanL := AnalyticBase56.aAtan
/-- Multiply a jet by an affine expression in one coordinate. -/
abbrev aMulByLin1 := AnalyticBase56.aMulByLin1
/-- Evaluate the product of analytic jets while skipping the fixed edge coordinate. -/
abbrev aMulWithNo3 := AnalyticBase56.aMulWithNo3

/-! ## 3. Exact `2^56` Constants & Scalar Horner Chain-Rule Evaluators -/

/-- A fixed-point enclosure of half of π. -/
abbrev lPi2 : SI := AnalyticBase56.siPi2
/-- A fixed-point enclosure of a quarter of π. -/
abbrev lPi4 : SI := AnalyticBase56.siPi4
/-- A fixed-point enclosure of the solid angle normalization constant. -/
abbrev lSol0 : SI := AnalyticBase56.siSol0
/-- The fixed-point unit interval. -/
abbrev lOne : SI := AnalyticBase56.siOne
/-- An interval enclosure of the slope of the radial score weight. -/
abbrev lRhoSlope : SI := AnalyticBase56.siRhoSlope
/-- The fixed-point interval containing only two. -/
abbrev lTwo : SI := AnalyticBase56.siTwo

-- Exact `siPackQR56K` reciprocal factorials for degree-11 `-sin`, degree-10 `cos`, degree-9 `sin`
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv2`. -/
noncomputable def lInv2  : SI := siPackQR56K ⟨1, 1⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv3`. -/
noncomputable def lInv3  : SI := siPackQR56K ⟨1, 5⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv4`. -/
noncomputable def lInv4  : SI := siPackQR56K ⟨1, 23⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv5`. -/
noncomputable def lInv5  : SI := siPackQR56K ⟨1, 119⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv6`. -/
noncomputable def lInv6  : SI := siPackQR56K ⟨1, 719⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv7`. -/
noncomputable def lInv7  : SI := siPackQR56K ⟨1, 5039⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv8`. -/
noncomputable def lInv8  : SI := siPackQR56K ⟨1, 40319⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv9`. -/
noncomputable def lInv9  : SI := siPackQR56K ⟨1, 362879⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv10`. -/
noncomputable def lInv10 : SI := siPackQR56K ⟨1, 3628799⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `lInv11`. -/
noncomputable def lInv11 : SI := siPackQR56K ⟨1, 39916799⟩

/-- Returns `(p(t), p'(t))` for `negSinPoly11(t) = -t + t^3/3! - t^5/5! + t^7/7! - t^9/9! + t^11/11!`. -/
noncomputable def negSin11VP (t : SI) : SI × SI :=
  let t2 := siMul56K t t
  let v := siMul56K t (siAddK (siNegK lOne) (siMul56K t2 (siAddK lInv3 (siMul56K t2 (siAddK (siNegK lInv5)
    (siMul56K t2 (siAddK lInv7 (siMul56K t2 (siAddK (siNegK lInv9) (siMul56K t2 lInv11))))))))))
  let d := siAddK (siNegK lOne) (siMul56K t2 (siAddK lInv2 (siMul56K t2 (siAddK (siNegK lInv4)
    (siMul56K t2 (siAddK lInv6 (siMul56K t2 (siAddK (siNegK lInv8) (siMul56K t2 lInv10)))))))))
  (v, d)

/-- Returns `(p'(t), p''(t))` for `negSinPoly11(t)` evaluated on box enclosure `tB`. -/
noncomputable def negSin11D2 (t : SI) : SI :=
  let t2 := siMul56K t t
  siMul56K t (siAddK lOne (siMul56K t2 (siAddK (siNegK lInv3) (siMul56K t2 (siAddK lInv5
    (siMul56K t2 (siAddK (siNegK lInv7) (siMul56K t2 lInv9))))))))

/-- Enclose the first two derivatives of the degree-eleven negative sine polynomial. -/
noncomputable def negSin11D12 (t : SI) : SI × SI :=
  let t2 := siMul56K t t
  let d1 := siAddK (siNegK lOne) (siMul56K t2 (siAddK lInv2 (siMul56K t2 (siAddK (siNegK lInv4)
    (siMul56K t2 (siAddK lInv6 (siMul56K t2 (siAddK (siNegK lInv8) (siMul56K t2 lInv10)))))))))
  let d2 := siMul56K t (siAddK lOne (siMul56K t2 (siAddK (siNegK lInv3) (siMul56K t2 (siAddK lInv5
    (siMul56K t2 (siAddK (siNegK lInv7) (siMul56K t2 lInv9))))))))
  (d1, d2)

/-- Build `negSinPoly11(t(y)) ± rem` for linear `t(y) = Lc0 - pi/2 + sum Ly_k y_k` (0 Hessian muls for `t`!). -/
noncomputable def evalNegSin11Lin (box : SBox56) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR) :
    AJ × SI × AFG :=
  let g0 := siPackQR56K (Ly 0); let g1 := siPackQR56K (Ly 1); let g2 := siPackQR56K (Ly 2)
  let g3 := siPackQR56K (Ly 3); let g4 := siPackQR56K (Ly 4); let g5 := siPackQR56K (Ly 5)
  let c := box.c; let w := box.w
  let tv := siSubK (siAddK (siPackQR56K Lc0)
    (siAddK (siAddK (siAddK (siMul56K c.c0 g0) (siMul56K c.c1 g1)) (siMul56K c.c2 g2))
            (siAddK (siAddK (siMul56K c.c3 g3) (siMul56K c.c4 g4)) (siMul56K c.c5 g5)))) lPi2
  let tr := Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL g0) w.w0) (ztMulL (ziAbsL g1) w.w1))
                             (Nat.add (ztMulL (ziAbsL g2) w.w2) (ztMulL (ziAbsL g3) w.w3)))
                    (Nat.add (ztMulL (ziAbsL g4) w.w4) (ztMulL (ziAbsL g5) w.w5))
  let tB := ziInfL tv tr
  let (pv, dv) := negSin11VP tv
  let d2B := negSin11D2 tB
  let rq := siPackQR56K remQ
  let v := if negSign then siAddK pv rq else siSubK pv rq
  let s0 := siMul56K d2B g0; let s1 := siMul56K d2B g1; let s2 := siMul56K d2B g2
  let s3 := siMul56K d2B g3; let s4 := siMul56K d2B g4; let s5 := siMul56K d2B g5
  let A : AJ :=
    ⟨v,
     ⟨siMul56K dv g0, siMul56K dv g1, siMul56K dv g2, siMul56K dv g3, siMul56K dv g4, siMul56K dv
         g5⟩,
     ⟨siMul56K s0 g0, siMul56K s0 g1, siMul56K s1 g1,
      siMul56K s0 g2, siMul56K s1 g2, siMul56K s2 g2,
      siMul56K s0 g3, siMul56K s1 g3, siMul56K s2 g3, siMul56K s3 g3,
      siMul56K s0 g4, siMul56K s1 g4, siMul56K s2 g4, siMul56K s3 g4, siMul56K s4 g4,
      siMul56K s0 g5, siMul56K s1 g5, siMul56K s2 g5, siMul56K s3 g5, siMul56K s4 g5, siMul56K s5 g5⟩⟩
  let vb := (aCalcVBPBL box A).1
  let pb : AFG := (aCalcVBPBL box A).2
  (A, vb, pb)

/-- Build `negSinPoly11(L(y)/rho(y0) - pi/2) - rem` (`RhazimCos`, `rhSlot=0, negSign=false`). -/
noncomputable def evalNegSin11Rhazim0 (box : SBox56) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR) :
    Option (AJ × SI × AFG) :=
  let g0 := siPackQR56K (Ly 0); let g1 := siPackQR56K (Ly 1); let g2 := siPackQR56K (Ly 2)
  let g3 := siPackQR56K (Ly 3); let g4 := siPackQR56K (Ly 4); let g5 := siPackQR56K (Ly 5)
  let c := box.c; let w := box.w
  let Lv := siAddK (siPackQR56K Lc0)
    (siAddK (siAddK (siAddK (siMul56K c.c0 g0) (siMul56K c.c1 g1)) (siMul56K c.c2 g2))
            (siAddK (siAddK (siMul56K c.c3 g3) (siMul56K c.c4 g4)) (siMul56K c.c5 g5)))
  let Lr := Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL g0) w.w0) (ztMulL (ziAbsL g1) w.w1))
                             (Nat.add (ztMulL (ziAbsL g2) w.w2) (ztMulL (ziAbsL g3) w.w3)))
                    (Nat.add (ztMulL (ziAbsL g4) w.w4) (ztMulL (ziAbsL g5) w.w5))
  let LB := ziInfL Lv Lr
  let rhoV := siAddK lOne (siMul56K (siSubK c.c0 lTwo) lRhoSlope)
  let Y0 := ziInfL c.c0 w.w0
  let rhoB := siAddK lOne (siMul56K (siSubK Y0 lTwo) lRhoSlope)
  Option.casesOn (siInvPos56K rhoV) none fun irV =>
  Option.casesOn (siInvPos56K rhoB) none fun irB =>
  let irB2 := siMul56K irB irB
  let ir1V := siNegK (siMul56K lRhoSlope (siMul56K irV irV))
  let ir1B := siNegK (siMul56K lRhoSlope irB2)
  let ir2B := siDblK (siMul56K (siMul56K lRhoSlope lRhoSlope) (siMul56K irB2 irB))
  -- t(y) = L(y) * ir(y0) - pi/2 (only row/col 0 of H_t is nonzero!)
  let tv := siSubK (siMul56K Lv irV) lPi2
  let tg0 := siAddK (siMul56K g0 irV) (siMul56K Lv ir1V)
  let tg1 := siMul56K g1 irV; let tg2 := siMul56K g2 irV
  let tg3 := siMul56K g3 irV; let tg4 := siMul56K g4 irV; let tg5 := siMul56K g5 irV
  let tp0 := siAddK (siMul56K g0 irB) (siMul56K LB ir1B)
  let tp1 := siMul56K g1 irB; let tp2 := siMul56K g2 irB
  let tp3 := siMul56K g3 irB; let tp4 := siMul56K g4 irB; let tp5 := siMul56K g5 irB
  let th00 := siAddK (siMul56K LB ir2B) (siDblK (siMul56K g0 ir1B))
  let th10 := siMul56K g1 ir1B; let th20 := siMul56K g2 ir1B
  let th30 := siMul56K g3 ir1B; let th40 := siMul56K g4 ir1B; let th50 := siMul56K g5 ir1B
  let r0 := Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL th00) w.w0) (ztMulL (ziAbsL th10) w.w1))
                             (Nat.add (ztMulL (ziAbsL th20) w.w2) (ztMulL (ziAbsL th30) w.w3)))
                    (Nat.add (ztMulL (ziAbsL th40) w.w4) (ztMulL (ziAbsL th50) w.w5))
  let r1 := ztMulL (ziAbsL th10) w.w0; let r2 := ztMulL (ziAbsL th20) w.w0
  let r3 := ztMulL (ziAbsL th30) w.w0; let r4 := ztMulL (ziAbsL th40) w.w0; let r5 := ztMulL (ziAbsL th50) w.w0
  let gl := Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL tg0) w.w0) (ztMulL (ziAbsL tg1) w.w1))
                             (Nat.add (ztMulL (ziAbsL tg2) w.w2) (ztMulL (ziAbsL tg3) w.w3)))
                    (Nat.add (ztMulL (ziAbsL tg4) w.w4) (ztMulL (ziAbsL tg5) w.w5))
  let q := Nat.add (Nat.add (Nat.add (ztMulL r0 w.w0) (ztMulL r1 w.w1))
                            (Nat.add (ztMulL r2 w.w2) (ztMulL r3 w.w3)))
                   (Nat.add (ztMulL r4 w.w4) (ztMulL r5 w.w5))
  let tB := ziInfL tv (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1))
  let (pv, dv) := negSin11VP tv
  let (d1B, d2B) := negSin11D12 tB
  let rq := siPackQR56K remQ
  let s0 := siMul56K d2B tp0; let s1 := siMul56K d2B tp1; let s2 := siMul56K d2B tp2
  let s3 := siMul56K d2B tp3; let s4 := siMul56K d2B tp4; let s5 := siMul56K d2B tp5
  let A : AJ :=
    ⟨siSubK pv rq,
     ⟨siMul56K dv tg0, siMul56K dv tg1, siMul56K dv tg2, siMul56K dv tg3, siMul56K dv tg4, siMul56K
         dv tg5⟩,
     ⟨siAddK (siMul56K s0 tp0) (siMul56K th00 d1B),
      siAddK (siMul56K s0 tp1) (siMul56K th10 d1B), siMul56K s1 tp1,
      siAddK (siMul56K s0 tp2) (siMul56K th20 d1B), siMul56K s1 tp2, siMul56K s2 tp2,
      siAddK (siMul56K s0 tp3) (siMul56K th30 d1B), siMul56K s1 tp3, siMul56K s2 tp3, siMul56K s3 tp3,
      siAddK (siMul56K s0 tp4) (siMul56K th40 d1B), siMul56K s1 tp4, siMul56K s2 tp4, siMul56K s3 tp4, siMul56K s4 tp4,
      siAddK (siMul56K s0 tp5) (siMul56K th50 d1B), siMul56K s1 tp5, siMul56K s2 tp5, siMul56K s3 tp5, siMul56K s4 tp5, siMul56K s5 tp5⟩⟩
  let vb := (aCalcVBPBL box A).1
  let pb : AFG := (aCalcVBPBL box A).2
  some (A, vb, pb)

/-! ## 4. Analytic `J3` `sqrt(upsX)`, 5-var `su`, and `d4` (`deltaX4`) -/

/-- Evaluate the square-root interval jet of the three-input triangle polynomial. -/
noncomputable def sqrtUps3 (wa wb wc : Nat) (ya yb yc Ya Yb Yc xa xb xc Xa Xb Xc : SI)
    (p0 p1 p2 p3 : QR) : Option (J3 × SI × SI × SI × SI) :=
  let v := siSubK (siDblK (siDblK (siMul56K xa xb))) (let s := siSubK (siAddK xa xb) xc; siMul56K s s)
  let ga := siDblK (siDblK (siMul56K ya (siSubK (siAddK xb xc) xa)))
  let gb := siDblK (siDblK (siMul56K yb (siSubK (siAddK xa xc) xb)))
  let gc := siDblK (siDblK (siMul56K yc (siSubK (siAddK xa xb) xc)))
  let haa := siDblK (siDblK (siSubK (siAddK Xb Xc) (siAddK (siDblK Xa) Xa)))
  let hbb := siDblK (siDblK (siSubK (siAddK Xa Xc) (siAddK (siDblK Xb) Xb)))
  let hcc := siDblK (siDblK (siSubK (siAddK Xa Xb) (siAddK (siDblK Xc) Xc)))
  let hab := siDblK (siDblK (siDblK (siMul56K Ya Yb)))
  let hac := siDblK (siDblK (siDblK (siMul56K Ya Yc)))
  let hbc := siDblK (siDblK (siDblK (siMul56K Yb Yc)))
  let ra := Nat.add (Nat.add (ztMulL (ziAbsL haa) wa) (ztMulL (ziAbsL hab) wb)) (ztMulL (ziAbsL hac) wc)
  let rb := Nat.add (Nat.add (ztMulL (ziAbsL hab) wa) (ztMulL (ziAbsL hbb) wb)) (ztMulL (ziAbsL hbc) wc)
  let rc := Nat.add (Nat.add (ztMulL (ziAbsL hac) wa) (ztMulL (ziAbsL hbc) wb)) (ztMulL (ziAbsL hcc) wc)
  let pa := ziInfL ga ra; let pb := ziInfL gb rb; let pc := ziInfL gc rc
  let gl := Nat.add (Nat.add (ztMulL (ziAbsL ga) wa) (ztMulL (ziAbsL gb) wb)) (ztMulL (ziAbsL gc) wc)
  let q := Nat.add (Nat.add (ztMulL ra wa) (ztMulL rb wb)) (ztMulL rc wc)
  let vb := ziInfL v (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1))
  Option.casesOn (siSqrtBr56K v p0 p1) none fun uV =>
  Option.casesOn (siSqrtBr56K vb p2 p3) none fun uB =>
  Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
  Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
  Option.casesOn (siInvPos56K (siDblK vb)) none fun i2vb =>
  let uSb := siNegK (siMul56K uFb i2vb)
  let sa := siMul56K pa uSb; let sb := siMul56K pb uSb; let sc := siMul56K pc uSb
  let j : J3 :=
    ⟨uV, siMul56K ga uFv, siMul56K gb uFv, siMul56K gc uFv,
     siAddK (siMul56K sa pa) (siMul56K haa uFb),
     siAddK (siMul56K sa pb) (siMul56K hab uFb),
     siAddK (siMul56K sb pb) (siMul56K hbb uFb),
     siAddK (siMul56K sa pc) (siMul56K hac uFb),
     siAddK (siMul56K sb pc) (siMul56K hbc uFb),
     siAddK (siMul56K sc pc) (siMul56K hcc uFb)⟩
  let ria := Nat.add (Nat.add (ztMulL (ziAbsL j.haa) wa) (ztMulL (ziAbsL j.hba) wb)) (ztMulL (ziAbsL j.hca) wc)
  let rib := Nat.add (Nat.add (ztMulL (ziAbsL j.hba) wa) (ztMulL (ziAbsL j.hbb) wb)) (ztMulL (ziAbsL j.hcb) wc)
  let ric := Nat.add (Nat.add (ztMulL (ziAbsL j.hca) wa) (ztMulL (ziAbsL j.hcb) wb)) (ztMulL (ziAbsL j.hcc) wc)
  let gl2 := Nat.add (Nat.add (ztMulL (ziAbsL j.ga) wa) (ztMulL (ziAbsL j.gb) wb)) (ztMulL (ziAbsL j.gc) wc)
  let q2 := Nat.add (Nat.add (ztMulL ria wa) (ztMulL rib wb)) (ztMulL ric wc)
  some (j, ziInfL uV (Nat.add gl2 (Nat.shiftRight (Nat.add q2 1) 1)),
        ziInfL j.ga ria, ziInfL j.gb rib, ziInfL j.gc ric)

/-- Exact 5-var product of `S1(y0,y1,y5)` and `S2(y0,y2,y4)` (zero coordinate 3!). -/
noncomputable def mulSu126At135 (box : SBox56) (S1 : J3) (V1 p10 p11 p15 : SI) (S2 : J3) (V2 p20 p22 p24 : SI) :
    AJ × SI × AFG :=
  let v := siMul56K S1.v S2.v
  let g0 := siAddK (siMul56K S2.ga S1.v) (siMul56K S1.ga S2.v)
  let g1 := siMul56K S1.gb S2.v
  let g2 := siMul56K S2.gb S1.v
  let g4 := siMul56K S2.gc S1.v
  let g5 := siMul56K S1.gc S2.v
  let h00 := siAddK (siAddK (siMul56K S1.haa V2) (siMul56K S2.haa V1)) (siDblK (siMul56K p10 p20))
  let h10 := siAddK (siMul56K S1.hba V2) (siMul56K p11 p20)
  let h11 := siMul56K S1.hbb V2
  let h20 := siAddK (siMul56K S2.hba V1) (siMul56K p10 p22)
  let h21 := siMul56K p11 p22
  let h22 := siMul56K S2.hbb V1
  let h40 := siAddK (siMul56K S2.hca V1) (siMul56K p10 p24)
  let h41 := siMul56K p11 p24
  let h42 := siMul56K S2.hcb V1
  let h44 := siMul56K S2.hcc V1
  let h50 := siAddK (siMul56K S1.hca V2) (siMul56K p15 p20)
  let h51 := siMul56K S1.hcb V2
  let h52 := siMul56K p15 p22
  let h54 := siMul56K p15 p24
  let h55 := siMul56K S1.hcc V2
  let A : AJ :=
    ⟨v, ⟨g0, g1, g2, .zero, g4, g5⟩,
     ⟨h00, h10, h11, h20, h21, h22, .zero, .zero, .zero, .zero,
      h40, h41, h42, .zero, h44, h50, h51, h52, .zero, h54, h55⟩⟩
  let (vb, pb) := aCalcVBPBL box A
  (A, vb, pb)

/-- Exact analytic `deltaX4(x0..x5)` using box endpoints `Y0..Y5` for Hessian bounds. -/
def mkD4AJ (y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 : SI) : AJ :=
  let v := siAddK (siMul56K (siSubK x4 x2) (siSubK x1 x5))
                  (siMul56K x0 (siSubK (siAddK (siAddK x1 x2) (siAddK x4 x5)) (siAddK x0 (siDblK x3))))
  let d0 := siSubK (siAddK (siAddK (siAddK x1 x2) x4) x5) (siAddK (siDblK x0) (siDblK x3))
  let d1 := siSubK (siAddK x0 x4) x2
  let d2 := siSubK (siAddK x0 x5) x1
  let d3 := siNegK (siDblK x0)
  let d4 := siSubK (siAddK x0 x1) x5
  let d5 := siSubK (siAddK x0 x2) x4
  let D1 := siSubK (siAddK X0 X4) X2
  let D2 := siSubK (siAddK X0 X5) X1
  let D3 := siNegK (siDblK X0)
  let D4 := siSubK (siAddK X0 X1) X5
  let D5 := siSubK (siAddK X0 X2) X4
  ⟨v, ⟨siDblK (siMul56K y0 d0), siDblK (siMul56K y1 d1), siDblK (siMul56K y2 d2),
       siDblK (siMul56K y3 d3), siDblK (siMul56K y4 d4), siDblK (siMul56K y5 d5)⟩,
      ⟨siDblK (siSubK (siAddK (siAddK X1 X2) (siAddK X4 X5))
                      (siDblK (siAddK (siAddK (siDblK X0) X0) X3))),
       siDblK (siDblK (siMul56K Y1 Y0)), siDblK D1,
       siDblK (siDblK (siMul56K Y2 Y0)), siNegK (siDblK (siDblK (siMul56K Y2 Y1))), siDblK D2,
       siNegK (siDblK (siDblK (siDblK (siMul56K Y3 Y0)))), .zero, .zero, siDblK D3,
       siDblK (siDblK (siMul56K Y4 Y0)), siDblK (siDblK (siMul56K Y4 Y1)), .zero, .zero, siDblK D4,
       siDblK (siDblK (siMul56K Y5 Y0)), .zero, siDblK (siDblK (siMul56K Y5 Y2)), .zero,
       siNegK (siDblK (siDblK (siMul56K Y5 Y4))), siDblK D5⟩⟩

/-! ## 5. Slot Involution Helpers & Canonical `slot = 0` Evaluators -/

/-- Involutive slot permutation matching `cosElimTarget`:
- `0`: id
- `1`: swap (0↔1, 3↔4)
- `2`: swap (0↔2, 3↔5) and (1↔1? Wait: `cosElimTarget` uses `(2,0,1,5,3,4)` = 3-cycle!). -/
noncomputable def permCosVec {α : Type} (slot : Fin 3) (f : Fin 6 → α) : Fin 6 → α :=
  match slot.val with
  | 0 => f
  | 1 => fun i => match i.val with | 0 => f 1 | 1 => f 0 | 2 => f 2 | 3 => f 4 | 4 => f 3 | _ => f 5
  | _ => fun i => match i.val with | 0 => f 2 | 1 => f 0 | 2 => f 1 | 3 => f 5 | 4 => f 3 | _ => f 4

/-- Relabel the edge coordinates to place the cosine inequality in the reference slot. -/
noncomputable def permCosBox (slot : Fin 3) (box : SBox56) : SBox56 :=
  let c := box.c; let w := box.w; let a := box.a
  match slot.val with
  | 0 => box
  | 1 => ⟨⟨c.c1, c.c0, c.c2, c.c4, c.c3, c.c5⟩, ⟨w.w1, w.w0, w.w2, w.w4, w.w3, w.w5⟩, ⟨a.a1, a.a0, a.a2, a.a4, a.a3, a.a5⟩⟩
  | _ => ⟨⟨c.c2, c.c0, c.c1, c.c5, c.c3, c.c4⟩, ⟨w.w2, w.w0, w.w1, w.w5, w.w3, w.w4⟩, ⟨a.a2, a.a0, a.a1, a.a5, a.a3, a.a4⟩⟩

/-- Undo the cosine-slot relabeling on the interval derivatives. -/
noncomputable def unpermCosAJ (slot : Fin 3) (A : AJ) : AJ :=
  let g := A.g; let h := A.h
  match slot.val with
  | 0 => A
  | 1 => ⟨A.v, ⟨g.g1, g.g0, g.g2, g.g4, g.g3, g.g5⟩,
          ⟨h.h11, h.h10, h.h00, h.h21, h.h20, h.h22,
           h.h41, h.h40, h.h42, h.h44,
           h.h31, h.h30, h.h32, h.h43, h.h33,
           h.h51, h.h50, h.h52, h.h54, h.h53, h.h55⟩⟩
  | _ => ⟨A.v, ⟨g.g1, g.g2, g.g0, g.g4, g.g5, g.g3⟩,
          ⟨h.h11, h.h21, h.h22, h.h10, h.h20, h.h00,
           h.h41, h.h42, h.h40, h.h44,
           h.h51, h.h52, h.h50, h.h54, h.h55,
           h.h31, h.h32, h.h30, h.h43, h.h53, h.h33⟩⟩

/-- Read and check the square-root brackets supplied with the analytic certificate. -/
noncomputable def unpackSqrt8 : List QR → Option (QR × QR × QR × QR × QR × QR × QR × QR)
  | [u0, u1, u2, u3, v0, v1, v2, v3] => some (u0, u1, u2, u3, v0, v1, v2, v3)
  | _ => none

/-- Evaluate the analytic jet of the cosine elimination inequality. -/
noncomputable def evalCosElimAJ (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    (sq : List QR) (box : SBox56) : Option AJ :=
  Option.casesOn (unpackSqrt8 sq) none fun (u0, u1, u2, u3, v0, v1, v2, v3) =>
  let pb := permCosBox dihSlot box
  let pLy := permCosVec dihSlot Ly
  let y0 := pb.c.c0; let y1 := pb.c.c1; let y2 := pb.c.c2
  let y3 := pb.c.c3; let y4 := pb.c.c4; let y5 := pb.c.c5
  let w0 := pb.w.w0; let w1 := pb.w.w1; let w2 := pb.w.w2
  let w3 := pb.w.w3; let w4 := pb.w.w4; let w5 := pb.w.w5
  let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
  let Y3 := ziInfL y3 w3; let Y4 := ziInfL y4 w4; let Y5 := ziInfL y5 w5
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
  Option.casesOn (sqrtUps3 w0 w1 w5 y0 y1 y5 Y0 Y1 Y5 x0 x1 x5 X0 X1 X5 u0 u1 u2 u3) none fun (s1, sv1, p10, p11, p15) =>
  Option.casesOn (sqrtUps3 w0 w2 w4 y0 y2 y4 Y0 Y2 Y4 x0 x2 x4 X0 X2 X4 v0 v1 v2 v3) none fun (s2, sv2, p20, p22, p24) =>
  let (su, suV, suP) := mulSu126At135 pb s1 sv1 p10 p11 p15 s2 sv2 p20 p22 p24
  let (cb, cbV, cbP) := evalNegSin11Lin pb negSign Lc0 pLy remQ
  let prod := aMulWithNo3 cb su cbV cbP suV suP
  let d4 := mkD4AJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  let res0 := if negSign then aSubL d4 prod else aSubL prod d4
  some (unpermCosAJ dihSlot res0)

/-- Evaluate the weighted-azimuth cosine target in its reference slot. -/
noncomputable def evalRhazimCos0AJ (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    (sq : List QR) (box : SBox56) : Option AJ :=
  Option.casesOn (unpackSqrt8 sq) none fun (u0, u1, u2, u3, v0, v1, v2, v3) =>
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
  Option.casesOn (sqrtUps3 w0 w1 w5 y0 y1 y5 Y0 Y1 Y5 x0 x1 x5 X0 X1 X5 u0 u1 u2 u3) none fun (s1, sv1, p10, p11, p15) =>
  Option.casesOn (sqrtUps3 w0 w2 w4 y0 y2 y4 Y0 Y2 Y4 x0 x2 x4 X0 X2 X4 v0 v1 v2 v3) none fun (s2, sv2, p20, p22, p24) =>
  let (su, suV, suP) := mulSu126At135 box s1 sv1 p10 p11 p15 s2 sv2 p20 p22 p24
  Option.casesOn (evalNegSin11Rhazim0 box Lc0 Ly remQ) none fun (cb, cbV, cbP) =>
  let prod := aMulWithNo3 cb su cbV cbP suV suP
  let d4 := mkD4AJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  some (aSubL prod d4)

/-! ## 6. Spec Descriptor & Drop-In `checkLpTreeAnalytic` -/

/-- Exact analytic `Delta(x0..x5)` with phantom-free `dxV` and combined diagonal `-6*d` terms. -/
def mkDeltaAJ (y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 : SI) : AJ :=
  let dxV (a b c d e f : SI) :=
    siAddK (siMul56K (siSubK e c) (siSubK b f))
           (siMul56K a (siSubK (siAddK (siAddK b c) (siAddK e f)) (siAddK a (siDblK d))))
  let dDiag (a b c d e f : SI) :=
    siAddK (siDblK (siMul56K (siSubK e c) (siSubK b f)))
           (siMul56K (siDblK a) (siSubK (siAddK (siAddK b c) (siAddK e f))
                                        (siAddK a (siDblK (siAddK (siDblK d) d)))))
  let a1 := siSubK (siAddK x1 x2) x3; let a2 := siSubK (siAddK x0 x2) x4; let a3 := siSubK (siAddK x0 x1) x5
  let Dv := siAddK (siSubK (siSubK (siSubK (siDblK (siDblK (siMul56K x0 (siMul56K x1 x2))))
    (siMul56K x0 (siMul56K a1 a1))) (siMul56K x1 (siMul56K a2 a2))) (siMul56K x2 (siMul56K a3 a3)))
    (siMul56K (siMul56K a1 a2) a3)
  let y10 := siDblK (siDblK (siMul56K Y1 Y0))
  let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
  let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1)); let y32 := siDblK (siDblK (siMul56K Y3 Y2))
  let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1)); let y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
  let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1)); let y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3)); let y54 := siDblK (siDblK (siMul56K Y5 Y4))
  ⟨Dv,
   ⟨siDblK (siMul56K y0 (dxV x3 x2 x4 x0 x5 x1)), siDblK (siMul56K y1 (dxV x4 x0 x5 x1 x3 x2)),
    siDblK (siMul56K y2 (dxV x5 x0 x4 x2 x3 x1)), siDblK (siMul56K y3 (dxV x0 x1 x2 x3 x4 x5)),
    siDblK (siMul56K y4 (dxV x1 x2 x0 x4 x5 x3)), siDblK (siMul56K y5 (dxV x2 x0 x1 x5 x3 x4))⟩,
   ⟨dDiag X3 X2 X4 X0 X5 X1,
    siMul56K y10 (siSubK (siAddK X3 X4) X5),
    dDiag X4 X0 X5 X1 X3 X2,
    siMul56K y20 (siSubK (siAddK X3 X5) X4),
    siMul56K y21 (siSubK (siAddK X4 X5) X3),
    dDiag X5 X0 X4 X2 X3 X1,
    siMul56K y30 (siSubK (siAddK (siAddK (siAddK X1 X2) X4) X5) (siAddK (siDblK X0) (siDblK X3))),
    siMul56K y31 (siSubK (siAddK X0 X4) X2),
    siMul56K y32 (siSubK (siAddK X0 X5) X1),
    dDiag X0 X1 X2 X3 X4 X5,
    siMul56K y40 (siSubK (siAddK X1 X3) X2),
    siMul56K y41 (siSubK (siAddK (siAddK (siAddK X0 X2) X3) X5) (siAddK (siDblK X1) (siDblK X4))),
    siMul56K y42 (siSubK (siAddK X1 X5) X0),
    siMul56K y43 (siSubK (siAddK X0 X1) X5),
    dDiag X1 X2 X0 X4 X5 X3,
    siMul56K y50 (siSubK (siAddK X2 X3) X1),
    siMul56K y51 (siSubK (siAddK X2 X4) X0),
    siMul56K y52 (siSubK (siAddK (siAddK (siAddK X0 X1) X3) X4) (siAddK (siDblK X2) (siDblK X5))),
    siMul56K y53 (siSubK (siAddK X0 X2) X4),
    siMul56K y54 (siSubK (siAddK X1 X2) X3),
    dDiag X2 X0 X1 X5 X3 X4⟩⟩

/-- Exact analytic `twoEulerAY(y0..y5)` jet. -/
def mkTwoEulerAAJ (y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 : SI) : AJ :=
  let a1 := siSubK (siAddK x1 x2) x3
  let a2 := siSubK (siAddK x0 x2) x4
  let a3 := siSubK (siAddK x0 x1) x5
  let v := siAddK (siDblK (siMul56K y0 (siMul56K y1 y2)))
                  (siAddK (siAddK (siMul56K y0 a1) (siMul56K y1 a2)) (siMul56K y2 a3))
  let g0 := siAddK (siAddK (siDblK (siMul56K y1 y2)) a1) (siDblK (siMul56K y0 (siAddK y1 y2)))
  let g1 := siAddK (siAddK (siDblK (siMul56K y0 y2)) a2) (siDblK (siMul56K y1 (siAddK y0 y2)))
  let g2 := siAddK (siAddK (siDblK (siMul56K y0 y1)) a3) (siDblK (siMul56K y2 (siAddK y0 y1)))
  let s012 := siDblK (siAddK (siAddK Y0 Y1) Y2)
  ⟨v, ⟨g0, g1, g2, siNegK (siDblK (siMul56K y0 y3)), siNegK (siDblK (siMul56K y1 y4)), siNegK
      (siDblK (siMul56K y2 y5))⟩,
   ⟨siDblK (siAddK Y1 Y2), s012, siDblK (siAddK Y0 Y2), s012, s012, siDblK (siAddK Y0 Y1),
    siNegK (siDblK Y3), .zero, .zero, siNegK (siDblK Y0),
    .zero, siNegK (siDblK Y4), .zero, .zero, siNegK (siDblK Y1),
    .zero, .zero, siNegK (siDblK Y5), .zero, .zero, siNegK (siDblK Y2)⟩⟩

/-- Build `cosPoly10(u) - rem` and `sinPoly9(u) + rem` for linear `u(y) = uc0 + sum uy_k y_k`. -/
noncomputable def evalCosSinLin (box : SBox56) (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR) :
    (AJ × SI × AFG) × (AJ × SI × AFG) :=
  let g0 := siPackQR56K (uy 0); let g1 := siPackQR56K (uy 1); let g2 := siPackQR56K (uy 2)
  let g3 := siPackQR56K (uy 3); let g4 := siPackQR56K (uy 4); let g5 := siPackQR56K (uy 5)
  let c := box.c; let w := box.w
  let uv := siAddK (siPackQR56K uc0)
    (siAddK (siAddK (siAddK (siMul56K c.c0 g0) (siMul56K c.c1 g1)) (siMul56K c.c2 g2))
            (siAddK (siAddK (siMul56K c.c3 g3) (siMul56K c.c4 g4)) (siMul56K c.c5 g5)))
  let ur := Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL g0) w.w0) (ztMulL (ziAbsL g1) w.w1))
                             (Nat.add (ztMulL (ziAbsL g2) w.w2) (ztMulL (ziAbsL g3) w.w3)))
                    (Nat.add (ztMulL (ziAbsL g4) w.w4) (ztMulL (ziAbsL g5) w.w5))
  let uB := ziInfL uv ur
  let u2 := siMul56K uv uv
  let cV := siAddK lOne (siMul56K u2 (siAddK (siNegK lInv2) (siMul56K u2 (siAddK lInv4
    (siMul56K u2 (siAddK (siNegK lInv6) (siMul56K u2 (siAddK lInv8 (siMul56K u2 (siNegK lInv10))))))))))
  let sV := siMul56K uv (siAddK lOne (siMul56K u2 (siAddK (siNegK lInv3) (siMul56K u2 (siAddK lInv5
    (siMul56K u2 (siAddK (siNegK lInv7) (siMul56K u2 lInv9))))))))
  let sdV := siAddK lOne (siMul56K u2 (siAddK (siNegK lInv2) (siMul56K u2 (siAddK lInv4
    (siMul56K u2 (siAddK (siNegK lInv6) (siMul56K u2 lInv8)))))))
  let cdV := siNegK sV
  let uB2 := siMul56K uB uB
  let cd2B := siAddK (siNegK lOne) (siMul56K uB2 (siAddK lInv2 (siMul56K uB2 (siAddK (siNegK lInv4)
    (siMul56K uB2 (siAddK lInv6 (siMul56K uB2 (siNegK lInv8))))))))
  let sd2B := siMul56K uB (siAddK (siNegK lOne) (siMul56K uB2 (siAddK lInv3 (siMul56K uB2 (siAddK (siNegK lInv5)
    (siMul56K uB2 lInv7))))))
  let rq := siPackQR56K remQ
  let mkJet (v dv d2B : SI) : AJ :=
    let s0 := siMul56K d2B g0; let s1 := siMul56K d2B g1; let s2 := siMul56K d2B g2
    let s3 := siMul56K d2B g3; let s4 := siMul56K d2B g4; let s5 := siMul56K d2B g5
    ⟨v,
     ⟨siMul56K dv g0, siMul56K dv g1, siMul56K dv g2, siMul56K dv g3, siMul56K dv g4, siMul56K dv
         g5⟩,
     ⟨siMul56K s0 g0, siMul56K s0 g1, siMul56K s1 g1,
      siMul56K s0 g2, siMul56K s1 g2, siMul56K s2 g2,
      siMul56K s0 g3, siMul56K s1 g3, siMul56K s2 g3, siMul56K s3 g3,
      siMul56K s0 g4, siMul56K s1 g4, siMul56K s2 g4, siMul56K s3 g4, siMul56K s4 g4,
      siMul56K s0 g5, siMul56K s1 g5, siMul56K s2 g5, siMul56K s3 g5, siMul56K s4 g5, siMul56K s5 g5⟩⟩
  let cl := mkJet (siSubK cV rq) cdV cd2B
  let su := mkJet (siAddK sV rq) sdV sd2B
  let (clV, clP) := aCalcVBPBL box cl
  let (suV, suP) := aCalcVBPBL box su
  ((cl, clV, clP), (su, suV, suP))

/-- Analytic evaluator for `solTanTarget false false` (`sqrt(D)*(cos - rem) - 2*ea*(sin + rem)`). -/
noncomputable def evalSolTan0AJ (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR) (sq : List QR) (box : SBox56) :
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
    let (eaV, eaP) := aCalcVBPBL box ea
    let ((cl, clV, clP), (su, suV, suP)) := evalCosSinLin box uc0 uy remQ
    some (aSubL (aMulWithL sD cl sDV sDP clV clP) (aMulWithL ea su eaV eaP suV suP))
  | _ => none

/-- Exact analytic `deltaX4` for cyclic slots `k = 0, 1, 2`. -/
def mkD4SlotAJ (k : Nat) (y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 : SI) : AJ :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm k
  let pb (f : Nat → SI) := (f i1, f i2, f i3, f i4, f i5, f i6)
  let fy : Nat → SI := fun | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5
  let fY : Nat → SI := fun | 0 => Y0 | 1 => Y1 | 2 => Y2 | 3 => Y3 | 4 => Y4 | _ => Y5
  let fx : Nat → SI := fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5
  let fX : Nat → SI := fun | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5
  let (py0, py1, py2, py3, py4, py5) := pb fy
  let (pY0, pY1, pY2, pY3, pY4, pY5) := pb fY
  let (px0, px1, px2, px3, px4, px5) := pb fx
  let (pX0, pX1, pX2, pX3, pX4, pX5) := pb fX
  let A := mkD4AJ py0 py1 py2 py3 py4 py5 pY0 pY1 pY2 pY3 pY4 pY5 px0 px1 px2 px3 px4 px5 pX0 pX1 pX2 pX3 pX4 pX5
  let g := A.g; let h := A.h
  match k with
  | 0 => A
  | 1 => ⟨A.v, ⟨g.g2, g.g0, g.g1, g.g5, g.g3, g.g4⟩,
          ⟨h.h22, h.h20, h.h00, h.h21, h.h10, h.h11,
           h.h52, h.h50, h.h51, h.h55,
           h.h32, h.h30, h.h31, h.h53, h.h33,
           h.h42, h.h40, h.h41, h.h54, h.h43, h.h44⟩⟩
  | _ => ⟨A.v, ⟨g.g1, g.g2, g.g0, g.g4, g.g5, g.g3⟩,
          ⟨h.h11, h.h21, h.h22, h.h10, h.h20, h.h00,
           h.h41, h.h42, h.h40, h.h44,
           h.h51, h.h52, h.h50, h.h54, h.h55,
           h.h31, h.h32, h.h30, h.h43, h.h53, h.h33⟩⟩

/-- Möbius-cancelled dihedral jet for slot `k ∈ {0,1,2}` (`sm = 0, 1, 2`). -/
def evalDihMobiusL (box : SBox56) (k : Nat) (yk Yk : SI) (sD : AJ) (sDV : SI) (sDP : AFG)
    (dxOpp : AJ) (sm : Nat) : Option AJ :=
  let den0 := aMulByLin1 (aDblL sD) (siDblK sDV) ⟨siDblK sDP.g0, siDblK sDP.g1, siDblK sDP.g2, siDblK sDP.g3, siDblK sDP.g4, siDblK sDP.g5⟩ k yk lOne Yk
  AnalyticBase56.evalDihMobiusFromDen box den0 dxOpp sm

/-- Analytic evaluator for `eulerTaumTarget 0 c0 cy` (`aDih = 0`). -/
noncomputable def evalEulerTaum0AJ (c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (sq : List QR) (box : SBox56) :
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
    let wt (k : Nat) (yk Yk : SI) (dk : AJ) :=
      let (dV, dP) := aCalcVBPBL box dk
      let bv := siMul56K (siSubK yk lTwo) lRhoSlope
      let bVB := siMul56K (siSubK Yk lTwo) lRhoSlope
      aMulByLin1 dk dV dP k bv lRhoSlope bVB
    let acc := aAddL (aAddL sol (wt 0 y0 Y0 d0)) (aAddL (wt 1 y1 Y1 d1) (wt 2 y2 Y2 d2))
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

/-- Apply a cyclic relabeling to the tetrahedral edge box. -/
def permCycBox (slot : Fin 3) (box : SBox56) : SBox56 :=
  let c := box.c; let w := box.w; let a := box.a
  match slot.val with
  | 0 => box
  | 1 => ⟨⟨c.c1, c.c2, c.c0, c.c4, c.c5, c.c3⟩, ⟨w.w1, w.w2, w.w0, w.w4, w.w5, w.w3⟩, ⟨a.a1, a.a2, a.a0, a.a4, a.a5, a.a3⟩⟩
  | _ => ⟨⟨c.c2, c.c0, c.c1, c.c5, c.c3, c.c4⟩, ⟨w.w2, w.w0, w.w1, w.w5, w.w3, w.w4⟩, ⟨a.a2, a.a0, a.a1, a.a5, a.a3, a.a4⟩⟩

/-- Undo the cyclic relabeling of a tetrahedral jet. -/
def unpermCycAJ (slot : Fin 3) (A : AJ) : AJ :=
  let g := A.g; let h := A.h
  match slot.val with
  | 0 => A
  | 1 => ⟨A.v, ⟨g.g2, g.g0, g.g1, g.g5, g.g3, g.g4⟩,
          ⟨h.h22, h.h20, h.h00, h.h21, h.h10, h.h11,
           h.h52, h.h50, h.h51, h.h55,
           h.h32, h.h30, h.h31, h.h53, h.h33,
           h.h42, h.h40, h.h41, h.h54, h.h43, h.h44⟩⟩
  | _ => ⟨A.v, ⟨g.g1, g.g2, g.g0, g.g4, g.g5, g.g3⟩,
          ⟨h.h11, h.h21, h.h22, h.h10, h.h20, h.h00,
           h.h41, h.h42, h.h40, h.h44,
           h.h51, h.h52, h.h50, h.h54, h.h55,
           h.h31, h.h32, h.h30, h.h43, h.h53, h.h33⟩⟩

/-- Embed a three-coordinate interval jet into the six-coordinate representation. -/
def ajFrom3 (v g0 g1 g2 h00 h10 h11 h20 h21 h22 : SI) : AJ :=
  ⟨v, ⟨g0, g1, g2, .zero, .zero, .zero⟩,
   ⟨h00, h10, h11, h20, h21, h22, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩

/-- Construct the interval jets for the paired coordinates in the analytic formula. -/
def mkY12 (y1 y2 _Y1 _Y2 : SI) : AJ :=
  ajFrom3 (siMul56K y1 y2) .zero y2 y1 .zero .zero .zero .zero lOne .zero

/-- Evaluate the common M and M-prime expressions in the reference slot. -/
def mkMMp0 (box : SBox56) :
    (SI × SI × SI × SI × SI × SI × SI × SI × SI × SI × SI × SI ×
     SI × SI × SI × SI × SI × SI × SI × SI × SI × SI × SI × SI) ×
    (AJ × AJ × AJ × AJ × AJ) :=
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
  let a1v := siSubK (siAddK x1 x2) x3
  let a2v := siSubK (siAddK x0 x2) x4
  let a3v := siSubK (siAddK x0 x1) x5
  let a1 : AJ := ⟨a1v, ⟨.zero, siDblK y1, siDblK y2, siNegK (siDblK y3), .zero, .zero⟩,
    ⟨.zero, .zero, lTwo, .zero, .zero, lTwo, .zero, .zero, .zero, siNegK lTwo,
     .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
  let a2 : AJ := ⟨a2v, ⟨siDblK y0, .zero, siDblK y2, .zero, siNegK (siDblK y4), .zero⟩,
    ⟨lTwo, .zero, .zero, .zero, .zero, lTwo, .zero, .zero, .zero, .zero,
     .zero, .zero, .zero, .zero, siNegK lTwo, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
  let a3 : AJ := ⟨a3v, ⟨siDblK y0, siDblK y1, .zero, .zero, .zero, siNegK (siDblK y5)⟩,
    ⟨lTwo, .zero, lTwo, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
     .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, siNegK lTwo⟩⟩
  let u : AJ :=
    ⟨siSubK (siDblK (siDblK (siMul56K x1 x2))) (siMul56K a1v a1v),
     ⟨.zero, siDblK (siDblK (siMul56K y1 (siSubK (siAddK x2 x3) x1))),
      siDblK (siDblK (siMul56K y2 (siSubK (siAddK x1 x3) x2))),
      siDblK (siDblK (siMul56K y3 a1v)), .zero, .zero⟩,
     ⟨.zero, .zero, siDblK (siDblK (siSubK (siAddK X2 X3) (siAddK (siDblK X1) X1))),
      .zero, siDblK (siDblK (siDblK (siMul56K Y1 Y2))), siDblK (siDblK (siSubK (siAddK X1 X3) (siAddK (siDblK X2) X2))),
      .zero, siDblK (siDblK (siDblK (siMul56K Y1 Y3))), siDblK (siDblK (siDblK (siMul56K Y2 Y3))),
      siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK (siDblK X3) X3))),
      .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
  let up := aDblL a1
  let d42 := mkD4SlotAJ 1 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  let d43 := mkD4SlotAJ 2 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  let e1v := siAddK lOne (siMul56K (siSubK y0 lTwo) lRhoSlope)
  let e1V := siAddK lOne (siMul56K (siSubK Y0 lTwo) lRhoSlope)
  let e2v := siAddK lOne (siMul56K (siSubK y1 lTwo) lRhoSlope)
  let e3v := siAddK lOne (siMul56K (siSubK y2 lTwo) lRhoSlope)
  let f0v := siDblK (siMul56K e1v y0)
  let f0g := siDblK (siAddK e1v (siMul56K lRhoSlope y0))
  let f0V := siDblK (siMul56K e1V Y0)
  let f0G := siDblK (siAddK e1V (siMul56K lRhoSlope Y0))
  let f0H := siDblK (siDblK lRhoSlope)
  let c1 := ajFrom3 (siMul56K (siMul56K f0v y1) y2)
    (siMul56K (siMul56K f0g y1) y2) (siMul56K f0v y2) (siMul56K f0v y1)
    (siMul56K (siMul56K f0H Y1) Y2) (siMul56K f0G Y2) .zero (siMul56K f0G Y1) f0V .zero
  let e2y3 := ajFrom3 (siMul56K e2v y2) .zero (siMul56K lRhoSlope y2) e2v
    .zero .zero .zero .zero lRhoSlope .zero
  let e3y2 := ajFrom3 (siMul56K e3v y1) .zero e3v (siMul56K lRhoSlope y1)
    .zero .zero .zero .zero lRhoSlope .zero
  let mul (A B : AJ) := let (va, pa) := aCalcVBPBL box A; let (vb, pb) := aCalcVBPBL box B; aMulWithL A B va pa vb pb
  let M := aAddL (mul c1 u) (aAddL (mul e2y3 (aSubL (mul d42 a1) (mul a3 u))) (mul e3y2 (aSubL (mul d43 a1) (mul a2 u))))
  let Mp := aSubL (aSubL (mul c1 up) (mul e2y3 (aAddL (mul a3 a1) d42))) (mul e3y2 (aAddL (mul a2 a1) d43))
  let D := mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
  ((y0, y1, y2, y3, y4, y5, Y0, Y1, Y2, Y3, Y4, Y5, x0, x1, x2, x3, x4, x5, X0, X1, X2, X3, X4, X5),
   (M, Mp, u, up, D))

/-- Analytic evaluator for `cleanDerivLinTarget slot negate cLin 0` (`cLin ≠ 0`). -/
noncomputable def evalCleanDerivLinAJ (slot : Fin 3) (negate : Bool) (cLin : QR) (sq : List QR) (box : SBox56) :
    Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let pb := permCycBox slot box
    let ((_, y1, y2, y3, _, _, _, Y1, Y2, Y3, _, _, _, _, _, _, _, _, _, _, _, _, _, _), (M, _, u, _, D)) := mkMMp0 pb
    Option.casesOn (aSqrtL pb s0 s1 s2 s3 D) none fun sD =>
    let (MV, MP) := aCalcVBPBL pb M
    let y3M := aMulByLin1 M MV MP 3 y3 lOne Y3
    let y12 := mkY12 y1 y2 Y1 Y2
    let mul (A B : AJ) := let (va, pa) := aCalcVBPBL pb A; let (vb, pb') := aCalcVBPBL pb B; aMulWithL A B va pa vb pb'
    let ct := aMulKL (mul (mul y12 u) sD) (siPackQR56K cLin)
    let raw := aAddL y3M ct
    some (unpermCycAJ slot (if negate then aNegL raw else raw))
  | _ => none

/-- Analytic evaluator for `muTarget slot cLin` (`cLin ≠ 0`). -/
noncomputable def evalMuAJ (slot : Fin 3) (cLin : QR) (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let pb := permCycBox slot box
    let ((y0, y1, y2, y3, y4, y5, Y0, Y1, Y2, Y3, Y4, Y5, x0, x1, x2, x3, x4, x5, X0, X1, X2, X3, X4, X5), (M, Mp, u, up, D)) := mkMMp0 pb
    Option.casesOn (aSqrtL pb s0 s1 s2 s3 D) none fun sD =>
    Option.casesOn (aInvPosL pb u) none fun invU =>
    let mul (A B : AJ) := let (va, pa) := aCalcVBPBL pb A; let (vb, pb') := aCalcVBPBL pb B; aMulWithL A B va pa vb pb'
    let lhs := mul (aDblL (aSubL (mul M up) (mul Mp u))) invU
    let d40 := mkD4AJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    let x3A : AJ := ⟨x3, ⟨.zero, .zero, .zero, siDblK y3, .zero, .zero⟩,
      ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, lTwo,
       .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
    let Dm := aSubL D (mul x3A d40)
    let y4_3 : AJ := ⟨siMul56K y3 x3, ⟨.zero, .zero, .zero, siAddK x3 (siDblK x3), .zero, .zero⟩,
      ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, siDblK (siAddK (siDblK Y3)
          Y3),
       .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
    Option.casesOn (aInvPosL pb (mul y4_3 sD)) none fun invDen =>
    let y12 := mkY12 y1 y2 Y1 Y2
    let rhs := aMulKL (mul (mul y12 u) (mul Dm invDen)) (siPackQR56K cLin)
    some (unpermCycAJ slot (aAddL lhs rhs))
  | _ => none

/-- Analytic evaluator for `uy2Target slot cLin` (`cLin ≠ 0`). -/
noncomputable def evalUy2AJ (slot : Fin 3) (cLin : QR) (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let pb := permCycBox slot box
    let ((y0, y1, y2, y3, y4, y5, Y0, Y1, Y2, Y3, Y4, Y5, x0, x1, x2, x3, x4, x5, X0, X1, X2, X3, X4, X5), (M, Mp, _, _, D)) := mkMMp0 pb
    Option.casesOn (aInvPosL pb D) none fun invD =>
    Option.casesOn (aSqrtL pb s0 s1 s2 s3 D) none fun sD =>
    let mul (A B : AJ) := let (va, pa) := aCalcVBPBL pb A; let (vb, pb') := aCalcVBPBL pb B; aMulWithL A B va pa vb pb'
    let d40 := mkD4AJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    let x3A : AJ := ⟨x3, ⟨.zero, .zero, .zero, siDblK y3, .zero, .zero⟩,
      ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, lTwo,
       .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
    let coef0 := mul x3A (mul d40 invD)
    let coef : AJ := ⟨siAddK lOne coef0.v, coef0.g, coef0.h⟩
    let core := aSubL (mul M coef) (mul (aDblL x3A) Mp)
    let x1m2 := siSubK x1 x2
    let diffSq : AJ := ⟨siSubK (siMul56K x3 x3) (siMul56K x1m2 x1m2),
      ⟨.zero, siNegK (siDblK (siDblK (siMul56K y1 x1m2))),
       siDblK (siDblK (siMul56K y2 x1m2)), siDblK (siDblK (siMul56K y3 x3)), .zero, .zero⟩,
      ⟨.zero, .zero, siNegK (siDblK (siDblK (siAddK (siSubK X1 X2) (siDblK X1)))),
       .zero, siDblK (siDblK (siDblK (siMul56K Y1 Y2))), siDblK (siDblK (siAddK (siSubK X1 X2) (siNegK (siDblK X2)))),
       .zero, .zero, .zero, siDblK (siDblK (siAddK (siDblK X3) X3)),
       .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
    Option.casesOn (siInvPos56K y3) none fun iy3V =>
    Option.casesOn (siInvPos56K Y3) none fun iy3B =>
    let iy3B2 := siMul56K iy3B iy3B
    let iy3A : AJ := ⟨iy3V, ⟨.zero, .zero, .zero, siNegK (siMul56K iy3V iy3V), .zero, .zero⟩,
      ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, siDblK (siMul56K iy3B2 iy3B),
       .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
    let y12 := mkY12 y1 y2 Y1 Y2
    let twoC := siDblK (siPackQR56K cLin)
    let ct := aMulKL (mul (mul y12 (mul diffSq iy3A)) sD) twoC
    some (unpermCycAJ slot (aAddL core ct))
  | _ => none

/-- Formula, slot and coefficients selected for analytic interval evaluation. -/
inductive LpAnalyticSpec where
  | cosElim (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
  | rhazimCos0 (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
  | solTan0 (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR)
  | eulerTaum0 (c0 : QR) (cy : Fin 6 → QR)
  | cleanDerivLin (slot : Fin 3) (negate : Bool) (cLin : QR)
  | mu (slot : Fin 3) (cLin : QR)
  | uy2 (slot : Fin 3) (cLin : QR)
  | dag (mk : Nat → List QR → List (NNode 6))

/-- Evaluate the formula selected by the analytic certificate specification on the box. -/
noncomputable def LpAnalyticSpec.eval (sp : LpAnalyticSpec) (tags : Nat) (sqrts : List QR) (box : SBox56) :
    Option SJet56 :=
  match sp with
  | .cosElim dihSlot negSign Lc0 Ly remQ =>
      Option.map (ajToSJet box) (evalCosElimAJ dihSlot negSign Lc0 Ly remQ sqrts box)
  | .rhazimCos0 Lc0 Ly remQ =>
      Option.map (ajToSJet box) (evalRhazimCos0AJ Lc0 Ly remQ sqrts box)
  | .solTan0 uc0 uy remQ =>
      Option.map (ajToSJet box) (evalSolTan0AJ uc0 uy remQ sqrts box)
  | .eulerTaum0 c0 cy =>
      Option.map (ajToSJet box) (evalEulerTaum0AJ c0 cy tags sqrts box)
  | .cleanDerivLin slot negate cLin =>
      Option.map (ajToSJet box) (evalCleanDerivLinAJ slot negate cLin sqrts box)
  | .mu slot cLin =>
      Option.map (ajToSJet box) (evalMuAJ slot cLin sqrts box)
  | .uy2 slot cLin =>
      Option.map (ajToSJet box) (evalUy2AJ slot cLin sqrts box)
  | .dag mk => sEvalRoot56 false lpLit7S56 box (mk tags sqrts)

/-- Check the target inequality on a terminal interval box. -/
noncomputable def checkLpLeafAnalytic (sp : LpAnalyticSpec) (cur : CBox6) : LpTreeL2Plus → Bool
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

/-- Check a monotonicity reduction using the derivative interval. -/
noncomputable def checkMonoStepAnalytic (sp : LpAnalyticSpec)
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match sp.eval tags sqrts box with
     | some root => sCheckMonoDir56 box root dim toHi
     | none => false)

/-- Check a concavity reduction to the two boundary faces. -/
noncomputable def checkConcaveStepAnalytic (sp : LpAnalyticSpec)
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match sp.eval tags sqrts box with
     | some root => sCheckConcave56 box root dim
     | none => false)

/-- Replay the analytic interval proof tree from its root box. -/
noncomputable def checkLpTreeAnalytic
    (specs : List LpAnalyticSpec)
    (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t tags sqrts =>
      match specs[0]? with
      | some sp => checkLpLeafAnalytic sp cur (.k2t tags sqrts)
      | none => false
  | cur, .quad tags sqrts =>
      match specs[0]? with
      | some sp => checkLpLeafAnalytic sp cur (.quad tags sqrts)
      | none => false
  | cur, .dualChol tags sqrts lam =>
      match specs[0]? with
      | some sp => checkLpLeafAnalytic sp cur (.dualChol tags sqrts lam)
      | none => false
  | cur, .disj dagIdx leaf =>
      match specs[dagIdx]? with
      | some sp => checkLpLeafAnalytic sp cur leaf
      | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkLpTreeAnalytic specs guard symPairs (boxSplitLeft cur dim cut) l &&
      checkLpTreeAnalytic specs guard symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match specs with
      | [sp] =>
          if guardMonoSafeB guard cur dim toHi && checkMonoStepAnalytic sp cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkLpTreeAnalytic [sp] guard nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match specs with
      | [sp] =>
          if guardConcSafeB guard cur dim && checkConcaveStepAnalytic sp cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkLpTreeAnalytic [sp] guard nspLo (boxPinFace cur dim false) loChild &&
            checkLpTreeAnalytic [sp] guard nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .guardPrune =>
      match guard with
      | some g => boxValidB cur.lo cur.hi && guardPrunedB g cur
      | none => false

theorem checkLpTreeAnalytic_bisect_eq
    {specs : List LpAnalyticSpec}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkLpTreeAnalytic specs guard symPairs bL l = true)
    (hr : checkLpTreeAnalytic specs guard symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeAnalytic specs guard symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkLpTreeAnalytic, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkLpTreeAnalytic_monoPin_eq
    {sp : LpAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkMonoStepAnalytic sp cur dim toHi tags sqrts) = true)
    (hch : checkLpTreeAnalytic [sp] guard
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeAnalytic [sp] guard symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkLpTreeAnalytic; dsimp only
  rw [ite_eq_left hstep]; exact hch

theorem checkLpTreeAnalytic_concaveSplit_eq
    {sp : LpAnalyticSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : (guardConcSafeB guard cur dim && checkConcaveStepAnalytic sp cur dim tags sqrts) = true)
    (hlo : checkLpTreeAnalytic [sp] guard (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkLpTreeAnalytic [sp] guard (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeAnalytic [sp] guard symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkLpTreeAnalytic; dsimp only
  rw [ite_eq_left hstep]; simp only [Bool.and_eq_true]; exact ⟨hlo, hhi⟩

end Kepler.Nli.Engines.LpCompact

/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Kepler.Text.Local.PentHexDirect.CertCore56

  Zero-Mathlib Direct `SJet56` (`AnalyticTetra56`) Evaluators & Tree Checker for ALL SIX
  4/5/6-gon `JEJTVGB` Contracts (`std3`, `std4`, `quad_pro`, `std5`, `pent_diag`, `pent_pro`, `std6`)!

  Imports ONLY `CoreL2Plus` + `AnalyticTetra56` (ZERO Mathlib, ZERO `FlatCore`, ZERO `LocalAuto*`).
  Zero `sorry`, zero `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreL2Plus
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreNatLeaf
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticTetra56

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact


/-- Exact rational constructor `n / d` (`d ≥ 1`, `QR` stores denominator minus 1). -/
def mkQ (n : Int) (d : Nat) : QR := ⟨n, d - 1⟩

-- 6T1_Mid 5-bucket specification: `(ear_lb, d0 - 4*sl, sl)` for buckets 0..4
/-- Exact rational parameters for the selected six-triangle linear bound. -/
def bk6Spec (b : Nat) : QR × QR × QR :=
  match b with
  | 0 => (mkQ 40 1000,   mkQ 301 100, mkQ 0 1)    -- 3.01
  | 1 => (mkQ (-175) 1000, mkQ 142 100, mkQ 42 100) -- 3.10 + 0.42*(s) = 1.42 + 0.42*(a+b)
  | 2 => (mkQ (-345) 1000, mkQ 154 100, mkQ 42 100) -- 3.22 + 0.42*(s) = 1.54 + 0.42*(a+b)
  | 3 => (mkQ (-472) 1000, mkQ 165 100, mkQ 42 100) -- 3.33 + 0.42*(s) = 1.65 + 0.42*(a+b)
  | _ => (mkQ (-552) 1000, mkQ 173 100, mkQ 42 100) -- 3.41 + 0.42*(s) = 1.73 + 0.42*(a+b)

/-! ## 1. Direct `SJet56` Evaluators & Multi-Evaluator Tree Checker (Zero `FlatCore`/`NNode`) -/

/-- Exact `2^56`-scaled `SI` constants (`1/2, 2, 3, 4, 8, 16`). -/
def phSiHalf : SI := .pos 36028797018963968 36028797018963968
/-- Singleton fixed-point interval containing two. -/
def phSiTwo : SI := .pos 144115188075855872 144115188075855872
/-- Singleton fixed-point interval containing three. -/
def phSiThree : SI := .pos 216172782113783808 216172782113783808
/-- Singleton fixed-point interval containing four. -/
def phSiFour : SI := .pos 288230376151711744 288230376151711744
/-- Singleton fixed-point interval containing eight. -/
def phSiEight : SI := .pos 576460752303423488 576460752303423488
/-- Singleton fixed-point interval containing sixteen. -/
def phSiSixteen : SI := .pos 1152921504606846976 1152921504606846976

/-- Pre-packed `2^56`-scaled `SI` transcendental constants matching `lpLit7S56`. -/
def phSiPi2 : SI := .pos 113187804032455044 113187804032455045
/-- Fixed-point enclosure of one quarter of π. -/
def phSiPi4 : SI := .pos 56593902016227522 56593902016227523
/-- Fixed-point enclosure of three quarters of π. -/
noncomputable def phSiThreePi4 : SI := siMul56 phSiThree phSiPi4
/-- Fixed-point enclosure of π. -/
def phSiPi : SI := .pos 226375608064910088 226375608064910089
/-- Fixed-point enclosure of the solid-angle reference constant. -/
def phSiSol0 : SI := .pos 39724313675525148 39724313963755525
/-- Fixed-point enclosure of the radial score slope. -/
def phSiRhoSlope : SI := .pos 24316618734433944 24316619011578537
/-- Fixed-point enclosure of half the radial score slope. -/
def phSiHalfRhoSlope : SI := .pos 12158309367216972 12158309505789269
/-- Fixed-point enclosure of π plus the solid-angle reference constant. -/
noncomputable def phSiPiPlusSol0 : SI := siAdd phSiPi phSiSol0

/-- Fast multiplication of 1-variable affine jet `av + s * (y_0 - c_0)` by `B : SJet56`. -/
noncomputable def phMulAff0 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w0 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨siMul56 s bv, .zero, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg0 := siMul56 s bg.p0
      .full (siMul56 av bv)
        ⟨siAdd (siMul56 bg.p0 av) (siMul56 s bv), siMul56 bg.p1 av, siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siAdd sg0 sg0, siMul56 s bg.p1, .zero, siMul56 s bg.p2, .zero, .zero⟩,
         if box.a.a3 then some ⟨siMul56 s bg.p3, .zero, .zero, .zero⟩ else none,
         if box.a.a4 then some ⟨siMul56 s bg.p4, .zero, .zero, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨siMul56 s bg.p5, .zero, .zero, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp0 := siMul56 s PB.p0
      .full (siMul56 av bv)
        ⟨siAdd (siMul56 bg.p0 av) (siMul56 s bv), siMul56 bg.p1 av, siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siAdd (siAdd (siMul56 b0.e00 VA) sp0) sp0,
          siAdd (siMul56 b0.e10 VA) (siMul56 s PB.p1), siMul56 b0.e11 VA,
          siAdd (siMul56 b0.e20 VA) (siMul56 s PB.p2), siMul56 b0.e21 VA, siMul56 b0.e22 VA⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siAdd (siMul56 rb.e30 VA) (siMul56 s PB.p3), siMul56 rb.e31 VA, siMul56 rb.e32 VA, siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siAdd (siMul56 rb.e40 VA) (siMul56 s PB.p4), siMul56 rb.e41 VA, siMul56 rb.e42 VA, siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siAdd (siMul56 rb.e50 VA) (siMul56 s PB.p5), siMul56 rb.e51 VA, siMul56 rb.e52 VA, siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Fast multiplication of 1-variable affine jet `av + s * (y_1 - c_1)` by `B : SJet56`. -/
noncomputable def phMulAff1 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w1 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨.zero, siMul56 s bv, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg1 := siMul56 s bg.p1
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siAdd (siMul56 bg.p1 av) (siMul56 s bv), siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨.zero, siMul56 s bg.p0, siAdd sg1 sg1, .zero, siMul56 s bg.p2, .zero⟩,
         if box.a.a3 then some ⟨.zero, siMul56 s bg.p3, .zero, .zero⟩ else none,
         if box.a.a4 then some ⟨.zero, siMul56 s bg.p4, .zero, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨.zero, siMul56 s bg.p5, .zero, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp1 := siMul56 s PB.p1
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siAdd (siMul56 bg.p1 av) (siMul56 s bv), siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siMul56 b0.e00 VA,
          siAdd (siMul56 b0.e10 VA) (siMul56 s PB.p0),
          siAdd (siAdd (siMul56 b0.e11 VA) sp1) sp1,
          siMul56 b0.e20 VA,
          siAdd (siMul56 b0.e21 VA) (siMul56 s PB.p2),
          siMul56 b0.e22 VA⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siMul56 rb.e30 VA, siAdd (siMul56 rb.e31 VA) (siMul56 s PB.p3), siMul56 rb.e32 VA, siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siMul56 rb.e40 VA, siAdd (siMul56 rb.e41 VA) (siMul56 s PB.p4), siMul56 rb.e42 VA, siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siMul56 rb.e50 VA, siAdd (siMul56 rb.e51 VA) (siMul56 s PB.p5), siMul56 rb.e52 VA, siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Fast multiplication of 1-variable affine jet `av + s * (y_2 - c_2)` by `B : SJet56`. -/
noncomputable def phMulAff2 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w2 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨.zero, .zero, siMul56 s bv, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg2 := siMul56 s bg.p2
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siMul56 bg.p1 av, siAdd (siMul56 bg.p2 av) (siMul56 s bv),
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨.zero, .zero, .zero, siMul56 s bg.p0, siMul56 s bg.p1, siAdd sg2 sg2⟩,
         if box.a.a3 then some ⟨.zero, .zero, siMul56 s bg.p3, .zero⟩ else none,
         if box.a.a4 then some ⟨.zero, .zero, siMul56 s bg.p4, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨.zero, .zero, siMul56 s bg.p5, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp2 := siMul56 s PB.p2
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siMul56 bg.p1 av, siAdd (siMul56 bg.p2 av) (siMul56 s bv),
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siMul56 b0.e00 VA, siMul56 b0.e10 VA, siMul56 b0.e11 VA,
          siAdd (siMul56 b0.e20 VA) (siMul56 s PB.p0),
          siAdd (siMul56 b0.e21 VA) (siMul56 s PB.p1),
          siAdd (siAdd (siMul56 b0.e22 VA) sp2) sp2⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siMul56 rb.e30 VA, siMul56 rb.e31 VA, siAdd (siMul56 rb.e32 VA) (siMul56 s PB.p3), siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siMul56 rb.e40 VA, siMul56 rb.e41 VA, siAdd (siMul56 rb.e42 VA) (siMul56 s PB.p4), siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siMul56 rb.e50 VA, siMul56 rb.e51 VA, siAdd (siMul56 rb.e52 VA) (siMul56 s PB.p5), siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Direct `SJet56` Euler-Gram `deltaX` returning `(delta, a1, a2, a3)`. -/
noncomputable def evalPhDeltaDirect56 (box : SBox56) (x0 x1 x2 x3 x4 x5 : SJet56) :
    SJet56 × SJet56 × SJet56 × SJet56 :=
  let a1 := sSubJet56 (sAddJet56 x1 x2) x3
  let a2 := sSubJet56 (sAddJet56 x0 x2) x4
  let a3 := sSubJet56 (sAddJet56 x0 x1) x5
  let xa1 := sMulJetS56 box x0 (sSqrJet56 box a1)
  let xa2 := sMulJetS56 box x1 (sSqrJet56 box a2)
  let xa3 := sMulJetS56 box x2 (sSqrJet56 box a3)
  let t4x := sMulJetS56 box (sMulJetK56 x0 phSiFour) (sMulJetS56 box x1 x2)
  let ta123 := sMulJetS56 box (sMulJetS56 box a1 a2) a3
  let delta := sSubJet56 (sAddJet56 t4x ta123) (sAddJet56 (sAddJet56 xa1 xa2) xa3)
  (delta, a1, a2, a3)

/-- Direct `SJet56` solid angle `2 * atan(sqrtD / twoEulerAY)`. -/
noncomputable def evalPhSolDirect56 (box : SBox56) (y2 a1 a2 a3 sqrtD : SJet56) :
    Option SJet56 :=
  let o0 := if box.a.a0 then siOne56 else .zero
  let o1 := if box.a.a1 then siOne56 else .zero
  let o2 := if box.a.a2 then siOne56 else .zero
  let y012 := phMulAff0 box box.c.c0 o0 (phMulAff1 box box.c.c1 o1 y2)
  let eA2 := sAddJet56 (sMulJetK56 y012 phSiTwo)
               (sAddJet56 (sAddJet56 (phMulAff0 box box.c.c0 o0 a1)
                                     (phMulAff1 box box.c.c1 o1 a2))
                          (phMulAff2 box box.c.c2 o2 a3))
  match sInvJet56 true box eA2 with
  | none => none
  | some invEA2 =>
    match sAtanJet56 box (sMulJetS56 box sqrtD invEA2) with
    | none => none
    | some atSol => some (sMulJetK56 atSol phSiTwo)

/-- Direct `SJet56` dihedral angle (`tag = 0`: pole-free `pi/2 + atan(t)`,
`tag = 1`: `pi/4 + atan((t+1)/(1-t))`, `tag = 2`: `3*pi/4 + atan((t-1)/(t+1))`). -/
noncomputable def evalPhDihDirect56 (box : SBox56) (tag : Nat) (S yTwoSqrtD xk xb xc xd xe xf : SJet56) :
    Option SJet56 :=
  let d4 := sAddJet56 (sMulJetS56 box (sSubJet56 xe xc) (sSubJet56 xb xf))
              (sMulJetS56 box xk (sSubJet56 (sSubJet56 S (sMulJetK56 xk phSiTwo)) (sMulJetK56 xd phSiThree)))
  match sInvJet56 true box yTwoSqrtD with
  | none => none
  | some invDen =>
    let t := sMulJetS56 box (sSubJet56 (.const .zero) d4) invDen
    if tag == 0 then
      match sAtanJet56 box t with
      | none => none
      | some atT => some (sAddJet56 (.const phSiPi2) atT)
    else if tag == 1 then
      match sInvJet56 true box (sSubJet56 (.const siOne56) t) with
      | none => none
      | some inv1mt =>
        match sAtanJet56 box (sMulJetS56 box (sAddJet56 t (.const siOne56)) inv1mt) with
        | none => none
        | some atT => some (sAddJet56 (.const phSiPi4) atT)
    else
      match sInvJet56 true box (sAddJet56 t (.const siOne56)) with
      | none => none
      | some invtp1 =>
        match sAtanJet56 box (sMulJetS56 box (sSubJet56 t (.const siOne56)) invtp1) with
        | none => none
        | some atT => some (sAddJet56 (.const phSiThreePi4) atT)

/-- Direct `SJet56` tetrahedron geometry `(sol, dih0, dih1, dih2)`. -/
noncomputable def evalPhTetraGeom56 (box : SBox56) (tags : Nat) (s0 s1 s2 s3 : QR) :
    Option (SJet56 × SJet56 × SJet56 × SJet56) :=
  let t0 := tags % 4
  let t1 := (tags / 4) % 4
  let t2 := (tags / 16) % 4
  let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
  let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
  let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
  let y3 : SJet56 := if box.a.a3 then .lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩ else .const box.c.c3
  let y4 : SJet56 := if box.a.a4 then .lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩ else .const box.c.c4
  let y5 : SJet56 := if box.a.a5 then .lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩ else .const box.c.c5
  let x0 := sSqrJet56 box y0; let x1 := sSqrJet56 box y1; let x2 := sSqrJet56 box y2
  let x3 := sSqrJet56 box y3; let x4 := sSqrJet56 box y4; let x5 := sSqrJet56 box y5
  let (delta, a1, a2, a3) := evalPhDeltaDirect56 box x0 x1 x2 x3 x4 x5
  match sSqrtJet56 box s0 s1 s2 s3 delta with
  | none => none
  | some sqrtD =>
    let S := sAddJet56 (sAddJet56 (sAddJet56 x0 x1) x2) (sAddJet56 (sAddJet56 x3 x4) x5)
    let twoSqrtD := sMulJetK56 sqrtD phSiTwo
    match evalPhSolDirect56 box y2 a1 a2 a3 sqrtD with
    | none => none
    | some sol =>
      match evalPhDihDirect56 box t0 S (phMulAff0 box box.c.c0 (if box.a.a0 then siOne56 else .zero) twoSqrtD) x0 x1 x2 x3 x4 x5 with
      | none => none
      | some dih0 =>
        match evalPhDihDirect56 box t1 S (phMulAff1 box box.c.c1 (if box.a.a1 then siOne56 else .zero) twoSqrtD) x1 x2 x0 x4 x5 x3 with
        | none => none
        | some dih1 =>
          match evalPhDihDirect56 box t2 S (phMulAff2 box box.c.c2 (if box.a.a2 then siOne56 else .zero) twoSqrtD) x2 x0 x1 x5 x3 x4 with
          | none => none
          | some dih2 => some (sol, dih0, dih1, dih2)

/-- Kernel-twin `SJet56` Euler-Gram `deltaX` returning `(delta, a1, a2, a3)`. -/
noncomputable def phMulAff0K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w0 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56K av bv) ⟨siMul56K s bv, .zero, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg0 := siMul56K s bg.p0
      .full (siMul56K av bv)
        ⟨siAddK (siMul56K bg.p0 av) (siMul56K s bv), siMul56K bg.p1 av, siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siAddK sg0 sg0, siMul56K s bg.p1, .zero, siMul56K s bg.p2, .zero, .zero⟩,
         Bool.casesOn box.a.a3 none (some ⟨siMul56K s bg.p3, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨siMul56K s bg.p4, .zero, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨siMul56K s bg.p5, .zero, .zero, .zero, .zero, .zero⟩)⟩
  | .full bv bg be =>
      let PB := sPB56K box B; let b0 := be.r012; let sp0 := siMul56K s PB.p0
      .full (siMul56K av bv)
        ⟨siAddK (siMul56K bg.p0 av) (siMul56K s bv), siMul56K bg.p1 av, siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siAddK (siAddK (siMul56K b0.e00 VA) sp0) sp0,
          siAddK (siMul56K b0.e10 VA) (siMul56K s PB.p1), siMul56K b0.e11 VA,
          siAddK (siMul56K b0.e20 VA) (siMul56K s PB.p2), siMul56K b0.e21 VA, siMul56K b0.e22 VA⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero (fun r => r)
            some ⟨siAddK (siMul56K rb.e30 VA) (siMul56K s PB.p3), siMul56K rb.e31 VA, siMul56K rb.e32 VA, siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero (fun r => r)
            some ⟨siAddK (siMul56K rb.e40 VA) (siMul56K s PB.p4), siMul56K rb.e41 VA, siMul56K rb.e42 VA, siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero (fun r => r)
            some ⟨siAddK (siMul56K rb.e50 VA) (siMul56K s PB.p5), siMul56K rb.e51 VA, siMul56K rb.e52 VA, siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩

/-- Multiply the jet by an affine expression in the selected first coordinate. -/
noncomputable def phMulAff1K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w1 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56K av bv) ⟨.zero, siMul56K s bv, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg1 := siMul56K s bg.p1
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siAddK (siMul56K bg.p1 av) (siMul56K s bv), siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨.zero, siMul56K s bg.p0, siAddK sg1 sg1, .zero, siMul56K s bg.p2, .zero⟩,
         Bool.casesOn box.a.a3 none (some ⟨.zero, siMul56K s bg.p3, .zero, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨.zero, siMul56K s bg.p4, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨.zero, siMul56K s bg.p5, .zero, .zero, .zero, .zero⟩)⟩
  | .full bv bg be =>
      let PB := sPB56K box B; let b0 := be.r012; let sp1 := siMul56K s PB.p1
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siAddK (siMul56K bg.p1 av) (siMul56K s bv), siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siMul56K b0.e00 VA,
          siAddK (siMul56K b0.e10 VA) (siMul56K s PB.p0),
          siAddK (siAddK (siMul56K b0.e11 VA) sp1) sp1,
          siMul56K b0.e20 VA,
          siAddK (siMul56K b0.e21 VA) (siMul56K s PB.p2),
          siMul56K b0.e22 VA⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero (fun r => r)
            some ⟨siMul56K rb.e30 VA, siAddK (siMul56K rb.e31 VA) (siMul56K s PB.p3), siMul56K rb.e32 VA, siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero (fun r => r)
            some ⟨siMul56K rb.e40 VA, siAddK (siMul56K rb.e41 VA) (siMul56K s PB.p4), siMul56K rb.e42 VA, siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero (fun r => r)
            some ⟨siMul56K rb.e50 VA, siAddK (siMul56K rb.e51 VA) (siMul56K s PB.p5), siMul56K rb.e52 VA, siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩

/-- Multiply the jet by an affine expression in the selected second coordinate. -/
noncomputable def phMulAff2K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w2 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56K av bv) ⟨.zero, .zero, siMul56K s bv, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg2 := siMul56K s bg.p2
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siMul56K bg.p1 av, siAddK (siMul56K bg.p2 av) (siMul56K s bv),
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨.zero, .zero, .zero, siMul56K s bg.p0, siMul56K s bg.p1, siAddK sg2 sg2⟩,
         Bool.casesOn box.a.a3 none (some ⟨.zero, .zero, siMul56K s bg.p3, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨.zero, .zero, siMul56K s bg.p4, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨.zero, .zero, siMul56K s bg.p5, .zero, .zero, .zero⟩)⟩
  | .full bv bg be =>
      let PB := sPB56K box B; let b0 := be.r012; let sp2 := siMul56K s PB.p2
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siMul56K bg.p1 av, siAddK (siMul56K bg.p2 av) (siMul56K s bv),
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siMul56K b0.e00 VA, siMul56K b0.e10 VA, siMul56K b0.e11 VA,
          siAddK (siMul56K b0.e20 VA) (siMul56K s PB.p0),
          siAddK (siMul56K b0.e21 VA) (siMul56K s PB.p1),
          siAddK (siAddK (siMul56K b0.e22 VA) sp2) sp2⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero (fun r => r)
            some ⟨siMul56K rb.e30 VA, siMul56K rb.e31 VA, siAddK (siMul56K rb.e32 VA) (siMul56K s PB.p3), siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero (fun r => r)
            some ⟨siMul56K rb.e40 VA, siMul56K rb.e41 VA, siAddK (siMul56K rb.e42 VA) (siMul56K s PB.p4), siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero (fun r => r)
            some ⟨siMul56K rb.e50 VA, siMul56K rb.e51 VA, siAddK (siMul56K rb.e52 VA) (siMul56K s PB.p5), siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩

/-- Evaluate the tetrahedral determinant with its interval derivatives. -/
noncomputable def evalPhDeltaDirect56K (box : SBox56) (x0 x1 x2 x3 x4 x5 : SJet56) :
    SJet56 × SJet56 × SJet56 × SJet56 :=
  let a1 := sSubJet56K (sAddJet56K x1 x2) x3
  let a2 := sSubJet56K (sAddJet56K x0 x2) x4
  let a3 := sSubJet56K (sAddJet56K x0 x1) x5
  let xa1 := sMulJetS56K box x0 (sSqrJet56K box a1)
  let xa2 := sMulJetS56K box x1 (sSqrJet56K box a2)
  let xa3 := sMulJetS56K box x2 (sSqrJet56K box a3)
  let t4x := sMulJetS56K box (sMulJetK56K x0 phSiFour) (sMulJetS56K box x1 x2)
  let ta123 := sMulJetS56K box (sMulJetS56K box a1 a2) a3
  let delta := sSubJet56K (sAddJet56K t4x ta123) (sAddJet56K (sAddJet56K xa1 xa2) xa3)
  (delta, a1, a2, a3)

/-- Evaluate the solid-angle jet on the tetrahedral edge box. -/
noncomputable def evalPhSolDirect56K (box : SBox56) (y2 a1 a2 a3 sqrtD : SJet56) :
    Option SJet56 :=
  let o0 := Bool.casesOn box.a.a0 .zero siOne56
  let o1 := Bool.casesOn box.a.a1 .zero siOne56
  let o2 := Bool.casesOn box.a.a2 .zero siOne56
  let y012 := phMulAff0K box box.c.c0 o0 (phMulAff1K box box.c.c1 o1 y2)
  let eA2 := sAddJet56K (sMulJetK56K y012 phSiTwo)
               (sAddJet56K (sAddJet56K (phMulAff0K box box.c.c0 o0 a1)
                                       (phMulAff1K box box.c.c1 o1 a2))
                           (phMulAff2K box box.c.c2 o2 a3))
  match sInvJet56K true box eA2 with
  | none => none
  | some invEA2 =>
    match sAtanJet56K box (sMulJetS56K box sqrtD invEA2) with
    | none => none
    | some atSol => some (sMulJetK56K atSol phSiTwo)

/-- Evaluate the selected dihedral-angle jet on the tetrahedral edge box. -/
noncomputable def evalPhDihDirect56K (box : SBox56) (tag : Nat) (S yTwoSqrtD xk xb xc xd xe xf : SJet56) :
    Option SJet56 :=
  let d4 := sAddJet56K (sMulJetS56K box (sSubJet56K xe xc) (sSubJet56K xb xf))
              (sMulJetS56K box xk (sSubJet56K (sSubJet56K S (sMulJetK56K xk phSiTwo)) (sMulJetK56K xd phSiThree)))
  match sInvJet56K true box yTwoSqrtD with
  | none => none
  | some invDen =>
    let t := sMulJetS56K box (sSubJet56K (.const .zero) d4) invDen
    Bool.casesOn (Nat.beq tag 0)
      (Bool.casesOn (Nat.beq tag 1)
        (match sInvJet56K true box (sAddJet56K t (.const siOne56)) with
         | none => none
         | some invtp1 =>
           match sAtanJet56K box (sMulJetS56K box (sSubJet56K t (.const siOne56)) invtp1) with
           | none => none
           | some atT => some (sAddJet56K (.const phSiThreePi4) atT))
        (match sInvJet56K true box (sSubJet56K (.const siOne56) t) with
         | none => none
         | some inv1mt =>
           match sAtanJet56K box (sMulJetS56K box (sAddJet56K t (.const siOne56)) inv1mt) with
           | none => none
           | some atT => some (sAddJet56K (.const phSiPi4) atT)))
      (match sAtanJet56K box t with
       | none => none
       | some atT => some (sAddJet56K (.const phSiPi2) atT))

/-- Compute the reusable tetrahedral geometry enclosures. -/
noncomputable def evalPhTetraGeom56K (box : SBox56) (tags : Nat) (s0 s1 s2 s3 : QR) :
    Option (SJet56 × SJet56 × SJet56 × SJet56) :=
  evalTetraGeomAnalytic56K box phSiPi2 phSiPi4 phSiThreePi4 tags s0 s1 s2 s3

/-- Optional linear term accumulation helper (kernel twin). -/
noncomputable def phOptAddLinK (acc yJ : SJet56) (cS : SI) : SJet56 :=
  match cS with
  | .zero => acc
  | _ => sAddJet56K acc (sMulJetK56K yJ cS)

/-- Optional linear term accumulation helper (zero-cost when `cS = .zero`). -/
noncomputable def phOptAddLin (acc yJ : SJet56) (cS : SI) : SJet56 :=
  match cS with
  | .zero => acc
  | _ => sAddJet56 acc (sMulJetK56 yJ cS)

/-- Spec `SJet56` Euler-factored `taum + c0 + sum_i cy_i * y_i`. -/
noncomputable def evalPhEulerDirect56Spec (c0Eff cy0 cy1 cy2 cy3 cy4 cy5 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalPhTetraGeom56 box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := if box.a.a0 then phSiRhoSlope else .zero
      let s1' := if box.a.a1 then phSiRhoSlope else .zero
      let s2' := if box.a.a2 then phSiRhoSlope else .zero
      let v0 := siMul56 (siSub box.c.c0 phSiTwo) phSiRhoSlope
      let v1 := siMul56 (siSub box.c.c1 phSiTwo) phSiRhoSlope
      let v2 := siMul56 (siSub box.c.c2 phSiTwo) phSiRhoSlope
      let main := sAddJet56 sol
                    (sAddJet56 (sAddJet56 (phMulAff0 box v0 s0' dih0) (phMulAff1 box v1 s1' dih1))
                               (phMulAff2 box v2 s2' dih2))
      let acc := sAddJet56 main (.const c0Eff)
      let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
      let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
      let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
      let y3 : SJet56 := if box.a.a3 then .lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩ else .const box.c.c3
      let y4 : SJet56 := if box.a.a4 then .lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩ else .const box.c.c4
      let y5 : SJet56 := if box.a.a5 then .lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩ else .const box.c.c5
      let acc := phOptAddLin acc y0 cy0
      let acc := phOptAddLin acc y1 cy1
      let acc := phOptAddLin acc y2 cy2
      let acc := phOptAddLin acc y3 cy3
      let acc := phOptAddLin acc y4 cy4
      let acc := phOptAddLin acc y5 cy5
      some acc
  | _ => none

/-- Spec `SJet56` Lagrange-factored `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y0 - y1 - y2) + c0`. -/
noncomputable def evalPhLagrangeDirect56Spec (cHalfSub cTwoDih cR1 c0Eff : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalPhTetraGeom56 box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := if box.a.a0 then phSiHalfRhoSlope else .zero
      let s1' := if box.a.a1 then phSiHalfRhoSlope else .zero
      let s2' := if box.a.a2 then phSiHalfRhoSlope else .zero
      let v0 := siAdd (siMul56 (siSub box.c.c0 phSiTwo) phSiHalfRhoSlope) cTwoDih
      let v1 := siMul56 (siSub box.c.c1 phSiTwo) phSiHalfRhoSlope
      let v2 := siMul56 (siSub box.c.c2 phSiTwo) phSiHalfRhoSlope
      let main := sAddJet56 (sMulJetK56 sol cHalfSub)
                    (sAddJet56 (sAddJet56 (phMulAff0 box v0 s0' dih0) (phMulAff1 box v1 s1' dih1))
                               (phMulAff2 box v2 s2' dih2))
      let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
      let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
      let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
      let lin := sMulJetK56 (sSubJet56 (sMulJetK56 y0 phSiTwo) (sAddJet56 y1 y2)) cR1
      some (sAddJet56 (sAddJet56 main (.const c0Eff)) lin)
  | _ => none

/-- Evaluate the three-term linearized dihedral expression with 3 active coordinates. -/
@[inline] noncomputable def phLin3DJet3 (box : SBox56) (d3_0 s3_0 s3_1 : SI) : SJet56 :=
  match s3_0, s3_1 with
  | .zero, .zero => .const d3_0
  | _, _ =>
    let v3 := siAdd (siAdd d3_0 (siMul56 s3_0 box.c.c0)) (siMul56 s3_1 (siAdd box.c.c1 box.c.c2))
    .lin v3 ⟨if box.a.a0 then s3_0 else .zero, if box.a.a1 then s3_1 else .zero,
             if box.a.a2 then s3_1 else .zero, .zero, .zero, .zero⟩

/-- Evaluate the three-term linearized dihedral expression with 4 active coordinates. -/
@[inline] noncomputable def phLin3DJet4 (box : SBox56) (d4_0 s4 : SI) : SJet56 :=
  match s4 with
  | .zero => .const d4_0
  | _ =>
    let v4 := siAdd d4_0 (siMul56 s4 (siAdd box.c.c0 box.c.c2))
    .lin v4 ⟨if box.a.a0 then s4 else .zero, .zero, if box.a.a2 then s4 else .zero, .zero, .zero, .zero⟩

/-- Evaluate the three-term linearized dihedral expression with 5 active coordinates. -/
@[inline] noncomputable def phLin3DJet5 (box : SBox56) (d5_0 s5 : SI) : SJet56 :=
  match s5 with
  | .zero => .const d5_0
  | _ =>
    let v5 := siAdd d5_0 (siMul56 s5 (siAdd box.c.c0 box.c.c1))
    .lin v5 ⟨if box.a.a0 then s5 else .zero, if box.a.a1 then s5 else .zero, .zero, .zero, .zero, .zero⟩

/-- Spec 3D `SJet56` `taum(y0, y1, y2, d3, d4, d5) + c0 + cy0*y0 + cy1*y1 + cy2*y2 + c3*d3`. -/
noncomputable def evalPhLin3DDirect56Spec
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4
    let t1 := (tags / 4) % 4
    let t2 := (tags / 16) % 4
    let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
    let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
    let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
    let d3 : SJet56 := phLin3DJet3 box d3_0 s3_0 s3_1
    let d4 : SJet56 := phLin3DJet4 box d4_0 s4
    let d5 : SJet56 := phLin3DJet5 box d5_0 s5
    let x0 := sSqrJet56 box y0; let x1 := sSqrJet56 box y1; let x2 := sSqrJet56 box y2
    let x3 := sSqrJet56 box d3; let x4 := sSqrJet56 box d4; let x5 := sSqrJet56 box d5
    let delta := (evalPhDeltaDirect56 box x0 x1 x2 x3 x4 x5).1
    match sSqrtJet56 box s0 s1 s2 s3 delta with
    | none => none
    | some sqrtD =>
      let S := sAddJet56 (sAddJet56 (sAddJet56 x0 x1) x2) (sAddJet56 (sAddJet56 x3 x4) x5)
      let twoSqrtD := sMulJetK56 sqrtD phSiTwo
      match evalPhDihDirect56 box t0 S (phMulAff0 box box.c.c0 (if box.a.a0 then siOne56 else .zero) twoSqrtD) x0 x1 x2 x3 x4 x5 with
      | none => none
      | some dih0 =>
        match evalPhDihDirect56 box t1 S (phMulAff1 box box.c.c1 (if box.a.a1 then siOne56 else .zero) twoSqrtD) x1 x2 x0 x4 x5 x3 with
        | none => none
        | some dih1 =>
          match evalPhDihDirect56 box t2 S (phMulAff2 box box.c.c2 (if box.a.a2 then siOne56 else .zero) twoSqrtD) x2 x0 x1 x5 x3 x4 with
          | none => none
          | some dih2 =>
            let r0 := siAdd siOne56 (siMul56 (siSub box.c.c0 phSiTwo) phSiRhoSlope)
            let r1 := siAdd siOne56 (siMul56 (siSub box.c.c1 phSiTwo) phSiRhoSlope)
            let r2 := siAdd siOne56 (siMul56 (siSub box.c.c2 phSiTwo) phSiRhoSlope)
            let sr0 := if box.a.a0 then phSiRhoSlope else .zero
            let sr1 := if box.a.a1 then phSiRhoSlope else .zero
            let sr2 := if box.a.a2 then phSiRhoSlope else .zero
            let sumRD := sAddJet56 (sAddJet56 (phMulAff0 box r0 sr0 dih0) (phMulAff1 box r1 sr1 dih1))
                                   (phMulAff2 box r2 sr2 dih2)
            let acc := sAddJet56 sumRD (.const c0Eff)
            let acc := phOptAddLin acc y0 cy0
            let acc := phOptAddLin acc y1 cy1
            let acc := phOptAddLin acc y2 cy2
            let acc := phOptAddLin acc d3 c3
            some acc
  | _ => none

/-- Spec O(1) `SJet56` linear guard `c0 + c1*y0 + ... + c6*y5`. -/
noncomputable def evalPhLinearDirect56Spec (c0 c1 c2 c3 c4 c5 c6 : SI)
    (box : SBox56) (_tags : Nat) (_sqrts : List QR) : Option SJet56 :=
  let v := siAdd
    (siAdd (siAdd c0 (siMul56 c1 box.c.c0))
           (siAdd (siMul56 c2 box.c.c1) (siMul56 c3 box.c.c2)))
    (siAdd (siAdd (siMul56 c4 box.c.c3) (siMul56 c5 box.c.c4))
           (siMul56 c6 box.c.c5))
  let g : SVec6 :=
    ⟨if box.a.a0 then c1 else .zero,
     if box.a.a1 then c2 else .zero,
     if box.a.a2 then c3 else .zero,
     if box.a.a3 then c4 else .zero,
     if box.a.a4 then c5 else .zero,
     if box.a.a5 then c6 else .zero⟩
  some (.lin v g)

/-- Direct `SJet56` Euler-factored `taum + c0 + sum_i cy_i * y_i` (kernel twin). -/
noncomputable def evalPhEulerDirect56 (c0Eff cy0 cy1 cy2 cy3 cy4 cy5 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalPhTetraGeom56K box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := Bool.casesOn box.a.a0 .zero phSiRhoSlope
      let s1' := Bool.casesOn box.a.a1 .zero phSiRhoSlope
      let s2' := Bool.casesOn box.a.a2 .zero phSiRhoSlope
      let v0 := siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope
      let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope
      let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope
      let main := sAddJet56K sol
                    (sAddJet56K (sAddJet56K (phMulAff0K box v0 s0' dih0) (phMulAff1K box v1 s1' dih1))
                                (phMulAff2K box v2 s2' dih2))
      let acc := sAddJet56K main (.const c0Eff)
      let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
      let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
      let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
      let y3 : SJet56 := Bool.casesOn box.a.a3 (.const box.c.c3) (.lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩)
      let y4 : SJet56 := Bool.casesOn box.a.a4 (.const box.c.c4) (.lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩)
      let y5 : SJet56 := Bool.casesOn box.a.a5 (.const box.c.c5) (.lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩)
      let acc := phOptAddLinK acc y0 cy0
      let acc := phOptAddLinK acc y1 cy1
      let acc := phOptAddLinK acc y2 cy2
      let acc := phOptAddLinK acc y3 cy3
      let acc := phOptAddLinK acc y4 cy4
      let acc := phOptAddLinK acc y5 cy5
      some acc
  | _ => none

/-- Direct `SJet56` Lagrange-factored evaluator (kernel twin). -/
noncomputable def evalPhLagrangeDirect56 (cHalfSub cTwoDih cR1 c0Eff : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalPhTetraGeom56K box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := Bool.casesOn box.a.a0 .zero phSiHalfRhoSlope
      let s1' := Bool.casesOn box.a.a1 .zero phSiHalfRhoSlope
      let s2' := Bool.casesOn box.a.a2 .zero phSiHalfRhoSlope
      let v0 := siAddK (siMul56K (siSubK box.c.c0 phSiTwo) phSiHalfRhoSlope) cTwoDih
      let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiHalfRhoSlope
      let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiHalfRhoSlope
      let main := sAddJet56K (sMulJetK56K sol cHalfSub)
                    (sAddJet56K (sAddJet56K (phMulAff0K box v0 s0' dih0) (phMulAff1K box v1 s1' dih1))
                                (phMulAff2K box v2 s2' dih2))
      let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
      let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
      let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
      let lin := sMulJetK56K (sSubJet56K (sMulJetK56K y0 phSiTwo) (sAddJet56K y1 y2)) cR1
      some (sAddJet56K (sAddJet56K main (.const c0Eff)) lin)
  | _ => none

/-- Evaluate the three-term linearized dihedral expression with 3 active coordinates. -/
@[inline] noncomputable def phLin3DJet3K (box : SBox56) (d3_0 s3_0 s3_1 : SI) : SJet56 :=
  match s3_0, s3_1 with
  | .zero, .zero => .const d3_0
  | _, _ =>
    let v3 := siAddK (siAddK d3_0 (siMul56K s3_0 box.c.c0)) (siMul56K s3_1 (siAddK box.c.c1 box.c.c2))
    .lin v3 ⟨Bool.casesOn box.a.a0 .zero s3_0, Bool.casesOn box.a.a1 .zero s3_1,
             Bool.casesOn box.a.a2 .zero s3_1, .zero, .zero, .zero⟩

/-- Evaluate the three-term linearized dihedral expression with 4 active coordinates. -/
@[inline] noncomputable def phLin3DJet4K (box : SBox56) (d4_0 s4 : SI) : SJet56 :=
  match s4 with
  | .zero => .const d4_0
  | _ =>
    let v4 := siAddK d4_0 (siMul56K s4 (siAddK box.c.c0 box.c.c2))
    .lin v4 ⟨Bool.casesOn box.a.a0 .zero s4, .zero, Bool.casesOn box.a.a2 .zero s4, .zero, .zero, .zero⟩

/-- Evaluate the three-term linearized dihedral expression with 5 active coordinates. -/
@[inline] noncomputable def phLin3DJet5K (box : SBox56) (d5_0 s5 : SI) : SJet56 :=
  match s5 with
  | .zero => .const d5_0
  | _ =>
    let v5 := siAddK d5_0 (siMul56K s5 (siAddK box.c.c0 box.c.c1))
    .lin v5 ⟨Bool.casesOn box.a.a0 .zero s5, Bool.casesOn box.a.a1 .zero s5, .zero, .zero, .zero, .zero⟩

/-- Check whether the interval is exactly zero. -/
@[inline] noncomputable def phIsZeroK (I : SI) : Bool :=
  SI.casesOn I true (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)

/-- Accumulate a fixed-point product into the current sum. -/
@[inline] noncomputable def phMAK (acc s x : SI) : SI :=
  SI.casesOn s acc
    (fun a b => siAddK acc (siMul56K (.pos a b) x))
    (fun a b => siAddK acc (siMul56K (.neg a b) x))
    (fun a b => siAddK acc (siMul56K (.mix a b) x))

/-- Lift a 3D affine-diagonal box `(y0, y1, y2)` into an enclosing 6D `SBox56`
for `(y0, y1, y2, d3(y), d4(y), d5(y))`. -/
@[inline] noncomputable def phLin3DBox6K (box : SBox56)
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : SI) : SBox56 :=
  let c3 := siAddK (siAddK d3_0 (siMul56K s3_0 box.c.c0)) (siMul56K s3_1 (siAddK box.c.c1 box.c.c2))
  let c4 := siAddK d4_0 (siMul56K s4 (siAddK box.c.c0 box.c.c2))
  let c5 := siAddK d5_0 (siMul56K s5 (siAddK box.c.c0 box.c.c1))
  let w3 := natCeilShift56K (Nat.add (wAbsK box.w.w0 s3_0) (Nat.add (wAbsK box.w.w1 s3_1) (wAbsK box.w.w2 s3_1)))
  let w4 := natCeilShift56K (Nat.add (wAbsK box.w.w0 s4) (wAbsK box.w.w2 s4))
  let w5 := natCeilShift56K (Nat.add (wAbsK box.w.w0 s5) (wAbsK box.w.w1 s5))
  let a3 := Bool.casesOn (Nat.beq w3 Nat.zero) true false
  let a4 := Bool.casesOn (Nat.beq w4 Nat.zero) true false
  let a5 := Bool.casesOn (Nat.beq w5 Nat.zero) true false
  ⟨⟨box.c.c0, box.c.c1, box.c.c2, c3, c4, c5⟩,
   ⟨box.w.w0, box.w.w1, box.w.w2, w3, w4, w5⟩,
   ⟨box.a.a0, box.a.a1, box.a.a2, a3, a4, a5⟩⟩

/-- Pull back a 6D analytic `SJet56` along the constant-Jacobian affine map
`F(y0, y1, y2) = (y0, y1, y2, d3_0 + s3_0*y0 + s3_1*(y1+y2), d4_0 + s4*(y0+y2), d5_0 + s5*(y0+y1))`.
Emits a purely 3D jet (`r3..r5` empty when `a3..a5 = false`). -/
noncomputable def phLin3DPullbackK (a3d : SBoxA) (s3_0 s3_1 s4 s5 : SI) (J : SJet56) : SJet56 :=
  let r3Out : Option SRow3 := Bool.casesOn a3d.a3 none (some sRow3Zero)
  let r4Out : Option SRow4 := Bool.casesOn a3d.a4 none (some sRow4Zero)
  let r5Out : Option SRow5 := Bool.casesOn a3d.a5 none (some sRow5Zero)
  SJet56.casesOn J
    (fun v => .const v)
    (fun v g =>
      Bool.casesOn (phIsZeroK s3_0 && phIsZeroK s3_1 && phIsZeroK s4 && phIsZeroK s5)
        (.lin v ⟨Bool.casesOn a3d.a0 .zero (phMAK (phMAK (phMAK g.p0 s3_0 g.p3) s4 g.p4) s5 g.p5),
                 Bool.casesOn a3d.a1 .zero (phMAK (phMAK g.p1 s3_1 g.p3) s5 g.p5),
                 Bool.casesOn a3d.a2 .zero (phMAK (phMAK g.p2 s3_1 g.p3) s4 g.p4),
                 .zero, .zero, .zero⟩)
        (.lin v ⟨Bool.casesOn a3d.a0 .zero g.p0, Bool.casesOn a3d.a1 .zero g.p1,
                 Bool.casesOn a3d.a2 .zero g.p2, .zero, .zero, .zero⟩))
    (fun v g e =>
      Bool.casesOn (phIsZeroK s3_0 && phIsZeroK s3_1 && phIsZeroK s4 && phIsZeroK s5)
        (let r0 := e.r012
         let r3 : SRow3 := Option.casesOn e.r3 sRow3Zero id
         let r4 : SRow4 := Option.casesOn e.r4 sRow4Zero id
         let r5 : SRow5 := Option.casesOn e.r5 sRow5Zero id
         let gp0 := Bool.casesOn a3d.a0 .zero (phMAK (phMAK (phMAK g.p0 s3_0 g.p3) s4 g.p4) s5 g.p5)
         let gp1 := Bool.casesOn a3d.a1 .zero (phMAK (phMAK g.p1 s3_1 g.p3) s5 g.p5)
         let gp2 := Bool.casesOn a3d.a2 .zero (phMAK (phMAK g.p2 s3_1 g.p3) s4 g.p4)
         let c0 : SI × SI × SI := Bool.casesOn a3d.a0 (.zero, .zero, .zero)
           (let m00 := phMAK (phMAK (phMAK r0.e00 s3_0 r3.e30) s4 r4.e40) s5 r5.e50
            let m30 := phMAK (phMAK (phMAK r3.e30 s3_0 r3.e33) s4 r4.e43) s5 r5.e53
            let m40 := phMAK (phMAK (phMAK r4.e40 s3_0 r4.e43) s4 r4.e44) s5 r5.e54
            let m50 := phMAK (phMAK (phMAK r5.e50 s3_0 r5.e53) s4 r5.e54) s5 r5.e55
            (phMAK (phMAK (phMAK m00 s3_0 m30) s4 m40) s5 m50,
             Bool.casesOn a3d.a1 .zero
               (let m10 := phMAK (phMAK (phMAK r0.e10 s3_0 r3.e31) s4 r4.e41) s5 r5.e51
                phMAK (phMAK m10 s3_1 m30) s5 m50),
             Bool.casesOn a3d.a2 .zero
               (let m20 := phMAK (phMAK (phMAK r0.e20 s3_0 r3.e32) s4 r4.e42) s5 r5.e52
                phMAK (phMAK m20 s3_1 m30) s4 m40)))
         let c1 : SI × SI := Bool.casesOn a3d.a1 (.zero, .zero)
           (let m11 := phMAK (phMAK r0.e11 s3_1 r3.e31) s5 r5.e51
            let m31 := phMAK (phMAK r3.e31 s3_1 r3.e33) s5 r5.e53
            let m51 := phMAK (phMAK r5.e51 s3_1 r5.e53) s5 r5.e55
            (phMAK (phMAK m11 s3_1 m31) s5 m51,
             Bool.casesOn a3d.a2 .zero
               (let m21 := phMAK (phMAK r0.e21 s3_1 r3.e32) s5 r5.e52
                let m41 := phMAK (phMAK r4.e41 s3_1 r4.e43) s5 r5.e54
                phMAK (phMAK m21 s3_1 m31) s4 m41)))
         let e22 := Bool.casesOn a3d.a2 .zero
           (let m22 := phMAK (phMAK r0.e22 s3_1 r3.e32) s4 r4.e42
            let m32 := phMAK (phMAK r3.e32 s3_1 r3.e33) s4 r4.e43
            let m42 := phMAK (phMAK r4.e42 s3_1 r4.e43) s4 r4.e44
            phMAK (phMAK m22 s3_1 m32) s4 m42)
         .full v ⟨gp0, gp1, gp2, .zero, .zero, .zero⟩
           ⟨⟨c0.1, c0.2.1, c1.1, c0.2.2, c1.2, e22⟩, r3Out, r4Out, r5Out⟩)
        (.full v ⟨Bool.casesOn a3d.a0 .zero g.p0, Bool.casesOn a3d.a1 .zero g.p1,
                  Bool.casesOn a3d.a2 .zero g.p2, .zero, .zero, .zero⟩
          ⟨e.r012, r3Out, r4Out, r5Out⟩))

/-- Exact 3D `SJet56` `taum` evaluator (preserves cross-slope cancellations for `≥ 2` slopes). -/
noncomputable def evalPhLin3DExact56
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4
    let t1 := (tags / 4) % 4
    let t2 := (tags / 16) % 4
    let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
    let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
    let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
    let d3 : SJet56 := phLin3DJet3K box d3_0 s3_0 s3_1
    let d4 : SJet56 := phLin3DJet4K box d4_0 s4
    let d5 : SJet56 := phLin3DJet5K box d5_0 s5
    let x0 := sSqrJet56K box y0; let x1 := sSqrJet56K box y1; let x2 := sSqrJet56K box y2
    let x3 := sSqrJet56K box d3; let x4 := sSqrJet56K box d4; let x5 := sSqrJet56K box d5
    let delta := (evalPhDeltaDirect56K box x0 x1 x2 x3 x4 x5).1
    match sSqrtJet56K box s0 s1 s2 s3 delta with
    | none => none
    | some sqrtD =>
      let S := sAddJet56K (sAddJet56K (sAddJet56K x0 x1) x2) (sAddJet56K (sAddJet56K x3 x4) x5)
      let twoSqrtD := sMulJetK56K sqrtD phSiTwo
      match evalPhDihDirect56K box t0 S (phMulAff0K box box.c.c0 (Bool.casesOn box.a.a0 .zero siOne56) twoSqrtD) x0 x1 x2 x3 x4 x5 with
      | none => none
      | some dih0 =>
        match evalPhDihDirect56K box t1 S (phMulAff1K box box.c.c1 (Bool.casesOn box.a.a1 .zero siOne56) twoSqrtD) x1 x2 x0 x4 x5 x3 with
        | none => none
        | some dih1 =>
          match evalPhDihDirect56K box t2 S (phMulAff2K box box.c.c2 (Bool.casesOn box.a.a2 .zero siOne56) twoSqrtD) x2 x0 x1 x5 x3 x4 with
          | none => none
          | some dih2 =>
            let r0 := siAddK siOne56 (siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope)
            let r1 := siAddK siOne56 (siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope)
            let r2 := siAddK siOne56 (siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope)
            let sr0 := Bool.casesOn box.a.a0 .zero phSiRhoSlope
            let sr1 := Bool.casesOn box.a.a1 .zero phSiRhoSlope
            let sr2 := Bool.casesOn box.a.a2 .zero phSiRhoSlope
            let sumRD := sAddJet56K (sAddJet56K (phMulAff0K box r0 sr0 dih0) (phMulAff1K box r1 sr1 dih1))
                                    (phMulAff2K box r2 sr2 dih2)
            let acc := sAddJet56K sumRD (.const c0Eff)
            let acc := phOptAddLinK acc y0 cy0
            let acc := phOptAddLinK acc y1 cy1
            let acc := phOptAddLinK acc y2 cy2
            let acc := phOptAddLinK acc d3 c3
            some acc
  | _ => none

/-- Direct 3D `SJet56` `taum` evaluator: uses closed-form `AnalyticTetra56` + `J^T H6 J` pullback
when `s3_0 = s4 = s5 = 0` (exact correlation), and falls back to `evalPhLin3DExact56` otherwise. -/
noncomputable def evalPhLin3DDirect56
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  Bool.casesOn (phIsZeroK s3_0 && phIsZeroK s4 && phIsZeroK s5)
    (evalPhLin3DExact56 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 box tags sqrts)
    (match sqrts with
     | [s0, s1, s2, s3] =>
       let t0 := tags % 4
       let t1 := (tags / 4) % 4
       let t2 := (tags / 16) % 4
       let box6 := phLin3DBox6K box d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
       let pre := mkTetraPre56 box6
       let delta := phLin3DPullbackK box.a s3_0 s3_1 s4 s5 pre.delta
       Option.casesOn (sSqrtJet56K box s0 s1 s2 s3 delta) none (fun sqrtD =>
         let twoSqrtD := sMulJetK56K sqrtD phSiTwo
         let d4_0 := phLin3DPullbackK box.a s3_0 s3_1 s4 s5 (mkD4Jet0 box6.a pre)
         Option.casesOn (evalDihAnalytic56 box phSiPi2 phSiPi4 phSiThreePi4 t0 d4_0
             (tetraMulAff0K box box.c.c0 (Bool.casesOn box.a.a0 .zero siOne56) twoSqrtD)) none (fun dih0 =>
           let d4_1 := phLin3DPullbackK box.a s3_0 s3_1 s4 s5 (mkD4Jet1 box6.a pre)
           Option.casesOn (evalDihAnalytic56 box phSiPi2 phSiPi4 phSiThreePi4 t1 d4_1
               (tetraMulAff1K box box.c.c1 (Bool.casesOn box.a.a1 .zero siOne56) twoSqrtD)) none (fun dih1 =>
             let d4_2 := phLin3DPullbackK box.a s3_0 s3_1 s4 s5 (mkD4Jet2 box6.a pre)
             Option.casesOn (evalDihAnalytic56 box phSiPi2 phSiPi4 phSiThreePi4 t2 d4_2
                 (tetraMulAff2K box box.c.c2 (Bool.casesOn box.a.a2 .zero siOne56) twoSqrtD)) none (fun dih2 =>
               let r0 := siAddK siOne56 (siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope)
               let r1 := siAddK siOne56 (siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope)
               let r2 := siAddK siOne56 (siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope)
               let sr0 := Bool.casesOn box.a.a0 .zero phSiRhoSlope
               let sr1 := Bool.casesOn box.a.a1 .zero phSiRhoSlope
               let sr2 := Bool.casesOn box.a.a2 .zero phSiRhoSlope
               let sumRD := sAddJet56K (sAddJet56K (tetraMulAff0K box r0 sr0 dih0) (tetraMulAff1K box r1 sr1 dih1))
                                       (tetraMulAff2K box r2 sr2 dih2)
               let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
               let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
               let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
               let acc := sAddJet56K sumRD (.const c0Eff)
               let acc := phOptAddLinK acc y0 cy0
               let acc := phOptAddLinK acc y1 cy1
               let acc := phOptAddLinK acc y2 cy2
               let acc := phOptAddLinK acc (phLin3DJet3K box d3_0 s3_0 s3_1) c3
               some acc))))
     | _ => none)

/-- Direct O(1) `SJet56` linear guard (kernel twin). -/
noncomputable def evalPhLinearDirect56 (c0 c1 c2 c3 c4 c5 c6 : SI)
    (box : SBox56) (_tags : Nat) (_sqrts : List QR) : Option SJet56 :=
  let v := siAddK
    (siAddK (siAddK c0 (siMul56K c1 box.c.c0))
            (siAddK (siMul56K c2 box.c.c1) (siMul56K c3 box.c.c2)))
    (siAddK (siAddK (siMul56K c4 box.c.c3) (siMul56K c5 box.c.c4))
            (siMul56K c6 box.c.c5))
  let g : SVec6 :=
    ⟨Bool.casesOn box.a.a0 .zero c1,
     Bool.casesOn box.a.a1 .zero c2,
     Bool.casesOn box.a.a2 .zero c3,
     Bool.casesOn box.a.a3 .zero c4,
     Bool.casesOn box.a.a4 .zero c5,
     Bool.casesOn box.a.a5 .zero c6⟩
  some (.lin v g)

/-! ### Concrete Pre-Packed Direct Adapters for All `PentHexDirect` Transcendental Families -/

-- 1A pre-packed `c0Eff` constants
/-- Effective constant in the Euler target for the ear case. -/
noncomputable def c0EffPh1AEar     : SI := siSub (siPackQR56 (mkQ (-103) 1000))  phSiSol0
/-- Effective constant in the Euler target for the ear diagonal case. -/
noncomputable def c0EffPh1AEarDiag : SI := siSub (siPackQR56 (mkQ (-1135) 10000)) phSiSol0
/-- Effective constant in the Euler target for the middle case. -/
noncomputable def c0EffPh1AMid     : SI := siSub (siPackQR56 (mkQ (-2759) 10000)) phSiSol0
/-- Effective constant in the Euler target for the middle diagonal case. -/
noncomputable def c0EffPh1AMidDiag : SI := siSub (siPackQR56 (mkQ (-43) 100))   phSiSol0
/-- Effective constant in the Euler target for the middle protracted case. -/
noncomputable def c0EffPh1AMidPro  : SI := siSub (siPackQR56 (mkQ (-44) 100))   phSiSol0

/-- Evaluate the Euler inequality in the ear case. -/
noncomputable def evPh1AEar     : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AEar     .zero .zero .zero .zero .zero .zero
/-- Evaluate the Euler inequality in the ear diagonal case. -/
noncomputable def evPh1AEarDiag : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AEarDiag .zero .zero .zero .zero .zero .zero
/-- Evaluate the Euler inequality in the middle case. -/
noncomputable def evPh1AMid     : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AMid     .zero .zero .zero .zero .zero .zero
/-- Evaluate the Euler inequality in the middle diagonal case. -/
noncomputable def evPh1AMidDiag : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AMidDiag .zero .zero .zero .zero .zero .zero
/-- Evaluate the Euler inequality in the middle protracted case. -/
noncomputable def evPh1AMidPro  : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AMidPro  .zero .zero .zero .zero .zero .zero

-- 1B Unified Lagrange pre-packed constants (`cDih = 33/200, r1 = -11/100`)
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `cHalfSubPhLag`. -/
noncomputable def cHalfSubPhLag : SI := siPackQR56 (mkQ 67 200)
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `cTwoDihPhLag`. -/
noncomputable def cTwoDihPhLag  : SI := siPackQR56 (mkQ 33 100)
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `cR1PhLag`. -/
noncomputable def cR1PhLag      : SI := siPackQR56 (mkQ (-11) 100)
/-- Constant contribution shared by the two weights in the Lagrange inequality. -/
noncomputable def cLagBasePh    : SI :=
  siSub (siSub .zero (siMul56 phSiSol0 (siPackQR56 (mkQ 1 2))))
        (siMul56 phSiPi (siPackQR56 (mkQ 33 200)))
/-- Effective constant in the Lagrange target for the standard quadrilateral case. -/
noncomputable def c0EffPh1BQStd : SI := siAdd cLagBasePh (siPackQR56 (mkQ (-471) 4000))
/-- Effective constant in the Lagrange target for the cut quadrilateral case. -/
noncomputable def c0EffPh1BQCut : SI := siAdd cLagBasePh (siPackQR56 (mkQ (-267) 2000))

/-- Evaluate the Lagrange inequality in the standard quadrilateral case. -/
noncomputable def evPh1BQStd : SBox56 → Nat → List QR → Option SJet56 := evalPhLagrangeDirect56 cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd
/-- Evaluate the Lagrange inequality in the cut quadrilateral case. -/
noncomputable def evPh1BQCut : SBox56 → Nat → List QR → Option SJet56 := evalPhLagrangeDirect56 cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut

-- Generic QR-parameterized direct adapters (`5T1_Mid`, `5T1_Ear`, `6T1_Ear`, `6T1_Mid`, linear guards)
/-- Evaluate the pentagon Euler score with the supplied constant and linear coefficients. -/
noncomputable def evPhEulerMid5 (c0 : QR) (cy : Fin 6 → QR) : SBox56 → Nat → List QR → Option SJet56 :=
  evalPhEulerDirect56 (siSubK (siPackQR56K c0) phSiSol0)
    (siPackQR56K (cy 0)) (siPackQR56K (cy 1)) (siPackQR56K (cy 2))
    (siPackQR56K (cy 3)) (siPackQR56K (cy 4)) (siPackQR56K (cy 5))

/-- Evaluate the ear inequality with a three-slot linearized dihedral term. -/
noncomputable def evPhEarLin3 (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : QR) :
    SBox56 → Nat → List QR → Option SJet56 :=
  evalPhLin3DDirect56
    (siPackQR56K d3_0) (siPackQR56K s3_0) (siPackQR56K s3_1)
    phSiTwo .zero phSiTwo .zero
    (siSubK (siPackQR56K c0) phSiPiPlusSol0)
    (siPackQR56K cy0) (siPackQR56K cy1) (siPackQR56K cy2) (siPackQR56K c3)

/-- Evaluate the affine expression with the supplied coordinate coefficients. -/
noncomputable def evPhLinear (c0 c1 c2 c3 c4 c5 c6 : QR) :
    SBox56 → Nat → List QR → Option SJet56 :=
  evalPhLinearDirect56
    (siPackQR56K c0) (siPackQR56K c1) (siPackQR56K c2) (siPackQR56K c3)
    (siPackQR56K c4) (siPackQR56K c5) (siPackQR56K c6)

/-- Fixed-point break point and slope for the selected six-triangle linear bound. -/
noncomputable def bk6SpecSI (b : Nat) : SI × SI :=
  let (_, d0, sl) := bk6Spec b
  (siPackQR56K d0, siPackQR56K sl)

/-- Evaluate the central hexagon bound using three piecewise linear dihedral terms. -/
noncomputable def evPh6T1Mid (b0 b1 b2 : Nat) (cGoal : QR) :
    SBox56 → Nat → List QR → Option SJet56 :=
  let (d3_0, s3_1) := bk6SpecSI b0
  let (d4_0, s4)   := bk6SpecSI b1
  let (d5_0, s5)   := bk6SpecSI b2
  evalPhLin3DDirect56 d3_0 .zero s3_1 d4_0 s4 d5_0 s5
    (siSubK (siPackQR56K cGoal) phSiPiPlusSol0) .zero .zero .zero .zero

-- QuadDirect `quad_pro` (`y4 ∈ [7071/2500, 301/100]`) pre-packed direct adapters
/-- Effective constant in the Euler target for the standard-edge case. -/
noncomputable def c0EffPhQProStd : SI := siSub (siPackQR56 (mkQ (-159408) 1000000)) phSiSol0
/-- Effective constant in the Euler target for the protracted-edge case. -/
noncomputable def c0EffPhQProPro : SI := siSub (siPackQR56 (mkQ (-317592) 1000000)) phSiSol0

/-- Evaluate the Euler inequality in the standard-edge case. -/
noncomputable def evPhQProStd : SBox56 → Nat → List QR → Option SJet56 :=
  evalPhEulerDirect56 c0EffPhQProStd .zero (siPackQR56 (mkQ (-3) 40)) (siPackQR56 (mkQ (-3) 40)) (siPackQR56 (mkQ 3 25)) .zero .zero

/-- Evaluate the Euler inequality in the protracted-edge case. -/
noncomputable def evPhQProPro : SBox56 → Nat → List QR → Option SJet56 :=
  evalPhEulerDirect56 c0EffPhQProPro .zero (siPackQR56 (mkQ 3 40)) (siPackQR56 (mkQ 3 40)) (siPackQR56 (mkQ (-3) 25)) .zero .zero

/-! ### Pure-Polynomial & Rational Direct `SJet56` Evaluators (Retiring `Flat56`) -/

/-- Direct `SJet56` `xrr a b c = 4 * (c^2 - (a - b)^2) / (a * b)` (kernel twin). -/
noncomputable def phXrrJetK (box : SBox56) (ya yb yc : SJet56) : Option SJet56 :=
  match sInvJet56K true box (sMulJetS56K box ya yb) with
  | none => none
  | some invAB =>
    let num := sMulJetK56K (sSubJet56K (sSqrJet56K box yc) (sSqrJet56K box (sSubJet56K ya yb))) phSiFour
    some (sMulJetS56K box num invAB)

/-- Direct `SJet56` `num1(e1, e2, e3, u, v, w)` (kernel twin). -/
noncomputable def phNum1JetK (box : SBox56) (e1 e2 e3 u v w : SJet56) : SJet56 :=
  let t1 := sMulJetS56K box (sSubJet56K (.const phSiSixteen) u) e1
  let t2 := sMulJetS56K box (sSubJet56K (.const phSiEight) v) e2
  let t3 := sMulJetS56K box (sSubJet56K (.const phSiEight) w) e3
  let ut := sMulJetS56K box u (sSubJet56K (sSubJet56K t1 t2) t3)
  let vw := sMulJetK56K (sMulJetS56K box (sSubJet56K v w) (sSubJet56K e2 e3)) phSiEight
  sMulJetK56K (sSubJet56K ut vw) phSiFour

/-- Direct `SJet56` clean-slot derivative `num1` (replaces `mkCleanDerivNodes slot false 0`). -/
noncomputable def evPhCleanDeriv (slot : Fin 3) (box : SBox56) (_tags : Nat) (_sqrts : List QR) :
    Option SJet56 :=
  let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
  let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
  let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
  let y3 : SJet56 := Bool.casesOn box.a.a3 (.const box.c.c3) (.lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩)
  let y4 : SJet56 := Bool.casesOn box.a.a4 (.const box.c.c4) (.lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩)
  let y5 : SJet56 := Bool.casesOn box.a.a5 (.const box.c.c5) (.lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩)
  let r0 : SJet56 := .lin (siAddK siOne56 (siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope))
    ⟨Bool.casesOn box.a.a0 .zero phSiRhoSlope, .zero, .zero, .zero, .zero, .zero⟩
  let r1 : SJet56 := .lin (siAddK siOne56 (siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope))
    ⟨.zero, Bool.casesOn box.a.a1 .zero phSiRhoSlope, .zero, .zero, .zero, .zero⟩
  let r2 : SJet56 := .lin (siAddK siOne56 (siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope))
    ⟨.zero, .zero, Bool.casesOn box.a.a2 .zero phSiRhoSlope, .zero, .zero, .zero⟩
  match phXrrJetK box y1 y2 y3 with
  | none => none
  | some u =>
    match phXrrJetK box y0 y2 y4 with
    | none => none
    | some v =>
      match phXrrJetK box y0 y1 y5 with
      | none => none
      | some w =>
        match slot.val with
        | 0 => some (phNum1JetK box r0 r1 r2 u v w)
        | 1 => some (phNum1JetK box r1 r2 r0 v w u)
        | _ => some (phNum1JetK box r2 r0 r1 w u v)

/-- Evaluate the clean derivative associated with edge coordinate four. -/
noncomputable def evPhDy4 : SBox56 → Nat → List QR → Option SJet56 := evPhCleanDeriv 0
/-- Evaluate the clean derivative associated with edge coordinate five. -/
noncomputable def evPhDy5 : SBox56 → Nat → List QR → Option SJet56 := evPhCleanDeriv 1
/-- Evaluate the clean derivative associated with edge coordinate six. -/
noncomputable def evPhDy6 : SBox56 → Nat → List QR → Option SJet56 := evPhCleanDeriv 2

/-- Direct `SJet56` Lagrange `num1(0.5*rho0 + cDih, 0.5*rho1 - cDih, 0.5*rho2 - cDih, u, v, w)`. -/
noncomputable def evPhLagNum1Of (cDih : SI) (box : SBox56) (_tags : Nat) (_sqrts : List QR) :
    Option SJet56 :=
  let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
  let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
  let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
  let y3 : SJet56 := Bool.casesOn box.a.a3 (.const box.c.c3) (.lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩)
  let y4 : SJet56 := Bool.casesOn box.a.a4 (.const box.c.c4) (.lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩)
  let y5 : SJet56 := Bool.casesOn box.a.a5 (.const box.c.c5) (.lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩)
  let e0 : SJet56 := .lin (siAddK (siMul56K (siAddK siOne56 (siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope)) phSiHalf) cDih)
    ⟨Bool.casesOn box.a.a0 .zero phSiHalfRhoSlope, .zero, .zero, .zero, .zero, .zero⟩
  let e1 : SJet56 := .lin (siSubK (siMul56K (siAddK siOne56 (siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope)) phSiHalf) cDih)
    ⟨.zero, Bool.casesOn box.a.a1 .zero phSiHalfRhoSlope, .zero, .zero, .zero, .zero⟩
  let e2 : SJet56 := .lin (siSubK (siMul56K (siAddK siOne56 (siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope)) phSiHalf) cDih)
    ⟨.zero, .zero, Bool.casesOn box.a.a2 .zero phSiHalfRhoSlope, .zero, .zero, .zero⟩
  match phXrrJetK box y1 y2 y3 with
  | none => none
  | some u =>
    match phXrrJetK box y0 y2 y4 with
    | none => none
    | some v =>
      match phXrrJetK box y0 y1 y5 with
      | none => none
      | some w => some (phNum1JetK box e0 e1 e2 u v w)

/-- Evaluate the first Lagrange numerator using the fixed dihedral coefficient. -/
noncomputable def evPhLagNum1 : SBox56 → Nat → List QR → Option SJet56 :=
  evPhLagNum1Of (siPackQR56 (mkQ 33 200))

/-- Direct `SJet56` Lagrange `y5`-derivative `num1(0.5*rho1 - cDih, 0.5*rho2 - cDih, 0.5*rho0 + cDih, v, w, u)`. -/
noncomputable def evPhLagNum1Y5Of (cDih : SI) (box : SBox56) (_tags : Nat) (_sqrts : List QR) :
    Option SJet56 :=
  let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
  let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
  let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
  let y3 : SJet56 := Bool.casesOn box.a.a3 (.const box.c.c3) (.lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩)
  let y4 : SJet56 := Bool.casesOn box.a.a4 (.const box.c.c4) (.lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩)
  let y5 : SJet56 := Bool.casesOn box.a.a5 (.const box.c.c5) (.lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩)
  let e0 : SJet56 := .lin (siAddK (siMul56K (siAddK siOne56 (siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope)) phSiHalf) cDih)
    ⟨Bool.casesOn box.a.a0 .zero phSiHalfRhoSlope, .zero, .zero, .zero, .zero, .zero⟩
  let e1 : SJet56 := .lin (siSubK (siMul56K (siAddK siOne56 (siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope)) phSiHalf) cDih)
    ⟨.zero, Bool.casesOn box.a.a1 .zero phSiHalfRhoSlope, .zero, .zero, .zero, .zero⟩
  let e2 : SJet56 := .lin (siSubK (siMul56K (siAddK siOne56 (siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope)) phSiHalf) cDih)
    ⟨.zero, .zero, Bool.casesOn box.a.a2 .zero phSiHalfRhoSlope, .zero, .zero, .zero⟩
  match phXrrJetK box y1 y2 y3 with
  | none => none
  | some u =>
    match phXrrJetK box y0 y2 y4 with
    | none => none
    | some v =>
      match phXrrJetK box y0 y1 y5 with
      | none => none
      | some w => some (phNum1JetK box e1 e2 e0 v w u)

/-- Evaluate the Lagrange derivative numerator in the fifth edge coordinate. -/
noncomputable def evPhLagNum1Y5 : SBox56 → Nat → List QR → Option SJet56 :=
  evPhLagNum1Y5Of (siPackQR56 (mkQ 33 200))

/-- Negated direct `SJet56` Lagrange `y5`-derivative (`-num1 > 0`, certifies decreasing in `y5`). -/
noncomputable def evPhLagNum1Y5NegOf (cDih : SI) (box : SBox56) (tags : Nat) (sqrts : List QR) :
    Option SJet56 :=
  match evPhLagNum1Y5Of cDih box tags sqrts with
  | none => none
  | some j => some (sSubJet56K (.const .zero) j)

/-- Evaluate the negated Lagrange derivative numerator in the fifth edge coordinate. -/
noncomputable def evPhLagNum1Y5Neg : SBox56 → Nat → List QR → Option SJet56 :=
  evPhLagNum1Y5NegOf (siPackQR56 (mkQ 33 200))

/-- Direct `SJet56` dihedral-ratio polynomial `deltaX4(x0..x5)^2 - 4 * rSq * x0 * deltaX(x0..x5)`. -/
noncomputable def evPhDihRatioPolyOf (fourRSq : SI) (box : SBox56) (_tags : Nat) (_sqrts : List QR) :
    Option SJet56 :=
  let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
  let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
  let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
  let y3 : SJet56 := Bool.casesOn box.a.a3 (.const box.c.c3) (.lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩)
  let y4 : SJet56 := Bool.casesOn box.a.a4 (.const box.c.c4) (.lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩)
  let y5 : SJet56 := Bool.casesOn box.a.a5 (.const box.c.c5) (.lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩)
  let x0 := sSqrJet56K box y0; let x1 := sSqrJet56K box y1; let x2 := sSqrJet56K box y2
  let x3 := sSqrJet56K box y3; let x4 := sSqrJet56K box y4; let x5 := sSqrJet56K box y5
  let delta := (evalPhDeltaDirect56K box x0 x1 x2 x3 x4 x5).1
  let S := sAddJet56K (sAddJet56K (sAddJet56K x0 x1) x2) (sAddJet56K (sAddJet56K x3 x4) x5)
  let d4 := sAddJet56K (sMulJetS56K box (sSubJet56K x4 x2) (sSubJet56K x1 x5))
              (sMulJetS56K box x0 (sSubJet56K (sSubJet56K S (sMulJetK56K x0 phSiTwo)) (sMulJetK56K x3 phSiThree)))
  some (sSubJet56K (sSqrJet56K box d4) (sMulJetK56K (sMulJetS56K box x0 delta) fourRSq))

/-- Evaluate the azimuth ratio target of the five-triangle certificate. -/
noncomputable def evPh5T1AzRatio : SBox56 → Nat → List QR → Option SJet56 :=
  evPhDihRatioPolyOf (siMul56 phSiFour (siPackQR56 (mkQ 1369 40000)))

/-- Evaluate the dihedral ratio target of the five-triangle middle case. -/
noncomputable def evPh5T1MidDihRatio : SBox56 → Nat → List QR → Option SJet56 :=
  evPhDihRatioPolyOf (siMul56 phSiFour (siPackQR56 (mkQ 62001 250000)))

/-- Direct `SJet56` 3D linear-curve `deltaY` polynomial: `±(deltaY(...) - cThr)`. -/
noncomputable def evPhLin3DDelta
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : QR) (neg : Bool)
    (box : SBox56) (_tags : Nat) (_sqrts : List QR) : Option SJet56 :=
  let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
  let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
  let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
  let d3 := phLin3DJet3K box (siPackQR56K d3_0) (siPackQR56K s3_0) (siPackQR56K s3_1)
  let d4 := phLin3DJet4K box (siPackQR56K d4_0) (siPackQR56K s4)
  let d5 := phLin3DJet5K box (siPackQR56K d5_0) (siPackQR56K s5)
  let delta := (evalPhDeltaDirect56K box (sSqrJet56K box y0) (sSqrJet56K box y1) (sSqrJet56K box y2)
    (sSqrJet56K box d3) (sSqrJet56K box d4) (sSqrJet56K box d5)).1
  let cJ : SJet56 := .const (siPackQR56K cThr)
  some (Bool.casesOn neg (sSubJet56K delta cJ) (sSubJet56K cJ delta))

/-! ### Direct Multi-Evaluator Tree Checker (`checkPhTreeDirect`) -/

/-- Check one terminal certificate using the direct interval evaluator. -/
noncomputable def checkPhLeafDirect (evs : List (SBox56 → Nat → List QR → Option SJet56))
    (cur : CBox6) (idx : Nat) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => sSlackOk56 box root
             | none => false
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => sCheckQuadCert56 box root
             | none => false
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => sCheckDualChol56 box root lam
             | none => false
         | none => false)
  | _ => false

/-- Verify a derivative sign allowing reduction to one face of the box. -/
noncomputable def checkPhMonoStepDirect (ev : SBox56 → Nat → List QR → Option SJet56)
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match ev box tags sqrts with
     | some root => sCheckMonoDir56 box root dim toHi
     | none => false)

/-- Verify a concavity bound allowing reduction to both faces. -/
noncomputable def checkPhConcaveStepDirect (ev : SBox56 → Nat → List QR → Option SJet56)
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match ev box tags sqrts with
     | some root => sCheckConcave56K box root dim
     | none => false)

/-- Replay the full subdivision tree using the direct expressions. -/
noncomputable def checkPhTreeDirect (evs : List (SBox56 → Nat → List QR → Option SJet56))
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t t s => checkPhLeafDirect evs cur 0 (.k2t t s)
  | cur, .quad t s => checkPhLeafDirect evs cur 0 (.quad t s)
  | cur, .dualChol t s l => checkPhLeafDirect evs cur 0 (.dualChol t s l)
  | cur, .disj idx leaf => checkPhLeafDirect evs cur idx leaf
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkPhTreeDirect evs symPairs (boxSplitLeft cur dim cut) l &&
      checkPhTreeDirect evs symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match evs with
      | [ev] =>
          if checkPhMonoStepDirect ev cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkPhTreeDirect [ev] nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match evs with
      | [ev] =>
          if checkPhConcaveStepDirect ev cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkPhTreeDirect [ev] nspLo (boxPinFace cur dim false) loChild &&
            checkPhTreeDirect [ev] nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | _, _ => false

theorem checkPhTreeDirect_bisect_eq
    {evs : List (SBox56 → Nat → List QR → Option SJet56)}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkPhTreeDirect evs symPairs bL l = true)
    (hr : checkPhTreeDirect evs symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTreeDirect evs symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkPhTreeDirect, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkPhTreeDirect_monoPin_eq
    {ev : SBox56 → Nat → List QR → Option SJet56}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hstep : checkPhMonoStepDirect ev cur dim toHi tags sqrts = true)
    (hch : checkPhTreeDirect [ev]
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTreeDirect [ev] symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkPhTreeDirect; dsimp only
  simp only [hstep, ↓reduceIte]
  exact hch

theorem checkPhTreeDirect_concaveSplit_eq
    {ev : SBox56 → Nat → List QR → Option SJet56}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : checkPhConcaveStepDirect ev cur dim tags sqrts = true)
    (hlo : checkPhTreeDirect [ev] (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkPhTreeDirect [ev] (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTreeDirect [ev] symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkPhTreeDirect; dsimp only
  simp only [hstep, ↓reduceIte, Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

end Kepler.Text.Local.PentHexDirect

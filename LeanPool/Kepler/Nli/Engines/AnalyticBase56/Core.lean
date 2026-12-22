/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.AnalyticBase56.Core — Shared Zero-Mathlib 6D Analytic Jet Core.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCoreV2`
(pure `Init` + `OxCompact.Core`). Shared by `AnalyticLpCore`, `Analytic56Core`,
`AnalyticTetra56`, and `Gamma3fAnalytic56Core` without altering downstream shard APIs.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2

@[expose] public section

namespace Kepler.Nli.Engines.AnalyticBase56

open OxI
open Kepler.Nli.Engines.LpCompact (SBox56 SJet56 SI siOne56
  halfPiLo56 halfPiHi56 qtrPiLo56 qtrPiHi56
  siAddK siSubK siNegK siDblK siMul56K siInvPos56K siPackQR56K
  siAtanValue56K siAtanFirst56K siCapTight56K siSqrtBr56K)


/-! ## 1. Flat Zero-`Option` Jet Structures (`FG`, `FH`, `AJ`, `J3`) -/

/-- Six midpoint first-derivative enclosures in edge-coordinate order. -/
structure FG where
  /-- First-derivative enclosure in coordinate 0. -/
  g0 : SI
  /-- First-derivative enclosure in coordinate 1. -/
  g1 : SI
  /-- First-derivative enclosure in coordinate 2. -/
  g2 : SI
  /-- First-derivative enclosure in coordinate 3. -/
  g3 : SI
  /-- First-derivative enclosure in coordinate 4. -/
  g4 : SI
  /-- First-derivative enclosure in coordinate 5. -/
  g5 : SI

/-- Lower-triangular second-derivative enclosures for six coordinates. -/
structure FH where
  /-- Second-derivative enclosure for coordinates (0, 0). -/
  h00 : SI
  /-- Second-derivative enclosure for coordinates (1, 0). -/
  h10 : SI
  /-- Second-derivative enclosure for coordinates (1, 1). -/
  h11 : SI
  /-- Second-derivative enclosure for coordinates (2, 0). -/
  h20 : SI
  /-- Second-derivative enclosure for coordinates (2, 1). -/
  h21 : SI
  /-- Second-derivative enclosure for coordinates (2, 2). -/
  h22 : SI
  /-- Second-derivative enclosure for coordinates (3, 0). -/
  h30 : SI
  /-- Second-derivative enclosure for coordinates (3, 1). -/
  h31 : SI
  /-- Second-derivative enclosure for coordinates (3, 2). -/
  h32 : SI
  /-- Second-derivative enclosure for coordinates (3, 3). -/
  h33 : SI
  /-- Second-derivative enclosure for coordinates (4, 0). -/
  h40 : SI
  /-- Second-derivative enclosure for coordinates (4, 1). -/
  h41 : SI
  /-- Second-derivative enclosure for coordinates (4, 2). -/
  h42 : SI
  /-- Second-derivative enclosure for coordinates (4, 3). -/
  h43 : SI
  /-- Second-derivative enclosure for coordinates (4, 4). -/
  h44 : SI
  /-- Second-derivative enclosure for coordinates (5, 0). -/
  h50 : SI
  /-- Second-derivative enclosure for coordinates (5, 1). -/
  h51 : SI
  /-- Second-derivative enclosure for coordinates (5, 2). -/
  h52 : SI
  /-- Second-derivative enclosure for coordinates (5, 3). -/
  h53 : SI
  /-- Second-derivative enclosure for coordinates (5, 4). -/
  h54 : SI
  /-- Second-derivative enclosure for coordinates (5, 5). -/
  h55 : SI

/-- Value, first derivatives and second derivatives of an analytic jet. -/
structure AJ where
  /-- Midpoint value enclosure. -/
  v : SI
  /-- Coordinate first-derivative enclosures at the midpoint. -/
  g : FG
  /-- Enclosures of the second derivatives throughout the box. -/
  h : FH

/-- Value and derivatives for three active coordinates in the tetrahedral computation. -/
structure J3 where
  /-- Midpoint value enclosure. -/
  v : SI
  /-- First-derivative enclosure in coordinate a. -/
  ga : SI
  /-- First-derivative enclosure in coordinate b. -/
  gb : SI
  /-- First-derivative enclosure in coordinate c. -/
  gc : SI
  /-- Second-derivative enclosure for coordinates (a, a). -/
  haa : SI
  /-- Second-derivative enclosure for coordinates (b, a). -/
  hba : SI
  /-- Second-derivative enclosure for coordinates (b, b). -/
  hbb : SI
  /-- Second-derivative enclosure for coordinates (c, a). -/
  hca : SI
  /-- Second-derivative enclosure for coordinates (c, b). -/
  hcb : SI
  /-- Second-derivative enclosure for coordinates (c, c). -/
  hcc : SI

/-- Gradient with all six components zero. -/
def fgZero : FG := ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
/-- Hessian enclosure with every entry zero. -/
def fhZero : FH := ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
                    .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Read a first derivative enclosure at the given edge-coordinate index. -/
@[inline] def fgGet (g : FG) (i : Fin 6) : SI :=
  match i.val with | 0 => g.g0 | 1 => g.g1 | 2 => g.g2 | 3 => g.g3 | 4 => g.g4 | _ => g.g5

/-- Read a symmetric second-derivative enclosure by its two indices. -/
@[inline] def fhGet (h : FH) (i j : Fin 6) : SI :=
  match i.val, j.val with
  | 0, 0 => h.h00
  | 1, 0 | 0, 1 => h.h10 | 1, 1 => h.h11
  | 2, 0 | 0, 2 => h.h20 | 2, 1 | 1, 2 => h.h21 | 2, 2 => h.h22
  | 3, 0 | 0, 3 => h.h30 | 3, 1 | 1, 3 => h.h31 | 3, 2 | 2, 3 => h.h32 | 3, 3 => h.h33
  | 4, 0 | 0, 4 => h.h40 | 4, 1 | 1, 4 => h.h41 | 4, 2 | 2, 4 => h.h42 | 4, 3 | 3, 4 => h.h43 | 4, 4 => h.h44
  | 5, 0 | 0, 5 => h.h50 | 5, 1 | 1, 5 => h.h51 | 5, 2 | 2, 5 => h.h52 | 5, 3 | 3, 5 => h.h53 | 5, 4 | 4, 5 => h.h54 | _, _ => h.h55

/-- Convert flat `AJ` to `SJet56` at the root (exact zero-cost leaf reuse). -/
def ajToSJet (box : SBox56) (A : AJ) : SJet56 :=
  let g := A.g; let h := A.h
  .full A.v ⟨g.g0, g.g1, g.g2, g.g3, g.g4, g.g5⟩
    ⟨⟨h.h00, h.h10, h.h11, h.h20, h.h21, h.h22⟩,
     if box.a.a3 then some ⟨h.h30, h.h31, h.h32, h.h33⟩ else none,
     if box.a.a4 then some ⟨h.h40, h.h41, h.h42, h.h43, h.h44⟩ else none,
     if box.a.a5 then some ⟨h.h50, h.h51, h.h52, h.h53, h.h54, h.h55⟩ else none⟩

/-! ## 2. Exact `2^56` Shared `SI` Constants -/

/-- Fixed-point enclosure of half of π. -/
def siPi2 : SI := .pos halfPiLo56 halfPiHi56
/-- Fixed-point enclosure of a quarter of π. -/
def siPi4 : SI := .pos qtrPiLo56 qtrPiHi56
/-- Fixed-point enclosure of eight times the packing constant mm1. -/
def si8Mm1 : SI := .pos 583424877518364384 583424912509532049
/-- Fixed-point enclosure of four times mm1 divided by π. -/
def si4Mm1Pi : SI := .pos 92854953177363685 92854958754621464
/-- Fixed-point enclosure of the constant coefficient in the cutoff function. -/
def siGchi0 : SI := .pos 70255454806503499 70255465132911015
/-- Fixed-point enclosure of the linear coefficient in the cutoff function. -/
def siGchi1 : SI := .pos 8968053024488273 8968054909071502
/-- Fixed-point enclosure of the solid angle reference value. -/
def siSol0 : SI := .pos 39724313675525148 39724313963755525
/-- Fixed-point enclosure of the radial weight slope. -/
def siRhoSlope : SI := .pos 24316618734433944 24316619011578537
/-- Singleton fixed-point interval for one. -/
def siOne : SI := siOne56
/-- Singleton fixed-point interval for two. -/
def siTwo : SI := .pos 144115188075855872 144115188075855872

/-- Multiply an `SI` enclosure by `4` via two exact doublings (`siDblK`). -/
@[inline] def siQuadK (I : SI) : SI := siDblK (siDblK I)

/-! ## 3. Exact Zero-Skipping Inflation & Core `AJ` Combinators -/

/-- Upper bound on the norm of a signed fixed-point interval. -/
@[inline] def ziAbs (a : SI) : Nat :=
  SI.casesOn a 0 (fun _ b => b) (fun a _ => a) (fun a b => Bool.casesOn (Nat.ble a b) a b)

/-- Enlarge both endpoints by the fixed-point error bound. -/
@[inline] def ziInf (v : SI) (r : Nat) : SI :=
  Bool.casesOn (Nat.beq r 0)
    (SI.casesOn v (.mix r r)
      (fun a b => Bool.casesOn (Nat.ble r a) (.mix (Nat.sub r a) (Nat.add b r)) (.pos (Nat.sub a r) (Nat.add b r)))
      (fun a b => Bool.casesOn (Nat.ble r b) (.mix (Nat.add a r) (Nat.sub r b)) (.neg (Nat.add a r) (Nat.sub b r)))
      (fun a b => .mix (Nat.add a r) (Nat.add b r)))
    v

/-- Round a product of nonnegative fixed-point bounds up. -/
@[inline] def ztMul (a w : Nat) : Nat :=
  Bool.casesOn (Nat.beq a 0) (Nat.add (Nat.shiftRight (Nat.mul a w) 56) 1) 0

/-- Negate all entries in a gradient enclosure. -/
@[inline] def fgNeg (g : FG) : FG :=
  ⟨siNegK g.g0, siNegK g.g1, siNegK g.g2, siNegK g.g3, siNegK g.g4, siNegK g.g5⟩

/-- Double all entries in a gradient enclosure. -/
@[inline] def fgDbl (g : FG) : FG :=
  ⟨siDblK g.g0, siDblK g.g1, siDblK g.g2, siDblK g.g3, siDblK g.g4, siDblK g.g5⟩

/-- Negate all entries in a Hessian enclosure. -/
@[inline] def fhNeg (h : FH) : FH :=
  ⟨siNegK h.h00, siNegK h.h10, siNegK h.h11, siNegK h.h20, siNegK h.h21, siNegK h.h22,
   siNegK h.h30, siNegK h.h31, siNegK h.h32, siNegK h.h33,
   siNegK h.h40, siNegK h.h41, siNegK h.h42, siNegK h.h43, siNegK h.h44,
   siNegK h.h50, siNegK h.h51, siNegK h.h52, siNegK h.h53, siNegK h.h54, siNegK h.h55⟩

/-- Negate an analytic jet componentwise. -/
def aNeg (A : AJ) : AJ := ⟨siNegK A.v, fgNeg A.g, fhNeg A.h⟩

/-- Enclose the sum by adding value and derivative enclosures. -/
def aAdd (A B : AJ) : AJ :=
  let ag := A.g; let bg := B.g; let ah := A.h; let bh := B.h
  ⟨siAddK A.v B.v,
   ⟨siAddK ag.g0 bg.g0, siAddK ag.g1 bg.g1, siAddK ag.g2 bg.g2, siAddK ag.g3 bg.g3, siAddK ag.g4
       bg.g4, siAddK ag.g5 bg.g5⟩,
   ⟨siAddK ah.h00 bh.h00, siAddK ah.h10 bh.h10, siAddK ah.h11 bh.h11, siAddK ah.h20 bh.h20, siAddK
       ah.h21 bh.h21, siAddK ah.h22 bh.h22,
    siAddK ah.h30 bh.h30, siAddK ah.h31 bh.h31, siAddK ah.h32 bh.h32, siAddK ah.h33 bh.h33,
    siAddK ah.h40 bh.h40, siAddK ah.h41 bh.h41, siAddK ah.h42 bh.h42, siAddK ah.h43 bh.h43, siAddK ah.h44 bh.h44,
    siAddK ah.h50 bh.h50, siAddK ah.h51 bh.h51, siAddK ah.h52 bh.h52, siAddK ah.h53 bh.h53, siAddK ah.h54 bh.h54, siAddK ah.h55 bh.h55⟩⟩

/-- Enclose the difference by subtracting value and derivative enclosures. -/
def aSub (A B : AJ) : AJ :=
  let ag := A.g; let bg := B.g; let ah := A.h; let bh := B.h
  ⟨siSubK A.v B.v,
   ⟨siSubK ag.g0 bg.g0, siSubK ag.g1 bg.g1, siSubK ag.g2 bg.g2, siSubK ag.g3 bg.g3, siSubK ag.g4
       bg.g4, siSubK ag.g5 bg.g5⟩,
   ⟨siSubK ah.h00 bh.h00, siSubK ah.h10 bh.h10, siSubK ah.h11 bh.h11, siSubK ah.h20 bh.h20, siSubK
       ah.h21 bh.h21, siSubK ah.h22 bh.h22,
    siSubK ah.h30 bh.h30, siSubK ah.h31 bh.h31, siSubK ah.h32 bh.h32, siSubK ah.h33 bh.h33,
    siSubK ah.h40 bh.h40, siSubK ah.h41 bh.h41, siSubK ah.h42 bh.h42, siSubK ah.h43 bh.h43, siSubK ah.h44 bh.h44,
    siSubK ah.h50 bh.h50, siSubK ah.h51 bh.h51, siSubK ah.h52 bh.h52, siSubK ah.h53 bh.h53, siSubK ah.h54 bh.h54, siSubK ah.h55 bh.h55⟩⟩

/-- Multiply each jet component by the fixed-point coefficient. -/
def aMulK (A : AJ) (k : SI) : AJ :=
  let ag := A.g; let ah := A.h
  ⟨siMul56K A.v k,
   ⟨siMul56K ag.g0 k, siMul56K ag.g1 k, siMul56K ag.g2 k, siMul56K ag.g3 k, siMul56K ag.g4 k,
       siMul56K ag.g5 k⟩,
   ⟨siMul56K ah.h00 k, siMul56K ah.h10 k, siMul56K ah.h11 k, siMul56K ah.h20 k, siMul56K ah.h21 k,
       siMul56K ah.h22 k,
    siMul56K ah.h30 k, siMul56K ah.h31 k, siMul56K ah.h32 k, siMul56K ah.h33 k,
    siMul56K ah.h40 k, siMul56K ah.h41 k, siMul56K ah.h42 k, siMul56K ah.h43 k, siMul56K ah.h44 k,
    siMul56K ah.h50 k, siMul56K ah.h51 k, siMul56K ah.h52 k, siMul56K ah.h53 k, siMul56K ah.h54 k, siMul56K ah.h55 k⟩⟩

/-- Double an analytic jet componentwise. -/
@[inline] def aDbl (A : AJ) : AJ :=
  let ag := A.g; let ah := A.h
  ⟨siDblK A.v, fgDbl ag,
   ⟨siDblK ah.h00, siDblK ah.h10, siDblK ah.h11, siDblK ah.h20, siDblK ah.h21, siDblK ah.h22,
    siDblK ah.h30, siDblK ah.h31, siDblK ah.h32, siDblK ah.h33,
    siDblK ah.h40, siDblK ah.h41, siDblK ah.h42, siDblK ah.h43, siDblK ah.h44,
    siDblK ah.h50, siDblK ah.h51, siDblK ah.h52, siDblK ah.h53, siDblK ah.h54, siDblK ah.h55⟩⟩

/-- Enclose the value and gradient over the full box using midpoint derivatives. -/
def aCalcVBPB (box : SBox56) (A : AJ) : SI × FG :=
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
  let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
  let h := A.h; let g := A.g
  let a00 := ziAbs h.h00; let a10 := ziAbs h.h10; let a11 := ziAbs h.h11
  let a20 := ziAbs h.h20; let a21 := ziAbs h.h21; let a22 := ziAbs h.h22
  let a30 := ziAbs h.h30; let a31 := ziAbs h.h31; let a32 := ziAbs h.h32; let a33 := ziAbs h.h33
  let a40 := ziAbs h.h40; let a41 := ziAbs h.h41; let a42 := ziAbs h.h42; let a43 := ziAbs h.h43; let a44 := ziAbs h.h44
  let a50 := ziAbs h.h50; let a51 := ziAbs h.h51; let a52 := ziAbs h.h52; let a53 := ziAbs h.h53; let a54 := ziAbs h.h54; let a55 := ziAbs h.h55
  let r0 := Nat.add (Nat.add (Nat.add (ztMul a00 w0) (ztMul a10 w1)) (Nat.add (ztMul a20 w2) (ztMul a30 w3))) (Nat.add (ztMul a40 w4) (ztMul a50 w5))
  let r1 := Nat.add (Nat.add (Nat.add (ztMul a10 w0) (ztMul a11 w1)) (Nat.add (ztMul a21 w2) (ztMul a31 w3))) (Nat.add (ztMul a41 w4) (ztMul a51 w5))
  let r2 := Nat.add (Nat.add (Nat.add (ztMul a20 w0) (ztMul a21 w1)) (Nat.add (ztMul a22 w2) (ztMul a32 w3))) (Nat.add (ztMul a42 w4) (ztMul a52 w5))
  let r3 := Nat.add (Nat.add (Nat.add (ztMul a30 w0) (ztMul a31 w1)) (Nat.add (ztMul a32 w2) (ztMul a33 w3))) (Nat.add (ztMul a43 w4) (ztMul a53 w5))
  let r4 := Nat.add (Nat.add (Nat.add (ztMul a40 w0) (ztMul a41 w1)) (Nat.add (ztMul a42 w2) (ztMul a43 w3))) (Nat.add (ztMul a44 w4) (ztMul a54 w5))
  let r5 := Nat.add (Nat.add (Nat.add (ztMul a50 w0) (ztMul a51 w1)) (Nat.add (ztMul a52 w2) (ztMul a53 w3))) (Nat.add (ztMul a54 w4) (ztMul a55 w5))
  let gl := Nat.add (Nat.add (Nat.add (ztMul (ziAbs g.g0) w0) (ztMul (ziAbs g.g1) w1)) (Nat.add (ztMul (ziAbs g.g2) w2) (ztMul (ziAbs g.g3) w3))) (Nat.add (ztMul (ziAbs g.g4) w4) (ztMul (ziAbs g.g5) w5))
  let q := Nat.add (Nat.add (Nat.add (ztMul r0 w0) (ztMul r1 w1)) (Nat.add (ztMul r2 w2) (ztMul r3 w3))) (Nat.add (ztMul r4 w4) (ztMul r5 w5))
  (ziInf A.v (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1)),
   ⟨ziInf g.g0 r0, ziInf g.g1 r1, ziInf g.g2 r2, ziInf g.g3 r3, ziInf g.g4 r4, ziInf g.g5 r5⟩)

/-- Calculate one second-derivative entry in the product rule for two analytic jets. -/
@[inline] def meF (VA VB ae be pai paj pbi pbj : SI) : SI :=
  siAddK (siAddK (siMul56K be VA) (siMul56K pbi paj)) (siAddK (siMul56K ae VB) (siMul56K pai pbj))

/-- Enclose a product jet given whole-box input values and gradient bounds. -/
def aMulWith (A B : AJ) (VA : SI) (PA : FG) (VB : SI) (PB : FG) : AJ :=
  let av := A.v; let bv := B.v; let ag := A.g; let bg := B.g; let ah := A.h; let bh := B.h
  ⟨siMul56K av bv,
   ⟨siAddK (siMul56K bg.g0 av) (siMul56K ag.g0 bv), siAddK (siMul56K bg.g1 av) (siMul56K ag.g1 bv),
    siAddK (siMul56K bg.g2 av) (siMul56K ag.g2 bv), siAddK (siMul56K bg.g3 av) (siMul56K ag.g3 bv),
    siAddK (siMul56K bg.g4 av) (siMul56K ag.g4 bv), siAddK (siMul56K bg.g5 av) (siMul56K ag.g5 bv)⟩,
   ⟨meF VA VB ah.h00 bh.h00 PA.g0 PA.g0 PB.g0 PB.g0, meF VA VB ah.h10 bh.h10 PA.g1 PA.g0 PB.g1
       PB.g0, meF VA VB ah.h11 bh.h11 PA.g1 PA.g1 PB.g1 PB.g1,
    meF VA VB ah.h20 bh.h20 PA.g2 PA.g0 PB.g2 PB.g0, meF VA VB ah.h21 bh.h21 PA.g2 PA.g1 PB.g2 PB.g1, meF VA VB ah.h22 bh.h22 PA.g2 PA.g2 PB.g2 PB.g2,
    meF VA VB ah.h30 bh.h30 PA.g3 PA.g0 PB.g3 PB.g0, meF VA VB ah.h31 bh.h31 PA.g3 PA.g1 PB.g3 PB.g1, meF VA VB ah.h32 bh.h32 PA.g3 PA.g2 PB.g3 PB.g2, meF VA VB ah.h33 bh.h33 PA.g3 PA.g3 PB.g3 PB.g3,
    meF VA VB ah.h40 bh.h40 PA.g4 PA.g0 PB.g4 PB.g0, meF VA VB ah.h41 bh.h41 PA.g4 PA.g1 PB.g4 PB.g1, meF VA VB ah.h42 bh.h42 PA.g4 PA.g2 PB.g4 PB.g2, meF VA VB ah.h43 bh.h43 PA.g4 PA.g3 PB.g4 PB.g3, meF VA VB ah.h44 bh.h44 PA.g4 PA.g4 PB.g4 PB.g4,
    meF VA VB ah.h50 bh.h50 PA.g5 PA.g0 PB.g5 PB.g0, meF VA VB ah.h51 bh.h51 PA.g5 PA.g1 PB.g5 PB.g1, meF VA VB ah.h52 bh.h52 PA.g5 PA.g2 PB.g5 PB.g2, meF VA VB ah.h53 bh.h53 PA.g5 PA.g3 PB.g5 PB.g3, meF VA VB ah.h54 bh.h54 PA.g5 PA.g4 PB.g5 PB.g4, meF VA VB ah.h55 bh.h55 PA.g5 PA.g5 PB.g5 PB.g5⟩⟩

/-- Compose a jet with a scalar function using its first and second derivative enclosures. -/
def aUnary (A : AJ) (PA : FG) (uV uFv uFb uSb : SI) : AJ :=
  let g := A.g; let h := A.h
  let s0 := siMul56K PA.g0 uSb; let s1 := siMul56K PA.g1 uSb; let s2 := siMul56K PA.g2 uSb
  let s3 := siMul56K PA.g3 uSb; let s4 := siMul56K PA.g4 uSb; let s5 := siMul56K PA.g5 uSb
  ⟨uV,
   ⟨siMul56K g.g0 uFv, siMul56K g.g1 uFv, siMul56K g.g2 uFv, siMul56K g.g3 uFv, siMul56K g.g4 uFv,
       siMul56K g.g5 uFv⟩,
   ⟨siAddK (siMul56K s0 PA.g0) (siMul56K h.h00 uFb), siAddK (siMul56K s0 PA.g1) (siMul56K h.h10
       uFb), siAddK (siMul56K s1 PA.g1) (siMul56K h.h11 uFb),
    siAddK (siMul56K s0 PA.g2) (siMul56K h.h20 uFb), siAddK (siMul56K s1 PA.g2) (siMul56K h.h21 uFb), siAddK (siMul56K s2 PA.g2) (siMul56K h.h22 uFb),
    siAddK (siMul56K s0 PA.g3) (siMul56K h.h30 uFb), siAddK (siMul56K s1 PA.g3) (siMul56K h.h31 uFb), siAddK (siMul56K s2 PA.g3) (siMul56K h.h32 uFb), siAddK (siMul56K s3 PA.g3) (siMul56K h.h33 uFb),
    siAddK (siMul56K s0 PA.g4) (siMul56K h.h40 uFb), siAddK (siMul56K s1 PA.g4) (siMul56K h.h41 uFb), siAddK (siMul56K s2 PA.g4) (siMul56K h.h42 uFb), siAddK (siMul56K s3 PA.g4) (siMul56K h.h43 uFb), siAddK (siMul56K s4 PA.g4) (siMul56K h.h44 uFb),
    siAddK (siMul56K s0 PA.g5) (siMul56K h.h50 uFb), siAddK (siMul56K s1 PA.g5) (siMul56K h.h51 uFb), siAddK (siMul56K s2 PA.g5) (siMul56K h.h52 uFb), siAddK (siMul56K s3 PA.g5) (siMul56K h.h53 uFb), siAddK (siMul56K s4 PA.g5) (siMul56K h.h54 uFb), siAddK (siMul56K s5 PA.g5) (siMul56K h.h55 uFb)⟩⟩

/-- Enclose the reciprocal jet on a strictly positive input range. -/
def aInvPos (box : SBox56) (A : AJ) : Option AJ :=
  let (VB, PA) := aCalcVBPB box A
  Option.casesOn (siInvPos56K A.v) none fun iv =>
  Option.casesOn (siInvPos56K VB) none fun ib =>
  let ib2 := siMul56K ib ib
  some (aUnary A PA iv (siNegK (siMul56K iv iv)) (siNegK ib2) (siDblK (siMul56K ib2 ib)))

/-- Enclose the square-root jet if the required interval bounds are available. -/
def aSqrt (box : SBox56) (p0 p1 p2 p3 : QR) (A : AJ) : Option AJ :=
  let (VB, PA) := aCalcVBPB box A
  Option.casesOn (siSqrtBr56K A.v p0 p1) none fun uV =>
  Option.casesOn (siSqrtBr56K VB p2 p3) none fun uB =>
  Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
  Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
  Option.casesOn (siInvPos56K (siDblK VB)) none fun i2VB =>
  some (aUnary A PA uV uFv uFb (siNegK (siMul56K uFb i2VB)))

/-- Enclose the arctangent jet by the second-order chain rule. -/
def aAtan (box : SBox56) (A : AJ) : AJ :=
  let (VB, PA) := aCalcVBPB box A
  aUnary A PA (siAtanValue56K A.v) (siAtanFirst56K A.v) (siAtanFirst56K VB) (siCapTight56K VB)

/-- Multiply a jet by an affine expression in one coordinate. -/
def aMulByLin1 (A : AJ) (_VA : SI) (PA : FG) (k : Nat) (bv bg bVB : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  let pAk := match k with | 0 => PA.g0 | 1 => PA.g1 | 2 => PA.g2 | 3 => PA.g3 | 4 => PA.g4 | _ => PA.g5
  let bgv := siMul56K bg av
  let bgP := siMul56K bg pAk
  let setG (i : Nat) (gi : SI) := if i == k then siAddK bgv (siMul56K gi bv) else siMul56K gi bv
  let setH (i j : Nat) (hij : SI) :=
    let t := siMul56K hij bVB
    if i == k && j == k then siAddK t (siDblK bgP)
    else if i == k then siAddK t (siMul56K bg (fgGet PA ⟨j % 6, Nat.mod_lt j (by decide)⟩))
    else if j == k then siAddK t (siMul56K bg (fgGet PA ⟨i % 6, Nat.mod_lt i (by decide)⟩))
    else t
  ⟨siMul56K av bv,
   ⟨setG 0 ag.g0, setG 1 ag.g1, setG 2 ag.g2, setG 3 ag.g3, setG 4 ag.g4, setG 5 ag.g5⟩,
   ⟨setH 0 0 ah.h00, setH 1 0 ah.h10, setH 1 1 ah.h11,
    setH 2 0 ah.h20, setH 2 1 ah.h21, setH 2 2 ah.h22,
    setH 3 0 ah.h30, setH 3 1 ah.h31, setH 3 2 ah.h32, setH 3 3 ah.h33,
    setH 4 0 ah.h40, setH 4 1 ah.h41, setH 4 2 ah.h42, setH 4 3 ah.h43, setH 4 4 ah.h44,
    setH 5 0 ah.h50, setH 5 1 ah.h51, setH 5 2 ah.h52, setH 5 3 ah.h53, setH 5 4 ah.h54, setH 5 5 ah.h55⟩⟩

/-- Product of `A` and `B` where `B` is independent of coordinate 3 (`g3 = 0, h3* = 0`). -/
def aMulWithNo3 (A B : AJ) (VA : SI) (PA : FG) (VB : SI) (PB : FG) : AJ :=
  let av := A.v; let bv := B.v; let ag := A.g; let bg := B.g; let ah := A.h; let bh := B.h
  ⟨siMul56K av bv,
   ⟨siAddK (siMul56K bg.g0 av) (siMul56K ag.g0 bv), siAddK (siMul56K bg.g1 av) (siMul56K ag.g1 bv),
    siAddK (siMul56K bg.g2 av) (siMul56K ag.g2 bv), siMul56K ag.g3 bv,
    siAddK (siMul56K bg.g4 av) (siMul56K ag.g4 bv), siAddK (siMul56K bg.g5 av) (siMul56K ag.g5 bv)⟩,
   ⟨meF VA VB ah.h00 bh.h00 PA.g0 PA.g0 PB.g0 PB.g0,
    meF VA VB ah.h10 bh.h10 PA.g1 PA.g0 PB.g1 PB.g0,
    meF VA VB ah.h11 bh.h11 PA.g1 PA.g1 PB.g1 PB.g1,
    meF VA VB ah.h20 bh.h20 PA.g2 PA.g0 PB.g2 PB.g0,
    meF VA VB ah.h21 bh.h21 PA.g2 PA.g1 PB.g2 PB.g1,
    meF VA VB ah.h22 bh.h22 PA.g2 PA.g2 PB.g2 PB.g2,
    siAddK (siMul56K ah.h30 VB) (siMul56K PA.g3 PB.g0),
    siAddK (siMul56K ah.h31 VB) (siMul56K PA.g3 PB.g1),
    siAddK (siMul56K ah.h32 VB) (siMul56K PA.g3 PB.g2),
    siMul56K ah.h33 VB,
    meF VA VB ah.h40 bh.h40 PA.g4 PA.g0 PB.g4 PB.g0,
    meF VA VB ah.h41 bh.h41 PA.g4 PA.g1 PB.g4 PB.g1,
    meF VA VB ah.h42 bh.h42 PA.g4 PA.g2 PB.g4 PB.g2,
    siAddK (siMul56K ah.h43 VB) (siMul56K PA.g3 PB.g4),
    meF VA VB ah.h44 bh.h44 PA.g4 PA.g4 PB.g4 PB.g4,
    meF VA VB ah.h50 bh.h50 PA.g5 PA.g0 PB.g5 PB.g0,
    meF VA VB ah.h51 bh.h51 PA.g5 PA.g1 PB.g5 PB.g1,
    meF VA VB ah.h52 bh.h52 PA.g5 PA.g2 PB.g5 PB.g2,
    siAddK (siMul56K ah.h53 VB) (siMul56K PA.g3 PB.g5),
    meF VA VB ah.h54 bh.h54 PA.g5 PA.g4 PB.g5 PB.g4,
    meF VA VB ah.h55 bh.h55 PA.g5 PA.g5 PB.g5 PB.g5⟩⟩

/-- Shared Möbius-cancelled dihedral tail given prebuilt `den0 = 2 * sqrt(delta) * y_k` (`sm = 0, 1, 2`). -/
@[inline] def evalDihMobiusFromDen (box : SBox56) (den0 dxOpp : AJ) (sm : Nat) : Option AJ :=
  match sm % 4 with
  | 0 =>
      Option.casesOn (aInvPos box den0) none fun iD =>
      let (ivb, ipb) := aCalcVBPB box iD
      let (dvb, dpb) := aCalcVBPB box dxOpp
      let t := aMulWith (aNeg dxOpp) iD (siNegK dvb) (fgNeg dpb) ivb ipb
      let atn := aAtan box t
      some ⟨siAddK siPi2 atn.v, atn.g, atn.h⟩
  | 1 =>
      let num := aSub den0 dxOpp
      let den := aAdd den0 dxOpp
      Option.casesOn (aInvPos box den) none fun iD =>
      let (nvb, npb) := aCalcVBPB box num
      let (ivb, ipb) := aCalcVBPB box iD
      let u := aMulWith num iD nvb npb ivb ipb
      let atn := aAtan box u
      some ⟨siAddK siPi4 atn.v, atn.g, atn.h⟩
  | _ =>
      let num := aSub (aNeg dxOpp) den0
      let den := aSub den0 dxOpp
      Option.casesOn (aInvPos box den) none fun iD =>
      let (nvb, npb) := aCalcVBPB box num
      let (ivb, ipb) := aCalcVBPB box iD
      let u := aMulWith num iD nvb npb ivb ipb
      let atn := aAtan box u
      some ⟨siAddK (siAddK siPi2 siPi4) atn.v, atn.g, atn.h⟩

end Kepler.Nli.Engines.AnalyticBase56

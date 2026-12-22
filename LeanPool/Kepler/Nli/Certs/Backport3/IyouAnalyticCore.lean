/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Backport3.IyouAnalyticCore — Zero-Mathlib `AnalyticBase56` Evaluator & Checker
for `bank_TSKAJXYIYOUOBFsharpv2` (`hS1`, `hS4`, `hS2`, `hSlice`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.AnalyticBase56.Core`.
Zero `FlatCore`, zero `DagFoldBridge`, zero `LpExtCore`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.Core

@[expose] public section

namespace Kepler.Nli.Backport3.IyouAnalytic

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact (SBox56 SJet56 SI mkSBox56 sSlackOk56
  siAddK siSubK siNegK siDblK siMul56K siPackQR56K)
open Kepler.Nli.Engines.AnalyticBase56


/-! ## 1. Verified `2^56` Constants -/

/-- Fixed-point enclosure of the coefficient of the solid-angle term in the IYOU inequalities. -/
def siC1Iyou : SI := .pos 46427476589915645 46427479374424295
/-- Fixed-point enclosure of the coefficient of the weighted dihedral term in the IYOU
inequalities. -/
def siC2Iyou : SI := .pos 4663387595400033 4663388531215132
/-- Fixed-point enclosure of the square root of eight. -/
def siSqrt8Iyou : SI := .pos 203809653520824722 203809653520824723
/-- Fixed-point enclosure of four times π. -/
def si4PiIyou : SI := .pos 905502432259640355 905502432259640356
/-- Fixed-point enclosure of the dihedral coefficient times the radial-weight slope and π/2. -/
def siC2SlopePi2 : SI := .pos 14086984817837033 14086987644711880
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `si63_13`. -/
def si63At13 : SI := siPackQR56K ⟨63, 12⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `si25_13`. -/
def si25At13 : SI := siPackQR56K ⟨25, 12⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `si50_13`. -/
def si50At13 : SI := siPackQR56K ⟨50, 12⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `si1_12`. -/
def si1At12 : SI := siPackQR56K ⟨1, 11⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `si8`. -/
def si8 : SI := siPackQR56K ⟨8, 0⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `si16`. -/
def si16 : SI := siPackQR56K ⟨16, 0⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `si32`. -/
def si32 : SI := siPackQR56K ⟨32, 0⟩

/-! ## 2. Compact `AJ` Helpers -/

/-- Build the jet of a constant with zero first and second derivatives. -/
@[inline] def iyConst (v : SI) : AJ := ⟨v, fgZero, fhZero⟩

/-- Build a gradient whose only potentially nonzero component is the selected edge. -/
@[inline] def iyFgSet (i : Nat) (v : SI) : FG :=
  ⟨if i == 0 then v else .zero, if i == 1 then v else .zero, if i == 2 then v else .zero,
   if i == 3 then v else .zero, if i == 4 then v else .zero, if i == 5 then v else .zero⟩

/-- Build the jet of an edge coordinate with unit derivative in that coordinate. -/
@[inline] def iyCoord (i : Nat) (yi : SI) : AJ := ⟨yi, iyFgSet i siOne, fhZero⟩

/-- Add a constant enclosure to the value of a jet while retaining its derivatives. -/
@[inline] def iyAddC (A : AJ) (c : SI) : AJ := ⟨siAddK A.v c, A.g, A.h⟩

/-- Multiply analytic jets using inflated value and gradient enclosures over the working box. -/
@[inline] def iyMul (box : SBox56) (A B : AJ) : AJ :=
  let (va, pa) := aCalcVBPB box A
  let (vb, pb) := aCalcVBPB box B
  aMulWith A B va pa vb pb

/-- Multiply every component of the jet by four. -/
@[inline] def iyQuad (A : AJ) : AJ := aDbl (aDbl A)

/-- Evaluate the analytic jet of the first partial derivative of the tetrahedral discriminant. -/
@[inline] def iyDx1 (box : SBox56) (a1 a2 a3 a4 a5 a6 : AJ) : AJ :=
  let m := iyMul box
  let t1 := m a4 (aSub (aAdd (aAdd (aAdd (aSub a2 (aDbl a1)) a3) a5) a6) a4)
  aSub (aSub (aAdd (aAdd t1 (m a2 a5)) (m a3 a6)) (m a3 a5)) (m a2 a6)

/-- Evaluate the analytic jet of the fourth partial derivative of the tetrahedral discriminant. -/
@[inline] def iyDx4 (box : SBox56) (a1 a2 a3 a4 a5 a6 : AJ) : AJ :=
  let m := iyMul box
  let t1 := m a1 (aSub (aAdd (aAdd (aAdd (aSub a2 a1) a3) a5) a6) (aDbl a4))
  aSub (aSub (aAdd (aAdd t1 (m a2 a5)) (m a3 a6)) (m a2 a3)) (m a5 a6)

/-- Evaluate the jet of the triangular discriminant on three squared edge lengths. -/
@[inline] def iyUps (box : SBox56) (a b c : AJ) : AJ :=
  let m := iyMul box
  aSub (aSub (aSub (aDbl (aAdd (aAdd (m a b) (m a c)) (m b c))) (m a a)) (m b b)) (m c c)

/-- Evaluate the jet of the tetrahedral discriminant on the six squared edge lengths. -/
@[inline] def iyDelta (box : SBox56) (x1 x2 x3 x4 x5 x6 : AJ) : AJ :=
  let m := iyMul box
  let t1 := m (m x1 x4) (aSub (aAdd (aAdd (aAdd (aSub x2 x1) x3) x5) x6) x4)
  let t2 := m (m x2 x5) (aSub (aAdd (aAdd (aAdd (aSub x1 x2) x3) x4) x6) x5)
  let t3 := m (m x3 x6) (aSub (aAdd (aAdd (aAdd (aSub x1 x3) x2) x4) x5) x6)
  let s1 := m (m x2 x3) x4
  let s2 := m (m x1 x3) x5
  let s3 := m (m x1 x2) x6
  let s4 := m (m x4 x5) x6
  aSub (aSub (aSub (aSub (aAdd (aAdd t1 t2) t3) s1) s2) s3) s4

/-- Evaluate the jet of the affine Marchal edge weight. -/
@[inline] def iyLm (y : AJ) : AJ := iyAddC (aMulK (aNeg y) si25At13) si63At13

/-! ## 3. Exact Closed-Form Evaluators for All 4 `IyouSharpV2` Slots -/

/-- `target_hS1` (0 `sqrt`, 0 `atan`). -/
noncomputable def evalIyouHS1AJ (box : SBox56) : AJ :=
  let m := iyMul box
  let y1 := iyCoord 0 box.c.c0
  let y4 := iyCoord 3 box.c.c3
  let x1 := m y1 y1
  let x4 := m y4 y4
  let m16x1 := aSub (iyConst si16) x1
  let l4 := iyLm y4
  let dv := aMulK (m y4 (m m16x1 (aSub (aSub (iyConst si16) (aDbl x1)) x4))) si1At12
  let ds := aSub (aAdd (iyQuad (m y1 y4)) (iyQuad m16x1)) (aMulK y4 si32)
  let ddh := aSub (aDbl (m l4 m16x1)) (aMulK y4 si16)
  aSub (aSub (aMulK ds siC1Iyou) (aMulK ddh siC2Iyou)) dv

/-- `target_hS4` (1 `sqrt`, 0 `atan`). -/
noncomputable def evalIyouHS4AJ (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let m := iyMul box
    let y1 := iyConst siSqrt8Iyou
    let y4 := iyCoord 3 box.c.c3
    let x4 := m y4 y4
    let m16x4 := aSub (iyConst si16) x4
    Option.casesOn (aSqrt box s0 s1 s2 s3 (aSub (iyConst si8) x4)) none fun sq8 =>
    let l4 := iyLm y4
    let dv := aMulK (m y1 (m m16x4 (aSub (iyConst si8) (aDbl x4)))) si1At12
    let ds := aSub (aAdd (iyQuad (m y1 y4)) (iyQuad m16x4)) (aMulK y1 si32)
    let ddh := aSub (m l4 (aDbl (m y1 y4))) (aMulK y1 si16)
    let tail := aMulK (m m16x4 sq8) (siMul56K siC2Iyou si50At13)
    some (aSub (aAdd (aSub dv (aMulK ds siC1Iyou)) (aMulK ddh siC2Iyou)) tail)
  | _ => none

/-- `target_hSlice` (2 `sqrt`, 3 `atan`). -/
noncomputable def evalIyouHSliceAJ (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [s0, s1, s2, s3, s4, s5, s6, s7] =>
    let m := iyMul box
    let y1 := iyCoord 0 box.c.c0
    let y4 := iyCoord 3 box.c.c3
    let x1 := m y1 y1
    let x4 := m y4 y4
    let m16x1 := aSub (iyConst si16) x1
    let m16x4 := aSub (iyConst si16) x4
    let sqArg := aSub m16x1 x4
    Option.casesOn (aSqrt box s0 s1 s2 s3 sqArg) none fun sqR =>
    Option.casesOn (aSqrt box s4 s5 s6 s7 (m m16x1 m16x4)) none fun sq14 =>
    let y1y4 := m y1 y4
    let vol := aMulK (m y1y4 sqR) si1At12
    Option.casesOn (aInvPos box (aAdd (aDbl (m y4 sqR)) m16x1)) none fun i1 =>
    Option.casesOn (aInvPos box (aAdd (aDbl (m y1 sqR)) m16x4)) none fun i4 =>
    Option.casesOn (aInvPos box (aAdd (iyQuad sqR) sq14)) none fun i2 =>
    let dih1 := aSub (iyConst siPi2) (aDbl (aAtan box (m (aSub sqArg x4) i1)))
    let dih4 := aSub (iyConst siPi2) (aDbl (aAtan box (m (aSub sqArg x1) i4)))
    let dih2 := aSub (iyConst siPi2) (aDbl (aAtan box (m y1y4 i2)))
    let s := aSub (aAdd (aAdd (aDbl dih1) (aDbl dih4)) (aDbl (iyQuad dih2))) (iyConst si4PiIyou)
    let dh := aAdd (m (iyLm y4) dih4) (iyQuad dih2)
    some (aAdd (aSub vol (aMulK s siC1Iyou)) (aMulK dh siC2Iyou))
  | _ => none

/-- `target_hS2` (1 `sqrt`, 0 `atan`). -/
noncomputable def evalIyouHS2AJ (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [s0, s1, s2, s3] =>
    let m := iyMul box
    let y1 := iyCoord 0 box.c.c0; let y2 := iyCoord 1 box.c.c1; let y3 := iyCoord 2 box.c.c2
    let y4 := iyCoord 3 box.c.c3; let y5 := iyCoord 4 box.c.c4; let y6 := iyCoord 5 box.c.c5
    let x1 := m y1 y1; let x2 := m y2 y2; let x3 := m y3 y3
    let x4 := m y4 y4; let x5 := m y5 y5; let x6 := m y6 y6
    let delX := iyDelta box x1 x2 x3 x4 x5 x6
    Option.casesOn (aSqrt box s0 s1 s2 s3 delX) none fun sqD =>
    Option.casesOn (aInvPos box (iyUps box x1 x2 x6)) none fun iu126 =>
    Option.casesOn (aInvPos box (iyUps box x2 x3 x4)) none fun iu234 =>
    let t1 := aNeg (aDbl (m (m y1 y2) (m (iyDx1 box x3 x1 x2 x6 x4 x5) iu126)))
    let d4p := iyDx4 box x2 x3 x1 x5 x6 x4
    let d1p := iyDx1 box x2 x3 x1 x5 x6 x4
    let linp := aAdd (aSub (aAdd (aAdd (aSub x3 (aDbl x2)) x1) x6) (aDbl x5)) x4
    let num2 := aSub (aAdd (m d4p delX) (m x2 (m d4p d1p))) (aDbl (m x2 (m delX linp)))
    let t2 := aDbl (m num2 (m iu234 iu126))
    let t3 := aNeg (aDbl (m (m y3 y2) (m (iyDx1 box x1 x3 x2 x4 x6 x5) iu234)))
    let t4 := aNeg (aDbl (m (m y4 y2) (m (iyDx4 box x3 x4 x5 x6 x1 x2) iu234)))
    let t5 := aDbl (m y5 y2)
    let t6 := aNeg (aDbl (m (m y6 y2) (m (iyDx4 box x1 x6 x5 x4 x3 x2) iu126)))
    let twoC1 := iyConst (siDblK siC1Iyou)
    let w (y : AJ) := aSub twoC1 (aMulK (iyLm y) siC2Iyou)
    let comb :=
      aAdd (aAdd (aAdd (aAdd (aAdd (m twoC1 t1) (m (w y2) t2)) (m (w y3) t3))
                 (m (w y4) t4)) (m (w y5) t5)) (m (w y6) t6)
    let dv := aMulK (m y2 (iyDx1 box x2 x1 x3 x5 x4 x6)) si1At12
    some (aSub (aSub dv comb) (aMulK sqD siC2SlopePi2))
  | _ => none

/-! ## 4. `IyouSpec` & Minimal Pure-Kernel Cover Tree Checker -/

/-- Select one of the four analytic IYOU inequality statements. -/
inductive IyouSpec where
  | hS1 | hS4 | hSlice | hS2

/-- Evaluate the selected IYOU inequality with the supplied root witnesses and return its
interval jet. -/
noncomputable def IyouSpec.eval (sp : IyouSpec) (sqrts : List QR) (box : SBox56) : Option SJet56 :=
  match sp with
  | .hS1 => some (ajToSJet box (evalIyouHS1AJ box))
  | .hS4 => Option.map (ajToSJet box) (evalIyouHS4AJ sqrts box)
  | .hSlice => Option.map (ajToSJet box) (evalIyouHSliceAJ sqrts box)
  | .hS2 => Option.map (ajToSJet box) (evalIyouHS2AJ sqrts box)

/-- Certificate tree for the IYOU inequalities with square-root witnesses at the terminal boxes. -/
inductive IyouTree where
  | k2t (sqrts : List QR) : IyouTree
  | bisect (dim : Fin 6) (cut : QR) (l r : IyouTree) : IyouTree

/-- Check the subdivision and interval slack for the selected IYOU inequality. -/
noncomputable def checkIyouTree (sp : IyouSpec) : CBox6 → IyouTree → Bool
  | cur, .k2t sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval sqrts box with
         | some root => sSlackOk56 box root
         | none => false)
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkIyouTree sp (boxSplitLeft cur dim cut) l &&
      checkIyouTree sp (boxSplitRight cur dim cut) r

end Kepler.Nli.Backport3.IyouAnalytic

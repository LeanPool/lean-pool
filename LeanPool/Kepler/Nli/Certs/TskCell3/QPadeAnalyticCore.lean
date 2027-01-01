/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.TskCell3.QPadeAnalyticCore — Zero-Mathlib Pure-Rational Analytic `SJet56`
Engine for `qPadeCFTarget` (`QPade` 365L + 2 `monoPin`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `RestCompact.Analytic56Core` and `TskCell3.WkgXllCore`.
Reuses `AJ`/`FG`/`FH`/`mkDx*A`/`mkDeltaA`/`invUps3`/`mulAJ3_*`/`mulDxBy2Term`/`mkOppTermAJ`/`mulByYk`
with ZERO `sqrt`, ZERO `atan`, ZERO `sm` tags, and ZERO DAG interpretation.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Core
public import LeanPool.Kepler.Nli.Certs.TskCell3.WkgXllCore

@[expose] public section

namespace Kepler.Nli.TskCell3

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact (SBox56 SI siAddK siSubK siMul56K siDblK siPackQR56K
  boxPinFace sSlackOk56 sCheckMonoDir56 mkSBox56)
open Kepler.Nli.Engines.RestCompact


/-- Fixed-point interval used in exact bound arithmetic for upstream entry `qpCFive`. -/
noncomputable def qpCFive : SI := siPackQR56K ⟨5, 0⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `qpCTwelve`. -/
noncomputable def qpCTwelve : SI := siPackQR56K ⟨12, 0⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `qpC8_9`. -/
noncomputable def qpC8At9 : SI := siPackQR56K ⟨8, 8⟩
/-- Fixed-point interval used in exact bound arithmetic for upstream entry `qpC50_9`. -/
noncomputable def qpC50At9 : SI := siPackQR56K ⟨50, 8⟩

/-- Exact pure-rational analytic `SJet56` evaluator for `qPadeCFTarget`:
`alg(1) - gchi1 * ((8/9)*(y1*D/d5) + (50/9)*(y1*D*d5 / (5*d5^2 + 12*x1*D)))`.
ZERO `sqrt`, ZERO `atan`, reuses `Analytic56Core` combinators directly. -/
noncomputable def evalQPadeAJ (box : SBox56) : Option AJ :=
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
  let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
  let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
  let Y0 := ziInfA y0 w0; let Y1 := ziInfA y1 w1; let Y2 := ziInfA y2 w2
  let Y3 := ziInfA y3 w3; let Y4 := ziInfA y4 w4; let Y5 := ziInfA y5 w5
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
  let S := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
  let y10 := siDblK (siDblK (siMul56K Y1 Y0))
  let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
  let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1)); let y32 := siDblK (siDblK (siMul56K Y3 Y2))
  let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1)); let y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
  let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1)); let y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3)); let y54 := siDblK (siDblK (siMul56K Y5 Y4))
  let dx0 := mkDx0A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx1 := mkDx1A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx2 := mkDx2A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx3 := mkDx3A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx4 := mkDx4A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx5 := mkDx5A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let D := mkDeltaA y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    dx0.v dx1.v dx2.v dx3.v dx4.v dx5.v
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  -- `alg` for `axis = 1`, `cfgXll`:
  let (dx1_vb, dx1_pb) := aCalcVBPB box dx1
  let tVol := aMulK (mulByYk 1 Y1 y1 dx1 dx1_vb dx1_pb) aC1At12
  let tOpp := mkOppTermAJ cfgXll 1 4 y1 Y1 y4 Y4 aOne .zero
  let (dx2_vb, dx2_pb) := aCalcVBPB box dx2
  let (dx3_vb, dx3_pb) := aCalcVBPB box dx3
  let (dx0_vb, dx0_pb) := aCalcVBPB box dx0
  let (dx5_vb, dx5_pb) := aCalcVBPB box dx5
  let tA1 := mulDxBy2Term box cfgXll 1 0 y1 Y1 w1 y0 Y0 w0 aOne .zero dx2 dx2_vb dx2_pb
  let tA2 := mulDxBy2Term box cfgXll 1 5 y1 Y1 w1 y5 Y5 w5 aOne .zero dx3 dx3_vb dx3_pb
  let sumA := aAdd tA1 tA2
  let tB1 := mulDxBy2Term box cfgXll 1 2 y1 Y1 w1 y2 Y2 w2 aOne .zero dx0 dx0_vb dx0_pb
  let tB2 := mulDxBy2Term box cfgXll 1 3 y1 Y1 w1 y3 Y3 w3 aOne .zero dx5 dx5_vb dx5_pb
  let sumB := aAdd tB1 tB2
  let (sAvb, sApb) := aCalcVBPB box sumA
  Option.casesOn (invUps3 w0 w1 w5 y0 y1 y5 Y0 Y1 Y5 x0 x1 x5 X0 X1 X5) none fun (invA, ivbA, pA0, pA1, pA5) =>
  let fA := mulAJ3At015 sumA sAvb sApb invA ivbA pA0 pA1 pA5
  let (sBvb, sBpb) := aCalcVBPB box sumB
  Option.casesOn (invUps3 w1 w2 w3 y1 y2 y3 Y1 Y2 Y3 x1 x2 x3 X1 X2 X3) none fun (invB, ivbB, pB1, pB2, pB3) =>
  let fB := mulAJ3At123 sumB sBvb sBpb invB ivbB pB1 pB2 pB3
  let alg := aSub (aSub (aAdd tVol tOpp) (aDbl fA)) (aDbl fB)
  -- Padé `[3,2]` term: `gchi1 * ((8/9) * (y1*D/d5) + (50/9) * (y1*D*d5 / (5*d5^2 + 12*x1*D)))`
  let (d_vb, d_pb) := aCalcVBPB box D
  let (d4_vb, d4_pb) := aCalcVBPB box dx4
  let y1D := mulByYk 1 Y1 y1 D d_vb d_pb
  let (y1d_vb, y1d_pb) := aCalcVBPB box y1D
  let x1D := mulByYk 1 Y1 y1 y1D y1d_vb y1d_pb
  let d5sq := aMulWith dx4 dx4 d4_vb d4_pb d4_vb d4_pb
  let pDen := aAdd (aMulK d5sq qpCFive) (aMulK x1D qpCTwelve)
  Option.casesOn (aInvPos box dx4) none fun invD5 =>
  Option.casesOn (aInvPos box pDen) none fun invPDen =>
  let (i5_vb, i5_pb) := aCalcVBPB box invD5
  let (ip_vb, ip_pb) := aCalcVBPB box invPDen
  let y1Dd5 := aMulWith y1D dx4 y1d_vb y1d_pb d4_vb d4_pb
  let (yd_vb, yd_pb) := aCalcVBPB box y1Dd5
  let p1 := aMulK (aMulWith y1D invD5 y1d_vb y1d_pb i5_vb i5_pb) qpC8At9
  let p2 := aMulK (aMulWith y1Dd5 invPDen yd_vb yd_pb ip_vb ip_pb) qpC50At9
  some (aSub alg (aMulK (aAdd p1 p2) aGchi1))

/-- Compact zero-Mathlib tree checker for `QPade` (`k2t`, `bisect`, `monoPin`). -/
noncomputable def checkQPadeTree : CBox6 → RestTree → Bool
  | cur, .k2t _ _ =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match evalQPadeAJ box with
         | some A => sSlackOk56 box (ajToSJet box A)
         | none => false)
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkQPadeTree (boxSplitLeft cur dim cut) l &&
      checkQPadeTree (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi _ _ child =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match evalQPadeAJ box with
         | some A =>
             if sCheckMonoDir56 box (ajToSJet box A) dim toHi then
               checkQPadeTree (boxPinFace cur dim toHi) child
             else false
         | none => false)
  | _, _ => false

theorem checkQPadeTree_bisect_eq {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : RestTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkQPadeTree bL l = true)
    (hr : checkQPadeTree bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkQPadeTree cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkQPadeTree, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkQPadeTree_monoPin_eq {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : RestTree}
    (bC : CBox6)
    (hstep : (Bool.casesOn (boxValidB cur.lo cur.hi) false
      (let box := mkSBox56 cur
       match evalQPadeAJ box with
       | some A => sCheckMonoDir56 box (ajToSJet box A) dim toHi
       | none => false)) = true)
    (hch : checkQPadeTree bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkQPadeTree cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkQPadeTree
  cases hv : boxValidB cur.lo cur.hi <;> simp only [hv] at hstep ⊢
  · cases hstep
  · cases he : evalQPadeAJ (mkSBox56 cur) <;> simp only [he] at hstep ⊢
    · cases hstep
    · rw [ite_eq_left hstep]; exact hch

end Kepler.Nli.TskCell3

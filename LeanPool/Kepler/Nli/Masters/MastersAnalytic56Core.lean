/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Masters.MastersAnalytic56Core — Zero-Mathlib Analytic `SJet56` Engine
for `RM3b` & `RM5` (`deltaPos`, `deriv`, `gamma4`, plus `O(1)` `.corner .rad2Gt2`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `RestCompact.Analytic56Core`.
Replaces `RestDagFast` (`checkLpTreeFlat56`) with exact closed-form `2^56` `SJet56`
evaluation plus `CornerGuardCore.checkCornerGuardB .rad2Gt2` (eliminating all 166
`rad2Gt2` `SJet56` leaves across `RM3b` & `RM5`!).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Core

@[expose] public section

namespace Kepler.Nli.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact (SBox56 SI siAddK siMul56K siDblK
  sSlackOk56 sCheckQuadCert56 sCheckDualChol56 mkSBox56)
open Kepler.Nli.Engines.RestCompact


/-- Closed-form analytic `AJ` for `deltaXY`. -/
noncomputable def evalDeltaPosAJ (box : SBox56) : AJ :=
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
  let dx0v := mkDxV x3 x2 x4 x0 x5 x1 S; let dx1v := mkDxV x4 x0 x5 x1 x3 x2 S
  let dx2v := mkDxV x5 x0 x4 x2 x3 x1 S; let dx3v := mkDxV x0 x1 x2 x3 x4 x5 S
  let dx4v := mkDxV x1 x2 x0 x4 x5 x3 S; let dx5v := mkDxV x2 x0 x1 x5 x3 x4 S
  mkDeltaA y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    dx0v dx1v dx2v dx3v dx4v dx5v
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54

/-- Select one of the real-valued master score or geometry inequalities for interval evaluation. -/
inductive MastersAnalyticSpec where
  | rad2Gt2
  | deltaPos
  | deriv (axis : Fin 6) (cfg : RestFormulaCfg)
  | gamma4 (cfg : RestFormulaCfg)

/-- Evaluate the selected master formula as a fixed-point interval jet. -/
noncomputable def MastersAnalyticSpec.eval (sp : MastersAnalyticSpec) (tags : Nat) (sqrts : List QR) (box : SBox56) :
    Option AJ :=
  match sp with
  | .rad2Gt2 => none
  | .deltaPos => some (evalDeltaPosAJ box)
  | .deriv axis cfg => evalRestDerivAJ axis cfg tags sqrts box
  | .gamma4 cfg => evalRestGamma4AJ cfg tags sqrts box

/-- Verify a terminal master inequality using the prescribed interval evaluator. -/
noncomputable def checkMastersLeaf (sp : MastersAnalyticSpec) (cur : CBox6) : RestTree → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some A => sSlackOk56 box (ajToSJet box A)
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some A => sCheckQuadCert56 box (ajToSJet box A)
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some A => sCheckDualChol56 box (ajToSJet box A) lam
         | none => false)
  | _ => false

/-- Replay the master interval certificate, selecting a formula at each leaf. -/
noncomputable def checkMastersTree (specs : List MastersAnalyticSpec) : CBox6 → RestTree → Bool
  | cur, .k2t tags sqrts =>
      match specs[0]? with
      | some sp => checkMastersLeaf sp cur (.k2t tags sqrts)
      | none => false
  | cur, .quad tags sqrts =>
      match specs[0]? with
      | some sp => checkMastersLeaf sp cur (.quad tags sqrts)
      | none => false
  | cur, .dualChol tags sqrts lam =>
      match specs[0]? with
      | some sp => checkMastersLeaf sp cur (.dualChol tags sqrts lam)
      | none => false
  | cur, .corner .rad2Gt2 =>
      boxValidB cur.lo cur.hi && checkCornerGuardB .rad2Gt2 cur
  | cur, .disj idx leaf =>
      match specs[idx]? with
      | some sp => checkMastersLeaf sp cur leaf
      | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkMastersTree specs (boxSplitLeft cur dim cut) l &&
      checkMastersTree specs (boxSplitRight cur dim cut) r
  | _, _ => false

theorem checkMastersTree_bisect_eq {specs : List MastersAnalyticSpec}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : RestTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkMastersTree specs bL l = true)
    (hr : checkMastersTree specs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkMastersTree specs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkMastersTree, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

end Kepler.Nli.Masters

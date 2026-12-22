/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSoundGeom
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSound

/-!
# Analytic Lp Sound

Kepler.Nli.Engines.LpCompact.AnalyticLpSound — Complete Mathlib Soundness for
`AnalyticLpCore` (`checkLpTreeAnalytic_sound` & all 7 drop-in `*_pos_of_analytic` bridges).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ qrToQ_def
  deltaXY dXPartY dXPartY_eq_dX4_0 dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5 dihYPerm)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators


/-! ## 0. `mkTwoEulerAAJ` & Möbius-Cancelled Dihedral Soundness -/

private theorem siMem_eq_r {s : SI} {a b : ℝ} (h : siMem s a) (he : b = a) : siMem s b := he ▸ h

theorem mkTwoEulerAAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
    let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
    let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
    let Y3 := ziInfL y3 w3; let Y4 := ziInfL y4 w4; let Y5 := ziInfL y5 w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    AEncl b (fun x => twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
      (mkTwoEulerAAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5) := by
  intro box y0 y1 y2 y3 y4 y5 w0 w1 w2 w3 w4 w5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5
  have hb : SBoxOk box b := mkSBox56_ok hv
  set fEA : (Fin 6 → ℝ) → ℝ := fun x => twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  have hcd : ∀ x, ContDiffAt ℝ 2 fEA x := fun x => by unfold fEA twoEulerAY; fun_prop
  have hp1 : ∀ i x, partial1 i fEA x = match i.val with
    | 0 => 2 * (x 1 * x 2) + (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) + 2 * (x 0 * (x 1 + x 2))
    | 1 => 2 * (x 0 * x 2) + (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) + 2 * (x 1 * (x 0 + x 2))
    | 2 => 2 * (x 0 * x 1) + (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) + 2 * (x 2 * (x 0 + x 1))
    | 3 => -(2 * (x 0 * x 3))
    | 4 => -(2 * (x 1 * x 4))
    | _ => -(2 * (x 2 * x 5)) := fun i x => by
    have f := fun m : Fin 6 => (hasFDerivAt_coord6 m x).mul (hasFDerivAt_coord6 m x)
    have c := hasFDerivAt_coord6
    have hd : HasFDerivAt (fun y : Fin 6 → ℝ =>
        2 * (y 0 * (y 1 * y 2)) +
        ((y 0 * (y 1 * y 1 + y 2 * y 2 - y 3 * y 3) +
          y 1 * (y 0 * y 0 + y 2 * y 2 - y 4 * y 4)) +
         y 2 * (y 0 * y 0 + y 1 * y 1 - y 5 * y 5))) _ x :=
      (((c 0 x).mul ((c 1 x).mul (c 2 x))).const_mul 2).add
        (((((c 0 x).mul (((f 1).add (f 2)).sub (f 3))).add
          ((c 1 x).mul (((f 0).add (f 2)).sub (f 4))))).add
          ((c 2 x).mul (((f 0).add (f 1)).sub (f 5))))
    have hfeq : fEA = fun y : Fin 6 → ℝ =>
        2 * (y 0 * (y 1 * y 2)) +
        ((y 0 * (y 1 * y 1 + y 2 * y 2 - y 3 * y 3) +
          y 1 * (y 0 * y 0 + y 2 * y 2 - y 4 * y 4)) +
         y 2 * (y 0 * y 0 + y 1 * y 1 - y 5 * y 5)) := by funext y; unfold fEA twoEulerAY; ring
    unfold partial1; rw [hfeq, hd.fderiv]
    fin_cases i <;> simp [coord] <;> ring
  have hp2 : ∀ j i x, partial2 j i fEA x = match i.val, j.val with
    | 0, 0 => 2 * (x 1 + x 2)
    | 1, 0 | 0, 1 | 2, 0 | 0, 2 | 2, 1 | 1, 2 => 2 * (x 0 + x 1 + x 2)
    | 1, 1 => 2 * (x 0 + x 2)
    | 2, 2 => 2 * (x 0 + x 1)
    | 3, 0 | 0, 3 => -(2 * x 3)
    | 3, 3 => -(2 * x 0)
    | 4, 1 | 1, 4 => -(2 * x 4)
    | 4, 4 => -(2 * x 1)
    | 5, 2 | 2, 5 => -(2 * x 5)
    | 5, 5 => -(2 * x 2)
    | _, _ => 0 := fun j i x => by
    have f := fun m : Fin 6 => (hasFDerivAt_coord6 m x).mul (hasFDerivAt_coord6 m x)
    have c := hasFDerivAt_coord6
    unfold partial2; rw [show (fun y => partial1 i fEA y) = _ from funext (hp1 i)]
    fin_cases i
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 2 * (y 1 * y 2) + (y 1 * y 1 + y 2 * y 2 - y 3 * y
      3) + 2 * (y 0 * (y 1 + y 2))) _ x :=
        ((((c 1 x).mul (c 2 x)).const_mul 2).add (((f 1).add (f 2)).sub (f 3))).add (((c 0 x).mul
          ((c 1 x).add (c 2 x))).const_mul 2)
      change (fderiv ℝ (fun y : Fin 6 → ℝ => 2 * (y 1 * y 2) + (y 1 * y 1 + y 2 * y 2 - y 3 * y 3) +
        2 * (y 0 * (y 1 + y 2))) x) _ = _
      rw [hd.fderiv]; fin_cases j <;> simp [coord] <;> ring
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 2 * (y 0 * y 2) + (y 0 * y 0 + y 2 * y 2 - y 4 * y
      4) + 2 * (y 1 * (y 0 + y 2))) _ x :=
        ((((c 0 x).mul (c 2 x)).const_mul 2).add (((f 0).add (f 2)).sub (f 4))).add (((c 1 x).mul
          ((c 0 x).add (c 2 x))).const_mul 2)
      change (fderiv ℝ (fun y : Fin 6 → ℝ => 2 * (y 0 * y 2) + (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) +
        2 * (y 1 * (y 0 + y 2))) x) _ = _
      rw [hd.fderiv]; fin_cases j <;> simp [coord] <;> ring
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 2 * (y 0 * y 1) + (y 0 * y 0 + y 1 * y 1 - y 5 * y
      5) + 2 * (y 2 * (y 0 + y 1))) _ x :=
        ((((c 0 x).mul (c 1 x)).const_mul 2).add (((f 0).add (f 1)).sub (f 5))).add (((c 2 x).mul
          ((c 0 x).add (c 1 x))).const_mul 2)
      change (fderiv ℝ (fun y : Fin 6 → ℝ => 2 * (y 0 * y 1) + (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) +
        2 * (y 2 * (y 0 + y 1))) x) _ = _
      rw [hd.fderiv]; fin_cases j <;> simp [coord] <;> ring
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => -(2 * (y 0 * y 3))) _ x := (((c 0 x).mul (c 3
      x)).const_mul 2).neg
      change (fderiv ℝ (fun y : Fin 6 → ℝ => -(2 * (y 0 * y 3))) x) _ = _
      rw [hd.fderiv]; fin_cases j <;> simp [coord]
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => -(2 * (y 1 * y 4))) _ x := (((c 1 x).mul (c 4
      x)).const_mul 2).neg
      change (fderiv ℝ (fun y : Fin 6 → ℝ => -(2 * (y 1 * y 4))) x) _ = _
      rw [hd.fderiv]; fin_cases j <;> simp [coord]
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => -(2 * (y 2 * y 5))) _ x := (((c 2 x).mul (c 5
      x)).const_mul 2).neg
      change (fderiv ℝ (fun y : Fin 6 → ℝ => -(2 * (y 2 * y 5))) x) _ = _
      rw [hd.fderiv]; fin_cases j <;> simp [coord]
  have hyc : ∀ k : Fin 6, siMem (box.c.get k) (boxMidV2 b k) := hb.c_mem
  have hxc : ∀ k : Fin 6, siMem (siMul56K (box.c.get k) (box.c.get k)) (boxMidV2 b k * boxMidV2 b k)
    :=
    fun k => siMem_mul56K (hyc k) (hyc k)
  refine ⟨hv, fun x _ => hcd x, ?_, ?_, ?_⟩
  · unfold fEA twoEulerAY
    have h := siMem_addK (siMem_dblK (siMem_mul56K (hyc 0) (siMem_mul56K (hyc 1) (hyc 2))))
      (siMem_addK (siMem_addK (siMem_mul56K (hyc 0) (siMem_subK (siMem_addK (hxc 1) (hxc 2)) (hxc
        3)))
                              (siMem_mul56K (hyc 1) (siMem_subK (siMem_addK (hxc 0) (hxc 2)) (hxc
                                4))))
                  (siMem_mul56K (hyc 2) (siMem_subK (siMem_addK (hxc 0) (hxc 1)) (hxc 5))))
    have heq : 2 * boxMidV2 b 0 * boxMidV2 b 1 * boxMidV2 b 2 +
        boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 3 *
          boxMidV2 b 3) +
        boxMidV2 b 1 * (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 4 *
          boxMidV2 b 4) +
        boxMidV2 b 2 * (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 - boxMidV2 b 5 *
          boxMidV2 b 5) =
        boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 2) + boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 2)
          +
        (boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 3 *
          boxMidV2 b 3) +
         boxMidV2 b 1 * (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 4 *
           boxMidV2 b 4) +
         boxMidV2 b 2 * (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 - boxMidV2 b 5 *
           boxMidV2 b 5)) := by ring
    have h_eq : boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 2) * 2 +
        (boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 3 *
          boxMidV2 b 3) +
         boxMidV2 b 1 * (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 4 *
           boxMidV2 b 4) +
         boxMidV2 b 2 * (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 - boxMidV2 b 5 *
           boxMidV2 b 5)) =
        boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 2) + boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 2)
          +
        (boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 3 *
          boxMidV2 b 3) +
         boxMidV2 b 1 * (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 4 *
           boxMidV2 b 4) +
         boxMidV2 b 2 * (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 - boxMidV2 b 5 *
           boxMidV2 b 5)) := by ring
    exact h_eq ▸ h
  · intro i; rw [hp1 i]
    have hg0 := siMem_addK (siMem_addK (siMem_dblK (siMem_mul56K (hyc 1) (hyc 2))) (siMem_subK
      (siMem_addK (hxc 1) (hxc 2)) (hxc 3))) (siMem_dblK (siMem_mul56K (hyc 0) (siMem_addK (hyc 1)
      (hyc 2))))
    have hg1 := siMem_addK (siMem_addK (siMem_dblK (siMem_mul56K (hyc 0) (hyc 2))) (siMem_subK
      (siMem_addK (hxc 0) (hxc 2)) (hxc 4))) (siMem_dblK (siMem_mul56K (hyc 1) (siMem_addK (hyc 0)
      (hyc 2))))
    have hg2 := siMem_addK (siMem_addK (siMem_dblK (siMem_mul56K (hyc 0) (hyc 1))) (siMem_subK
      (siMem_addK (hxc 0) (hxc 1)) (hxc 5))) (siMem_dblK (siMem_mul56K (hyc 2) (siMem_addK (hyc 0)
      (hyc 1))))
    have hg3 := siMem_negK (siMem_dblK (siMem_mul56K (hyc 0) (hyc 3)))
    have hg4 := siMem_negK (siMem_dblK (siMem_mul56K (hyc 1) (hyc 4)))
    have hg5 := siMem_negK (siMem_dblK (siMem_mul56K (hyc 2) (hyc 5)))
    fin_cases i
    · exact siMem_eq_r hg0 (by simp; ring)
    · exact siMem_eq_r hg1 (by simp; ring)
    · exact siMem_eq_r hg2 (by simp; ring)
    · exact siMem_eq_r hg3 (by simp; ring)
    · exact siMem_eq_r hg4 (by simp; ring)
    · exact siMem_eq_r hg5 (by simp; ring)
  · intro i j ξ hξ; rw [hp2 j i ξ]
    have hY : ∀ k : Fin 6, siMem (ziInfL (box.c.get k) (box.w.get k)) (ξ k) :=
      fun k => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hξ k)
    match i, j with
    | 0, 0 =>
      exact siMem_eq_r (siMem_dblK (siMem_addK (hY 1) (hY 2))) (by simp; ring)
    | 1, 1 =>
      exact siMem_eq_r (siMem_dblK (siMem_addK (hY 0) (hY 2))) (by simp; ring)
    | 2, 2 =>
      exact siMem_eq_r (siMem_dblK (siMem_addK (hY 0) (hY 1))) (by simp; ring)
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 =>
      exact siMem_eq_r (siMem_dblK (siMem_addK (siMem_addK (hY 0) (hY 1)) (hY 2))) (by simp; ring)
    | 3, 3 =>
      exact siMem_eq_r (siMem_negK (siMem_dblK (hY 0))) (by simp; ring)
    | 4, 4 =>
      exact siMem_eq_r (siMem_negK (siMem_dblK (hY 1))) (by simp; ring)
    | 5, 5 =>
      exact siMem_eq_r (siMem_negK (siMem_dblK (hY 2))) (by simp; ring)
    | 0, 3 | 3, 0 =>
      exact siMem_eq_r (siMem_negK (siMem_dblK (hY 3))) (by simp; ring)
    | 1, 4 | 4, 1 =>
      exact siMem_eq_r (siMem_negK (siMem_dblK (hY 4))) (by simp; ring)
    | 2, 5 | 5, 2 =>
      exact siMem_eq_r (siMem_negK (siMem_dblK (hY 5))) (by simp; ring)
    | 0, 4 | 0, 5 | 1, 3 | 1, 5 | 2, 3 | 2, 4 | 3, 1 | 3, 2 | 3, 4 | 3, 5
    | 4, 0 | 4, 2 | 4, 3 | 4, 5 | 5, 0 | 5, 1 | 5, 3 | 5, 4 => exact siMem_zero


/-! ## 4. Möbius-Cancelled Dihedral Soundness (`evalDihMobiusL_encl`) -/

theorem evalDihMobiusL_encl {b : CBox6} (k : Fin 3)
    (hpos : ∀ x, boxMemV2 b x → 0 < x ⟨k.val, by omega⟩)
    (hdel : ∀ x, boxMemV2 b x → 0 < deltaXY x)
    {sD dxOpp : AJ} {sDV : SI} {sDP : AFG} {sm : Nat} {R : AJ}
    (hsD : AEncl b (fun x => Real.sqrt (deltaXY x)) sD)
    (_hsDV : ∀ x, boxMemV2 b x → siMem sDV (Real.sqrt (deltaXY x)))
    (hsDP : ∀ i x, boxMemV2 b x → siMem (afgGet sDP i) (partial1 i (fun y => Real.sqrt (deltaXY y))
      x))
    (hdx : AEncl b (dXPartY (k.val + 3)) dxOpp)
    (hres : evalDihMobiusL (mkSBox56 b) k.val ((mkSBox56 b).c.get ⟨k.val, by omega⟩)
      (ziInfL ((mkSBox56 b).c.get ⟨k.val, by omega⟩) ((mkSBox56 b).w.get ⟨k.val, by omega⟩))
      sD sDV sDP dxOpp sm = some R) :
    AEncl b (fun x => dihYPerm k.val x) R := by
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hsD.valid
  set kf : Fin 6 := ⟨k.val, by omega⟩
  have hden0 : AEncl b (fun x => (Real.sqrt (deltaXY x) + Real.sqrt (deltaXY x)) * x kf)
      (aMulByLin1 (aDblL sD) (siDblK sDV)
        ⟨siDblK sDP.g0, siDblK sDP.g1, siDblK sDP.g2, siDblK sDP.g3, siDblK sDP.g4, siDblK sDP.g5⟩
        kf.val (box.c.get kf) lOne (ziInfL (box.c.get kf) (box.w.get kf))) := by
    have h := aMulByLin1_encl kf (aDblL_encl hsD) (VA := siDblK sDV)
      (PA := ⟨siDblK sDP.g0, siDblK sDP.g1, siDblK sDP.g2, siDblK sDP.g3, siDblK sDP.g4, siDblK
        sDP.g5⟩) (c0 := 0) (c1 := 1)
      (fun i x hx => by
        rw [partial1_add ((hsD.diff2 x hx).of_le (by norm_num)) ((hsD.diff2 x hx).of_le (by
          norm_num)) i]
        match i with
        | 0 => exact siMem_dblK (hsDP 0 x hx)
        | 1 => exact siMem_dblK (hsDP 1 x hx)
        | 2 => exact siMem_dblK (hsDP 2 x hx)
        | 3 => exact siMem_dblK (hsDP 3 x hx)
        | 4 => exact siMem_dblK (hsDP 4 x hx)
        | 5 => exact siMem_dblK (hsDP 5 x hx))
      (by simpa [zero_add, one_mul] using hb.c_mem kf) lOne_mem
      (fun x hx => by simpa [zero_add, one_mul] using siMem_ziInfL (hb.c_mem kf) (sBoxOk_delta_bound
        hb hx kf))
    have hfeq : (fun x => (Real.sqrt (deltaXY x) + Real.sqrt (deltaXY x)) * (0 + 1 * x kf)) =
        fun x => (Real.sqrt (deltaXY x) + Real.sqrt (deltaXY x)) * x kf := by funext x; ring
    rwa [hfeq] at h
  have hdx' : AEncl b
      (dXPartY (match kf.val with
        | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2)) dxOpp := by
    fin_cases k <;> (dsimp only [kf]; exact hdx)
  exact AEncl.ofBase (AnalyticBase56.evalDihMobiusFromDen_dihYPerm_encl kf hpos hdel hden0.toBase
    hdx'.toBase hres)

/-! ## 1. Evaluator Soundness (`CosElim`, `RhazimCos0`, `SolTan0`, `EulerTaum0`) -/

private theorem unpackSqrt8_some {sq : List QR} {u0 u1 u2 u3 v0 v1 v2 v3 : QR}
    (h : unpackSqrt8 sq = some (u0, u1, u2, u3, v0, v1, v2, v3)) :
    sq = [u0, u1, u2, u3, v0, v1, v2, v3] := by
  unfold unpackSqrt8 at h
  match sq with
  | [a0, a1, a2, a3, b0, b1, b2, b3] => simp only [Option.some.injEq, Prod.mk.injEq] at h; simp_all
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h

theorem evalCosElimAJ_encl (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR)
    (remQ : QR) (sq : List QR) {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalCosElimAJ dihSlot negSign Lc0 Ly remQ sq (mkSBox56 b) = some R) :
    AEncl b (cosElimTarget dihSlot negSign (OxCompact.qrToQ Lc0 : ℝ)
      (fun i => (OxCompact.qrToQ (Ly i) : ℝ)) (OxCompact.qrToQ remQ : ℝ)) R := by
  unfold evalCosElimAJ at hok; dsimp only at hok
  obtain ⟨⟨u0, u1, u2, u3, v0, v1, v2, v3⟩, _, hok⟩ := opt_some_lp hok
  set bp := permCBox (cosEquiv dihSlot) b
  set pb := mkSBox56 bp
  have hvp : boxValidB bp.lo bp.hi = true := boxValidB_permCBox (cosEquiv dihSlot) hv
  have hpb_eq : permCosBox dihSlot (mkSBox56 b) = pb := (mkSBox56_permCBox_cos dihSlot b).symm
  rw [hpb_eq] at hok
  obtain ⟨⟨s1, sv1, p10, p11, p15⟩, hs1, hok⟩ := opt_some_lp hok
  obtain ⟨⟨s2, sv2, p20, p22, p24⟩, hs2, hok⟩ := opt_some_lp hok
  injection hok with hR; subst hR
  dsimp only at hs1 hs2
  have hS1 := sqrtUps3_encl (b := bp) 0 1 5 (by decide) (by decide) (by decide) u0 u1 u2 u3 hvp hs1
  have hS2 := sqrtUps3_encl (b := bp) 0 2 4 (by decide) (by decide) (by decide) v0 v1 v2 v3 hvp hs2
  have hsu := mulSu126_135_encl hvp hS1.2.1 hS2.2.1 hS1.2.2.1 hS2.2.2.1
    ⟨hS1.2.2.2.1, hS1.2.2.2.2.1, hS1.2.2.2.2.2.1⟩
    ⟨hS2.2.2.2.1, hS2.2.2.2.2.1, hS2.2.2.2.2.2.1⟩
    hS1.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.1
    hS1.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.1
    hS2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.1
    hS1.2.2.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.2.2
    hS2.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.2
  have hcb := evalNegSin11Lin_encl (b := bp) negSign Lc0 (permCosVec dihSlot Ly) remQ hvp
  have hprod := aMulWithNo3_encl hcb.1 hsu.1 hcb.2.1 hcb.2.2 hsu.2.1 hsu.2.2.1 hsu.2.2.2.1
    hsu.2.2.2.2
  have hd4 := mkD4AJ_encl (b := bp) hvp
  have hfeq : (fun x =>
      let px := fun k => x (cosEquiv dihSlot k)
      let L := (OxCompact.qrToQ Lc0 : ℝ) + ∑ k : Fin 6, px k * (OxCompact.qrToQ (permCosVec dihSlot
        Ly k) : ℝ)
      let cb := if negSign then negSinPoly11 (L - Real.pi / 2) + (OxCompact.qrToQ remQ : ℝ)
                else negSinPoly11 (L - Real.pi / 2) - (OxCompact.qrToQ remQ : ℝ)
      let su := Real.sqrt (upsX (px 0 * px 0) (px 1 * px 1) (px 5 * px 5)) * Real.sqrt (upsX (px 0 *
        px 0) (px 2 * px 2) (px 4 * px 4))
      let d4 := dXPartY 3 px
      if negSign then d4 - cb * su else cb * su - d4) =
      cosElimTarget dihSlot negSign (OxCompact.qrToQ Lc0 : ℝ)
        (fun i => (OxCompact.qrToQ (Ly i) : ℝ)) (OxCompact.qrToQ remQ : ℝ) := by
    funext x
    have hsum : (∑ k : Fin 6, x (cosEquiv dihSlot k) * (OxCompact.qrToQ (permCosVec dihSlot Ly k) :
      ℝ)) =
        ∑ k : Fin 6, x k * (OxCompact.qrToQ (Ly k) : ℝ) := by
      rw [Fin.sum_univ_six, Fin.sum_univ_six]
      fin_cases dihSlot <;> simp [cosEquiv, permCosVec] <;> ring
    unfold cosElimTarget
    fin_cases dihSlot <;> (dsimp only; rw [hsum]; simp [cosEquiv, ← dXPartY_eq_dX4_3])
  cases negSign
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    have hu := aEncl_unpermCos dihSlot hv (aSubL_encl hprod hd4)
    rw [← hfeq]; exact hu
  · dsimp only [↓reduceIte]
    have hu := aEncl_unpermCos dihSlot hv (aSubL_encl hd4 hprod)
    rw [← hfeq]; exact hu

theorem evalRhazimCos0AJ_encl (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR) (sq : List QR)
    {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalRhazimCos0AJ Lc0 Ly remQ sq (mkSBox56 b) = some R) :
    AEncl b (rhazimCosTarget 0 false (OxCompact.qrToQ Lc0 : ℝ)
      (fun i => (OxCompact.qrToQ (Ly i) : ℝ)) (OxCompact.qrToQ remQ : ℝ)) R := by
  unfold evalRhazimCos0AJ at hok; dsimp only at hok
  obtain ⟨⟨u0, u1, u2, u3, v0, v1, v2, v3⟩, _, hok⟩ := opt_some_lp hok
  obtain ⟨⟨s1, sv1, p10, p11, p15⟩, hs1, hok⟩ := opt_some_lp hok
  obtain ⟨⟨s2, sv2, p20, p22, p24⟩, hs2, hok⟩ := opt_some_lp hok
  obtain ⟨⟨cb, cbV, cbP⟩, hcb_ok, hok⟩ := opt_some_lp hok
  injection hok with hR; subst hR
  dsimp only at hs1 hs2
  have hS1 := sqrtUps3_encl (b := b) 0 1 5 (by decide) (by decide) (by decide) u0 u1 u2 u3 hv hs1
  have hS2 := sqrtUps3_encl (b := b) 0 2 4 (by decide) (by decide) (by decide) v0 v1 v2 v3 hv hs2
  have hsu := mulSu126_135_encl hv hS1.2.1 hS2.2.1 hS1.2.2.1 hS2.2.2.1
    ⟨hS1.2.2.2.1, hS1.2.2.2.2.1, hS1.2.2.2.2.2.1⟩
    ⟨hS2.2.2.2.1, hS2.2.2.2.2.1, hS2.2.2.2.2.2.1⟩
    hS1.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.1
    hS1.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.1
    hS2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.1
    hS1.2.2.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.2.2
    hS2.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.2
  have hcb := evalNegSin11Rhazim0_encl Lc0 Ly remQ hv hcb_ok
  have hprod := aMulWithNo3_encl hcb.1 hsu.1 hcb.2.1 hcb.2.2 hsu.2.1 hsu.2.2.1 hsu.2.2.2.1
    hsu.2.2.2.2
  have hd4 := mkD4AJ_encl (b := b) hv
  have hres := aSubL_encl hprod hd4
  have hfeq : (fun x =>
      (negSinPoly11 (((OxCompact.qrToQ Lc0 : ℝ) + ∑ k : Fin 6, x k * (OxCompact.qrToQ (Ly k) : ℝ)) *
        (rho (x 0))⁻¹ - Real.pi / 2) - (OxCompact.qrToQ remQ : ℝ)) *
      (Real.sqrt (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) * Real.sqrt (upsX (x 0 * x 0) (x 2 * x
        2) (x 4 * x 4))) - dXPartY 3 x) =
      rhazimCosTarget 0 false (OxCompact.qrToQ Lc0 : ℝ)
        (fun i => (OxCompact.qrToQ (Ly i) : ℝ)) (OxCompact.qrToQ remQ : ℝ) := by
    funext x; simp [rhazimCosTarget, dXPartY_eq_dX4_3]
  simpa [hfeq] using hres

theorem evalSolTan0AJ_encl (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR) (sq : List QR)
    {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalSolTan0AJ uc0 uy remQ sq (mkSBox56 b) = some R) :
    AEncl b (solTanTarget false false (OxCompact.qrToQ uc0 : ℝ)
      (fun i => (OxCompact.qrToQ (uy i) : ℝ)) (OxCompact.qrToQ remQ : ℝ)) R := by
  unfold evalSolTan0AJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    obtain ⟨sD, hsD_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    have hD := mkDeltaAJ_encl hv
    obtain ⟨_, hsD⟩ := aSqrtL_encl hD hsD_ok
    have hea := mkTwoEulerAAJ_encl hv
    have hcs := evalCosSinLin_encl uc0 uy remQ hv
    have ht1 := aMulWithL_encl hsD hcs.1.1 (fun x hx => (aCalcVBPBL_mem hsD hx).1)
      (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i) hcs.1.2.1 hcs.1.2.2
    have ht2 := aMulWithL_encl hea hcs.2.1 (fun x hx => (aCalcVBPBL_mem hea hx).1)
      (fun i x hx => (aCalcVBPBL_mem hea hx).2 i) hcs.2.2.1 hcs.2.2.2
    have hres := aSubL_encl ht1 ht2
    have hfeq : (fun x => Real.sqrt (deltaXY x) * (cosPoly10 ((OxCompact.qrToQ uc0 : ℝ) + ∑ k : Fin
      6, x k * (OxCompact.qrToQ (uy k) : ℝ)) - (OxCompact.qrToQ remQ : ℝ)) -
        twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) * (sinPoly9 ((OxCompact.qrToQ uc0 : ℝ) + ∑ k
          : Fin 6, x k * (OxCompact.qrToQ (uy k) : ℝ)) + (OxCompact.qrToQ remQ : ℝ))) =
        solTanTarget false false (OxCompact.qrToQ uc0 : ℝ)
          (fun i => (OxCompact.qrToQ (uy i) : ℝ)) (OxCompact.qrToQ remQ : ℝ) := by
      funext x; rfl
    rwa [hfeq] at hres
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

theorem evalEulerTaum0AJ_encl (c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (sq : List QR)
    {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hpos : ∀ x, boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, boxMemV2 b x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea_pos : ∀ x, boxMemV2 b x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hok : evalEulerTaum0AJ c0 cy sig sq (mkSBox56 b) = some R) :
    AEncl b (eulerTaumTarget 0 (OxCompact.qrToQ c0 : ℝ) (fun i => (OxCompact.qrToQ (cy i) : ℝ))) R
      := by
  unfold evalEulerTaum0AJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set box := mkSBox56 b
    have hb : SBoxOk box b := mkSBox56_ok hv
    obtain ⟨sD, hsD_ok, hok⟩ := opt_some_lp hok
    obtain ⟨iEA, hiEA_ok, hok⟩ := opt_some_lp hok
    obtain ⟨d0, hd0_ok, hok⟩ := opt_some_lp hok
    obtain ⟨d1, hd1_ok, hok⟩ := opt_some_lp hok
    obtain ⟨d2, hd2_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    have hD := mkDeltaAJ_encl hv
    obtain ⟨hdel_pos, hsD⟩ := aSqrtL_encl hD hsD_ok
    have hea := mkTwoEulerAAJ_encl hv
    obtain ⟨_, hiEA⟩ := aInvPosL_encl hea hiEA_ok
    have hsEA := aMulWithL_encl hsD hiEA (fun x hx => (aCalcVBPBL_mem hsD hx).1)
      (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i) (fun x hx => (aCalcVBPBL_mem hiEA hx).1)
      (fun i x hx => (aCalcVBPBL_mem hiEA hx).2 i)
    have hsol := aDblL_encl (aAtanL_encl hsEA)
    have hd0 := evalDihMobiusL_encl 0 (fun x hx => (hpos x hx).1) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 0 hv) hd0_ok
    have hd1 := evalDihMobiusL_encl 1 (fun x hx => (hpos x hx).2.1) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 1 hv) hd1_ok
    have hd2 := evalDihMobiusL_encl 2 (fun x hx => (hpos x hx).2.2) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 2 hv) hd2_ok
    have hwt : ∀ (k : Fin 3) {dk : AJ}, AEncl b (fun x => dihYPerm k.val x) dk →
        AEncl b (fun x => dihYPerm k.val x * ((x ⟨k.val, by omega⟩ - 2) * ((25 / 13 : ℝ) * const1)))
          (aMulByLin1 dk (aCalcVBPBL box dk).1 (aCalcVBPBL box dk).2 k.val
            (siMul56K (siSubK (box.c.get ⟨k.val, by omega⟩) lTwo) lRhoSlope) lRhoSlope
            (siMul56K (siSubK (ziInfL (box.c.get ⟨k.val, by omega⟩) (box.w.get ⟨k.val, by omega⟩))
              lTwo) lRhoSlope)) := by
      intro k dk hdk
      set kf : Fin 6 := ⟨k.val, by omega⟩
      set sR : ℝ := (25 / 13 : ℝ) * const1
      have h := aMulByLin1_encl kf hdk (VA := (aCalcVBPBL box dk).1) (fun i x hx => (aCalcVBPBL_mem
        hdk hx).2 i)
        (c0 := -(2 * sR)) (c1 := sR)
        (by convert siMem_mul56K (siMem_subK (hb.c_mem kf) lTwo_mem) lRhoSlope_mem using 1; ring)
        lRhoSlope_mem
        (fun x hx => by
          convert siMem_mul56K (siMem_subK (siMem_ziInfL (hb.c_mem kf) (sBoxOk_delta_bound hb hx
            kf)) lTwo_mem) lRhoSlope_mem using 1; ring)
      have hfeq : (fun x => dihYPerm k.val x * (-(2 * sR) + sR * x kf)) =
          fun x => dihYPerm k.val x * ((x kf - 2) * sR) := by funext x; ring
      rwa [hfeq] at h
    have hacc := aAddL_encl (aAddL_encl hsol (hwt 0 hd0)) (aAddL_encl (hwt 1 hd1) (hwt 2 hd2))
    set c0R : ℝ := (OxCompact.qrToQ c0 : ℝ) - sol0
    set kR : Fin 6 → ℝ := fun i => (OxCompact.qrToQ (cy i) : ℝ)
    have haff_m := siMem_sum6_lin c0R kR (siMem_subK (siMem_packQR56K c0) lSol0_mem) (fun i =>
      siMem_packQR56K (cy i)) hv
    set accF : (Fin 6 → ℝ) → ℝ := fun x =>
      ((Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹) +
        Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹)) +
       dihYPerm 0 x * ((x 0 - 2) * ((25 / 13 : ℝ) * const1))) +
      (dihYPerm 1 x * ((x 1 - 2) * ((25 / 13 : ℝ) * const1)) +
       dihYPerm 2 x * ((x 2 - 2) * ((25 / 13 : ℝ) * const1)))
    have haff_cd : ∀ x, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => c0R + ∑ i : Fin 6, y i * kR i) x := fun
      x =>
      contDiffAt_const.add (ContDiffAt.sum fun i _ => (contDiff_coord6_lp i).contDiffAt.mul
        contDiffAt_const)
    have haff_p1 : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => c0R + ∑ j : Fin 6, y j * kR j) x = kR i
      := fun i x => by
      have hf : HasFDerivAt (fun y : Fin 6 → ℝ => c0R + ∑ j : Fin 6, y j * kR j) _ x :=
        (hasFDerivAt_const c0R x).add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((hasFDerivAt_coord6 j x).mul_const (kR j)))
      unfold partial1; rw [hf.fderiv]
      simp only [zero_add, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      fin_cases i <;> simp [Fin.sum_univ_six, coord]
    have haff_p2 : ∀ j i x, partial2 j i (fun y : Fin 6 → ℝ => c0R + ∑ m : Fin 6, y m * kR m) x = 0
      := fun j i x => by
      unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => kR i from funext (haff_p1 i)];
        simp
    let solJ := aDblL (aAtanL box (aMulWithL sD iEA (aCalcVBPBL box sD).1 (aCalcVBPBL box sD).2
      (aCalcVBPBL box iEA).1 (aCalcVBPBL box iEA).2))
    let accJ := aAddL (aAddL solJ (aMulByLin1 d0 (aCalcVBPBL box d0).1 (aCalcVBPBL box d0).2 0
      (siMul56K (siSubK box.c.c0 lTwo) lRhoSlope) lRhoSlope (siMul56K (siSubK (ziInfL box.c.c0
      box.w.w0) lTwo) lRhoSlope)))
      (aAddL (aMulByLin1 d1 (aCalcVBPBL box d1).1 (aCalcVBPBL box d1).2 1 (siMul56K (siSubK box.c.c1
        lTwo) lRhoSlope) lRhoSlope (siMul56K (siSubK (ziInfL box.c.c1 box.w.w1) lTwo) lRhoSlope))
             (aMulByLin1 d2 (aCalcVBPBL box d2).1 (aCalcVBPBL box d2).2 2 (siMul56K (siSubK box.c.c2
               lTwo) lRhoSlope) lRhoSlope (siMul56K (siSubK (ziInfL box.c.c2 box.w.w2) lTwo)
               lRhoSlope)))
    let k0 := siPackQR56K (cy 0); let k1 := siPackQR56K (cy 1); let k2 := siPackQR56K (cy 2)
    let k3 := siPackQR56K (cy 3); let k4 := siPackQR56K (cy 4); let k5 := siPackQR56K (cy 5)
    let affV := siAddK (siSubK (siPackQR56K c0) lSol0)
      (siAddK (siAddK (siAddK (siMul56K box.c.c0 k0) (siMul56K box.c.c1 k1)) (siMul56K box.c.c2 k2))
              (siAddK (siAddK (siMul56K box.c.c3 k3) (siMul56K box.c.c4 k4)) (siMul56K box.c.c5
                k5)))
    have htot : AEncl b (fun x => accF x + (c0R + ∑ i : Fin 6, x i * kR i))
        ⟨siAddK accJ.v affV,
         ⟨siAddK accJ.g.g0 k0, siAddK accJ.g.g1 k1, siAddK accJ.g.g2 k2,
          siAddK accJ.g.g3 k3, siAddK accJ.g.g4 k4, siAddK accJ.g.g5 k5⟩,
         accJ.h⟩ := by
      refine ⟨hv, fun x hx => (hacc.diff2 x hx).add (haff_cd x), siMem_addK hacc.v_mem haff_m.1, ?_,
        ?_⟩
      · intro i
        have hp := partial1_add (f := accF) (g := fun y : Fin 6 → ℝ => c0R + ∑ j : Fin 6, y j * kR
          j)
          ((hacc.diff2 _ hacc.mid_mem).of_le (by norm_num)) ((haff_cd _).of_le (by norm_num)) i
        rw [hp, haff_p1]
        have hg := hacc.g_mem i; have hk := siMem_packQR56K (cy i)
        fin_cases i <;> exact siMem_addK hg hk
      · intro i j ξ hξ
        have hp := partial2_add (f := accF) (g := fun y : Fin 6 → ℝ => c0R + ∑ m : Fin 6, y m * kR
          m)
          (hacc.diff2 ξ hξ) (haff_cd ξ) j i
        rw [hp, haff_p2, add_zero]
        exact hacc.e_mem i j ξ hξ
    refine aEncl_of_ev htot fun x hx => ?_
    have ho : ∀ᶠ y in 𝓝 x, (0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2) ∧
        0 < upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) ∧
        0 < upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) ∧
        0 < upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4) ∧
        0 < twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) ∧
        0 < deltaXY y := by
      have hc0 := (contDiff_coord6_lp 0).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).1)
      have hc1 := (contDiff_coord6_lp 1).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).2.1)
      have hc2 := (contDiff_coord6_lp 2).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).2.2)
      have hcd_u1 : Continuous (fun y : Fin 6 → ℝ => upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5)) := by
        unfold upsX; fun_prop
      have hcd_u2 : Continuous (fun y : Fin 6 → ℝ => upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)) := by
        unfold upsX; fun_prop
      have hcd_u3 : Continuous (fun y : Fin 6 → ℝ => upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4)) := by
        unfold upsX; fun_prop
      have hcd_ea : Continuous (fun y : Fin 6 → ℝ => twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))
        := by unfold twoEulerAY; fun_prop
      have hcd_d : Continuous deltaXY := by unfold deltaXY deltaX; fun_prop
      filter_upwards [hc0, hc1, hc2,
        hcd_u1.continuousAt.eventually (isOpen_Ioi.mem_nhds (hu1 x hx)),
        hcd_u2.continuousAt.eventually (isOpen_Ioi.mem_nhds (hu2 x hx)),
        hcd_u3.continuousAt.eventually (isOpen_Ioi.mem_nhds (hu3 x hx)),
        hcd_ea.continuousAt.eventually (isOpen_Ioi.mem_nhds (hea_pos x hx)),
        hcd_d.continuousAt.eventually (isOpen_Ioi.mem_nhds (hdel_pos x hx))]
        with y y0 y1 y2 U1 U2 U3 EA D
      exact ⟨⟨y0, y1, y2⟩, U1, U2, U3, EA, D⟩
    filter_upwards [ho] with y ⟨⟨y0, y1, y2⟩, U1, U2, U3, EA, D⟩
    have ht := taumCombo_eq_eulerTaum 0 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) y0 y1 y2 U1 U2 U3 EA D
    unfold eulerTaumTarget accF
    simp only [zero_mul, add_zero] at ht ⊢
    change _ = taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) + (OxCompact.qrToQ c0 : ℝ) + ∑ i : Fin 6, y
      i * kR i
    rw [ht]
    dsimp [c0R, dihYPerm]
    unfold deltaXY deltaY
    ring_nf
    ac_rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

/-! ## 2. `mkMMp0`, `CleanDerivLin`, `Mu`, `Uy2` Soundness -/

private theorem aEncl_ajFrom3 {b : CBox6} {f : (Fin 6 → ℝ) → ℝ}
    {v g0 g1 g2 h00 h10 h11 h20 h21 h22 : SI}
    (hv : boxValidB b.lo b.hi = true)
    (hcd : ∀ x, ContDiffAt ℝ 2 f x)
    (hvm : siMem v (f (boxMidV2 b)))
    (hg : siMem g0 (partial1 0 f (boxMidV2 b)) ∧ siMem g1 (partial1 1 f (boxMidV2 b)) ∧ siMem g2
      (partial1 2 f (boxMidV2 b)))
    (hh : ∀ ξ, boxMemV2 b ξ → siMem h00 (partial2 0 0 f ξ) ∧ siMem h10 (partial2 0 1 f ξ) ∧ siMem
      h11 (partial2 1 1 f ξ) ∧
      siMem h20 (partial2 0 2 f ξ) ∧ siMem h21 (partial2 1 2 f ξ) ∧ siMem h22 (partial2 2 2 f ξ))
    (hz1 : ∀ k : Fin 6, 3 ≤ k.val → ∀ x, partial1 k f x = 0)
    (hz2 : ∀ j k : Fin 6, 3 ≤ k.val ∨ 3 ≤ j.val → ∀ x, partial2 j k f x = 0) :
    AEncl b f (ajFrom3 v g0 g1 g2 h00 h10 h11 h20 h21 h22) where
  valid := hv
  diff2 := fun x _ => hcd x
  v_mem := hvm
  g_mem := fun i => by
    match i with
    | 0 => exact hg.1 | 1 => exact hg.2.1 | 2 => exact hg.2.2
    | 3 => rw [hz1 3 (by decide)]; exact siMem_zero
    | 4 => rw [hz1 4 (by decide)]; exact siMem_zero
    | 5 => rw [hz1 5 (by decide)]; exact siMem_zero
  e_mem := fun i j ξ hξ => by
    have hc := hh ξ hξ
    have hz : ∀ (a b' : Fin 6), 3 ≤ b'.val ∨ 3 ≤ a.val → partial2 a b' f ξ = 0 := fun a b' h => hz2
      a b' h ξ
    match i with
    | 0 => match j with
      | 0 => exact hc.1
      | 1 => rw [partial2_comm (hcd ξ) _ _]; exact hc.2.1
      | 2 => rw [partial2_comm (hcd ξ) _ _]; exact hc.2.2.2.1
      | 3 => rw [hz 3 0 (Or.inr (by decide))]; exact siMem_zero
      | 4 => rw [hz 4 0 (Or.inr (by decide))]; exact siMem_zero
      | 5 => rw [hz 5 0 (Or.inr (by decide))]; exact siMem_zero
    | 1 => match j with
      | 0 => exact hc.2.1
      | 1 => exact hc.2.2.1
      | 2 => rw [partial2_comm (hcd ξ) _ _]; exact hc.2.2.2.2.1
      | 3 => rw [hz 3 1 (Or.inr (by decide))]; exact siMem_zero
      | 4 => rw [hz 4 1 (Or.inr (by decide))]; exact siMem_zero
      | 5 => rw [hz 5 1 (Or.inr (by decide))]; exact siMem_zero
    | 2 => match j with
      | 0 => exact hc.2.2.2.1
      | 1 => exact hc.2.2.2.2.1
      | 2 => exact hc.2.2.2.2.2
      | 3 => rw [hz 3 2 (Or.inr (by decide))]; exact siMem_zero
      | 4 => rw [hz 4 2 (Or.inr (by decide))]; exact siMem_zero
      | 5 => rw [hz 5 2 (Or.inr (by decide))]; exact siMem_zero
    | 3 => match j with
      | 0 | 1 | 2 | 3 | 4 | 5 => rw [hz _ 3 (Or.inl (by decide))]; exact siMem_zero
    | 4 => match j with
      | 0 | 1 | 2 | 3 | 4 | 5 => rw [hz _ 4 (Or.inl (by decide))]; exact siMem_zero
    | 5 => match j with
      | 0 | 1 | 2 | 3 | 4 | 5 => rw [hz _ 5 (Or.inl (by decide))]; exact siMem_zero

private theorem mkY12_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    AEncl b (fun x => x 1 * x 2)
      (mkY12 box.c.c1 box.c.c2 (ziInfL box.c.c1 box.w.w1) (ziInfL box.c.c2 box.w.w2)) := by
  intro box
  have hb := mkSBox56_ok hv
  refine aEncl_ajFrom3 hv (fun x => (contDiff_coord6_lp 1).contDiffAt.mul (contDiff_coord6_lp
    2).contDiffAt)
    (siMem_mul56K (hb.c_mem 1) (hb.c_mem 2)) ?_ ?_ ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;>
      (rw [partial1_mul ((contDiff_coord6_lp 1).contDiffAt.of_le (by norm_num)) ((contDiff_coord6_lp
        2).contDiffAt.of_le (by norm_num)), partial1_coord6, partial1_coord6]
       simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one])
    · exact siMem_zero
    · exact hb.c_mem 2
    · exact hb.c_mem 1
  · intro ξ _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [partial2_mul (contDiff_coord6_lp 1).contDiffAt (contDiff_coord6_lp 2).contDiffAt,
        partial2_coord6, partial2_coord6]
       simp only [partial1_coord6, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero,
         zero_add, mul_one]) <;>
      first | exact siMem_zero | exact lOne_mem
  · intro k hk x
    rw [partial1_mul ((contDiff_coord6_lp 1).contDiffAt.of_le (by norm_num)) ((contDiff_coord6_lp
      2).contDiffAt.of_le (by norm_num)), partial1_coord6, partial1_coord6]
    fin_cases k <;> simp at hk ⊢
  · intro j k hk x
    rw [partial2_mul (contDiff_coord6_lp 1).contDiffAt (contDiff_coord6_lp 2).contDiffAt,
        partial1_coord6, partial1_coord6, partial1_coord6, partial1_coord6, partial2_coord6,
          partial2_coord6]
    fin_cases j <;> fin_cases k <;> simp at hk ⊢

private theorem sqDiff_encl_core {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (y0 y1 y2 y3 y4 y5 : SI)
    (hyc : ∀ k : Fin 6,
      siMem (match k with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | 5 => y5)
        (boxMidV2 b k))
    (p q r : Fin 6) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let yc : Fin 6 → SI := fun | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | 5 => y5
    AEncl b (fun x => x p * x p + x q * x q - x r * x r)
      ⟨siSubK (siAddK (siMul56K (yc p) (yc p)) (siMul56K (yc q) (yc q))) (siMul56K (yc r) (yc r)),
       ⟨if 0 = p then siDblK y0 else if 0 = q then siDblK y0 else if 0 = r then siNegK (siDblK y0)
           else .zero,
        if 1 = p then siDblK y1 else if 1 = q then siDblK y1 else if 1 = r then siNegK (siDblK y1)
          else .zero,
        if 2 = p then siDblK y2 else if 2 = q then siDblK y2 else if 2 = r then siNegK (siDblK y2)
          else .zero,
        if 3 = p then siDblK y3 else if 3 = q then siDblK y3 else if 3 = r then siNegK (siDblK y3)
          else .zero,
        if 4 = p then siDblK y4 else if 4 = q then siDblK y4 else if 4 = r then siNegK (siDblK y4)
          else .zero,
        if 5 = p then siDblK y5 else if 5 = q then siDblK y5 else if 5 = r then siNegK (siDblK y5)
          else .zero⟩,
       ⟨if 0 = p ∨ 0 = q then lTwo else if 0 = r then siNegK lTwo else .zero,
        .zero, if 1 = p ∨ 1 = q then lTwo else if 1 = r then siNegK lTwo else .zero,
        .zero, .zero, if 2 = p ∨ 2 = q then lTwo else if 2 = r then siNegK lTwo else .zero,
        .zero, .zero, .zero, if 3 = p ∨ 3 = q then lTwo else if 3 = r then siNegK lTwo else .zero,
        .zero, .zero, .zero, .zero, if 4 = p ∨ 4 = q then lTwo else if 4 = r then siNegK lTwo else
          .zero,
        .zero, .zero, .zero, .zero, .zero, if 5 = p ∨ 5 = q then lTwo else if 5 = r then siNegK lTwo
          else .zero⟩⟩ := by
  intro yc
  have hxc : ∀ k : Fin 6, siMem (siMul56K (yc k) (yc k)) (boxMidV2 b k * boxMidV2 b k) :=
    fun k => siMem_mul56K (hyc k) (hyc k)
  have hp_cd := fun x => ((contDiff_coord6_lp p).contDiffAt (x := x)).mul (contDiff_coord6_lp
    p).contDiffAt
  have hq_cd := fun x => ((contDiff_coord6_lp q).contDiffAt (x := x)).mul (contDiff_coord6_lp
    q).contDiffAt
  have hr_cd := fun x => ((contDiff_coord6_lp r).contDiffAt (x := x)).mul (contDiff_coord6_lp
    r).contDiffAt
  refine ⟨hv, fun x _ => ((hp_cd x).add (hq_cd x)).sub (hr_cd x), siMem_subK (siMem_addK (hxc p)
    (hxc q)) (hxc r), ?_, ?_⟩
  · intro i
    have hstep : ∀ k : Fin 6, siMem
        (if k = p then siDblK (yc k) else if k = q then siDblK (yc k) else if k = r then siNegK
          (siDblK (yc k)) else .zero)
        ((if k = p then boxMidV2 b p + boxMidV2 b p else 0) + (if k = q then boxMidV2 b q + boxMidV2
          b q else 0) -
         (if k = r then boxMidV2 b r + boxMidV2 b r else 0)) := fun k => by
      by_cases h1 : k = p
      · subst k; simpa [hpq, hpr] using siMem_dblK (hyc p)
      · by_cases h2 : k = q
        · subst k; simpa [h1, hqr] using siMem_dblK (hyc q)
        · by_cases h3 : k = r
          · subst k; simpa [h1, h2] using siMem_negK (siMem_dblK (hyc r))
          · simpa [h1, h2, h3] using siMem_zero
    rw [partial1_sub (((hp_cd _).add (hq_cd _)).of_le (by norm_num)) ((hr_cd _).of_le (by norm_num))
      i,
        partial1_add ((hp_cd _).of_le (by norm_num)) ((hq_cd _).of_le (by norm_num)) i,
        partial1_sq_coord6, partial1_sq_coord6, partial1_sq_coord6]
    have hs := hstep i
    match i with | 0 | 1 | 2 | 3 | 4 | 5 => exact hs
  · intro i j ξ _
    rw [partial2_sub ((hp_cd ξ).add (hq_cd ξ)) (hr_cd ξ) j i,
        partial2_add (hp_cd ξ) (hq_cd ξ) j i,
        partial2_sq_coord6, partial2_sq_coord6, partial2_sq_coord6]
    have hdiag : ∀ k : Fin 6, siMem (if k = p ∨ k = q then lTwo else if k = r then siNegK lTwo else
      .zero)
        ((if k = p ∧ k = p then (2 : ℝ) else 0) + (if k = q ∧ k = q then 2 else 0) - (if k = r ∧ k =
          r then 2 else 0)) := fun k => by
      by_cases h1 : k = p
      · subst h1; simpa [hpq, hpr] using lTwo_mem
      · by_cases h2 : k = q
        · subst h2; simpa [h1, hqr] using lTwo_mem
        · by_cases h3 : k = r
          · subst h3; simpa [h1, h2] using siMem_negK lTwo_mem
          · simpa [h1, h2, h3] using siMem_zero
    by_cases hij : i = j
    · subst hij; have hd := hdiag i
      match i with | 0 | 1 | 2 | 3 | 4 | 5 => exact hd
    · simp only [show ¬(i = p ∧ j = p) from fun ⟨a, b⟩ => hij (a.trans b.symm),
                 show ¬(i = q ∧ j = q) from fun ⟨a, b⟩ => hij (a.trans b.symm),
                 show ¬(i = r ∧ j = r) from fun ⟨a, b⟩ => hij (a.trans b.symm), ↓reduceIte,
                   add_zero, sub_zero]
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => exact absurd rfl hij
      | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
      | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 => exact siMem_zero

private theorem ups123_encl_core {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (y1 y2 y3 Y1 Y2 Y3 : SI)
    (hy1 : siMem y1 (boxMidV2 b 1)) (hy2 : siMem y2 (boxMidV2 b 2)) (hy3 : siMem y3 (boxMidV2 b 3))
    (hY1 : ∀ ξ, boxMemV2 b ξ → siMem Y1 (ξ 1))
    (hY2 : ∀ ξ, boxMemV2 b ξ → siMem Y2 (ξ 2))
    (hY3 : ∀ ξ, boxMemV2 b ξ → siMem Y3 (ξ 3)) :
    let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2; let x3 := siMul56K y3 y3
    let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2; let X3 := siMul56K Y3 Y3
    let a1v := siSubK (siAddK x1 x2) x3
    AEncl b (fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
      ⟨siSubK (siDblK (siDblK (siMul56K x1 x2))) (siMul56K a1v a1v),
       ⟨.zero,
        siDblK (siDblK (siMul56K y1 (siSubK (siAddK x2 x3) x1))),
        siDblK (siDblK (siMul56K y2 (siSubK (siAddK x1 x3) x2))),
        siDblK (siDblK (siMul56K y3 a1v)),
        .zero, .zero⟩,
       ⟨.zero, .zero,
        siDblK (siDblK (siSubK (siAddK X2 X3) (siAddK (siDblK X1) X1))),
        .zero, siDblK (siDblK (siDblK (siMul56K Y1 Y2))),
        siDblK (siDblK (siSubK (siAddK X1 X3) (siAddK (siDblK X2) X2))),
        .zero, siDblK (siDblK (siDblK (siMul56K Y1 Y3))),
        siDblK (siDblK (siDblK (siMul56K Y2 Y3))),
        siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK (siDblK X3) X3))),
        .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩ := by
  intro x1 x2 x3 X1 X2 X3 a1v
  have hx1 := siMem_mul56K hy1 hy1; have hx2 := siMem_mul56K hy2 hy2; have hx3 := siMem_mul56K hy3
    hy3
  have hX1 := fun ξ hξ => siMem_mul56K (hY1 ξ hξ) (hY1 ξ hξ)
  have hX2 := fun ξ hξ => siMem_mul56K (hY2 ξ hξ) (hY2 ξ hξ)
  have hX3 := fun ξ hξ => siMem_mul56K (hY3 ξ hξ) (hY3 ξ hξ)
  have hcd : ∀ x, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)) x
    := fun x => by
    unfold upsX; fun_prop
  have heq : ∀ x : Fin 6 → ℝ, upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) =
      4 * ((x 1 * x 1) * (x 2 * x 2)) - (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * (x 1 * x 1 + x 2 * x 2
        - x 3 * x 3) :=
    fun x => by unfold upsX; ring
  have hp1 : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)) x =
      match i.val with
      | 1 => 4 * (x 1 * (x 2 * x 2 + x 3 * x 3 - x 1 * x 1))
      | 2 => 4 * (x 2 * (x 1 * x 1 + x 3 * x 3 - x 2 * x 2))
      | 3 => 4 * (x 3 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3))
      | _ => 0 := fun i x => by
    have f := fun m : Fin 6 => (hasFDerivAt_coord6 m x).mul (hasFDerivAt_coord6 m x)
    have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * ((y 1 * y 1) * (y 2 * y 2)) - (y 1 * y 1 + y 2 *
      y 2 - y 3 * y 3) * (y 1 * y 1 + y 2 * y 2 - y 3 * y 3)) _ x :=
      (((f 1).mul (f 2)).const_mul 4).sub ((((f 1).add (f 2)).sub (f 3)).mul (((f 1).add (f 2)).sub
        (f 3)))
    rw [funext heq]; unfold partial1; rw [hd.fderiv]; fin_cases i <;> simp [coord] <;> ring
  have hp2 : ∀ j i x, partial2 j i (fun y : Fin 6 → ℝ => upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)) x
    =
      match i.val, j.val with
      | 1, 1 => 4 * (x 2 * x 2 + x 3 * x 3 - (x 1 * x 1 + x 1 * x 1 + x 1 * x 1))
      | 2, 2 => 4 * (x 1 * x 1 + x 3 * x 3 - (x 2 * x 2 + x 2 * x 2 + x 2 * x 2))
      | 3, 3 => 4 * (x 1 * x 1 + x 2 * x 2 - (x 3 * x 3 + x 3 * x 3 + x 3 * x 3))
      | 1, 2 | 2, 1 => 8 * (x 1 * x 2)
      | 1, 3 | 3, 1 => 8 * (x 1 * x 3)
      | 2, 3 | 3, 2 => 8 * (x 2 * x 3)
      | _, _ => 0 := fun j i x => by
    have f := fun m : Fin 6 => (hasFDerivAt_coord6 m x).mul (hasFDerivAt_coord6 m x)
    unfold partial2; rw [show (fun y => partial1 i _ y) = _ from funext (hp1 i)]
    fin_cases i
    · dsimp only; simp
    · dsimp only
      have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y 1 * (y 2 * y 2 + y 3 * y 3 - y 1 * y 1))) _
        x :=
        ((hasFDerivAt_coord6 1 x).mul (((f 2).add (f 3)).sub (f 1))).const_mul 4
      change (fderiv ℝ (fun y : Fin 6 → ℝ => 4 * (y 1 * (y 2 * y 2 + y 3 * y 3 - y 1 * y 1))) x) _ =
        _
      rw [hd.fderiv]; match j with | 0 | 4 | 5 => simp [coord] | 1 | 2 | 3 => simp [coord]; ring
    · dsimp only
      have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y 2 * (y 1 * y 1 + y 3 * y 3 - y 2 * y 2))) _
        x :=
        ((hasFDerivAt_coord6 2 x).mul (((f 1).add (f 3)).sub (f 2))).const_mul 4
      change (fderiv ℝ (fun y : Fin 6 → ℝ => 4 * (y 2 * (y 1 * y 1 + y 3 * y 3 - y 2 * y 2))) x) _ =
        _
      rw [hd.fderiv]; match j with | 0 | 4 | 5 => simp [coord] | 1 | 2 | 3 => simp [coord]; ring
    · dsimp only
      have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y 3 * (y 1 * y 1 + y 2 * y 2 - y 3 * y 3))) _
        x :=
        ((hasFDerivAt_coord6 3 x).mul (((f 1).add (f 2)).sub (f 3))).const_mul 4
      change (fderiv ℝ (fun y : Fin 6 → ℝ => 4 * (y 3 * (y 1 * y 1 + y 2 * y 2 - y 3 * y 3))) x) _ =
        _
      rw [hd.fderiv]; match j with | 0 | 4 | 5 => simp [coord] | 1 | 2 | 3 => simp [coord]; ring
    · dsimp only; simp
    · dsimp only; simp
  refine ⟨hv, fun x _ => hcd x, ?_, ?_, ?_⟩
  · rw [heq]; have a1m := siMem_subK (siMem_addK hx1 hx2) hx3
    exact siMem_eq_r (siMem_subK (siMem_dblK (siMem_dblK (siMem_mul56K hx1 hx2))) (siMem_mul56K a1m
      a1m)) (by ring)
  · intro i; rw [hp1 i]
    match i with
    | 0 | 4 | 5 => exact siMem_zero
    | 1 => exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_mul56K hy1 (siMem_subK (siMem_addK hx2
      hx3) hx1)))) (by simp only [Fin.val_one]; ring)
    | 2 => exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_mul56K hy2 (siMem_subK (siMem_addK hx1
      hx3) hx2)))) (by simp only [Fin.val_two]; ring)
    | 3 => exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_mul56K hy3 (siMem_subK (siMem_addK hx1
      hx2) hx3)))) (by simp only [show (3 : Fin 6).val = 3 from rfl]; ring)
  · intro i j ξ hξ; rw [hp2 j i ξ]
    match i, j with
    | 1, 1 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX2 ξ hξ) (hX3 ξ
      hξ)) (siMem_addK (siMem_dblK (hX1 ξ hξ)) (hX1 ξ hξ))))) (by simp only [Fin.val_one]; ring)
    | 2, 2 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX1 ξ hξ) (hX3 ξ
      hξ)) (siMem_addK (siMem_dblK (hX2 ξ hξ)) (hX2 ξ hξ))))) (by simp only [Fin.val_two]; ring)
    | 3, 3 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX1 ξ hξ) (hX2 ξ
      hξ)) (siMem_addK (siMem_dblK (hX3 ξ hξ)) (hX3 ξ hξ))))) (by
        simp only [show (3 : Fin 6).val = 3 from rfl]
        ring)
    | 1, 2 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_dblK
        (siMem_mul56K (hY1 ξ hξ) (hY2 ξ hξ)))))
        (by simp only [Fin.val_one, Fin.val_two]; ring)
    | 2, 1 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_dblK
        (siMem_mul56K (hY1 ξ hξ) (hY2 ξ hξ)))))
        (by simp only [Fin.val_one, Fin.val_two]; ring)
    | 1, 3 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_dblK
        (siMem_mul56K (hY1 ξ hξ) (hY3 ξ hξ)))))
        (by simp only [Fin.val_one, show (3 : Fin 6).val = 3 from rfl]; ring)
    | 3, 1 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_dblK
        (siMem_mul56K (hY1 ξ hξ) (hY3 ξ hξ)))))
        (by simp only [Fin.val_one, show (3 : Fin 6).val = 3 from rfl]; ring)
    | 2, 3 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_dblK
        (siMem_mul56K (hY2 ξ hξ) (hY3 ξ hξ)))))
        (by simp only [Fin.val_two, show (3 : Fin 6).val = 3 from rfl]; ring)
    | 3, 2 =>
      exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_dblK
        (siMem_mul56K (hY2 ξ hξ) (hY3 ξ hξ)))))
        (by simp only [Fin.val_two, show (3 : Fin 6).val = 3 from rfl]; ring)
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 4 | 1, 5
    | 2, 0 | 2, 4 | 2, 5
    | 3, 0 | 3, 4 | 3, 5
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => exact siMem_zero

private theorem mm_poly_coefficient_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let e1v := siAddK lOne (siMul56K (siSubK box.c.c0 lTwo) lRhoSlope)
    let e1V := siAddK lOne (siMul56K (siSubK (ziInfL box.c.c0 box.w.w0) lTwo) lRhoSlope)
    let f0v := siDblK (siMul56K e1v box.c.c0)
    let f0g := siDblK (siAddK e1v (siMul56K lRhoSlope box.c.c0))
    let f0V := siDblK (siMul56K e1V (ziInfL box.c.c0 box.w.w0))
    let f0G := siDblK (siAddK e1V (siMul56K lRhoSlope (ziInfL box.c.c0 box.w.w0)))
    let f0H := siDblK (siDblK lRhoSlope)
    AEncl b (fun x => 2 * (rho (x 0) * (x 0 * (x 1 * x 2))))
      (ajFrom3 (siMul56K (siMul56K f0v box.c.c1) box.c.c2)
        (siMul56K (siMul56K f0g box.c.c1) box.c.c2) (siMul56K f0v box.c.c2) (siMul56K f0v box.c.c1)
        (siMul56K (siMul56K f0H (ziInfL box.c.c1 box.w.w1)) (ziInfL box.c.c2 box.w.w2))
        (siMul56K f0G (ziInfL box.c.c2 box.w.w2)) .zero
        (siMul56K f0G (ziInfL box.c.c1 box.w.w1)) f0V .zero) := by
  intro box e1v e1V f0v f0g f0V f0G f0H
  have hb := mkSBox56_ok hv
  have hyc : ∀ k : Fin 6, siMem (box.c.get k) (boxMidV2 b k) := hb.c_mem
  have hY (k : Fin 6) (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ) :
      siMem (ziInfL (box.c.get k) (box.w.get k)) (ξ k) :=
    siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hξ k)
  set sR : ℝ := (25 / 13 : ℝ) * const1
  have hsol0_lp : solY 2 2 2 2 2 2 = sol0 := AnalyticBase56.solY_222222_eq_sol0
  have hrho_eq : ∀ y : ℝ, rho y = 1 + (y - 2) * sR := fun y => by
    dsimp [sR]; unfold rho const1 h0; rw [hsol0_lp]; unfold sol0; norm_num; ring
  have hcd : ∀ x, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => 2 * (rho (y 0) * (y 0 * (y 1 * y 2)))) x :=
    fun x => by
    simp_rw [hrho_eq]; fun_prop
  have he : (fun y : Fin 6 → ℝ => 2 * (rho (y 0) * (y 0 * (y 1 * y 2)))) =
      fun y => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * (y 1 * y 2) := by funext y; rw [hrho_eq]; ring
  have hd_all : ∀ x, HasFDerivAt (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * (y 1 *
    y 2)) _ x := fun x =>
    (((((hasFDerivAt_coord6 0 x).sub (hasFDerivAt_const 2 x)).mul_const sR).const_add 1).mul
      (hasFDerivAt_coord6 0 x) |>.const_mul 2).mul
      ((hasFDerivAt_coord6 1 x).mul (hasFDerivAt_coord6 2 x))
  have hp1_all : ∀ i y, partial1 i (fun z : Fin 6 → ℝ => 2 * (rho (z 0) * (z 0 * (z 1 * z 2)))) y
    =
      match i.val with
      | 0 => (2 * ((1 + (y 0 - 2) * sR) + sR * y 0)) * (y 1 * y 2)
      | 1 => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * y 2
      | 2 => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * y 1
      | _ => 0 := fun i y => by
    rw [he]
    unfold partial1
    rw [(hd_all y).fderiv]
    fin_cases i <;> simp [coord]
    ring
  have e0 := siMem_addK lOne_mem (siMem_mul56K (siMem_subK (hyc 0) lTwo_mem) lRhoSlope_mem)
  have f0v_m := siMem_dblK (siMem_mul56K e0 (hyc 0))
  have f0g_m := siMem_dblK (siMem_addK e0 (siMem_mul56K lRhoSlope_mem (hyc 0)))
  refine aEncl_ajFrom3 hv hcd
    (by rw [hrho_eq]; exact siMem_eq_r (siMem_mul56K (siMem_mul56K f0v_m (hyc 1)) (hyc 2)) (by
      ring))
    ⟨by rw [hp1_all 0]; exact siMem_eq_r (siMem_mul56K (siMem_mul56K f0g_m (hyc 1)) (hyc 2)) (by
      simp [sR]; ring),
     by
       rw [hp1_all 1]
       apply siMem_eq_r (siMem_mul56K f0v_m (hyc 2))
       simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.one_mod, mul_eq_mul_right_iff]
       left
       ring,
     by
       rw [hp1_all 2]
       apply siMem_eq_r (siMem_mul56K f0v_m (hyc 1))
       simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, mul_eq_mul_right_iff]
       left
       ring⟩
    (by
      intro ξ hξ
      have e0B := siMem_addK lOne_mem (siMem_mul56K (siMem_subK (hY 0 ξ hξ) lTwo_mem)
        lRhoSlope_mem)
      have f0vB := siMem_dblK (siMem_mul56K e0B (hY 0 ξ hξ))
      have f0gB := siMem_dblK (siMem_addK e0B (siMem_mul56K lRhoSlope_mem (hY 0 ξ hξ)))
      have f0hB := siMem_dblK (siMem_dblK lRhoSlope_mem)
      have c0 := hasFDerivAt_coord6 0 ξ; have c1 := hasFDerivAt_coord6 1 ξ; have c2 :=
        hasFDerivAt_coord6 2 ξ
      have hd0 : HasFDerivAt (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) + sR * y 0)) * (y 1
        * y 2)) _ ξ :=
        (((((c0.sub (hasFDerivAt_const 2 ξ)).mul_const sR).const_add 1).add (c0.const_mul
          sR)).const_mul 2).mul (c1.mul c2)
      have hd1 : HasFDerivAt (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * y 2) _ ξ
        :=
        ((((c0.sub (hasFDerivAt_const 2 ξ)).mul_const sR).const_add 1).mul c0 |>.const_mul 2).mul
          c2
      have hd2 : HasFDerivAt (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * y 1) _ ξ
        :=
        ((((c0.sub (hasFDerivAt_const 2 ξ)).mul_const sR).const_add 1).mul c0 |>.const_mul 2).mul
          c1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold partial2; rw [show (fun y => partial1 0 _ y) = fun y => (2 * ((1 + (y 0 - 2) * sR)
        + sR * y 0)) * (y 1 * y 2) from funext (hp1_all 0)]
        rw [hd0.fderiv]
        simp only [Fin.isValue, Pi.sub_apply, Pi.add_apply, smul_add, sub_zero,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact siMem_eq_r (siMem_mul56K (siMem_mul56K f0hB (hY 1 ξ hξ)) (hY 2 ξ hξ))
          (by simp [coord]; ring)
      · unfold partial2; rw [show (fun y => partial1 1 _ y) = fun y => (2 * ((1 + (y 0 - 2) * sR)
        * y 0)) * y 2 from funext (hp1_all 1)]
        rw [hd1.fderiv]
        simp only [Fin.isValue, Pi.sub_apply, Pi.mul_apply, sub_zero, smul_add,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact siMem_eq_r (siMem_mul56K f0gB (hY 2 ξ hξ)) (by simp [coord]; ring)
      · unfold partial2; rw [show (fun y => partial1 1 _ y) = fun y => (2 * ((1 + (y 0 - 2) * sR)
        * y 0)) * y 2 from funext (hp1_all 1)]
        rw [hd1.fderiv]
        simp only [Fin.isValue, Pi.sub_apply, Pi.mul_apply, sub_zero, smul_add,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        simpa [coord] using siMem_zero
      · unfold partial2; rw [show (fun y => partial1 2 _ y) = fun y => (2 * ((1 + (y 0 - 2) * sR)
        * y 0)) * y 1 from funext (hp1_all 2)]
        rw [hd2.fderiv]
        simp only [Fin.isValue, Pi.sub_apply, Pi.mul_apply, sub_zero, smul_add,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact siMem_eq_r (siMem_mul56K f0gB (hY 1 ξ hξ)) (by simp [coord]; ring)
      · unfold partial2; rw [show (fun y => partial1 2 _ y) = fun y => (2 * ((1 + (y 0 - 2) * sR)
        * y 0)) * y 1 from funext (hp1_all 2)]
        rw [hd2.fderiv]
        simp only [Fin.isValue, Pi.sub_apply, Pi.mul_apply, sub_zero, smul_add,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact siMem_eq_r f0vB (by simp [coord]; ring)
      · unfold partial2; rw [show (fun y => partial1 2 _ y) = fun y => (2 * ((1 + (y 0 - 2) * sR)
        * y 0)) * y 1 from funext (hp1_all 2)]
        rw [hd2.fderiv]
        simp only [Fin.isValue, Pi.sub_apply, Pi.mul_apply, sub_zero, smul_add,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        simpa [coord] using siMem_zero)
    (fun k hk x => by rw [hp1_all k x]; fin_cases k <;> simp at hk ⊢)
    (fun j k hk x => by
      unfold partial2; rw [show (fun y => partial1 k _ y) = _ from funext (hp1_all k)]
      have c0 := hasFDerivAt_coord6 0 x; have c1 := hasFDerivAt_coord6 1 x; have c2 :=
        hasFDerivAt_coord6 2 x
      rcases hk with hk | hj
      · fin_cases k
        · simp at hk
        · simp at hk
        · simp at hk
        · simp
        · simp
        · simp
      · fin_cases k
        · have hd0 : HasFDerivAt (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) + sR * y 0)) *
          (y 1 * y 2)) _ x :=
            (((((c0.sub (hasFDerivAt_const 2 x)).mul_const sR).const_add 1).add (c0.const_mul
              sR)).const_mul 2).mul (c1.mul c2)
          change (fderiv ℝ (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) + sR * y 0)) * (y 1 *
            y 2)) x) _ = _
          rw [hd0.fderiv]; fin_cases j <;> (first | exact absurd hj (by decide) | simp [coord,
            Fin.ext_iff])
        · have hd1 :
              HasFDerivAt (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * y 2)
                _ x :=
            ((((c0.sub (hasFDerivAt_const 2 x)).mul_const sR).const_add 1).mul c0 |>.const_mul
              2).mul c2
          change (fderiv ℝ
            (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * y 2) x) _ = _
          rw [hd1.fderiv]; fin_cases j <;> (first | exact absurd hj (by decide) | simp [coord,
            Fin.ext_iff])
        · have hd2 :
              HasFDerivAt (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * y 1)
                _ x :=
            ((((c0.sub (hasFDerivAt_const 2 x)).mul_const sR).const_add 1).mul c0 |>.const_mul
              2).mul c1
          change (fderiv ℝ
            (fun y : Fin 6 → ℝ => (2 * ((1 + (y 0 - 2) * sR) * y 0)) * y 1) x) _ = _
          rw [hd2.fderiv]; fin_cases j <;> (first | exact absurd hj (by decide) | simp [coord,
            Fin.ext_iff])
        · simp
        · simp
        · simp)

private theorem rho_mul_coord_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (p q : Fin 6) (hpq : p ≠ q) (hp3 : p.val < 3) (hq3 : q.val < 3) :
    let box := mkSBox56 b
    AEncl b (fun x => rho (x p) * x q)
        (ajFrom3 (siMul56K (siAddK lOne (siMul56K (siSubK (box.c.get p) lTwo) lRhoSlope)) (box.c.get
          q))
          (if 0 = p then siMul56K lRhoSlope (box.c.get q) else if 0 = q then siAddK lOne (siMul56K
            (siSubK (box.c.get p) lTwo) lRhoSlope) else .zero)
          (if 1 = p then siMul56K lRhoSlope (box.c.get q) else if 1 = q then siAddK lOne (siMul56K
            (siSubK (box.c.get p) lTwo) lRhoSlope) else .zero)
          (if 2 = p then siMul56K lRhoSlope (box.c.get q) else if 2 = q then siAddK lOne (siMul56K
            (siSubK (box.c.get p) lTwo) lRhoSlope) else .zero)
          .zero
          (if (0 = p ∧ 1 = q) ∨ (1 = p ∧ 0 = q) then lRhoSlope else .zero) .zero
          (if (0 = p ∧ 2 = q) ∨ (2 = p ∧ 0 = q) then lRhoSlope else .zero)
          (if (1 = p ∧ 2 = q) ∨ (2 = p ∧ 1 = q) then lRhoSlope else .zero) .zero) := by
  intro box
  have hyc := (mkSBox56_ok hv).c_mem
  set sR : ℝ := (25 / 13 : ℝ) * const1
  have hsol0_lp : solY 2 2 2 2 2 2 = sol0 := AnalyticBase56.solY_222222_eq_sol0
  have hrho_eq : ∀ y : ℝ, rho y = 1 + (y - 2) * sR := fun y => by
    dsimp [sR]; unfold rho const1 h0; rw [hsol0_lp]; unfold sol0; norm_num; ring
  have he : (fun x : Fin 6 → ℝ => rho (x p) * x q) = fun x => (1 + (x p - 2) * sR) * x q := by
    funext x; rw [hrho_eq]
  have hcd (x : Fin 6 → ℝ) :
      ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => rho (y p) * y q) x := by
    rw [he]
    fun_prop
  have hp1 : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => rho (y p) * y q) x =
      if i = p then sR * x q else if i = q then 1 + (x p - 2) * sR else 0 := fun i x => by
    have hd : HasFDerivAt (fun y : Fin 6 → ℝ => (1 + (y p - 2) * sR) * y q) _ x :=
      ((((hasFDerivAt_coord6 p x).sub (hasFDerivAt_const 2 x)).mul_const sR).const_add 1).mul
        (hasFDerivAt_coord6 q x)
    rw [he]; unfold partial1; rw [hd.fderiv]
    by_cases h1 : i = p
    · subst h1; simp [hpq.symm, coord]; ring
    · by_cases h2 : i = q
      · subst h2; simp [h1, hpq, coord]
      · simp [h1, h2, coord]
  have hp2 : ∀ j i x, partial2 j i (fun y : Fin 6 → ℝ => rho (y p) * y q) x =
      if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then sR else 0 := fun j i x => by
    unfold partial2; rw [show (fun y => partial1 i _ y) = _ from funext (hp1 i)]
    by_cases h1 : i = p
    · subst h1; simp only [↓reduceIte]
      have hd : HasFDerivAt (fun y : Fin 6 → ℝ => sR * y q) _ x := (hasFDerivAt_coord6 q
        x).const_mul sR
      rw [hd.fderiv]
      by_cases hj : j = q
      · subst hj; simp [coord]
      · simp [hj, hpq, coord]
    · by_cases h2 : i = q
      · subst h2; simp only [h1, ↓reduceIte]
        have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 1 + (y p - 2) * sR) _ x :=
          (((hasFDerivAt_coord6 p x).sub (hasFDerivAt_const 2 x)).mul_const sR).const_add 1
        rw [hd.fderiv]
        by_cases hj : j = p
        · subst hj; simp [coord]
        · simp [hj, coord]
      · simp [h1, h2]
  have ep := siMem_addK lOne_mem (siMem_mul56K (siMem_subK (hyc p) lTwo_mem) lRhoSlope_mem)
  have hg_at : ∀ i : Fin 6, siMem (if i = p then siMul56K lRhoSlope (box.c.get q) else if i = q
    then siAddK lOne (siMul56K (siSubK (box.c.get p) lTwo) lRhoSlope) else .zero) (partial1 i (fun
    y => rho (y p) * y q) (boxMidV2 b)) := fun i => by
    rw [hp1]
    by_cases h1 : i = p
    · simpa only [h1, ite_true] using siMem_mul56K lRhoSlope_mem (hyc q)
    · by_cases h2 : i = q
      · simpa only [hpq.symm, h2, ite_false, ite_true] using ep
      · simpa only [h1, h2, ite_false] using siMem_zero
  have hh_at : ∀ (ξ : Fin 6 → ℝ) (i j : Fin 6), siMem (if (i = p ∧ j = q) ∨ (j = p ∧ i = q) then
    lRhoSlope else .zero) (partial2 i j (fun y => rho (y p) * y q) ξ) := fun ξ i j => by
    rw [hp2]; by_cases h : (j = p ∧ i = q) ∨ (j = q ∧ i = p)
    · rw [ite_eq_left h, ite_eq_left (h.elim (fun ⟨a, b⟩ => Or.inr ⟨a, b⟩) (fun ⟨a, b⟩ => Or.inl
      ⟨b, a⟩))]; exact lRhoSlope_mem
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (h'.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun
      ⟨a, b⟩ => Or.inl ⟨a, b⟩)))]; exact siMem_zero
  have hdiag : ∀ (ξ : Fin 6 → ℝ) (k : Fin 6), siMem .zero (partial2 k k (fun y => rho (y p) * y q)
    ξ) := fun ξ k => by
    have hne : ¬ ((k = p ∧ k = q) ∨ (k = q ∧ k = p)) := by
      rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact hpq (a.symm.trans b)
      · exact hpq (b.symm.trans a)
    rw [hp2, ite_eq_right hne]
    exact siMem_zero
  refine aEncl_ajFrom3 hv hcd (by rw [hrho_eq]; exact siMem_mul56K ep (hyc q)) ⟨hg_at 0, hg_at 1,
    hg_at 2⟩
    (fun ξ _ => ⟨hdiag ξ 0, hh_at ξ 0 1, hdiag ξ 1, hh_at ξ 0 2, hh_at ξ 1 2, hdiag ξ 2⟩)
    (fun k hk x => by rw [hp1, ite_eq_right (fun h => by subst h; omega), ite_eq_right (fun h =>
      by subst h; omega)])
    (fun j k hk x => by rw [hp2, ite_eq_right (by rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rcases hk with h |
      h <;> (subst a; omega))])

theorem mkMMp0_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let res := (mkMMp0 (mkSBox56 b)).2
    AEncl b (fun x => mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x
      5)) res.1 ∧
    AEncl b (fun x => mpPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4)
      (x 5)) res.2.1 ∧
    AEncl b (fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) res.2.2.1 ∧
    AEncl b (fun x => 2 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) res.2.2.2.1 ∧
    AEncl b deltaXY res.2.2.2.2 := by
  set box := mkSBox56 b
  have hb := mkSBox56_ok hv
  have hyc : ∀ k : Fin 6, siMem (box.c.get k) (boxMidV2 b k) := hb.c_mem
  have hY : ∀ k : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (ziInfL (box.c.get k) (box.w.get k)) (ξ k) :=
    fun k ξ hξ => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hξ k)
  have hyc_m (k : Fin 6) :
      siMem (match k with
        | 0 => box.c.c0 | 1 => box.c.c1 | 2 => box.c.c2
        | 3 => box.c.c3 | 4 => box.c.c4 | 5 => box.c.c5) (boxMidV2 b k) := by
    match k with
    | 0 => exact hyc 0
    | 1 => exact hyc 1
    | 2 => exact hyc 2
    | 3 => exact hyc 3
    | 4 => exact hyc 4
    | 5 => exact hyc 5
  have ha1 := sqDiff_encl_core hv box.c.c0 box.c.c1 box.c.c2 box.c.c3 box.c.c4 box.c.c5 hyc_m 1 2 3
    (by decide) (by decide) (by decide)
  have ha2 := sqDiff_encl_core hv box.c.c0 box.c.c1 box.c.c2 box.c.c3 box.c.c4 box.c.c5 hyc_m 0 2 4
    (by decide) (by decide) (by decide)
  have ha3 := sqDiff_encl_core hv box.c.c0 box.c.c1 box.c.c2 box.c.c3 box.c.c4 box.c.c5 hyc_m 0 1 5
    (by decide) (by decide) (by decide)
  have hu := ups123_encl_core hv box.c.c1 box.c.c2 box.c.c3
    (ziInfL box.c.c1 box.w.w1) (ziInfL box.c.c2 box.w.w2) (ziInfL box.c.c3 box.w.w3)
    (hyc 1) (hyc 2) (hyc 3) (hY 1) (hY 2) (hY 3)
  have hc1_encl := mm_poly_coefficient_encl hv
  have he2y3 := rho_mul_coord_encl hv 1 2 (by decide) (by decide) (by decide)
  have he3y2 := rho_mul_coord_encl hv 2 1 (by decide) (by decide) (by decide)
  have hd42 := mkD4SlotAJ_encl 1 hv
  have hd43 := mkD4SlotAJ_encl 2 hv
  have hD := mkDeltaAJ_encl hv
  have hmul_e : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}, AEncl b f A → AEncl b g B →
      AEncl b (fun x => f x * g x)
        (let (va, pa) := aCalcVBPBL box A
         let (vb, pb) := aCalcVBPBL box B
         aMulWithL A B va pa vb pb) :=
    fun hA hB => aMulWithL_encl hA hB (fun x hx => (aCalcVBPBL_mem hA hx).1)
      (fun i x hx => (aCalcVBPBL_mem hA hx).2 i) (fun x hx => (aCalcVBPBL_mem hB hx).1)
      (fun i x hx => (aCalcVBPBL_mem hB hx).2 i)
  have hM_eq : (fun x : Fin 6 → ℝ =>
      2 * (rho (x 0) * (x 0 * (x 1 * x 2))) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) +
      (rho (x 1) * x 2 * (dXPartY ((1 : Fin 3).val + 3) x * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) - (x
        0 * x 0 + x 1 * x 1 - x 5 * x 5) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) +
       rho (x 2) * x 1 * (dXPartY ((2 : Fin 3).val + 3) x * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) - (x
         0 * x 0 + x 2 * x 2 - x 4 * x 4) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)))) =
      fun x => mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
        by
    funext x; rw [show (1 : Fin 3).val + 3 = 4 from rfl, show (2 : Fin 3).val + 3 = 5 from rfl, ←
      dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5]; unfold mPolyCore upsX; ring
  have hMp_eq : (fun x : Fin 6 → ℝ =>
      2 * (rho (x 0) * (x 0 * (x 1 * x 2))) * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3 + (x 1 * x 1 + x 2
        * x 2 - x 3 * x 3)) -
      rho (x 1) * x 2 * ((x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) +
        dXPartY ((1 : Fin 3).val + 3) x) -
      rho (x 2) * x 1 * ((x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) +
        dXPartY ((2 : Fin 3).val + 3) x)) =
      fun x => mpPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
        by
    funext x; rw [show (1 : Fin 3).val + 3 = 4 from rfl, show (2 : Fin 3).val + 3 = 5 from rfl, ←
      dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5]; unfold mpPolyCore; ring
  have hup_eq : (fun x : Fin 6 → ℝ => x 1 * x 1 + x 2 * x 2 - x 3 * x 3 + (x 1 * x 1 + x 2 * x 2 - x
    3 * x 3)) =
      fun x => 2 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) := by funext x; ring
  have hmk_eq : (mkMMp0 box).2 =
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
          .zero, siDblK (siDblK (siDblK (siMul56K Y1 Y2))), siDblK (siDblK (siSubK (siAddK X1 X3)
            (siAddK (siDblK X2) X2))),
          .zero, siDblK (siDblK (siDblK (siMul56K Y1 Y3))), siDblK (siDblK (siDblK (siMul56K Y2
            Y3))),
          siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK (siDblK X3) X3))),
          .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
      let d42 := mkD4SlotAJ 1 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4
        X5
      let d43 := mkD4SlotAJ 2 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4
        X5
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
      let mul (A B : AJ) := let (va, pa) := aCalcVBPBL box A; let (vb, pb) := aCalcVBPBL box B;
        aMulWithL A B va pa vb pb
      let M := aAddL (mul c1 u) (aAddL (mul e2y3 (aSubL (mul d42 a1) (mul a3 u))) (mul e3y2 (aSubL
        (mul d43 a1) (mul a2 u))))
      let Mp := aSubL (aSubL (mul c1 (aDblL a1)) (mul e2y3 (aAddL (mul a3 a1) d42))) (mul e3y2
        (aAddL (mul a2 a1) d43))
      let D := mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
      (M, Mp, u, aDblL a1, D) := rfl
  simp only [SBoxC.get, Fin.isValue, Fin.reduceEq, eq_self, or_self, or_true, and_self, and_false,
    false_and, ↓reduceIte] at ha1 ha2 ha3 he2y3 he3y2
  rw [hmk_eq]
  dsimp only
  refine ⟨hM_eq ▸ aAddL_encl (hmul_e hc1_encl hu) (aAddL_encl (hmul_e he2y3 (aSubL_encl (hmul_e hd42
    ha1) (hmul_e ha3 hu)))
            (hmul_e he3y2 (aSubL_encl (hmul_e hd43 ha1) (hmul_e ha2 hu)))),
          hMp_eq ▸ aSubL_encl (aSubL_encl (hmul_e hc1_encl (aDblL_encl ha1)) (hmul_e he2y3
            (aAddL_encl (hmul_e ha3 ha1) hd42)))
            (hmul_e he3y2 (aAddL_encl (hmul_e ha2 ha1) hd43)),
          hu, hup_eq ▸ aDblL_encl ha1, hD⟩

theorem evalCleanDerivLinAJ_encl (slot : Fin 3) (negate : Bool) (cLin : QR) (sq : List QR)
    {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true) (hcne : cLin.n ≠ 0)
    (hok : evalCleanDerivLinAJ slot negate cLin sq (mkSBox56 b) = some R) :
    AEncl b (cleanDerivLinTarget slot negate (OxCompact.qrToQ cLin : ℝ) 0) R := by
  unfold evalCleanDerivLinAJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set bp := permCBox (cycEquiv slot) b
    set pb := mkSBox56 bp
    have hvp := boxValidB_permCBox (cycEquiv slot) hv
    have hpb := mkSBox56_ok hvp
    rw [(mkSBox56_permCBox_cyc slot b).symm] at hok
    obtain ⟨sD, hsD_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    have ⟨hM, _, hu, _, hD⟩ := mkMMp0_encl hvp
    obtain ⟨_, hsD⟩ := aSqrtL_encl hD hsD_ok
    have hpack :
        ∀ (mul : AJ → AJ → AJ)
          (hmul_e : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}, AEncl bp f A → AEncl bp g B → AEncl bp
            (fun x => f x * g x) (mul A B))
          (y1 y2 y3 Y1 Y2 Y3 : SI) (M u : AJ) (MV : SI) (MP : AFG),
          AEncl bp (fun x => mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3)
            (x 4) (x 5)) M →
          AEncl bp (fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) u →
          siMem y3 (boxMidV2 bp 3) →
          (∀ x, boxMemV2 bp x → siMem Y3 (x 3)) →
          AEncl bp (fun x => x 1 * x 2) (mkY12 y1 y2 Y1 Y2) →
          aCalcVBPBL pb M = (MV, MP) →
          AEncl b (fun x =>
            let px := fun k => x (cycEquiv slot k)
            let r := cleanDerivLinCore (OxCompact.qrToQ cLin : ℝ) (rho (px 0)) (rho (px 1)) (rho (px
              2)) (px 0) (px 1) (px 2) (px 3) (px 4) (px 5)
            if negate then -r else r)
            (unpermCycAJ slot (if negate then
                aNegL (aAddL (aMulByLin1 M MV MP 3 y3 lOne Y3)
                  (aMulKL (mul (mul (mkY12 y1 y2 Y1 Y2) u) sD) (siPackQR56K cLin)))
              else
                aAddL (aMulByLin1 M MV MP 3 y3 lOne Y3)
                  (aMulKL (mul (mul (mkY12 y1 y2 Y1 Y2) u) sD) (siPackQR56K cLin)))) := by
      intro mul hmul_e y1 y2 y3 Y1 Y2 Y3 M u MV MP hM' hu' hy3 hY3 hy12' hmvmp
      have hy3M : AEncl bp (fun x => x 3 * mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1)
        (x 2) (x 3) (x 4) (x 5))
          (aMulByLin1 M MV MP 3 y3 lOne Y3) := by
        have h := aMulByLin1_encl 3 hM' (VA := MV) (PA := MP)
          (fun i x hx => by have := (aCalcVBPBL_mem hM' hx).2 i; rwa [hmvmp] at this) (c0 := 0) (c1
            := 1)
          (by simpa [zero_add, one_mul] using hy3) lOne_mem
          (fun x hx => by simpa [zero_add, one_mul] using hY3 x hx)
        have heq : (fun x : Fin 6 → ℝ => mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1)
          (x 2) (x 3) (x 4) (x 5) * (0 + 1 * x 3)) =
            fun x => x 3 * mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x
              4) (x 5) := by funext x; ring
        rw [show (3 : Fin 6).val = 3 from rfl] at h
        rwa [heq] at h
      have hct := aMulKL_encl (hmul_e (hmul_e hy12' hu') hsD) (siMem_packQR56K cLin)
      have hraw := aAddL_encl hy3M hct
      have hcRne : (OxCompact.qrToQ cLin : ℝ) ≠ 0 := by
        rw [qrToQ_real_lp]; exact div_ne_zero (by exact_mod_cast hcne) (by positivity)
      have heq : (fun x : Fin 6 → ℝ => x 3 * mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x
        1) (x 2) (x 3) (x 4) (x 5) +
          (x 1 * x 2 * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) * Real.sqrt (deltaXY x)) *
            (OxCompact.qrToQ cLin : ℝ)) =
          fun x => cleanDerivLinCore (OxCompact.qrToQ cLin : ℝ) (rho (x 0)) (rho (x 1)) (rho (x 2))
            (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
        funext x; unfold cleanDerivLinCore deltaXY deltaY; simp only [hcRne, ↓reduceIte]; ring
      rw [heq] at hraw
      cases negate
      · exact aEncl_unpermCyc slot hv hraw
      · exact aEncl_unpermCyc slot hv (aNegL_encl hraw)
    have hfeq : (fun x =>
        let px := fun k => x (cycEquiv slot k)
        let r := cleanDerivLinCore (OxCompact.qrToQ cLin : ℝ) (rho (px 0)) (rho (px 1)) (rho (px 2))
          (px 0) (px 1) (px 2) (px 3) (px 4) (px 5)
        if negate then -r else r) =
        cleanDerivLinTarget slot negate (OxCompact.qrToQ cLin : ℝ) 0 := by
      funext x; unfold cleanDerivLinTarget; fin_cases slot <;> simp [cycEquiv]
    have hcongr : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}, f = g → AEncl b f A → AEncl b g A :=
      fun h hA => h ▸ hA
    have hhy12 := mkY12_encl hvp
    have hmp_fst : (mkMMp0 pb).1.2.1 = pb.c.c1 ∧ (mkMMp0 pb).1.2.2.1 = pb.c.c2 ∧ (mkMMp0
      pb).1.2.2.2.1 = pb.c.c3 ∧
        (mkMMp0 pb).1.2.2.2.2.2.2.2.1 = ziInfL pb.c.c1 pb.w.w1 ∧ (mkMMp0 pb).1.2.2.2.2.2.2.2.2.1 =
          ziInfL pb.c.c2 pb.w.w2 ∧
        (mkMMp0 pb).1.2.2.2.2.2.2.2.2.2.1 = ziInfL pb.c.c3 pb.w.w3 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    generalize hmp : mkMMp0 pb = mp at hM hu hmp_fst ⊢
    rcases hmp_fst with ⟨hy1e, hy2e, hy3e, hY1e, hY2e, hY3e⟩
    have hY3_m : ∀ x, boxMemV2 bp x → siMem mp.1.2.2.2.2.2.2.2.2.2.1 (x 3) := by
      rw [hY3e]; exact fun x hx => siMem_ziInfL (hpb.c_mem 3) (sBoxOk_delta_bound hpb hx 3)
    have hy3_m : siMem mp.1.2.2.2.1 (boxMidV2 bp 3) := by rw [hy3e]; exact hpb.c_mem 3
    have hy12_m : AEncl bp (fun x => x 1 * x 2) (mkY12 mp.1.2.1 mp.1.2.2.1 mp.1.2.2.2.2.2.2.2.1
      mp.1.2.2.2.2.2.2.2.2.1) := by
      rw [hy1e, hy2e, hY1e, hY2e]; exact hhy12
    generalize hmv : aCalcVBPBL pb mp.2.1 = mvp
    exact hcongr hfeq (by
      have hm := hpack (fun X Y => aMulWithL X Y (aCalcVBPBL pb X).1 (aCalcVBPBL pb X).2 (aCalcVBPBL
        pb Y).1 (aCalcVBPBL pb Y).2)
        (fun hA hB => aMulWithL_encl hA hB (fun x hx => (aCalcVBPBL_mem hA hx).1)
          (fun i x hx => (aCalcVBPBL_mem hA hx).2 i) (fun x hx => (aCalcVBPBL_mem hB hx).1)
          (fun i x hx => (aCalcVBPBL_mem hB hx).2 i))
        mp.1.2.1 mp.1.2.2.1 mp.1.2.2.2.1 mp.1.2.2.2.2.2.2.2.1 mp.1.2.2.2.2.2.2.2.2.1
          mp.1.2.2.2.2.2.2.2.2.2.1
        mp.2.1 mp.2.2.2.1 mvp.1 mvp.2 hM hu hy3_m hY3_m hy12_m hmv
      have heq_mv : (mvp.1, mvp.2) = AnalyticBase56.aCalcVBPB (mkSBox56 (permCBox (cycEquiv slot)
        b)) mp.2.1 := hmv.symm
      rw [show (AnalyticBase56.aCalcVBPB (mkSBox56 (permCBox (cycEquiv slot) b)) mp.2.1).1 = mvp.1
        from congrArg Prod.fst heq_mv.symm,
          show (AnalyticBase56.aCalcVBPB (mkSBox56 (permCBox (cycEquiv slot) b)) mp.2.1).2 = mvp.2
            from congrArg Prod.snd heq_mv.symm]
      exact hm)
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

theorem evalMuAJ_encl (slot : Fin 3) (cLin : QR) (sq : List QR) {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true) (hcne : cLin.n ≠ 0)
    (hok : evalMuAJ slot cLin sq (mkSBox56 b) = some R) :
    AEncl b (muTarget slot (OxCompact.qrToQ cLin : ℝ)) R := by
  unfold evalMuAJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set bp := permCBox (cycEquiv slot) b
    set pb := mkSBox56 bp
    have hvp := boxValidB_permCBox (cycEquiv slot) hv
    have hpb := mkSBox56_ok hvp
    rw [(mkSBox56_permCBox_cyc slot b).symm] at hok
    obtain ⟨sD, hsD_ok, hok⟩ := opt_some_lp hok
    obtain ⟨invU, hiu_ok, hok⟩ := opt_some_lp hok
    obtain ⟨invDen, hid_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    have ⟨hM, hMp, hu, hup, hD⟩ := mkMMp0_encl hvp
    obtain ⟨_, hsD⟩ := aSqrtL_encl hD hsD_ok
    obtain ⟨_, hiU⟩ := aInvPosL_encl hu hiu_ok
    have hd40 := mkD4AJ_encl (b := bp) hvp
    have hY3 : ∀ x, boxMemV2 bp x → siMem (ziInfL (pb.c.get 3) (pb.w.get 3)) (x 3) :=
      fun x hx => siMem_ziInfL (hpb.c_mem 3) (sBoxOk_delta_bound hpb hx 3)
    have hX3 := fun x hx => siMem_mul56K (hY3 x hx) (hY3 x hx)
    have hx3A : AEncl bp (fun x => x 3 * x 3)
        ⟨siMul56K pb.c.c3 pb.c.c3, ⟨.zero, .zero, .zero, siDblK pb.c.c3, .zero, .zero⟩,
         ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, lTwo,
          .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩ :=
      ⟨hvp, fun x _ => (contDiff_coord6_lp 3).contDiffAt.mul (contDiff_coord6_lp 3).contDiffAt,
       siMem_mul56K (hpb.c_mem 3) (hpb.c_mem 3),
       fun i => by rw [partial1_sq_coord6]; match i with
         | 3 => exact siMem_dblK (hpb.c_mem 3)
         | 0 | 1 | 2 | 4 | 5 => exact siMem_zero,
       fun i j _ _ => by rw [partial2_sq_coord6]; match i, j with
         | 3, 3 => exact lTwo_mem
         | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
         | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
         | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
         | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
         | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
         | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => exact siMem_zero⟩
    have hy4_3 : AEncl bp (fun x => x 3 * (x 3 * x 3))
        ⟨siMul56K pb.c.c3 (siMul56K pb.c.c3 pb.c.c3),
         ⟨.zero, .zero, .zero, siAddK (siMul56K pb.c.c3 pb.c.c3) (siDblK (siMul56K pb.c.c3
             pb.c.c3)), .zero, .zero⟩,
         ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
          siDblK (siAddK (siDblK (ziInfL pb.c.c3 pb.w.w3)) (ziInfL pb.c.c3 pb.w.w3)),
          .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩ :=
      ⟨hvp, fun x _ => (contDiff_coord6_lp 3).contDiffAt.mul ((contDiff_coord6_lp 3).contDiffAt.mul
          (contDiff_coord6_lp 3).contDiffAt),
       siMem_mul56K (hpb.c_mem 3) (siMem_mul56K (hpb.c_mem 3) (hpb.c_mem 3)),
       fun i => by
         have hd : HasFDerivAt (fun y : Fin 6 → ℝ => y 3 * (y 3 * y 3)) _ (boxMidV2 bp) :=
           (hasFDerivAt_coord6 3 _).mul ((hasFDerivAt_coord6 3 _).mul (hasFDerivAt_coord6 3 _))
         unfold partial1; rw [hd.fderiv]
         have c_add : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f + g) v = f v + g v := fun _ _ _ => rfl
         have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ =>
           rfl
         have c_proj : ∀ (k : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) k v = v k :=
           fun _ _ => rfl
         match i with
         | 3 =>
           simp only [c_add, c_smul, c_proj, coord, Pi.single_eq_same]
           exact siMem_eq_r (siMem_addK (siMem_mul56K (hpb.c_mem 3) (hpb.c_mem 3)) (siMem_dblK
             (siMem_mul56K (hpb.c_mem 3) (hpb.c_mem 3)))) (by ring)
         | 0 =>
           simp only [c_add, c_smul, c_proj, coord, Pi.single_eq_of_ne (by decide : (3 : Fin 6) ≠
             0), mul_zero, add_zero]
           exact siMem_zero
         | 1 =>
           simp only [c_add, c_smul, c_proj, coord, Pi.single_eq_of_ne (by decide : (3 : Fin 6) ≠
             1), mul_zero, add_zero]
           exact siMem_zero
         | 2 =>
           simp only [c_add, c_smul, c_proj, coord, Pi.single_eq_of_ne (by decide : (3 : Fin 6) ≠
             2), mul_zero, add_zero]
           exact siMem_zero
         | 4 =>
           simp only [c_add, c_smul, c_proj, coord, Pi.single_eq_of_ne (by decide : (3 : Fin 6) ≠
             4), mul_zero, add_zero]
           exact siMem_zero
         | 5 =>
           simp only [c_add, c_smul, c_proj, coord, Pi.single_eq_of_ne (by decide : (3 : Fin 6) ≠
             5), mul_zero, add_zero]
           exact siMem_zero,
       fun i j ξ hξ => by
         have hp1 : ∀ m y, partial1 m (fun z : Fin 6 → ℝ => z 3 * (z 3 * z 3)) y = if m = 3 then 3 *
           (y 3 * y 3) else 0 := fun m y => by
           have hd : HasFDerivAt (fun z : Fin 6 → ℝ => z 3 * (z 3 * z 3)) _ y :=
             (hasFDerivAt_coord6 3 y).mul ((hasFDerivAt_coord6 3 y).mul (hasFDerivAt_coord6 3 y))
           unfold partial1; rw [hd.fderiv]; by_cases hm : m = 3 <;> simp [hm, coord]; ring
         unfold partial2; rw [show (fun y => partial1 i _ y) = _ from funext (hp1 i)]
         by_cases hi : i = 3
         · subst hi; simp only [↓reduceIte]
           have hd : HasFDerivAt (fun z : Fin 6 → ℝ => 3 * (z 3 * z 3)) _ ξ :=
             ((hasFDerivAt_coord6 3 ξ).mul (hasFDerivAt_coord6 3 ξ)).const_mul 3
           rw [hd.fderiv]; by_cases hj : j = 3
           · subst j
             exact siMem_eq_r (siMem_dblK (siMem_addK (siMem_dblK (hY3 ξ hξ)) (hY3 ξ hξ)))
               (by simp [coord, smul_eq_mul]; ring)
           · have hzero : coord (n := 6) j 3 = 0 := Pi.single_eq_of_ne (Ne.symm hj) 1
             simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
               hzero, smul_eq_mul, mul_zero, add_zero]
             fin_cases j <;> first | exact absurd rfl hj | exact siMem_zero
         · simp only [hi, ↓reduceIte, fderiv_const_apply]
           fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact siMem_zero⟩
    have hmul_e : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}, AEncl bp f A → AEncl bp g B →
        AEncl bp (fun x => f x * g x) (aMulWithL A B (aCalcVBPBL pb A).1 (aCalcVBPBL pb A).2
          (aCalcVBPBL pb B).1 (aCalcVBPBL pb B).2) :=
      fun hA hB => aMulWithL_encl hA hB (fun x hx => (aCalcVBPBL_mem hA hx).1)
        (fun i x hx => (aCalcVBPBL_mem hA hx).2 i) (fun x hx => (aCalcVBPBL_mem hB hx).1)
        (fun i x hx => (aCalcVBPBL_mem hB hx).2 i)
    obtain ⟨_, hiDen⟩ := aInvPosL_encl (hmul_e hy4_3 hsD) hid_ok
    have hlhs := hmul_e (aDblL_encl (aSubL_encl (hmul_e hM hup) (hmul_e hMp hu))) hiU
    have hDm := aSubL_encl hD (hmul_e hx3A hd40)
    have hy12 := mkY12_encl hvp
    have hrhs := aMulKL_encl (hmul_e (hmul_e hy12 hu) (hmul_e hDm hiDen)) (siMem_packQR56K cLin)
    have hraw := aAddL_encl hlhs hrhs
    have hcRne : (OxCompact.qrToQ cLin : ℝ) ≠ 0 := by
      rw [qrToQ_real_lp]; exact div_ne_zero (by exact_mod_cast hcne) (by positivity)
    have hcore_eq : (fun x : Fin 6 → ℝ =>
        ((mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) * (2 *
          (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) -
          mpPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) * upsX
            (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) +
         (mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) * (2 *
           (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) -
          mpPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) * upsX
            (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))) *
        (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹ +
        (x 1 * x 2 * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) *
          ((deltaXY x - x 3 * x 3 * dXPartY 3 x) * (x 3 * (x 3 * x 3) * Real.sqrt (deltaXY x))⁻¹)) *
            (OxCompact.qrToQ cLin : ℝ)) =
        fun x => muCore (OxCompact.qrToQ cLin : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      funext x
      have hdm := delta_sub_x4_deltaDeriv (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x
        4) (x 5 * x 5)
      rw [← dXPartY_eq_dX4_3]
      unfold muCore deltaXY deltaY
      simp only [hcRne, ↓reduceIte, upsX] at hdm ⊢
      have hd_eq : deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) -
          x 3 * x 3 * deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x
            5) = _ := hdm
      rw [hd_eq]; ring
    have hu_p := aEncl_unpermCyc slot hv (hcore_eq ▸ hraw)
    have hfeq : (fun x => muCore (OxCompact.qrToQ cLin : ℝ) (x (cycEquiv slot 0)) (x (cycEquiv slot
      1)) (x (cycEquiv slot 2)) (x (cycEquiv slot 3)) (x (cycEquiv slot 4)) (x (cycEquiv slot 5))) =
        muTarget slot (OxCompact.qrToQ cLin : ℝ) := by
      funext x; unfold muTarget; fin_cases slot <;> simp [cycEquiv]
    rwa [hfeq] at hu_p
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

private theorem uy2DiffSq_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let pb := mkSBox56 b
    let X1 := siMul56K (ziInfL pb.c.c1 pb.w.w1) (ziInfL pb.c.c1 pb.w.w1)
    let X2 := siMul56K (ziInfL pb.c.c2 pb.w.w2) (ziInfL pb.c.c2 pb.w.w2)
    let X3 := siMul56K (ziInfL pb.c.c3 pb.w.w3) (ziInfL pb.c.c3 pb.w.w3)
    let x1m2 := siSubK (siMul56K pb.c.c1 pb.c.c1) (siMul56K pb.c.c2 pb.c.c2)
    AEncl b (fun x => (x 3 * x 3) * (x 3 * x 3) - (x 1 * x 1 - x 2 * x 2) * (x 1 * x
      1 - x 2 * x 2))
        ⟨siSubK (siMul56K (siMul56K pb.c.c3 pb.c.c3) (siMul56K pb.c.c3 pb.c.c3)) (siMul56K x1m2
            x1m2),
         ⟨.zero, siNegK (siDblK (siDblK (siMul56K pb.c.c1 x1m2))),
          siDblK (siDblK (siMul56K pb.c.c2 x1m2)), siDblK (siDblK (siMul56K pb.c.c3 (siMul56K
            pb.c.c3 pb.c.c3))), .zero, .zero⟩,
         ⟨.zero, .zero, siNegK (siDblK (siDblK (siAddK (siSubK X1 X2) (siDblK X1)))),
          .zero, siDblK (siDblK (siDblK (siMul56K (ziInfL pb.c.c1 pb.w.w1) (ziInfL pb.c.c2
            pb.w.w2)))),
          siDblK (siDblK (siAddK (siSubK X1 X2) (siNegK (siDblK X2)))),
          .zero, .zero, .zero, siDblK (siDblK (siAddK (siDblK X3) X3)),
          .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩ := by
  intro pb X1 X2 X3 x1m2
  have hpb := mkSBox56_ok hv
  have hY (k : Fin 6) (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ) :=
    siMem_ziInfL (hpb.c_mem k) (sBoxOk_delta_bound hpb hξ k)
  have hX (k : Fin 6) (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ) :=
    siMem_mul56K (hY k ξ hξ) (hY k ξ hξ)
  have hyc := hpb.c_mem
  have hxc := fun k => siMem_mul56K (hyc k) (hyc k)
  have hp1 : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => (y 3 * y 3) * (y 3 * y 3) - (y 1 * y 1 - y
    2 * y 2) * (y 1 * y 1 - y 2 * y 2)) x =
      match i.val with
      | 1 => -(4 * (x 1 * (x 1 * x 1 - x 2 * x 2)))
      | 2 => 4 * (x 2 * (x 1 * x 1 - x 2 * x 2))
      | 3 => 4 * (x 3 * (x 3 * x 3))
      | _ => 0 := fun i x => by
    have f := fun m : Fin 6 => (hasFDerivAt_coord6 m x).mul (hasFDerivAt_coord6 m x)
    have hd : HasFDerivAt (fun y : Fin 6 → ℝ => (y 3 * y 3) * (y 3 * y 3) - (y 1 * y 1 - y 2 * y
      2) * (y 1 * y 1 - y 2 * y 2)) _ x :=
      ((f 3).mul (f 3)).sub (((f 1).sub (f 2)).mul ((f 1).sub (f 2)))
    unfold partial1; rw [hd.fderiv]
    have c_add : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f + g) v = f v + g v := fun _ _ _ => rfl
    have c_sub : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f - g) v = f v - g v := fun _ _ _ => rfl
    have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ =>
      rfl
    have c_proj : ∀ (k : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) k v = v k :=
      fun _ _ => rfl
    match i with
    | 0 | 4 | 5 => simp only [c_add, c_sub, c_smul, c_proj, coord, Pi.mul_apply, Pi.sub_apply,
      Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
      add_zero, sub_zero, Fin.val_zero, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl]
    | 1 | 2 | 3 =>
      simp only [c_add, c_sub, c_smul, c_proj, coord, Pi.mul_apply, Pi.sub_apply,
        Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, sub_zero, zero_sub, Fin.val_one, Fin.val_two,
        show (3 : Fin 6).val = 3 from rfl]
      ring
  have hp2 : ∀ j i x, partial2 j i (fun y : Fin 6 → ℝ => (y 3 * y 3) * (y 3 * y 3) - (y 1 * y 1
    - y 2 * y 2) * (y 1 * y 1 - y 2 * y 2)) x =
      match i.val, j.val with
      | 1, 1 => -(4 * (x 1 * x 1 - x 2 * x 2 + (x 1 * x 1 + x 1 * x 1)))
      | 1, 2 | 2, 1 => 8 * (x 1 * x 2)
      | 2, 2 => 4 * (x 1 * x 1 - x 2 * x 2 + -(x 2 * x 2 + x 2 * x 2))
      | 3, 3 => 4 * (x 3 * x 3 + x 3 * x 3 + x 3 * x 3)
      | _, _ => 0 := fun j i x => by
    have f := fun m : Fin 6 => (hasFDerivAt_coord6 m x).mul (hasFDerivAt_coord6 m x)
    unfold partial2; rw [show (fun y => partial1 i _ y) = _ from funext (hp1 i)]
    fin_cases i
    · simp
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => -(4 * (y 1 * (y 1 * y 1 - y 2 * y 2)))) _ x :=
        (((hasFDerivAt_coord6 1 x).mul ((f 1).sub (f 2))).const_mul 4).neg
      change (fderiv ℝ (fun y : Fin 6 → ℝ => -(4 * (y 1 * (y 1 * y 1 - y 2 * y 2)))) x) _ = _
      rw [hd.fderiv]; fin_cases j <;> simp [coord] <;> ring
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y 2 * (y 1 * y 1 - y 2 * y 2))) _ x :=
        ((hasFDerivAt_coord6 2 x).mul ((f 1).sub (f 2))).const_mul 4
      change (fderiv ℝ (fun y : Fin 6 → ℝ => 4 * (y 2 * (y 1 * y 1 - y 2 * y 2))) x) _ = _
      rw [hd.fderiv]; fin_cases j <;> simp [coord] <;> ring
    · have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y 3 * (y 3 * y 3))) _ x :=
        ((hasFDerivAt_coord6 3 x).mul (f 3)).const_mul 4
      change (fderiv ℝ (fun y : Fin 6 → ℝ => 4 * (y 3 * (y 3 * y 3))) x) _ = _
      rw [hd.fderiv]
      fin_cases j <;> simp [coord]
      ring
    · simp
    · simp
  refine ⟨hv, fun x _ => by fun_prop,
    siMem_subK (siMem_mul56K (hxc 3) (hxc 3)) (siMem_mul56K (siMem_subK (hxc 1) (hxc 2))
      (siMem_subK (hxc 1) (hxc 2))),
    fun i => by
      rw [hp1 i]; fin_cases i
      · exact siMem_zero
      · exact siMem_eq_r (siMem_negK (siMem_dblK (siMem_dblK (siMem_mul56K (hyc 1) (siMem_subK
        (hxc 1) (hxc 2)))))) (by simp; ring)
      · exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_mul56K (hyc 2) (siMem_subK (hxc 1) (hxc
        2))))) (by simp; ring)
      · exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_mul56K (hyc 3) (hxc 3)))) (by
          simp
          ring)
      · exact siMem_zero
      · exact siMem_zero,
    fun i j ξ hξ => by
      rw [hp2 j i ξ]
      match i, j with
      | 1, 1 => exact siMem_eq_r (siMem_negK (siMem_dblK (siMem_dblK (siMem_addK (siMem_subK (hX
        1 ξ hξ) (hX 2 ξ hξ)) (siMem_dblK (hX 1 ξ hξ)))))) (by simp only [Fin.val_one]; ring)
      | 1, 2 | 2, 1 => exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY 1
        ξ hξ) (hY 2 ξ hξ))))) (by simp only [Fin.val_one, Fin.val_two]; ring)
      | 2, 2 => exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_addK (siMem_subK (hX 1 ξ hξ) (hX
        2 ξ hξ)) (siMem_negK (siMem_dblK (hX 2 ξ hξ)))))) (by simp only [Fin.val_two]; ring)
      | 3, 3 => exact siMem_eq_r (siMem_dblK (siMem_dblK (siMem_addK (siMem_dblK (hX 3 ξ hξ))
        (hX 3 ξ hξ)))) (by simp only [show (3 : Fin 6).val = 3 from rfl]; ring)
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
      | 1, 0 | 1, 3 | 1, 4 | 1, 5
      | 2, 0 | 2, 3 | 2, 4 | 2, 5
      | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
      | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => exact siMem_zero⟩

theorem evalUy2AJ_encl (slot : Fin 3) (cLin : QR) (sq : List QR) {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true) (hcne : cLin.n ≠ 0)
    (hok : evalUy2AJ slot cLin sq (mkSBox56 b) = some R) :
    AEncl b (uy2Target slot (OxCompact.qrToQ cLin : ℝ)) R := by
  unfold evalUy2AJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set bp := permCBox (cycEquiv slot) b
    set pb := mkSBox56 bp
    have hvp := boxValidB_permCBox (cycEquiv slot) hv
    have hpb := mkSBox56_ok hvp
    rw [(mkSBox56_permCBox_cyc slot b).symm] at hok
    obtain ⟨invD, hiD_ok, hok⟩ := opt_some_lp hok
    obtain ⟨sD, hsD_ok, hok⟩ := opt_some_lp hok
    obtain ⟨iy3V, hiy3V_ok, hok⟩ := opt_some_lp hok
    obtain ⟨iy3B, hiy3B_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    rw [siInvPos56K_eq] at hiy3V_ok hiy3B_ok
    have ⟨hM, hMp, _, _, hD⟩ := mkMMp0_encl hvp
    obtain ⟨_, hiD⟩ := aInvPosL_encl hD hiD_ok
    obtain ⟨_, hsD⟩ := aSqrtL_encl hD hsD_ok
    have hd40 := mkD4AJ_encl (b := bp) hvp
    have hY : ∀ k : Fin 6, ∀ ξ, boxMemV2 bp ξ → siMem (ziInfL (pb.c.get k) (pb.w.get k)) (ξ k) :=
      fun k ξ hξ => siMem_ziInfL (hpb.c_mem k) (sBoxOk_delta_bound hpb hξ k)
    have hyc := hpb.c_mem
    have hxc := fun k => siMem_mul56K (hyc k) (hyc k)
    have hx3A : AEncl bp (fun x => x 3 * x 3)
        ⟨siMul56K pb.c.c3 pb.c.c3, ⟨.zero, .zero, .zero, siDblK pb.c.c3, .zero, .zero⟩,
         ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, lTwo,
          .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩ :=
      ⟨hvp, fun x _ => (contDiff_coord6_lp 3).contDiffAt.mul (contDiff_coord6_lp 3).contDiffAt,
       hxc 3,
       fun i => by
         rw [partial1_sq_coord6]
         match i with
         | 3 => exact siMem_dblK (hyc 3)
         | 0 | 1 | 2 | 4 | 5 => exact siMem_zero,
       fun i j _ _ => by rw [partial2_sq_coord6]; match i, j with
         | 3, 3 => exact lTwo_mem
         | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
         | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
         | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
         | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
         | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
         | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => exact siMem_zero⟩
    have hmul_e : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}, AEncl bp f A → AEncl bp g B →
        AEncl bp (fun x => f x * g x) (aMulWithL A B (aCalcVBPBL pb A).1 (aCalcVBPBL pb A).2
          (aCalcVBPBL pb B).1 (aCalcVBPBL pb B).2) :=
      fun hA hB => aMulWithL_encl hA hB (fun x hx => (aCalcVBPBL_mem hA hx).1)
        (fun i x hx => (aCalcVBPBL_mem hA hx).2 i) (fun x hx => (aCalcVBPBL_mem hB hx).1)
        (fun i x hx => (aCalcVBPBL_mem hB hx).2 i)
    have hcoef := aEncl_const_add (hmul_e hx3A (hmul_e hd40 hiD)) lOne_mem
    have hcore := aSubL_encl (hmul_e hM hcoef) (hmul_e (aDblL_encl hx3A) hMp)
    have hdiffSq := uy2DiffSq_encl hvp
    have hy3_pos : ∀ x, boxMemV2 bp x → 0 < x 3 := fun x hx => (siMem_invPos56 hiy3B_ok (hY 3 x
      hx)).1
    have hiy3A : AEncl bp (fun x => (x 3)⁻¹)
        ⟨iy3V, ⟨.zero, .zero, .zero, siNegK (siMul56K iy3V iy3V), .zero, .zero⟩,
         ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
          siDblK (siMul56K (siMul56K iy3B iy3B) iy3B),
          .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩ := by
      have hv_m := (siMem_invPos56 hiy3V_ok (hyc 3)).2
      have hm := sBoxOk_mid_mem hpb
      have hp1 : ∀ i x, boxMemV2 bp x → partial1 i (fun y : Fin 6 → ℝ => (y 3)⁻¹) x = if i = 3 then
        -((x 3)⁻¹ * (x 3)⁻¹) else 0 := fun i x hx => by
        change partial1 i (Inv.inv ∘ fun y : Fin 6 → ℝ => y 3) x = _
        rw [partial1_comp (contDiffAt_inv ℝ (ne_of_gt (hy3_pos x hx)))
              ((contDiff_coord6_lp 3).contDiffAt.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) i,
                partial1_coord6, (hasDerivAt_inv (ne_of_gt (hy3_pos x hx))).deriv]
        by_cases hi : i = 3 <;> simp [hi]; ring
      refine ⟨hvp, fun x hx => (contDiffAt_inv ℝ (ne_of_gt (hy3_pos x hx))).comp x
        (contDiff_coord6_lp 3).contDiffAt,
        hv_m, fun i => by
          rw [hp1 i _ hm]
          fin_cases i <;> first | exact siMem_zero | exact siMem_negK (siMem_mul56K hv_m hv_m),
        fun i j ξ hξ => by
          have hb_m := (siMem_invPos56 hiy3B_ok (hY 3 ξ hξ)).2
          have hev : (fun y => partial1 i (fun z : Fin 6 → ℝ => (z 3)⁻¹) y) =ᶠ[𝓝 ξ]
              fun y => if i = 3 then -(((y 3) ^ 2)⁻¹) else 0 := by
            have ho : ∀ᶠ y in 𝓝 ξ, 0 < y 3 := (contDiff_coord6_lp
              3).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (hy3_pos ξ hξ))
            filter_upwards [ho] with y hy
            change partial1 i (Inv.inv ∘ fun z : Fin 6 → ℝ => z 3) y = _
            rw [partial1_comp (contDiffAt_inv ℝ (ne_of_gt hy))
                  ((contDiff_coord6_lp 3).contDiffAt.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) i,
                    partial1_coord6, (hasDerivAt_inv (ne_of_gt hy)).deriv]
            by_cases hi : i = 3 <;> simp [hi, pow_two]
          unfold partial2; rw [hev.fderiv_eq]
          by_cases hi : i = 3
          · subst hi; simp only [↓reduceIte]
            have hd0 : HasFDerivAt (fun y : Fin 6 → ℝ => ((y 3) ^ 2)⁻¹) _ ξ :=
              (hasDerivAt_inv (pow_ne_zero 2 (ne_of_gt (hy3_pos ξ hξ)))).comp_hasFDerivAt ξ
                ((hasFDerivAt_coord6 3 ξ).pow 2)
            have hd : HasFDerivAt (fun y : Fin 6 → ℝ => -(((y 3) ^ 2)⁻¹)) _ ξ := hd0.neg
            rw [hd.fderiv]
            by_cases hj : j = 3
            · subst hj
              simp only [Fin.isValue, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
                neg_smul, neg_neg, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
                coord, Pi.single_eq_same]
              exact siMem_eq_r (siMem_dblK (siMem_mul56K (siMem_mul56K hb_m hb_m) hb_m)) (by
                field_simp [ne_of_gt (hy3_pos ξ hξ)]; ring)
            · have hzero : coord (n := 6) j 3 = 0 := Pi.single_eq_of_ne (Ne.symm hj) 1
              simp only [Fin.isValue, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
                neg_smul, neg_neg, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hzero,
                mul_zero]
              fin_cases j <;> first | exact absurd rfl hj | exact siMem_zero
          · simp only [hi, ↓reduceIte, fderiv_const_apply]
            fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact siMem_zero⟩
    have hy12 := mkY12_encl hvp
    have hct := aMulKL_encl (hmul_e (hmul_e hy12 (hmul_e hdiffSq hiy3A)) hsD) (siMem_dblK
      (siMem_packQR56K cLin))
    have hraw := aAddL_encl hcore hct
    have hcRne : (OxCompact.qrToQ cLin : ℝ) ≠ 0 := by
      rw [qrToQ_real_lp]; exact div_ne_zero (by exact_mod_cast hcne) (by positivity)
    have hcore_eq : (fun x : Fin 6 → ℝ =>
        (mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) *
          (1 + x 3 * x 3 * (dXPartY 3 x * (deltaXY x)⁻¹)) -
         (x 3 * x 3 + x 3 * x 3) * mpPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2)
           (x 3) (x 4) (x 5)) +
        (x 1 * x 2 * (((x 3 * x 3) * (x 3 * x 3) - (x 1 * x 1 - x 2 * x 2) * (x 1 * x 1 - x 2 * x
          2)) * (x 3)⁻¹) *
          Real.sqrt (deltaXY x)) * ((OxCompact.qrToQ cLin : ℝ) + (OxCompact.qrToQ cLin : ℝ))) =
        fun x => uy2Core (OxCompact.qrToQ cLin : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      funext x; rw [← dXPartY_eq_dX4_3]; unfold uy2Core deltaXY deltaY; simp only [hcRne,
        ↓reduceIte]; ring
    have hu_p := aEncl_unpermCyc slot hv (hcore_eq ▸ hraw)
    have hfeq : (fun x => uy2Core (OxCompact.qrToQ cLin : ℝ) (x (cycEquiv slot 0)) (x (cycEquiv slot
      1)) (x (cycEquiv slot 2)) (x (cycEquiv slot 3)) (x (cycEquiv slot 4)) (x (cycEquiv slot 5))) =
        uy2Target slot (OxCompact.qrToQ cLin : ℝ) := by
      funext x; unfold uy2Target; fin_cases slot <;> simp [cycEquiv]
    rwa [hfeq] at hu_p
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

/-! ## 3. Master Tree Checker Soundness & Drop-In `*_pos_of_analytic` Wrappers -/

/-- An LP analytic specification has the required interval evaluation soundness property. -/
def LpAnalyticSpecSound (sp : LpAnalyticSpec) (root : CBox6) (F : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ tags sqrts cur out,
    (∀ x, (tBox cur).mem x → (tBox root).mem x) →
    boxValidB cur.lo cur.hi = true →
    sp.eval tags sqrts (mkSBox56 cur) = some out →
    SActiveEncl (mkSBox56 cur) cur F out

theorem checkLpLeafAnalytic_sound {sp : LpAnalyticSpec} {root cur : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (hspec : LpAnalyticSpecSound sp root F) (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (leaf : LpTreeL2Plus) (hchk : checkLpLeafAnalytic sp cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLpLeafAnalytic at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases ho : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [ho] at hchk; cases hchk
      | some out =>
        rw [ho] at hchk
        exact sSlackOk56_pos (mkSBox56_ok hv) (hspec tags sqrts cur out hsub hv ho) hchk
  | quad tags sqrts =>
    unfold checkLpLeafAnalytic at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases ho : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [ho] at hchk; cases hchk
      | some out =>
        rw [ho] at hchk
        exact sCheckQuadCert56_pos hv (hspec tags sqrts cur out hsub hv ho) hchk
  | dualChol tags sqrts lam =>
    unfold checkLpLeafAnalytic at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases ho : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [ho] at hchk; cases hchk
      | some out =>
        rw [ho] at hchk
        exact sCheckDualChol56_pos hv (hspec tags sqrts cur out hsub hv ho) lam hchk
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
    guardPrune =>
    unfold checkLpLeafAnalytic at hchk; cases hchk

private abbrev analyticTreeSoundOn
    (specs : List LpAnalyticSpec) (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard) (root : CBox6) (tree : LpTreeL2Plus) : Prop :=
  ∀ (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
    (∀ x, (tBox cur).mem x → (tBox root).mem x) →
    checkLpTreeAnalytic specs guard symPairs cur tree = true →
    ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      ∃ F ∈ Fs, 0 < F x

private theorem analytic_pinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6)
    (toHi : Bool) {x : Fin 6 → ℝ} (hx : (tBox (boxPinFace b d toHi)).mem x) :
    (tBox b).mem x := by
  intro i
  have hi := hx i
  dsimp only [boxPinFace, tBox] at hi
  dsimp only [tBox]
  by_cases h : i = d
  · subst h
    have hle : (OxCompact.qrToQ (b.lo i) : ℝ) ≤ (OxCompact.qrToQ (b.hi i) : ℝ) := by
      exact_mod_cast (OxCompact.qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte] at hi
      exact ⟨hi.1, hi.2.trans hle⟩
    · simp only [↓reduceIte] at hi
      exact ⟨hle.trans hi.1, hi.2⟩
  · simpa only [h, ↓reduceIte] using hi

private theorem analyticTreeSoundOn_concave
    (specs : List LpAnalyticSpec) (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard) (root : CBox6)
    (hlen : specs.length = Fs.length)
    (hspec : ∀ (idx : Nat) sp F, specs[idx]? = some sp → Fs[idx]? = some F →
      LpAnalyticSpecSound sp root F)
    (dim : Fin 6) (tags : Nat) (sqrts : List QR) (loChild hiChild : LpTreeL2Plus)
    (ihlo : analyticTreeSoundOn specs Fs guard root loChild)
    (ihhi : analyticTreeSoundOn specs Fs guard root hiChild) :
    analyticTreeSoundOn specs Fs guard root (.concaveSplit dim tags sqrts loChild hiChild) := by
  intro symPairs cur hsub hchk x hx hsym hg
  unfold checkLpTreeAnalytic at hchk
  match specs, Fs, hlen with
  | [sp], [F], _ =>
    dsimp only at hchk
    split at hchk
    · rename_i hstep
      simp only [Bool.and_eq_true] at hstep hchk
      have hgsLo := guardConcSafeB_sound guard cur dim false x hx hg hstep.1
      have hgsHi := guardConcSafeB_sound guard cur dim true x hx hg hstep.1
      have hc := hstep.2
      unfold checkConcaveStepAnalytic at hc
      cases hv : boxValidB cur.lo cur.hi with
      | false => rw [hv] at hc; cases hc
      | true =>
        rw [hv] at hc; dsimp only at hc
        cases ho : sp.eval tags sqrts (mkSBox56 cur) with
        | none => rw [ho] at hc; cases hc
        | some out =>
          rw [ho] at hc
          have hmin := sCheckConcave56_sound (hspec 0 sp F rfl rfl tags sqrts cur out hsub hv ho)
            dim hc x hx
          have hsubPin (toHi : Bool) (y : Fin 6 → ℝ)
              (hy : (tBox (boxPinFace cur dim toHi)).mem y) : (tBox root).mem y :=
            hsub y (analytic_pinFace_sub hv dim toHi hy)
          rcases le_total (F (Function.update x dim (OxCompact.qrToQ (cur.lo dim) : ℝ)))
                          (F (Function.update x dim (OxCompact.qrToQ (cur.hi dim) : ℝ))) with
                            hlo_le | hhi_le
          · have hmemL : (tBox (boxPinFace cur dim false)).mem (Function.update x dim
            (OxCompact.qrToQ (cur.lo dim) : ℝ)) := fun i => by
              by_cases hi : i = dim
              · subst hi; simp [boxPinFace, tBox]
              · simpa [boxPinFace, tBox, hi] using hx i
            have hsymL : ∀ p ∈ symPairs.filter (fun p => p.2 != dim),
                Function.update x dim (OxCompact.qrToQ (cur.lo dim) : ℝ) p.1 ≤ Function.update x
                  dim (OxCompact.qrToQ (cur.lo dim) : ℝ) p.2 := by
              intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp; rw [Function.update_of_ne
                hp.2]
              by_cases h1 : p.1 = dim
              · rw [h1, Function.update_self]
                exact le_trans (hx dim).1 (by
                  rw [← h1]
                  exact hsym p hp.1)
              · rw [Function.update_of_ne h1]; exact hsym p hp.1
            obtain ⟨G, hGm, hGp⟩ := ihlo _ (boxPinFace cur dim false) (hsubPin false) hchk.1 _
              hmemL hsymL hgsLo
            simp only [List.mem_singleton] at hGm; subst hGm
            exact ⟨G, by simp, lt_of_lt_of_le hGp (le_trans (min_eq_left hlo_le).symm.le (by exact
              hmin))⟩
          · have hmemH : (tBox (boxPinFace cur dim true)).mem (Function.update x dim
            (OxCompact.qrToQ (cur.hi dim) : ℝ)) := fun i => by
              by_cases hi : i = dim
              · subst hi; simp [boxPinFace, tBox]
              · simpa [boxPinFace, tBox, hi] using hx i
            have hsymH : ∀ p ∈ symPairs.filter (fun p => p.1 != dim),
                Function.update x dim (OxCompact.qrToQ (cur.hi dim) : ℝ) p.1 ≤ Function.update x
                  dim (OxCompact.qrToQ (cur.hi dim) : ℝ) p.2 := by
              intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp; rw [Function.update_of_ne
                hp.2]
              by_cases h2 : p.2 = dim
              · rw [h2, Function.update_self]
                exact le_trans (by rw [← h2]; exact hsym p hp.1) (hx dim).2
              · rw [Function.update_of_ne h2]; exact hsym p hp.1
            obtain ⟨G, hGm, hGp⟩ := ihhi _ (boxPinFace cur dim true) (hsubPin true) hchk.2 _ hmemH
              hsymH hgsHi
            simp only [List.mem_singleton] at hGm; subst hGm
            exact ⟨G, by simp, lt_of_lt_of_le hGp (le_trans (min_eq_right hhi_le).symm.le (by
              exact hmin))⟩
    · cases hchk
  | [], _, _ | _ :: _ :: _, _, _ => cases hchk

theorem checkLpTreeAnalytic_sound
    (specs : List LpAnalyticSpec) (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard) (root : CBox6)
    (hlen : specs.length = Fs.length)
    (hspec : ∀ (idx : Nat) sp F, specs[idx]? = some sp → Fs[idx]? = some F → LpAnalyticSpecSound sp
      root F) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeAnalytic specs guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x := by
  have hlookup : ∀ (idx : Nat) sp, specs[idx]? = some sp → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx sp hsp
    have hlt : idx < specs.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsp; cases hsp
    have hltF : idx < Fs.length := by omega
    exact ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro _ cur hsub hchk x hx _ _
    unfold checkLpTreeAnalytic at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; obtain ⟨F, hF, hFm⟩ := hlookup 0 sp h0
      exact ⟨F, hFm, checkLpLeafAnalytic_sound (hspec 0 sp F h0 hF) hsub _ hchk x hx⟩
  | quad tags sqrts =>
    intro _ cur hsub hchk x hx _ _
    unfold checkLpTreeAnalytic at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; obtain ⟨F, hF, hFm⟩ := hlookup 0 sp h0
      exact ⟨F, hFm, checkLpLeafAnalytic_sound (hspec 0 sp F h0 hF) hsub _ hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro _ cur hsub hchk x hx _ _
    unfold checkLpTreeAnalytic at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; obtain ⟨F, hF, hFm⟩ := hlookup 0 sp h0
      exact ⟨F, hFm, checkLpLeafAnalytic_sound (hspec 0 sp F h0 hF) hsub _ hchk x hx⟩
  | disj dagIdx leaf =>
    intro _ cur hsub hchk x hx _ _
    unfold checkLpTreeAnalytic at hchk
    cases hd : specs[dagIdx]? with
    | none => rw [hd] at hchk; cases hchk
    | some sp =>
      rw [hd] at hchk; obtain ⟨F, hF, hFm⟩ := hlookup dagIdx sp hd
      exact ⟨F, hFm, checkLpLeafAnalytic_sound (hspec dagIdx sp F hd hF) hsub leaf hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym hg
    unfold checkLpTreeAnalytic at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hlo_c, hc_hi⟩, hl⟩, hr⟩
    have hlo_cR : (OxCompact.qrToQ (cur.lo dim) : ℝ) ≤ (OxCompact.qrToQ cut : ℝ) := by
      exact_mod_cast (OxCompact.qrVal_le _ _).mp hlo_c
    have hc_hiR : (OxCompact.qrToQ cut : ℝ) ≤ (OxCompact.qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (OxCompact.qrVal_le _ _).mp hc_hi
    by_cases hle : x dim ≤ (OxCompact.qrToQ cut : ℝ)
    · exact ihl symPairs (boxSplitLeft cur dim cut) (fun y hy => hsub y (fun i => by
        have hi := hy i; by_cases hd : i = dim
        · subst hd; dsimp only [boxSplitLeft, tBox] at hi ⊢; simp only [↓reduceIte] at hi
          exact ⟨hi.1, le_trans hi.2 hc_hiR⟩
        · dsimp only [boxSplitLeft, tBox] at hi ⊢; simp only [hd, ↓reduceIte] at hi; exact hi)) hl x
          (fun i => by
        have hi := hx i; by_cases hd : i = dim
        · subst hd; dsimp only [boxSplitLeft, tBox]; simp only [↓reduceIte]; exact ⟨hi.1, hle⟩
        · dsimp only [boxSplitLeft, tBox]; simp only [hd, ↓reduceIte]; exact hi) hsym hg
    · exact ihr symPairs (boxSplitRight cur dim cut) (fun y hy => hsub y (fun i => by
        have hi := hy i; by_cases hd : i = dim
        · subst hd; dsimp only [boxSplitRight, tBox] at hi ⊢; simp only [↓reduceIte] at hi
          exact ⟨le_trans hlo_cR hi.1, hi.2⟩
        · dsimp only [boxSplitRight, tBox] at hi ⊢; simp only [hd, ↓reduceIte] at hi; exact hi)) hr
          x (fun i => by
        have hi := hx i; by_cases hd : i = dim
        · subst hd; dsimp only [boxSplitRight, tBox]; simp only [↓reduceIte]; exact ⟨le_of_not_ge
          hle, hi.2⟩
        · dsimp only [boxSplitRight, tBox]; simp only [hd, ↓reduceIte]; exact hi) hsym hg
  | monoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub hchk x hx hsym hg
    unfold checkLpTreeAnalytic at hchk
    match specs, Fs, hlen with
    | [sp], [F], _ =>
      dsimp only at hchk
      split at hchk
      · rename_i hstep
        simp only [Bool.and_eq_true] at hstep
        have hgs := guardMonoSafeB_sound guard cur dim toHi x hx hg hstep.1
        have hm := hstep.2
        unfold checkMonoStepAnalytic at hm
        cases hv : boxValidB cur.lo cur.hi with
        | false => rw [hv] at hm; cases hm
        | true =>
          rw [hv] at hm; dsimp only at hm
          cases ho : sp.eval tags sqrts (mkSBox56 cur) with
          | none => rw [ho] at hm; cases hm
          | some out =>
            rw [ho] at hm
            have hle := sCheckMonoDir56_sound hv (hspec 0 sp F rfl rfl tags sqrts cur out hsub hv
              ho) dim toHi hm x hx
            set v := if toHi then (OxCompact.qrToQ (cur.hi dim) : ℝ) else (OxCompact.qrToQ (cur.lo
              dim) : ℝ)
            have hpin_mem : (tBox (boxPinFace cur dim toHi)).mem (Function.update x dim v) := fun i
              => by
              by_cases hi : i = dim
              · subst hi; cases toHi <;> simp [boxPinFace, tBox, v]
              · simpa [boxPinFace, tBox, hi] using hx i
            have hpin_sub (y : Fin 6 → ℝ) (hy : (tBox (boxPinFace cur dim toHi)).mem y) :
                (tBox root).mem y := hsub y (analytic_pinFace_sub hv dim toHi hy)
            have hsym' : ∀ p ∈ symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim),
                Function.update x dim v p.1 ≤ Function.update x dim v p.2 := by
              intro p hp; simp only [List.mem_filter] at hp
              have hb := hsym p hp.1
              cases toHi
              · simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hp; rw
                [Function.update_of_ne hp.2]
                by_cases h1 : p.1 = dim
                · rw [h1, Function.update_self]; exact le_trans (hx dim).1 (by rwa [← h1])
                · rw [Function.update_of_ne h1]; exact hb
              · simp only [↓reduceIte, bne_iff_ne] at hp; rw [Function.update_of_ne hp.2]
                by_cases h2 : p.2 = dim
                · rw [h2, Function.update_self]; exact le_trans (by rwa [← h2]) (hx dim).2
                · rw [Function.update_of_ne h2]; exact hb
            obtain ⟨G, hGm, hGp⟩ := ih _ (boxPinFace cur dim toHi) hpin_sub hchk _ hpin_mem hsym'
              hgs
            simp only [List.mem_singleton] at hGm; subst hGm
            exact ⟨G, by simp, lt_of_lt_of_le hGp hle⟩
      · cases hchk
    | [], _, _ | _ :: _ :: _, _, _ => cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihlo ihhi =>
    exact analyticTreeSoundOn_concave specs Fs guard root hlen hspec dim tags sqrts loChild hiChild
      ihlo ihhi
  | symPrune a b' =>
    intro symPairs cur _ hchk x hx hsym _
    unfold checkLpTreeAnalytic at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b' := by simpa using hp_eq.2
    have hxy : x a ≤ x b' := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR : (OxCompact.qrToQ (cur.hi b') : ℝ) < (OxCompact.qrToQ (cur.lo a) : ℝ) := by
      exact_mod_cast (OxCompact.qrVal_lt _ _).mp hlt
    have hxa : (OxCompact.qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b' ≤ (OxCompact.qrToQ (cur.hi b') : ℝ) := (hx b').2
    linarith
  | guardPrune =>
    intro _ cur _ hchk x hx _ hg
    unfold checkLpTreeAnalytic at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      simp only [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      simp only [guardActive] at hg
      linarith

theorem checkLpTreeAnalytic_single_sound (sp : LpAnalyticSpec) (F : (Fin 6 → ℝ) → ℝ)
    (guard : Option LpGuard) (root : CBox6) (hspec : LpAnalyticSpecSound sp root F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeAnalytic [sp] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x → 0 < F x := by
  intro x hx hsym hg
  obtain ⟨G, hGm, hGp⟩ := checkLpTreeAnalytic_sound [sp] [F] guard root rfl
    (fun idx s g hs hgf => by
      match idx with
      | 0 =>
        injection hs with hs
        injection hgf with hgf
        subst s
        subst g
        exact hspec
      | _ + 1 => cases hs)
    tree symPairs root (fun _ h => h) hchk x hx hsym hg
  simp only [List.mem_singleton] at hGm; rwa [hGm] at hGp

/-! ## 4. Individual `LpAnalyticSpecSound` Instances & Drop-In Wrappers -/

private theorem lift_aEncl {b : CBox6} {F : (Fin 6 → ℝ) → ℝ} {o : Option AJ} {out : SJet56}
    (_hv : boxValidB b.lo b.hi = true) (ho : Option.map (ajToSJet (mkSBox56 b)) o = some out)
    (h : ∀ R, o = some R → AEncl b F R) : SActiveEncl (mkSBox56 b) b F out := by
  cases ho_eq : o with
  | none => rw [ho_eq] at ho; cases ho
  | some R => rw [ho_eq] at ho; injection ho with hO; subst hO; exact (h R ho_eq).toSActiveEncl

theorem specAnalytic_cosElim (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ :
  QR) (root : CBox6) :
    LpAnalyticSpecSound (.cosElim dihSlot negSign Lc0 Ly remQ) root
      (cosElimTarget dihSlot negSign (OxCompact.qrToQ Lc0 : ℝ) (fun i => (OxCompact.qrToQ (Ly i) :
        ℝ)) (OxCompact.qrToQ remQ : ℝ)) :=
  fun _ sq _ _ _ hv ho => lift_aEncl hv ho fun _ hr => evalCosElimAJ_encl dihSlot negSign Lc0 Ly
    remQ sq hv hr

theorem specAnalytic_rhazimCos0 (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR) (root : CBox6) :
    LpAnalyticSpecSound (.rhazimCos0 Lc0 Ly remQ) root
      (rhazimCosTarget 0 false (OxCompact.qrToQ Lc0 : ℝ) (fun i => (OxCompact.qrToQ (Ly i) : ℝ))
        (OxCompact.qrToQ remQ : ℝ)) :=
  fun _ sq _ _ _ hv ho => lift_aEncl hv ho fun _ hr => evalRhazimCos0AJ_encl Lc0 Ly remQ sq hv hr

theorem specAnalytic_solTan0 (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR) (root : CBox6) :
    LpAnalyticSpecSound (.solTan0 uc0 uy remQ) root
      (solTanTarget false false (OxCompact.qrToQ uc0 : ℝ) (fun i => (OxCompact.qrToQ (uy i) : ℝ))
        (OxCompact.qrToQ remQ : ℝ)) :=
  fun _ sq _ _ _ hv ho => lift_aEncl hv ho fun _ hr => evalSolTan0AJ_encl uc0 uy remQ sq hv hr

theorem specAnalytic_eulerTaum0 (c0 : QR) (cy : Fin 6 → QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    LpAnalyticSpecSound (.eulerTaum0 c0 cy) root
      (eulerTaumTarget 0 (OxCompact.qrToQ c0 : ℝ) (fun i => (OxCompact.qrToQ (cy i) : ℝ))) :=
  fun sig sq _cur _ hsub hv ho => lift_aEncl hv ho fun _ hr =>
    evalEulerTaum0AJ_encl c0 cy sig sq hv
      (fun x hx => hpos x (hsub x hx)) (fun x hx => hu1 x (hsub x hx))
      (fun x hx => hu2 x (hsub x hx)) (fun x hx => hu3 x (hsub x hx))
      (fun x hx => hea x (hsub x hx)) hr

theorem specAnalytic_cleanDerivLin (slot : Fin 3) (negate : Bool) (cLin : QR) (hcne : cLin.n ≠ 0)
  (root : CBox6) :
    LpAnalyticSpecSound (.cleanDerivLin slot negate cLin) root
      (cleanDerivLinTarget slot negate (OxCompact.qrToQ cLin : ℝ) 0) :=
  fun _ sq _ _ _ hv ho => lift_aEncl hv ho fun _ hr => evalCleanDerivLinAJ_encl slot negate cLin sq
    hv hcne hr

theorem specAnalytic_mu (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    LpAnalyticSpecSound (.mu slot cLin) root (muTarget slot (OxCompact.qrToQ cLin : ℝ)) :=
  fun _ sq _ _ _ hv ho => lift_aEncl hv ho fun _ hr => evalMuAJ_encl slot cLin sq hv hcne hr

theorem specAnalytic_uy2 (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    LpAnalyticSpecSound (.uy2 slot cLin) root (uy2Target slot (OxCompact.qrToQ cLin : ℝ)) :=
  fun _ sq _ _ _ hv ho => lift_aEncl hv ho fun _ hr => evalUy2AJ_encl slot cLin sq hv hcne hr

theorem cosElim_pos_of_analytic (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR)
  (remQ : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeAnalytic [.cosElim dihSlot negSign Lc0 Ly remQ] guard symPairs root tree =
      true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cosElimTarget dihSlot negSign (OxCompact.qrToQ Lc0 : ℝ) (fun i => (OxCompact.qrToQ (Ly i)
        : ℝ)) (OxCompact.qrToQ remQ : ℝ) x :=
  checkLpTreeAnalytic_single_sound _ _ guard root (specAnalytic_cosElim dihSlot negSign Lc0 Ly remQ
    root) symPairs tree hchk

theorem rhazimCos0_pos_of_analytic (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeAnalytic [.rhazimCos0 Lc0 Ly remQ] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < rhazimCosTarget 0 false (OxCompact.qrToQ Lc0 : ℝ) (fun i => (OxCompact.qrToQ (Ly i) : ℝ))
        (OxCompact.qrToQ remQ : ℝ) x :=
  checkLpTreeAnalytic_single_sound _ _ guard root (specAnalytic_rhazimCos0 Lc0 Ly remQ root)
    symPairs tree hchk

theorem solTan0_pos_of_analytic (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeAnalytic [.solTan0 uc0 uy remQ] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < solTanTarget false false (OxCompact.qrToQ uc0 : ℝ) (fun i => (OxCompact.qrToQ (uy i) : ℝ))
        (OxCompact.qrToQ remQ : ℝ) x :=
  checkLpTreeAnalytic_single_sound _ _ guard root (specAnalytic_solTan0 uc0 uy remQ root) symPairs
    tree hchk

theorem eulerTaum0_pos_of_analytic (c0 : QR) (cy : Fin 6 → QR)
    (guard : Option LpGuard) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeAnalytic [.eulerTaum0 c0 cy] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget 0 (OxCompact.qrToQ c0 : ℝ) (fun i => (OxCompact.qrToQ (cy i) : ℝ)) x :=
  checkLpTreeAnalytic_single_sound _ _ guard root (specAnalytic_eulerTaum0 c0 cy root hpos hu1 hu2
    hu3 hea) symPairs tree hchk

theorem cleanDerivLin_pos_of_analytic (slot : Fin 3) (negate : Bool) (cLin : QR) (hcne : cLin.n ≠ 0)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeAnalytic [.cleanDerivLin slot negate cLin] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cleanDerivLinTarget slot negate (OxCompact.qrToQ cLin : ℝ) 0 x :=
  checkLpTreeAnalytic_single_sound _ _ guard root (specAnalytic_cleanDerivLin slot negate cLin hcne
    root) symPairs tree hchk

end Kepler.Nli.Engines.LpCompact

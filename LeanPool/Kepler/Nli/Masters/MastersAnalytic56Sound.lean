/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Masters.MastersAnalytic56Core
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Sound
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import LeanPool.Kepler.Nli.Engines.RestCompact.CornerGuardSound
public import LeanPool.Kepler.Nli.Engines.OxCompact.Y4Mono
public import LeanPool.Kepler.Nli.Engines.OxCompact.ShapeBank
public import LeanPool.Kepler.Text.Packing.Tskajxy.Cell3Gamma
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion

/-!
# Masters Analytic56Sound

Kepler.Nli.Masters.MastersAnalytic56Sound — Soundness of `MastersAnalytic56Core`
reusing `Analytic56SoundBase`, `Analytic56Sound`, and `CornerGuardSound`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox
  qrToQ qrToQ_def qrVal qrVal_le deltaXY vec6 gchi0R gchi1R)
open Kepler.Nli.Engines.LpCompact (SBox56 SI siAddK siMul56K siDblK mkSBox56
  sSlackOk56 sCheckQuadCert56 sCheckDualChol56 sCheckQuadCert56_pos sCheckDualChol56_pos)
open Kepler.Nli.Engines.LpCompact.V2Sound (siMem boxMemV2 boxMidV2
  mkSBox56_ok sBoxOk_delta_bound sSlackOk56_pos)
open Kepler.Nli.Engines.RestCompact

open Kepler.Nli.Engines.OxCompact (oxGenFCfg dihYPerm oxDerivTarget oxDerivAlg1 oxDerivAlg2
  oxDerivAlg4 oxDerivCoef
  dXPartY dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2 dXPartY_eq_dX4_3 dXPartY_eq_dX4_4
  dXPartY_eq_dX4_5 oxGenFCfg_hasDerivAt_y1 oxGenFCfg_hasDerivAt_y2 oxGenFCfg_hasDerivAt_y4
  lmfun_continuous OxDebtCfg)

/-! ## 0. Hoisted Pure-Math Definitions & Bounds (retired legacy `RestDag*` / `BoxConcaveBounds`) -/

/-- Exact rational parameter for certificate replay for upstream entry `qrZero`. -/
def qrZero : QR := ⟨0, 0⟩

/-- Reorder the six edge coordinates to make the chosen dihedral edge the first coordinate. -/
def restDihPerm (k : Nat) : Fin 6 → Fin 6 :=
  match k with
  | 0 => vec6 0 1 2 3 4 5
  | 1 => vec6 1 2 0 4 5 3
  | 2 => vec6 2 0 1 5 3 4
  | 3 => vec6 3 2 4 0 5 1
  | 4 => vec6 4 0 5 1 3 2
  | _ => vec6 5 0 4 2 3 1

theorem oxGenFCfg_eq_sum (cfg : OxDebtCfg) (x : Fin 6 → ℝ) :
    oxGenFCfg cfg x =
      let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
      gR * volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      + (8 * mm1) * gR
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrToQ cfg.cB : ℝ)) *
        dihYPerm 0 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2))) * dihYPerm 1 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihYPerm 2 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2))) * dihYPerm 3 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihYPerm 4 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihYPerm 5 x
      + (if cfg.hasBump then bump (x 0 / 2) - bump (x 3 / 2) else 0)
      + ((qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC :
        ℝ)) := by
  unfold oxGenFCfg oxGenF gamma4fgcy dihYPerm vol4f solY; simp only [qrToQ_def]
  have hdih_sym : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f)
      (e*e) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f)
      (e*e) := by unfold deltaX4; ring
    rw [ha, hb]
  have hdih_opp : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a e f d b c := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (e*e) (f*f) (d*d) (b*b)
      (c*c) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (e*e) (f*f) (d*d) (b*b)
      (c*c) := by unfold deltaX4; ring
    rw [ha, hb]
  have e0 : dihY (x 0) (x 4) (x 5) (x 3) (x 1) (x 2) = dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
    hdih_opp _ _ _ _ _ _
  have e1 : dihY (x 1) (x 5) (x 3) (x 4) (x 2) (x 0) = dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) :=
    by rw [hdih_opp, hdih_sym]
  have e2 : dihY (x 2) (x 3) (x 4) (x 5) (x 0) (x 1) = dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) :=
    by rw [hdih_opp, hdih_sym]
  have e3a : dihY (x 3) (x 4) (x 2) (x 0) (x 1) (x 5) = dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) :=
    hdih_sym _ _ _ _ _ _
  have e3b : dihY (x 3) (x 1) (x 5) (x 0) (x 4) (x 2) = dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) :=
    by rw [hdih_opp, hdih_sym]
  have e4a : dihY (x 4) (x 5) (x 0) (x 1) (x 2) (x 3) = dihY (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) :=
    hdih_sym _ _ _ _ _ _
  have e4b : dihY (x 4) (x 2) (x 3) (x 1) (x 5) (x 0) = dihY (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) :=
    by rw [hdih_opp, hdih_sym]
  have e5 : dihY (x 5) (x 3) (x 1) (x 2) (x 0) (x 4) = dihY (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) :=
    by rw [hdih_opp, hdih_sym]
  rw [e0, e1, e2, e3a, e3b, e4a, e4b, e5]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  cases cfg.gHalf <;> cases cfg.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    field_simp [hpi] <;> ring

/-- Circumradius numerator minus eight times the tetrahedral discriminant in squared-edge
coordinates. -/
noncomputable def rhoSub8Delta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rhoX x1 x2 x3 x4 x5 x6 - 8 * deltaX x1 x2 x3 x4 x5 x6

/-- The same discriminant expression evaluated at the squares of the ordinary edge lengths. -/
noncomputable def rhoSub8DeltaY (x : Fin 6 → ℝ) : ℝ :=
  rhoSub8Delta (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)

/-- Polynomial testing the specified circumradius bound on the face with edge coordinates zero,
one and five. -/
noncomputable def eta126GtTarget (x : Fin 6 → ℝ) : ℝ :=
  x 0 * x 0 * (x 1 * x 1) * (x 5 * x 5) -
    (4489 / 2500 : ℝ) * upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)

/-- Gamma-four score divided by the weight parameter with the constant offset added. -/
noncomputable def gamma4DivTarget (w : Nat) (cC : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / (w : ℝ) + cC

/-- Gamma-three face score at radius √2 with the constant offset added. -/
noncomputable def gamma3fTarget (cC : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  gamma3f (x 0) (x 1) (x 5) (Real.sqrt 2) lmfun + cC

/-- Arctangent argument obtained from the opposite discriminant derivative and scaled
discriminant root. -/
noncomputable def dihRatio (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  let p := restDihPerm k.val
  let dx4 := deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
    (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))
  (-dx4) * (x (p 0) * (2 * Real.sqrt (deltaXY x)))⁻¹

private theorem atn2_eq_arctan_div {a b : ℝ} (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]
  split_ifs with h1 h2 h3
  · rfl
  · have hba : 0 < b / a := div_pos h2 ha
    rw [show a / b = (b / a)⁻¹ from by field_simp, Real.arctan_inv_of_pos hba]; ring
  · have hz : 0 < -(b / a) := by rw [neg_pos]; exact div_neg_of_neg_of_pos h3 ha
    have h1' : a / b = -(-(b / a))⁻¹ := by field_simp
    have h2' : b / a = -(-(b / a)) := by ring
    rw [h1', Real.arctan_neg, Real.arctan_inv_of_pos hz, h2', Real.arctan_neg]; ring
  · have hb0 : b = 0 := by linarith
    rw [hb0] at h1; simp at h1; linarith

theorem dihY_eq_pi2_add_arctan {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan
        (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
          (y1 * (2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)))⁻¹) := by
  unfold dihY dihXf deltaY at *
  have hden : 0 < Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 *
    y5) (y6 * y6)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6
    * y6)) =
      y1 * (2 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) :=
        by
    have h4 : (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 := by ring
    rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
  rw [atn2_eq_arctan_div hden, hsq]; congr 1

theorem dihYPerm_eq_pi2_add_arctan (k : Fin 6) (x : Fin 6 → ℝ)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x) :
    dihYPerm k x = Real.pi / 2 + Real.arctan (dihRatio k x) := by
  have hd_perm : ∀ p : Fin 6 → Fin 6,
      deltaX (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
        (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5)) = deltaXY x →
      dihY (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5)) =
        Real.pi / 2 + Real.arctan
          (-(deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
            (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))) *
            (x (p 0) * (2 * Real.sqrt (deltaXY x)))⁻¹) := by
    intro p hp
    have hd' : 0 < deltaY (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5)) := by
      unfold deltaY; rw [hp]; exact hd
    rw [dihY_eq_pi2_add_arctan (hpos (p 0)) hd']; unfold deltaY; rw [hp]
  fin_cases k
  · exact hd_perm (restDihPerm 0) (by simp only [deltaX, deltaXY, restDihPerm, vec6])
  · exact hd_perm (restDihPerm 1) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)
  · exact hd_perm (restDihPerm 2) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)
  · exact hd_perm (restDihPerm 3) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)
  · exact hd_perm (restDihPerm 4) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)
  · exact hd_perm (restDihPerm 5) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)

theorem rhoSub8Delta_mono_0 {a b x2 x3 x4 x5 x6 : ℝ}
    (hab : a ≤ b) (ha : 4 ≤ a) (_hb : b ≤ 8)
    (h2 : 4 ≤ x2) (h3 : 4 ≤ x3) (h4l : 4 ≤ x4) (h4h : x4 ≤ 8)
    (h5 : 4 ≤ x5) (h6 : 4 ≤ x6) :
    rhoSub8Delta a x2 x3 x4 x5 x6 ≤ rhoSub8Delta b x2 x3 x4 x5 x6 := by
  have hdiff : rhoSub8Delta b x2 x3 x4 x5 x6 - rhoSub8Delta a x2 x3 x4 x5 x6 =
      (b - a) * (2 * (x2 - 4) * (x4 - 4) * (x5 - 4) +
                 2 * (x3 - 4) * (x4 - 4) * (x6 - 4) +
                 8 * (x2 - 4) * (x6 - 4) +
                 8 * (x3 - 4) * (x5 - 4) +
                 x4 * (8 - x4) * (a + b - 8)) := by
    unfold rhoSub8Delta rhoX deltaX; ring
  have hnonneg : 0 ≤ (b - a) * (2 * (x2 - 4) * (x4 - 4) * (x5 - 4) +
                 2 * (x3 - 4) * (x4 - 4) * (x6 - 4) +
                 8 * (x2 - 4) * (x6 - 4) +
                 8 * (x3 - 4) * (x5 - 4) +
                 x4 * (8 - x4) * (a + b - 8)) := by
    apply mul_nonneg (by linarith)
    have t1 : 0 ≤ 2 * (x2 - 4) * (x4 - 4) * (x5 - 4) := by
      have : 0 ≤ (x2 - 4) * (x4 - 4) := mul_nonneg (by linarith) (by linarith); nlinarith
    have t2 : 0 ≤ 2 * (x3 - 4) * (x4 - 4) * (x6 - 4) := by
      have : 0 ≤ (x3 - 4) * (x4 - 4) := mul_nonneg (by linarith) (by linarith); nlinarith
    have t3 : 0 ≤ 8 * (x2 - 4) * (x6 - 4) := by nlinarith
    have t4 : 0 ≤ 8 * (x3 - 4) * (x5 - 4) := by nlinarith
    have t5 : 0 ≤ x4 * (8 - x4) * (a + b - 8) := by
      have : 0 ≤ x4 * (8 - x4) := mul_nonneg (by linarith) (by linarith); nlinarith
    linarith
  linarith

theorem rhoSub8DeltaY_mono_axis (axis : Fin 6) (y : Fin 6 → ℝ) (t : ℝ)
    (hy_lo : ∀ i : Fin 6, 2 ≤ y i) (hy_hi : ∀ i : Fin 6, y i ≤ Real.sqrt 8)
    (ht_lo : 2 ≤ t) (ht_le : t ≤ y axis) :
    rhoSub8DeltaY (Function.update y axis t) ≤ rhoSub8DeltaY y := by
  have hsq_b : ∀ i : Fin 6, 4 ≤ y i * y i ∧ y i * y i ≤ 8 := fun i => by
    have h1 := hy_lo i; have h2 := hy_hi i
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    exact ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg 8]⟩
  have htsq_lo : 4 ≤ t * t := by nlinarith
  have htsq_le : t * t ≤ y axis * y axis := by have := hy_lo axis; nlinarith
  have htsq_hi : y axis * y axis ≤ 8 := (hsq_b axis).2
  fin_cases axis
  · simpa [rhoSub8DeltaY, Function.update] using
      rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 1).1 (hsq_b 2).1 (hsq_b 3).1 (hsq_b 3).2
        (hsq_b 4).1 (hsq_b 5).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta b c a e f d := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    change rhoSub8Delta (y 0 * y 0) (t * t) (y 2 * y 2) (y 3 * y 3)
      (y 4 * y 4) (y 5 * y 5) ≤
        rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)
          (y 4 * y 4) (y 5 * y 5)
    rw [hsym (y 0 * y 0) (t * t), hsym (y 0 * y 0) (y 1 * y 1)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 2).1 (hsq_b 0).1 (hsq_b 4).1 (hsq_b
      4).2 (hsq_b 5).1 (hsq_b 3).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta c a b f d e := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    change rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (t * t) (y 3 * y 3)
      (y 4 * y 4) (y 5 * y 5) ≤
        rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)
          (y 4 * y 4) (y 5 * y 5)
    rw [hsym (y 0 * y 0) (y 1 * y 1) (t * t), hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 0).1 (hsq_b 1).1 (hsq_b 5).1 (hsq_b
      5).2 (hsq_b 3).1 (hsq_b 4).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta d c e a f b := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    change rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (t * t)
      (y 4 * y 4) (y 5 * y 5) ≤
        rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)
          (y 4 * y 4) (y 5 * y 5)
    rw [hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (t * t), hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)
      (y 3 * y 3)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 2).1 (hsq_b 4).1 (hsq_b 0).1 (hsq_b
      0).2 (hsq_b 5).1 (hsq_b 1).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta e a f b d c := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    change rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)
      (t * t) (y 5 * y 5) ≤
        rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)
          (y 4 * y 4) (y 5 * y 5)
    rw [hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (t * t),
        hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 0).1 (hsq_b 5).1 (hsq_b 1).1 (hsq_b
      1).2 (hsq_b 3).1 (hsq_b 2).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta f a e c d b := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    change rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)
      (y 4 * y 4) (t * t) ≤
        rhoSub8Delta (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)
          (y 4 * y 4) (y 5 * y 5)
    rw [hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (t * t),
        hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 0).1 (hsq_b 4).1 (hsq_b 2).1 (hsq_b
      2).2 (hsq_b 3).1 (hsq_b 1).1

theorem downward_fermat_guarded {f f' H : ℝ → ℝ} {lo b : ℝ}
    (hle : lo ≤ b)
    (hcont : ContinuousOn f (Set.Icc lo b))
    (hf'_cont : ContinuousWithinAt f' (Set.Icc lo b) b)
    (hderiv : ∀ t ∈ Set.Ioo lo b, HasDerivAt f (f' t) t)
    (hHmono : ∀ t ∈ Set.Icc lo b, H t ≤ H b)
    (hstep : ∀ t ∈ Set.Ioc lo b, 0 < H t ∨ 0 < f' t ∨ 0 < f t)
    (hbase : 0 < H lo ∨ 0 < f lo) :
    0 < H b ∨ 0 < f b := by
  by_contra hneg
  push Not at hneg
  obtain ⟨hHb, hfb⟩ := hneg
  have hHle : ∀ t ∈ Set.Icc lo b, H t ≤ 0 := fun t ht => le_trans (hHmono t ht) hHb
  have hflo : 0 < f lo := by
    rcases hbase with h1 | h2
    · linarith [hHle lo ⟨le_refl lo, hle⟩]
    · exact h2
  have hlo_lt_b : lo < b := by
    by_contra hge
    have heq : lo = b := le_antisymm hle (not_lt.mp hge)
    rw [heq] at hflo; linarith
  obtain ⟨t0, ht0_mem, ht0_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hle) hcont
  have hft0_le : f t0 ≤ 0 := le_trans (ht0_min ⟨hle, le_refl b⟩) hfb
  have ht0_ne_lo : t0 ≠ lo := by intro heq; rw [heq] at hft0_le; linarith
  have ht0_gt : lo < t0 := lt_of_le_of_ne ht0_mem.1 (Ne.symm ht0_ne_lo)
  have ht0_ioc : t0 ∈ Set.Ioc lo b := ⟨ht0_gt, ht0_mem.2⟩
  have hf'_pos : 0 < f' t0 := by
    rcases hstep t0 ht0_ioc with h1 | h2 | h3
    · linarith [hHle t0 ht0_mem]
    · exact h2
    · linarith
  by_cases ht0_eq_b : t0 = b
  · -- Right endpoint `t0 = b`: use continuity of `f'` at `b` + MVT on `[c, b]`!
    subst ht0_eq_b
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hf'_cont
    have hev := hf'_cont (f' t0 / 2) (by linarith)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set c : ℝ := max lo (t0 - δ / 2)
    have hc_lt : c < t0 := max_lt hlo_lt_b (by linarith)
    have hc_ge : lo ≤ c := le_max_left _ _
    have hcont_cb : ContinuousOn f (Set.Icc c t0) :=
      hcont.mono (Set.Icc_subset_Icc_left hc_ge)
    have hderiv_cb : ∀ t ∈ Set.Ioo c t0, HasDerivAt f (f' t) t :=
      fun t ht => hderiv t ⟨lt_of_le_of_lt hc_ge ht.1, ht.2⟩
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope f f' hc_lt hcont_cb hderiv_cb
    have hξ_dist : dist ξ t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2)]
      have : t0 - δ / 2 ≤ c := le_max_right _ _
      linarith [hξ_mem.1]
    have hξ_icc : ξ ∈ Set.Icc lo t0 := ⟨le_trans hc_ge (le_of_lt hξ_mem.1), le_of_lt hξ_mem.2⟩
    have hξ_pos : 0 < f' ξ := by
      have h1 : dist (f' ξ) (f' t0) < f' t0 / 2 := hδ ⟨hξ_dist, hξ_icc⟩
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hft0_gt : f c < f t0 := by
      have hmul : 0 < f' ξ * (t0 - c) := mul_pos hξ_pos (by linarith)
      rw [hξ_slope, div_mul_cancel₀ _ (ne_of_gt (by linarith : 0 < t0 - c))] at hmul
      linarith
    have hmin_c : f t0 ≤ f c := ht0_min ⟨hc_ge, le_of_lt hc_lt⟩
    linarith
  · -- Interior minimum `t0 ∈ (lo, b)`: `HasDerivAt` directly contradicts `IsMinOn`!
    have ht0_ioo : t0 ∈ Set.Ioo lo b := ⟨ht0_gt, lt_of_le_of_ne ht0_mem.2 ht0_eq_b⟩
    have htend := hasDerivAt_iff_tendsto_slope.mp (hderiv t0 ht0_ioo)
    rw [Metric.tendsto_nhds] at htend
    have hev := htend (f' t0 / 2) (by linarith)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set t1 : ℝ := max lo (t0 - δ / 2)
    have ht1_lt : t1 < t0 := max_lt ht0_gt (by linarith)
    have ht1_mem : t1 ∈ Set.Icc lo b := ⟨le_max_left _ _, le_trans (le_of_lt ht1_lt) ht0_mem.2⟩
    have ht1_dist : dist t1 t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1_lt)]
      have : t0 - δ / 2 ≤ t1 := le_max_right _ _
      linarith
    have hslope : dist (slope f t0 t1) (f' t0) < f' t0 / 2 := hδ ⟨ht1_dist, ne_of_lt ht1_lt⟩
    rw [Real.dist_eq, slope_def_field] at hslope
    have hpos_slope : f' t0 / 2 < (f t1 - f t0) / (t1 - t0) := by
      have := (abs_lt.mp hslope).1; linarith
    have hneg_dt : t1 - t0 < 0 := sub_neg.mpr ht1_lt
    have hft1_lt : f t1 < f t0 := by
      have hmul : (f t1 - f t0) / (t1 - t0) * (t1 - t0) < (f' t0 / 2) * (t1 - t0) :=
        mul_lt_mul_of_neg_right hpos_slope hneg_dt
      rw [div_mul_cancel₀ _ (ne_of_lt hneg_dt)] at hmul
      have : (f' t0 / 2) * (t1 - t0) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg_dt
      linarith
    have hmin_t1 : f t0 ≤ f t1 := ht0_min ht1_mem
    linarith

/-- Evaluate the complete gamma-three target using the selected first-edge cutoff branch. -/
noncomputable def gamma3fTotal (lm1 : Bool) (cC : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let r : ℝ := (1 / 2 : ℝ) * Real.sqrt 8
  let ysT : Fin 6 → ℝ := vec6 r r r (x 0) (x 1) (x 5)
  let xsT : Fin 6 → ℝ := vec6 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  let D : ℝ := deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  let sD : ℝ := Real.sqrt D
  let dihT (k : Fin 6) : ℝ :=
    let p := restDihPerm k.val
    let dx4 := deltaX4 (xsT (p 0)) (xsT (p 1)) (xsT (p 2)) (xsT (p 3)) (xsT (p 4)) (xsT (p 5))
    Real.pi / 2 + Real.arctan (-dx4 * (ysT (p 0) * (2 * sD))⁻¹)
  let sumSol := 2 * (dihT 3 + dihT 4 + dihT 5) + (dihT 0 + dihT 1 + dihT 2) - 3 * Real.pi
  let lmTerm (y d : ℝ) : ℝ := ((63 / 13 : ℝ) - (25 / 13 : ℝ) * y) * d
  let lmSum := if lm1 then lmTerm (x 0) (dihT 3) + (lmTerm (x 1) (dihT 4) + lmTerm (x 5) (dihT 5))
               else lmTerm (x 1) (dihT 4) + lmTerm (x 5) (dihT 5)
  sD * (1 / 12) - (((1 / 2) * (4 * mm1 / Real.pi)) * sumSol - (8 * mm2 / Real.pi) * lmSum) + cC

/-- When `0 < deltaX 2 2 2 (x 0^2) (x 1^2) (x 5^2)` and `lm` signs hold, `gamma3fTotal` equals
the exact verbatim `gamma3f (x 0) (x 1) (x 5) (Real.sqrt 2) lmfun + cC`! -/
theorem gamma3fTotal_eq_gamma3f (lm1 : Bool) (cC : ℝ) (x : Fin 6 → ℝ)
    (hx0 : 0 < x 0) (h1 : 0 < x 1) (h5 : 0 < x 5)
    (hlm0 : if lm1 then x 0 ≤ 2 * h0 else 2 * h0 ≤ x 0)
    (hlm1 : x 1 ≤ 2 * h0) (hlm5 : x 5 ≤ 2 * h0)
    (hd : 0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) :
    gamma3fTotal lm1 cC x = gamma3f (x 0) (x 1) (x 5) (Real.sqrt 2) lmfun + cC := by
  have hr : (1 / 2 : ℝ) * Real.sqrt 8 = Real.sqrt 2 := by
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- Identify all 6 `dihT k` with `dihY` on the tetrahedron `(√2, √2, √2, x0, x1, x5)`
  have hd_eq : ∀ a b c d e f : ℝ,
      deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) =
        deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) →
      0 < a →
      dihY a b c d e f = Real.pi / 2 + Real.arctan
        (-(deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)) *
          (a * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    intro a b c d e f hde ha
    have hdy : 0 < deltaY a b c d e f := by unfold deltaY; rw [hde]; exact hd
    rw [dihY_eq_pi2_add_arctan ha hdy]; unfold deltaY; rw [hde]
  -- Check `dihY` symmetry: `dihY y1 y2 y3 y4 y5 y6 = dihY y1 y3 y2 y4 y6 y5`
  have hdih_sw : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have h1 : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f)
      (e*e) := by unfold deltaX; ring
    have h2 : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f)
      (e*e) := by unfold deltaX4; ring
    rw [h1, h2]
  -- Now unfold `gamma3f`, `vol3r`, `vol3f`, `solY`, `volY`, `volXf` and match every term!
  unfold gamma3fTotal gamma3f vol3r vol3f solY volY volXf
  simp only [hr, hr2, vec6, restDihPerm,
    show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
    show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
    show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
  -- Match each of the 9 `dihY` terms in `vol3f` to the 6 `dihT` terms via `hd_eq` + `deltaX4`
  -- `ring`!
  have d_r0 : dihY (Real.sqrt 2) (x 5) (x 1) (x 0) (Real.sqrt 2) (Real.sqrt 2) =
      Real.pi / 2 + Real.arctan (-(deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) *
        (Real.sqrt 2 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) hrpos]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_r1 : dihY (Real.sqrt 2) (x 0) (x 5) (x 1) (Real.sqrt 2) (Real.sqrt 2) =
      Real.pi / 2 + Real.arctan (-(deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)) *
        (Real.sqrt 2 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) hrpos]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_r2 : dihY (Real.sqrt 2) (x 1) (x 0) (x 5) (Real.sqrt 2) (Real.sqrt 2) =
      Real.pi / 2 + Real.arctan (-(deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)) *
        (Real.sqrt 2 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) hrpos]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_y0 : dihY (x 0) (x 1) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 5) =
      Real.pi / 2 + Real.arctan (-(deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2) *
        (x 0 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) hx0]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_y1 : dihY (x 1) (x 5) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 0) =
      Real.pi / 2 + Real.arctan (-(deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2) *
        (x 1 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) h1]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_y5 : dihY (x 5) (x 0) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 1) =
      Real.pi / 2 + Real.arctan (-(deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2) *
        (x 5 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) h5]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_y0b : dihY (x 0) (Real.sqrt 2) (x 5) (Real.sqrt 2) (x 1) (Real.sqrt 2) = dihY (x 0) (x 1)
    (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 5) := by
    unfold dihY dihXf
    have hD : deltaX (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2)
      (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX (x 0 * x 0) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
          (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) := by
      rw [hr2]; unfold deltaX; ring
    have h4 : deltaX4 (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt
      2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX4 (x 0 * x 0) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
          (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) := by
      rw [hr2]; unfold deltaX4; ring
    rw [hD, h4]
  have d_y1b : dihY (x 1) (Real.sqrt 2) (x 0) (Real.sqrt 2) (x 5) (Real.sqrt 2) = dihY (x 1) (x 5)
    (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 0) := by
    unfold dihY dihXf
    have hD : deltaX (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2)
      (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX (x 1 * x 1) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
          (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) := by
      rw [hr2]; unfold deltaX; ring
    have h4 : deltaX4 (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt
      2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX4 (x 1 * x 1) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
          (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) := by
      rw [hr2]; unfold deltaX4; ring
    rw [hD, h4]
  have d_y5b : dihY (x 5) (Real.sqrt 2) (x 1) (Real.sqrt 2) (x 0) (Real.sqrt 2) = dihY (x 5) (x 0)
    (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 1) := by
    unfold dihY dihXf
    have hD : deltaX (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2)
      (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX (x 5 * x 5) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
          (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) := by
      rw [hr2]; unfold deltaX; ring
    have h4 : deltaX4 (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt
      2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX4 (x 5 * x 5) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
          (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) := by
      rw [hr2]; unfold deltaX4; ring
    rw [hD, h4]
  have d_r0b : dihY (Real.sqrt 2) (x 1) (x 5) (x 0) (Real.sqrt 2) (Real.sqrt 2) = dihY (Real.sqrt 2)
    (x 5) (x 1) (x 0) (Real.sqrt 2) (Real.sqrt 2) := hdih_sw _ _ _ _ _ _
  have d_r1b : dihY (Real.sqrt 2) (x 5) (x 0) (x 1) (Real.sqrt 2) (Real.sqrt 2) = dihY (Real.sqrt 2)
    (x 0) (x 5) (x 1) (Real.sqrt 2) (Real.sqrt 2) := hdih_sw _ _ _ _ _ _
  have d_r2b : dihY (Real.sqrt 2) (x 0) (x 1) (x 5) (Real.sqrt 2) (Real.sqrt 2) = dihY (Real.sqrt 2)
    (x 1) (x 0) (x 5) (Real.sqrt 2) (Real.sqrt 2) := hdih_sw _ _ _ _ _ _
  -- Check `lmfun` evaluations
  have hlm_eq : ∀ y : ℝ, y ≤ 2 * h0 → lmfun (y / 2) = (63 / 13 : ℝ) - (25 / 13 : ℝ) * y := by
    intro y hy; unfold lmfun; simp only [show y / 2 ≤ h0 from by linarith, ↓reduceIte]; norm_num
      [h0]; ring
  rw [d_y0b, d_y1b, d_y5b, d_r0b, d_r1b, d_r2b, d_r0, d_r1, d_r2, d_y0, d_y1, d_y5,
      hlm_eq (x 1) hlm1, hlm_eq (x 5) hlm5]
  cases lm1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlm0 ⊢
    have hlm0' : lmfun (x 0 / 2) = 0 := by
      unfold lmfun
      split_ifs with hle
      · have heq : x 0 / 2 = h0 := by linarith
        rw [heq]; ring
      · rfl
    rw [hlm0']; ring
  · simp only [↓reduceIte] at hlm0 ⊢
    rw [hlm_eq (x 0) hlm0]; ring

/-- Half-weight gamma-four configuration with the supplied cutoff mask and all extra terms zero. -/
def pureHalfCfg (lmMask : Fin 6 → Bool) : OxDebtCfg :=
  ⟨true, false, lmMask, qrZero, qrZero, qrZero, qrZero⟩

theorem oxGenFCfg_pureHalf (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) :
    oxGenFCfg (pureHalfCfg lmMask) x =
      gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 := by
  unfold oxGenFCfg oxGenF pureHalfCfg
  simp [qrZero]
  ring

/-- Canonical `S_4` tetrahedral edge permutation sending edge `axis` to slot `0` (for `lm=false`)
or slot `1` (for `lm=true`). Every permutation here is a rigid symmetry of the tetrahedron! -/
def tetPermTo0 (axis : Fin 6) : Fin 6 → Fin 6 := restDihPerm axis.val

theorem dihYPerm_comp (k : Nat) (j : Fin 6) (x : Fin 6 → ℝ) :
    dihYPerm j.val (fun i => x (restDihPerm k i)) = dihYPerm (restDihPerm k j).val x := by
  have hdih : ∀ a b c d e f b' c' e' f' : ℝ,
      deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (b'*b') (c'*c') (d*d) (e'*e')
        (f'*f') →
      deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (b'*b') (c'*c') (d*d) (e'*e')
        (f'*f') →
      dihY a b c d e f = dihY a b' c' d e' f' := fun a b c d e f b' c' e' f' h1 h2 => by
    unfold dihY dihXf; rw [h1, h2]
  match k with
  | 0 =>
    fin_cases j <;>
      simp only [dihYPerm, restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
  | 1 | 2 | 3 | 4 | _ + 5 =>
    (fin_cases j <;>
      simp only [dihYPerm, restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]) <;>
      exact hdih _ _ _ _ _ _ _ _ _ _ (by unfold deltaX; ring) (by unfold deltaX4; ring)

theorem gamma4fgcy_tetPerm (k : Nat) (x : Fin 6 → ℝ) :
    gamma4fgcy (x (restDihPerm k 0)) (x (restDihPerm k 1)) (x (restDihPerm k 2))
      (x (restDihPerm k 3)) (x (restDihPerm k 4)) (x (restDihPerm k 5)) lmfun =
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  have hvol : ∀ a b c d e f : ℝ, deltaY a b c d e f = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      volY a b c d e f = volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := fun a b c d e f h => by
    unfold volY volXf
    unfold deltaY at h; rw [h]
  have hd0 := dihYPerm_comp k 0 x; have hd1 := dihYPerm_comp k 1 x; have hd2 := dihYPerm_comp k 2 x
  have hd3 := dihYPerm_comp k 3 x; have hd4 := dihYPerm_comp k 4 x; have hd5 := dihYPerm_comp k 5 x
  change dihYPerm 0 _ = _ at hd0; change dihYPerm 1 _ = _ at hd1; change dihYPerm 2 _ = _ at hd2
  change dihYPerm 3 _ = _ at hd3; change dihYPerm 4 _ = _ at hd4; change dihYPerm 5 _ = _ at hd5
  have heq : oxGenFCfg (pureHalfCfg (vec6 false false false false false false)) (fun i => x
    (restDihPerm k i)) =
      oxGenFCfg (pureHalfCfg (vec6 false false false false false false)) x := by
    rw [oxGenFCfg_eq_sum, oxGenFCfg_eq_sum]
    simp only [pureHalfCfg, Bool.false_eq_true, ↓reduceIte, qrZero, qrToQ_def,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, add_zero]
    rw [hd0, hd1, hd2, hd3, hd4, hd5]
    match k with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | _ + 5 =>
      rw [hvol _ _ _ _ _ _ (by simp only [deltaY, deltaX, restDihPerm, vec6, Fin.isValue]; ring)]
      simp only [restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
      ring
  linarith [oxGenFCfg_pureHalf (vec6 false false false false false false) (fun i => x (restDihPerm k
    i)),
            oxGenFCfg_pureHalf (vec6 false false false false false false) x, heq]

/-- Exact algebraic Schläfli target `√Δ * ∂(gamma4/2)/∂y_axis` matching `buildSchlafliM axis 2
lmMask`. -/
noncomputable def schlafliTarget (axis : Fin 6) (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) : ℝ :=
  let c (k : Fin 6) : ℝ :=
    -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)
  let dc (k : Fin 6) : ℝ := c k * x axis - c axis * x k
  let alg : ℝ :=
    match axis with
    | 0 =>
      let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      let Ub := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
      (x 0 * dXPartY 0 x) * (1 / 24 : ℝ) +
        (dc 3 * x 3 - (dc 1 * x 1 * dXPartY 2 x + dc 5 * x 5 * dXPartY 4 x) * Ua⁻¹
          - (dc 2 * x 2 * dXPartY 1 x + dc 4 * x 4 * dXPartY 5 x) * Ub⁻¹) * 2
    | 1 =>
      let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
      (x 1 * dXPartY 1 x) * (1 / 24 : ℝ) +
        (dc 4 * x 4 - (dc 0 * x 0 * dXPartY 2 x + dc 5 * x 5 * dXPartY 3 x) * Ua⁻¹
          - (dc 2 * x 2 * dXPartY 0 x + dc 3 * x 3 * dXPartY 5 x) * Ub⁻¹) * 2
    | 2 =>
      let Ua := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
      let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
      (x 2 * dXPartY 2 x) * (1 / 24 : ℝ) +
        (dc 5 * x 5 - (dc 0 * x 0 * dXPartY 1 x + dc 4 * x 4 * dXPartY 3 x) * Ua⁻¹
          - (dc 1 * x 1 * dXPartY 0 x + dc 3 * x 3 * dXPartY 4 x) * Ub⁻¹) * 2
    | 3 =>
      let Ua := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
      let Ub := upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      (x 3 * dXPartY 3 x) * (1 / 24 : ℝ) +
        (dc 0 * x 0 - (dc 1 * x 1 * dXPartY 5 x + dc 2 * x 2 * dXPartY 4 x) * Ua⁻¹
          - (dc 4 * x 4 * dXPartY 2 x + dc 5 * x 5 * dXPartY 1 x) * Ub⁻¹) * 2
    | 4 =>
      let Ua := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
      let Ub := upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      (x 4 * dXPartY 4 x) * (1 / 24 : ℝ) +
        (dc 1 * x 1 - (dc 0 * x 0 * dXPartY 5 x + dc 2 * x 2 * dXPartY 3 x) * Ua⁻¹
          - (dc 3 * x 3 * dXPartY 2 x + dc 5 * x 5 * dXPartY 0 x) * Ub⁻¹) * 2
    | 5 =>
      let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      let Ub := upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      (x 5 * dXPartY 5 x) * (1 / 24 : ℝ) +
        (dc 2 * x 2 - (dc 0 * x 0 * dXPartY 4 x + dc 1 * x 1 * dXPartY 3 x) * Ua⁻¹
          - (dc 3 * x 3 * dXPartY 1 x + dc 4 * x 4 * dXPartY 0 x) * Ub⁻¹) * 2
  if lmMask axis then alg - Real.sqrt (deltaXY x) * dihYPerm axis x * (gchi1R / 2)
  else alg

theorem dXPartY_comp (k : Nat) (j : Fin 6) (x : Fin 6 → ℝ) :
    dXPartY j.val (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k j).val x := by
  match k with
  | 0 =>
    fin_cases j <;>
      simp only [restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        ← dXPartY_eq_dX4_0, ← dXPartY_eq_dX4_1, ← dXPartY_eq_dX4_2,
        ← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5]
  | 1 | 2 | 3 | 4 | _ + 5 =>
    (fin_cases j <;>
      simp only [restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        ← dXPartY_eq_dX4_0, ← dXPartY_eq_dX4_1, ← dXPartY_eq_dX4_2,
        ← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5]) <;>
      (unfold deltaX4; ring)

/-- Exact `HasDerivAt` of `gamma4fgcy / 2 + cC` along ANY coordinate `axis : Fin 6`,
proved directly from `Y4Mono`'s `oxGenFCfg_hasDerivAt_y1`, `y2`, `y4` + tetrahedral symmetry! -/
private theorem gamma4Div2_pull_axis_one (lmMask : Fin 6 → Bool) (cC : ℝ) (x : Fin 6 → ℝ)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i) :
    ∀ (k : Fin 6) (_hlmf : lmMask k = false) (_hgt : 2 * h0 < x k),
    let p := restDihPerm k.val
    let x' : Fin 6 → ℝ := fun i => x (p i)
    let lm' : Fin 6 → Bool := fun i => lmMask (p i)
    HasDerivAt (fun t => gamma4DivTarget 2 cC (Function.update x k t))
      (oxDerivTarget .d1 (pureHalfCfg lm') x' / Real.sqrt (deltaXY x')) (x k) := by
  intro k hlmf hgt p x' lm'
  have hp0 : p 0 = k := by fin_cases k <;> rfl
  have hD' : deltaXY x' = deltaXY x := by
    fin_cases k <;> simp only [deltaXY, deltaX, x', p, restDihPerm, vec6, Fin.isValue] <;> ring
  have hderiv := oxGenFCfg_hasDerivAt_y1 (pureHalfCfg lm') x'
    (by simp [pureHalfCfg, lm', hp0, hlmf]) (fun i => hpos (p i)) (by rw [hD']; exact hd)
    (fun i => hlm (p i)) (by simpa only [x', hp0] using hgt)
  rw [show x' 0 = x k from by simp [x', hp0]] at hderiv
  have hfun : (fun t => gamma4DivTarget 2 cC (Function.update x k t)) =
      (fun t => oxGenFCfg (pureHalfCfg lm') (Function.update x' 0 t) + cC) := by
    funext t
    rw [oxGenFCfg_pureHalf]
    unfold gamma4DivTarget
    have hupd : Function.update x' 0 t = fun i => Function.update x k t (p i) := by
      funext i; fin_cases k <;> fin_cases i <;> simp [p, x', restDihPerm, vec6, Function.update]
    rw [hupd, gamma4fgcy_tetPerm k.val (Function.update x k t)]
    push_cast; rfl
  rw [hfun]
  simpa using hderiv.add_const cC
-- Helper: pull `HasDerivAt` through `oxGenFCfg_hasDerivAt_y2` via ANY rigid tetrahedral perm `p`
-- with `p 1 = axis`!

private theorem gamma4Div2_pull_axis_two (axis : Fin 6) (lmMask : Fin 6 → Bool)
    (cC : ℝ) (x : Fin 6 → ℝ)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i) :
    ∀ (p : Fin 6 → Fin 6) (_hp1 : p 1 = axis) (_hinj : Function.Injective p)
    (_hlma : lmMask axis = true) (_hlt : x axis < 2 * h0)
    (_hgam : ∀ y : Fin 6 → ℝ, gamma4fgcy (y (p 0)) (y (p 1)) (y (p 2)) (y (p 3)) (y (p 4)) (y (p
      5)) lmfun =
      gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun)
    (_hD' : deltaXY (fun i => x (p i)) = deltaXY x),
    HasDerivAt (fun t => gamma4DivTarget 2 cC (Function.update x axis t))
      (oxDerivTarget .d2 (pureHalfCfg (fun i => lmMask (p i))) (fun i => x (p i)) / Real.sqrt
        (deltaXY x)) (x axis) := by
  intro p hp1 hinj hlma hlt hgam hD'
  let x' : Fin 6 → ℝ := fun i => x (p i)
  let lm' : Fin 6 → Bool := fun i => lmMask (p i)
  have hderiv := oxGenFCfg_hasDerivAt_y2 (pureHalfCfg lm') x'
    (by simp [pureHalfCfg, lm', hp1, hlma]) (fun i => hpos (p i)) (by rw [hD']; exact hd)
    (fun i => hlm (p i)) (by simpa only [x', hp1] using hlt)
  rw [show x' 1 = x axis from by simp [x', hp1], hD'] at hderiv
  have hfun : (fun t => gamma4DivTarget 2 cC (Function.update x axis t)) =
      (fun t => oxGenFCfg (pureHalfCfg lm') (Function.update x' 1 t) + cC) := by
    funext t
    rw [oxGenFCfg_pureHalf]; unfold gamma4DivTarget
    have hupd : Function.update x' 1 t = fun i => Function.update x axis t (p i) := by
      funext i; by_cases hi : i = 1
      · subst hi; simp [hp1, Function.update]
      · have hne : p i ≠ axis := by rw [← hp1]; exact fun h => hi (hinj h)
        simp [hi, hne, x', Function.update]
    rw [hupd, hgam (Function.update x axis t)]
    push_cast; rfl
  rw [hfun]
  simpa using hderiv.add_const cC

private theorem oxDerivCoef_pureHalfCfg (lm : Fin 6 → Bool) (y : Fin 6 → ℝ) (k : Fin 6) :
    oxDerivCoef (pureHalfCfg lm) k y =
      -(1 / 2 : ℝ) * (if lm k then gchi0R + y k * gchi1R else 4 * mm1 / Real.pi) := by
  unfold oxDerivCoef pureHalfCfg
  cases hlk : lm k <;> simp [hlk, qrZero, Kepler.Nli.Engines.OxCompact.qrVal] <;> ring

theorem gamma4Div2_hasDerivAt (axis : Fin 6) (lmMask : Fin 6 → Bool) (cC : ℝ) (x : Fin 6 → ℝ)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (hstrict : if lmMask axis then x axis < 2 * h0 else 2 * h0 < x axis) :
    HasDerivAt (fun t => gamma4DivTarget 2 cC (Function.update x axis t))
      (schlafliTarget axis lmMask x / Real.sqrt (deltaXY x)) (x axis) := by
  have hcoef := oxDerivCoef_pureHalfCfg
  -- Helper: pull `HasDerivAt` through a tetrahedral permutation `restDihPerm k` (`p 0 = k` or `p 1
  -- = ...`)!
  have pull_y1 := gamma4Div2_pull_axis_one lmMask cC x hpos hd hlm
  have pull_y2_gen := gamma4Div2_pull_axis_two axis lmMask cC x hpos hd hlm
  have hu1 : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) :=
    by unfold upsX; ring
  have hu2 : upsX (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) :=
    by unfold upsX; ring
  have hu3 : upsX (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) :=
    by unfold upsX; ring
  have hu4 : upsX (x 4 * x 4) (x 0 * x 0) (x 2 * x 2) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) :=
    by unfold upsX; ring
  have hu5 : upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) :=
    by unfold upsX; ring
  have hu6 : upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) :=
    by unfold upsX; ring
  have hu7 : upsX (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) :=
    by unfold upsX; ring
  have hu8 : upsX (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) :=
    by unfold upsX; ring
  have hf0 : ∀ h, (⟨0, h⟩ : Fin 6) = 0 := fun _ => rfl
  have hf1 : ∀ h, (⟨1, h⟩ : Fin 6) = 1 := fun _ => rfl
  have hf2 : ∀ h, (⟨2, h⟩ : Fin 6) = 2 := fun _ => rfl
  have hf3 : ∀ h, (⟨3, h⟩ : Fin 6) = 3 := fun _ => rfl
  have hf4 : ∀ h, (⟨4, h⟩ : Fin 6) = 4 := fun _ => rfl
  have hf5 : ∀ h, (⟨5, h⟩ : Fin 6) = 5 := fun _ => rfl
  have hdx_c : ∀ (k : Nat) (j : Fin 6),
      dXPartY j.val (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k j).val x :=
    fun k j => dXPartY_comp k j x
  have hdx_c0 : ∀ k, dXPartY 0 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 0).val x :=
    fun k => hdx_c k 0
  have hdx_c1 : ∀ k, dXPartY 1 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 1).val x :=
    fun k => hdx_c k 1
  have hdx_c2 : ∀ k, dXPartY 2 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 2).val x :=
    fun k => hdx_c k 2
  have hdx_c3 : ∀ k, dXPartY 3 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 3).val x :=
    fun k => hdx_c k 3
  have hdx_c4 : ∀ k, dXPartY 4 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 4).val x :=
    fun k => hdx_c k 4
  have hdx_c5 : ∀ k, dXPartY 5 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 5).val x :=
    fun k => hdx_c k 5
  have hdx_comp2 : ∀ (k1 k2 : Nat) (j : Fin 6),
      dXPartY j.val (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY (restDihPerm k1
        (restDihPerm k2 j)).val x :=
    fun k1 k2 j => (dXPartY_comp k2 j (fun i => x (restDihPerm k1 i))).trans (dXPartY_comp k1
      (restDihPerm k2 j) x)
  have hdx2_0 : ∀ k1 k2, dXPartY 0 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY
    (restDihPerm k1 (restDihPerm k2 0)).val x := fun k1 k2 => hdx_comp2 k1 k2 0
  have hdx2_1 : ∀ k1 k2, dXPartY 1 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY
    (restDihPerm k1 (restDihPerm k2 1)).val x := fun k1 k2 => hdx_comp2 k1 k2 1
  have hdx2_2 : ∀ k1 k2, dXPartY 2 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY
    (restDihPerm k1 (restDihPerm k2 2)).val x := fun k1 k2 => hdx_comp2 k1 k2 2
  have hdx2_3 : ∀ k1 k2, dXPartY 3 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY
    (restDihPerm k1 (restDihPerm k2 3)).val x := fun k1 k2 => hdx_comp2 k1 k2 3
  have hdx2_4 : ∀ k1 k2, dXPartY 4 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY
    (restDihPerm k1 (restDihPerm k2 4)).val x := fun k1 k2 => hdx_comp2 k1 k2 4
  have hdx2_5 : ∀ k1 k2, dXPartY 5 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY
    (restDihPerm k1 (restDihPerm k2 5)).val x := fun k1 k2 => hdx_comp2 k1 k2 5
  -- Now dispatch all 6 × 2 cases cleanly!
  cases hlma : lmMask axis
  · -- lmMask axis = false (use `pull_y1 axis`)
    simp only [hlma, Bool.false_eq_true, ↓reduceIte] at hstrict
    have hd1 := pull_y1 axis hlma hstrict
    have hD' : deltaXY (fun i => x (restDihPerm axis.val i)) = deltaXY x := by
      fin_cases axis <;> simp only [deltaXY, deltaX, restDihPerm, vec6, Fin.isValue] <;> ring
    refine hd1.congr_deriv ?_
    rw [hD']; congr 1
    fin_cases axis <;> (
      dsimp only at hlma ⊢
      simp only [hf0, hf1, hf2, hf3, hf4, hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg1
      simp only [hcoef, hdx_c0, hdx_c1, hdx_c2, hdx_c4, hdx_c5]
      simp only [pureHalfCfg, hlma, Bool.false_eq_true, ↓reduceIte, qrZero,
        Kepler.Nli.Engines.OxCompact.qrVal,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      ring)
  · simp only [hlma, ↓reduceIte] at hstrict
    have hcomp_gam : ∀ (k1 k2 : Nat) (y : Fin 6 → ℝ),
        let p := fun i => restDihPerm k1 (restDihPerm k2 i)
        gamma4fgcy (y (p 0)) (y (p 1)) (y (p 2)) (y (p 3)) (y (p 4)) (y (p 5)) lmfun =
        gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun := by
      intro k1 k2 y; dsimp only
      rw [gamma4fgcy_tetPerm k2 (fun i => y (restDihPerm k1 i)), gamma4fgcy_tetPerm k1 y]
    have hdih_c : ∀ (k : Nat), dihYPerm 1 (fun i => x (restDihPerm k i)) = dihYPerm (restDihPerm k
      1).val x :=
      fun k => dihYPerm_comp k 1 x
    have hdih_comp2 : ∀ (k1 k2 : Nat),
        dihYPerm 1 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) =
          dihYPerm (restDihPerm k1 (restDihPerm k2 1)).val x := fun k1 k2 => by
      have h1 := dihYPerm_comp k2 1 (fun i => x (restDihPerm k1 i))
      have h2 := dihYPerm_comp k1 (restDihPerm k2 1) x
      exact h1.trans h2
    fin_cases axis
    · -- axis = 0: `p = restDihPerm 2` (`p 1 = 0`)
      have hD' : deltaXY (fun i => x (restDihPerm 2 i)) = deltaXY x := by
        simp only [deltaXY, deltaX, restDihPerm, vec6, Fin.isValue]
        ring
      refine (pull_y2_gen (restDihPerm 2) rfl (by decide) hlma hstrict (gamma4fgcy_tetPerm 2)
        hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf0] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hdih_c 2, hD']
      simp only [hcoef, hdx_c0, hdx_c1, hdx_c2, hdx_c3, hdx_c5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, Kepler.Nli.Engines.OxCompact.qrVal,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div,
        restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
      ring
    · -- axis = 1: `p = restDihPerm 0` (`p 1 = 1`)
      have hD' : deltaXY (fun i => x (restDihPerm 0 i)) = deltaXY x := by simp only [deltaXY,
        deltaX, restDihPerm, vec6, Fin.isValue]
      refine (pull_y2_gen (restDihPerm 0) rfl (by decide) hlma hstrict (gamma4fgcy_tetPerm 0)
        hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf1] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hdih_c 0, hD']
      simp only [hcoef, hdx_c0, hdx_c1, hdx_c2, hdx_c3, hdx_c5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, Kepler.Nli.Engines.OxCompact.qrVal,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div,
        restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((5 : Fin 6) : Nat) = 5 from rfl, hu1]
      ring
    · -- axis = 2: `p = restDihPerm 1` (`p 1 = 2`)
      have hD' : deltaXY (fun i => x (restDihPerm 1 i)) = deltaXY x := by
        simp only [deltaXY, deltaX, restDihPerm, vec6, Fin.isValue]
        ring
      refine (pull_y2_gen (restDihPerm 1) rfl (by decide) hlma hstrict (gamma4fgcy_tetPerm 1)
        hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf2] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hdih_c 1, hD']
      simp only [hcoef, hdx_c0, hdx_c1, hdx_c2, hdx_c3, hdx_c5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, Kepler.Nli.Engines.OxCompact.qrVal,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div,
        restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, hu3, hu5]
      ring
    · -- axis = 3: `p = restDihPerm 3 ∘ restDihPerm 2` (`p 1 = 3`)
      let p : Fin 6 → Fin 6 := fun i => restDihPerm 3 (restDihPerm 2 i)
      have hD' : deltaXY (fun i => x (p i)) = deltaXY x := by
        simp only [deltaXY, deltaX, p, restDihPerm, vec6, Fin.isValue]
        ring
      refine (pull_y2_gen p rfl (by decide) hlma hstrict (hcomp_gam 3 2) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf3] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hD']; dsimp only [p]; rw [hdih_comp2 3 2]
      simp only [hcoef, hdx2_0, hdx2_1, hdx2_2, hdx2_3, hdx2_5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, Kepler.Nli.Engines.OxCompact.qrVal,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div,
        restDihPerm, vec6, Fin.isValue,
        show ((1 : Fin 6) : Nat) = 1 from rfl, show ((2 : Fin 6) : Nat) = 2 from rfl,
        show ((3 : Fin 6) : Nat) = 3 from rfl, show ((4 : Fin 6) : Nat) = 4 from rfl,
        show ((5 : Fin 6) : Nat) = 5 from rfl, hu6]
      ring
    · -- axis = 4: `p = restDihPerm 4 ∘ restDihPerm 2` (`p 1 = 4`)
      let p : Fin 6 → Fin 6 := fun i => restDihPerm 4 (restDihPerm 2 i)
      have hD' : deltaXY (fun i => x (p i)) = deltaXY x := by
        simp only [deltaXY, deltaX, p, restDihPerm, vec6, Fin.isValue]
        ring
      refine (pull_y2_gen p rfl (by decide) hlma hstrict (hcomp_gam 4 2) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf4] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hD']; dsimp only [p]; rw [hdih_comp2 4 2]
      simp only [hcoef, hdx2_0, hdx2_1, hdx2_2, hdx2_3, hdx2_5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, Kepler.Nli.Engines.OxCompact.qrVal,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div,
        restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((2 : Fin 6) : Nat) = 2 from rfl,
        show ((3 : Fin 6) : Nat) = 3 from rfl, show ((4 : Fin 6) : Nat) = 4 from rfl,
        show ((5 : Fin 6) : Nat) = 5 from rfl, hu4, hu7]
      ring
    · -- axis = 5: `p = restDihPerm 5 ∘ restDihPerm 2` (`p 1 = 5`)
      let p : Fin 6 → Fin 6 := fun i => restDihPerm 5 (restDihPerm 2 i)
      have hD' : deltaXY (fun i => x (p i)) = deltaXY x := by
        simp only [deltaXY, deltaX, p, restDihPerm, vec6, Fin.isValue]
        ring
      refine (pull_y2_gen p rfl (by decide) hlma hstrict (hcomp_gam 5 2) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hD']; dsimp only [p]; rw [hdih_comp2 5 2]
      simp only [hcoef, hdx2_0, hdx2_1, hdx2_2, hdx2_3, hdx2_5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, Kepler.Nli.Engines.OxCompact.qrVal,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div,
        restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((3 : Fin 6) : Nat) = 3 from rfl, show ((4 : Fin 6) : Nat) = 4 from rfl,
        show ((5 : Fin 6) : Nat) = 5 from rfl, hu2, hu8]
      ring

/-- `gamma4DivTarget 2 cC (Function.update x axis ·)` is continuous on `[lo, hi]` whenever
`0 < y_i` and `0 < deltaXY` on `[lo, hi]`. -/
theorem gamma4Div2_continuousOn (axis : Fin 6) (cC : ℝ) (x : Fin 6 → ℝ) (lo hi : ℝ)
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6, 0 < Function.update x axis t i)
    (hd : ∀ t ∈ Set.Icc lo hi, 0 < deltaXY (Function.update x axis t)) :
    ContinuousOn (fun t => gamma4DivTarget 2 cC (Function.update x axis t)) (Set.Icc lo hi) := by
  have heq : (fun t => gamma4DivTarget 2 cC (Function.update x axis t)) =
      fun t =>
        let y := Function.update x axis t
        (1 / 2 : ℝ) * (Real.sqrt (deltaXY y) / 12) + (8 * mm1) * (1 / 2 : ℝ) +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 0 / 2))) * dihYPerm 0 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 1 / 2))) * dihYPerm 1 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 2 / 2))) * dihYPerm 2 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 3 / 2))) * dihYPerm 3 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 4 / 2))) * dihYPerm 4 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 5 / 2))) * dihYPerm 5 y +
          cC := by
    funext t
    have hs := oxGenFCfg_eq_sum (pureHalfCfg (vec6 false false false false false false))
      (Function.update x axis t)
    rw [oxGenFCfg_pureHalf] at hs
    unfold gamma4DivTarget; push_cast; rw [hs]
    simp only [pureHalfCfg, Bool.false_eq_true, ↓reduceIte, qrZero, qrToQ_def,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, add_zero, volY, volXf, deltaXY]
    ring
  rw [heq]
  have hcoord : ∀ i : Fin 6, ContinuousOn (fun t => Function.update x axis t i) (Set.Icc lo hi) :=
    fun i => by
    by_cases hi : i = axis
    · subst hi; simp only [Function.update_self]; exact continuousOn_id
    · simp only [Function.update_of_ne hi]; exact continuousOn_const
  have hdel : ContinuousOn (fun t => deltaXY (Function.update x axis t)) (Set.Icc lo hi) := by
    unfold deltaXY deltaX; fun_prop (disch := assumption)
  have hdih : ∀ k : Fin 6, ContinuousOn (fun t => dihYPerm k (Function.update x axis t)) (Set.Icc lo
    hi) := fun k => by
    refine ContinuousOn.congr ?_ (fun t ht => dihYPerm_eq_pi2_add_arctan k _ (hpos t ht) (hd t ht))
    unfold dihRatio
    have hden_ne : ∀ t ∈ Set.Icc lo hi,
        Function.update x axis t (restDihPerm k.val 0) * (2 * Real.sqrt (deltaXY (Function.update x
          axis t))) ≠ 0 := by
      intro t ht; exact mul_ne_zero (ne_of_gt (hpos t ht _)) (mul_ne_zero (by norm_num) (ne_of_gt
        (Real.sqrt_pos.mpr (hd t ht))))
    have hdx_c : ContinuousOn (fun t =>
        let y := Function.update x axis t; let p := restDihPerm k.val
        deltaX4 (y (p 0) * y (p 0)) (y (p 1) * y (p 1)) (y (p 2) * y (p 2))
          (y (p 3) * y (p 3)) (y (p 4) * y (p 4)) (y (p 5) * y (p 5))) (Set.Icc lo hi) := by
      unfold deltaX4; fun_prop
    exact continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
      (hdx_c.neg.mul (((hcoord _).mul (continuousOn_const.mul
        (Real.continuous_sqrt.comp_continuousOn hdel))).inv₀ hden_ne)))
  have hlm_c : ∀ k : Fin 6, ContinuousOn (fun t => lmfun (Function.update x axis t k / 2)) (Set.Icc
    lo hi) := fun k =>
    lmfun_continuous.comp_continuousOn ((hcoord k).div_const 2)
  have hw_c : ∀ k : Fin 6, ContinuousOn (fun t => -(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 /
    Real.pi * lmfun (Function.update x axis t k / 2))) (Set.Icc lo hi) :=
    fun k => continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (hlm_c k)))
  exact ((((((((continuousOn_const.mul ((Real.continuous_sqrt.comp_continuousOn hdel).div_const
    12)).add continuousOn_const).add
    ((hw_c 0).mul (hdih 0))).add ((hw_c 1).mul (hdih 1))).add ((hw_c 2).mul (hdih 2))).add
    ((hw_c 3).mul (hdih 3))).add ((hw_c 4).mul (hdih 4))).add ((hw_c 5).mul (hdih 5))).add
      continuousOn_const

theorem upsX_pos_of_Icc_4_8 {a b c : ℝ}
    (ha1 : 4 ≤ a) (ha2 : a ≤ 8) (hb1 : 4 ≤ b) (hb2 : b ≤ 8) (hc1 : 4 ≤ c) (hc2 : c ≤ 8) :
    0 < upsX a b c := by
  have hEq : upsX a b c =
      48 + (a - 4) * (8 - a) + (b - 4) * (8 - b) + (c - 4) * (8 - c) +
        4 * ((a - 4) + (b - 4) + (c - 4)) +
        2 * ((a - 4) * (b - 4) + (b - 4) * (c - 4) + (c - 4) * (a - 4)) := by
    unfold upsX; ring
  rw [hEq]
  have t1 : 0 ≤ (a - 4) * (8 - a) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (b - 4) * (8 - b) := mul_nonneg (by linarith) (by linarith)
  have t3 : 0 ≤ (c - 4) * (8 - c) := mul_nonneg (by linarith) (by linarith)
  have t4 : 0 ≤ (a - 4) * (b - 4) := mul_nonneg (by linarith) (by linarith)
  have t5 : 0 ≤ (b - 4) * (c - 4) := mul_nonneg (by linarith) (by linarith)
  have t6 : 0 ≤ (c - 4) * (a - 4) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem schlafliTarget_div_sqrt_continuousOn (axis : Fin 6) (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ)
  (lo hi : ℝ)
    (hlo : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6, 2 ≤ Function.update x axis t i)
    (hhi : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6, Function.update x axis t i ≤ Real.sqrt 8)
    (hd : ∀ t ∈ Set.Icc lo hi, 0 < deltaXY (Function.update x axis t)) :
    ContinuousOn (fun t => schlafliTarget axis lmMask (Function.update x axis t) /
        Real.sqrt (deltaXY (Function.update x axis t))) (Set.Icc lo hi) := by
  have hpos : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6, 0 < Function.update x axis t i :=
    fun t ht i => lt_of_lt_of_le (by norm_num) (hlo t ht i)
  have hsq : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6,
      4 ≤ Function.update x axis t i * Function.update x axis t i ∧
      Function.update x axis t i * Function.update x axis t i ≤ 8 := fun t ht i => by
    have h1 := hlo t ht i; have h2 := hhi t ht i
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    exact ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg 8]⟩
  have hcoord : ∀ i : Fin 6, ContinuousOn (fun t => Function.update x axis t i) (Set.Icc lo hi) :=
    fun i => by
    by_cases hi' : i = axis
    · subst hi'; simp only [Function.update_self]; exact continuousOn_id
    · simp only [Function.update_of_ne hi']; exact continuousOn_const
  have hdel : ContinuousOn (fun t => deltaXY (Function.update x axis t)) (Set.Icc lo hi) := by
    unfold deltaXY deltaX; fun_prop
  have hsdel : ContinuousOn (fun t => Real.sqrt (deltaXY (Function.update x axis t))) (Set.Icc lo
    hi) :=
    Real.continuous_sqrt.comp_continuousOn hdel
  have hsdel_ne : ∀ t ∈ Set.Icc lo hi, Real.sqrt (deltaXY (Function.update x axis t)) ≠ 0 :=
    fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hd t ht))
  have hdx : ∀ j : Fin 6, ContinuousOn (fun t => dXPartY j (Function.update x axis t)) (Set.Icc lo
    hi) := fun j => by
    fin_cases j <;> (dsimp only [Fin.val_mk]; simp only [← dXPartY_eq_dX4_0, ← dXPartY_eq_dX4_1, ←
      dXPartY_eq_dX4_2,
      ← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5]; unfold deltaX4; fun_prop)
  have hups_inv : ∀ a b c : Fin 6, ContinuousOn
      (fun t => (upsX (Function.update x axis t a * Function.update x axis t a)
                      (Function.update x axis t b * Function.update x axis t b)
                      (Function.update x axis t c * Function.update x axis t c))⁻¹) (Set.Icc lo hi)
                        := by
    intro a b c
    refine ContinuousOn.inv₀ (by unfold upsX; fun_prop) fun t ht => ne_of_gt ?_
    exact upsX_pos_of_Icc_4_8 (hsq t ht a).1 (hsq t ht a).2 (hsq t ht b).1 (hsq t ht b).2 (hsq t ht
      c).1 (hsq t ht c).2
  have hdih : ContinuousOn (fun t => dihYPerm axis (Function.update x axis t)) (Set.Icc lo hi) := by
    refine ContinuousOn.congr ?_ (fun t ht => dihYPerm_eq_pi2_add_arctan axis _ (hpos t ht) (hd t
      ht))
    unfold dihRatio
    have hden_ne : ∀ t ∈ Set.Icc lo hi,
        Function.update x axis t (restDihPerm axis.val 0) * (2 * Real.sqrt (deltaXY (Function.update
          x axis t))) ≠ 0 := by
      intro t ht; exact mul_ne_zero (ne_of_gt (hpos t ht _)) (mul_ne_zero (by norm_num) (hsdel_ne t
        ht))
    have hdx_c : ContinuousOn (fun t =>
        let y := Function.update x axis t; let p := restDihPerm axis.val
        deltaX4 (y (p 0) * y (p 0)) (y (p 1) * y (p 1)) (y (p 2) * y (p 2))
          (y (p 3) * y (p 3)) (y (p 4) * y (p 4)) (y (p 5) * y (p 5))) (Set.Icc lo hi) := by
      unfold deltaX4; fun_prop
    exact continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
      (hdx_c.neg.mul (((hcoord _).mul (continuousOn_const.mul hsdel)).inv₀ hden_ne)))
  have hc : ∀ k : Fin 6, ContinuousOn (fun t =>
      -(1 / 2 : ℝ) * (if lmMask k then gchi0R + Function.update x axis t k * gchi1R else 4 * mm1 /
        Real.pi)) (Set.Icc lo hi) := by
    intro k
    cases lmMask k
    · simp only [one_div, Bool.false_eq_true, ↓reduceIte, neg_mul, continuousOn_fun_neg_iff]
      fun_prop
    · simp only [one_div, ↓reduceIte, neg_mul, continuousOn_fun_neg_iff]
      fun_prop
  have hdc : ∀ k : Fin 6, ContinuousOn (fun t =>
      (-(1 / 2 : ℝ) * (if lmMask k then gchi0R + Function.update x axis t k * gchi1R else 4 * mm1 /
        Real.pi)) *
        Function.update x axis t axis -
      (-(1 / 2 : ℝ) * (if lmMask axis then gchi0R + Function.update x axis t axis * gchi1R else 4 *
        mm1 / Real.pi)) *
        Function.update x axis t k) (Set.Icc lo hi) :=
    fun k => ((hc k).mul (hcoord axis)).sub ((hc axis).mul (hcoord k))
  have hsch : ContinuousOn (fun t => schlafliTarget axis lmMask (Function.update x axis t)) (Set.Icc
    lo hi) := by
    unfold schlafliTarget
    have halg : ContinuousOn (fun t =>
        match axis with
        | 0 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 *
            mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 0 * dXPartY 0 y) * (1 / 24 : ℝ) +
            (dc 3 * y 3 - (dc 1 * y 1 * dXPartY 2 y + dc 5 * y 5 * dXPartY 4 y) * (upsX (y 0 * y 0)
              (y 1 * y 1) (y 5 * y 5))⁻¹
              - (dc 2 * y 2 * dXPartY 1 y + dc 4 * y 4 * dXPartY 5 y) * (upsX (y 0 * y 0) (y 2 * y
                2) (y 4 * y 4))⁻¹) * 2
        | 1 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 *
            mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 1 * dXPartY 1 y) * (1 / 24 : ℝ) +
            (dc 4 * y 4 - (dc 0 * y 0 * dXPartY 2 y + dc 5 * y 5 * dXPartY 3 y) * (upsX (y 0 * y 0)
              (y 1 * y 1) (y 5 * y 5))⁻¹
              - (dc 2 * y 2 * dXPartY 0 y + dc 3 * y 3 * dXPartY 5 y) * (upsX (y 1 * y 1) (y 2 * y
                2) (y 3 * y 3))⁻¹) * 2
        | 2 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 *
            mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 2 * dXPartY 2 y) * (1 / 24 : ℝ) +
            (dc 5 * y 5 - (dc 0 * y 0 * dXPartY 1 y + dc 4 * y 4 * dXPartY 3 y) * (upsX (y 0 * y 0)
              (y 2 * y 2) (y 4 * y 4))⁻¹
              - (dc 1 * y 1 * dXPartY 0 y + dc 3 * y 3 * dXPartY 4 y) * (upsX (y 1 * y 1) (y 2 * y
                2) (y 3 * y 3))⁻¹) * 2
        | 3 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 *
            mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 3 * dXPartY 3 y) * (1 / 24 : ℝ) +
            (dc 0 * y 0 - (dc 1 * y 1 * dXPartY 5 y + dc 2 * y 2 * dXPartY 4 y) * (upsX (y 1 * y 1)
              (y 2 * y 2) (y 3 * y 3))⁻¹
              - (dc 4 * y 4 * dXPartY 2 y + dc 5 * y 5 * dXPartY 1 y) * (upsX (y 3 * y 3) (y 4 * y
                4) (y 5 * y 5))⁻¹) * 2
        | 4 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 *
            mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 4 * dXPartY 4 y) * (1 / 24 : ℝ) +
            (dc 1 * y 1 - (dc 0 * y 0 * dXPartY 5 y + dc 2 * y 2 * dXPartY 3 y) * (upsX (y 0 * y 0)
              (y 2 * y 2) (y 4 * y 4))⁻¹
              - (dc 3 * y 3 * dXPartY 2 y + dc 5 * y 5 * dXPartY 0 y) * (upsX (y 3 * y 3) (y 4 * y
                4) (y 5 * y 5))⁻¹) * 2
        | 5 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 *
            mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 5 * dXPartY 5 y) * (1 / 24 : ℝ) +
            (dc 2 * y 2 - (dc 0 * y 0 * dXPartY 4 y + dc 1 * y 1 * dXPartY 3 y) * (upsX (y 0 * y 0)
              (y 1 * y 1) (y 5 * y 5))⁻¹
              - (dc 3 * y 3 * dXPartY 1 y + dc 4 * y 4 * dXPartY 0 y) * (upsX (y 3 * y 3) (y 4 * y
                4) (y 5 * y 5))⁻¹) * 2) (Set.Icc lo hi) := by
      fin_cases axis
      · exact (((hcoord 0).mul (hdx 0)).mul continuousOn_const).add
          (((((hdc 3).mul (hcoord 3)).sub
            (((((hdc 1).mul (hcoord 1)).mul (hdx 2)).add (((hdc 5).mul (hcoord 5)).mul (hdx 4))).mul
              (hups_inv 0 1 5))).sub
            (((((hdc 2).mul (hcoord 2)).mul (hdx 1)).add (((hdc 4).mul (hcoord 4)).mul (hdx 5))).mul
              (hups_inv 0 2 4))).mul continuousOn_const)
      · exact (((hcoord 1).mul (hdx 1)).mul continuousOn_const).add
          (((((hdc 4).mul (hcoord 4)).sub
            (((((hdc 0).mul (hcoord 0)).mul (hdx 2)).add (((hdc 5).mul (hcoord 5)).mul (hdx 3))).mul
              (hups_inv 0 1 5))).sub
            (((((hdc 2).mul (hcoord 2)).mul (hdx 0)).add (((hdc 3).mul (hcoord 3)).mul (hdx 5))).mul
              (hups_inv 1 2 3))).mul continuousOn_const)
      · exact (((hcoord 2).mul (hdx 2)).mul continuousOn_const).add
          (((((hdc 5).mul (hcoord 5)).sub
            (((((hdc 0).mul (hcoord 0)).mul (hdx 1)).add (((hdc 4).mul (hcoord 4)).mul (hdx 3))).mul
              (hups_inv 0 2 4))).sub
            (((((hdc 1).mul (hcoord 1)).mul (hdx 0)).add (((hdc 3).mul (hcoord 3)).mul (hdx 4))).mul
              (hups_inv 1 2 3))).mul continuousOn_const)
      · exact (((hcoord 3).mul (hdx 3)).mul continuousOn_const).add
          (((((hdc 0).mul (hcoord 0)).sub
            (((((hdc 1).mul (hcoord 1)).mul (hdx 5)).add (((hdc 2).mul (hcoord 2)).mul (hdx 4))).mul
              (hups_inv 1 2 3))).sub
            (((((hdc 4).mul (hcoord 4)).mul (hdx 2)).add (((hdc 5).mul (hcoord 5)).mul (hdx 1))).mul
              (hups_inv 3 4 5))).mul continuousOn_const)
      · exact (((hcoord 4).mul (hdx 4)).mul continuousOn_const).add
          (((((hdc 1).mul (hcoord 1)).sub
            (((((hdc 0).mul (hcoord 0)).mul (hdx 5)).add (((hdc 2).mul (hcoord 2)).mul (hdx 3))).mul
              (hups_inv 0 2 4))).sub
            (((((hdc 3).mul (hcoord 3)).mul (hdx 2)).add (((hdc 5).mul (hcoord 5)).mul (hdx 0))).mul
              (hups_inv 3 4 5))).mul continuousOn_const)
      · exact (((hcoord 5).mul (hdx 5)).mul continuousOn_const).add
          (((((hdc 2).mul (hcoord 2)).sub
            (((((hdc 0).mul (hcoord 0)).mul (hdx 4)).add (((hdc 1).mul (hcoord 1)).mul (hdx 3))).mul
              (hups_inv 0 1 5))).sub
            (((((hdc 3).mul (hcoord 3)).mul (hdx 1)).add (((hdc 4).mul (hcoord 4)).mul (hdx 0))).mul
              (hups_inv 3 4 5))).mul continuousOn_const)
    cases hlm : lmMask axis
    · exact halg.congr fun t _ => by
        dsimp only; simp only [hlm, Bool.false_eq_true, ↓reduceIte]
    · exact (halg.sub ((hsdel.mul hdih).mul (continuousOn_const (c := gchi1R / 2)))).congr fun t _
      => by
        simp only [Pi.sub_apply, Pi.mul_apply, hlm, ↓reduceIte]
  exact hsch.div hsdel hsdel_ne


/-! ## 1. 1D Concave-Quadratic & Affine Endpoint Lower Bounds -/

theorem concave_quad_ge {a b c lo hi x M : ℝ}
    (ha : a ≤ 0) (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : M ≤ a * lo * lo + b * lo + c)
    (hhi : M ≤ a * hi * hi + b * hi + c) :
    M ≤ a * x * x + b * x + c := by
  by_cases heq : lo = hi
  · have : x = lo := by linarith
    subst this; exact hlo
  · have hpos : 0 < hi - lo := lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
    have hid : (hi - lo) * (a * x * x + b * x + c) =
        (hi - x) * (a * lo * lo + b * lo + c) +
        (x - lo) * (a * hi * hi + b * hi + c) +
        (-a) * (hi - lo) * (x - lo) * (hi - x) := by ring
    have ht1 : (hi - x) * M ≤ (hi - x) * (a * lo * lo + b * lo + c) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have ht2 : (x - lo) * M ≤ (x - lo) * (a * hi * hi + b * hi + c) :=
      mul_le_mul_of_nonneg_left hhi (by linarith)
    have ht3 : 0 ≤ (-a) * (hi - lo) * (x - lo) * (hi - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hpos)) (by linarith)) (by linarith)
    have hsum : (hi - lo) * M ≤ (hi - lo) * (a * x * x + b * x + c) := by linarith
    exact le_of_mul_le_mul_left hsum hpos

theorem affine_ge {b c lo hi x M : ℝ}
    (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : M ≤ b * lo + c) (hhi : M ≤ b * hi + c) :
    M ≤ b * x + c := by
  have h := concave_quad_ge (a := 0) (b := b) (c := c) (M := M) (le_refl 0) hx1 hx2 (by linarith)
    (by linarith)
  linarith

theorem affine_le {b c lo hi x M : ℝ}
    (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : b * lo + c ≤ M) (hhi : b * hi + c ≤ M) :
    b * x + c ≤ M := by
  have h := affine_ge (b := -b) (c := -c) (M := -M) hx1 hx2 (by linarith) (by linarith)
  linarith

/-! ## 2. 6-Variable Concave Minimization for `deltaX` -/

theorem deltaX_ge_var1 {a1 b1 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx4 : 0 ≤ x4) (h1l : a1 ≤ x1) (h1h : x1 ≤ b1)
    (hlo : M ≤ deltaX a1 x2 x3 x4 x5 x6) (hhi : M ≤ deltaX b1 x2 x3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hrew : ∀ t, deltaX t x2 x3 x4 x5 x6 =
      (-x4) * t * t + (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * t +
      (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x4
        * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [hrew] at hlo hhi ⊢
  exact concave_quad_ge (by linarith) h1l h1h hlo hhi

theorem deltaX_ge_var2 {a2 b2 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx5 : 0 ≤ x5) (h2l : a2 ≤ x2) (h2h : x2 ≤ b2)
    (hlo : M ≤ deltaX x1 a2 x3 x4 x5 x6) (hhi : M ≤ deltaX x1 b2 x3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 t x3 x4 x5 x6 = deltaX t x3 x1 x5 x6 x4 := fun t => by
    unfold deltaX
    ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx5 h2l h2h hlo hhi

theorem deltaX_ge_var3 {a3 b3 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx6 : 0 ≤ x6) (h3l : a3 ≤ x3) (h3h : x3 ≤ b3)
    (hlo : M ≤ deltaX x1 x2 a3 x4 x5 x6) (hhi : M ≤ deltaX x1 x2 b3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 t x4 x5 x6 = deltaX t x1 x2 x6 x4 x5 := fun t => by
    unfold deltaX
    ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx6 h3l h3h hlo hhi

theorem deltaX_ge_var4 {a4 b4 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx1 : 0 ≤ x1) (h4l : a4 ≤ x4) (h4h : x4 ≤ b4)
    (hlo : M ≤ deltaX x1 x2 x3 a4 x5 x6) (hhi : M ≤ deltaX x1 x2 x3 b4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 t x5 x6 = deltaX t x3 x5 x1 x6 x2 := fun t => by
    unfold deltaX
    ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx1 h4l h4h hlo hhi

theorem deltaX_ge_var5 {a5 b5 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx2 : 0 ≤ x2) (h5l : a5 ≤ x5) (h5h : x5 ≤ b5)
    (hlo : M ≤ deltaX x1 x2 x3 x4 a5 x6) (hhi : M ≤ deltaX x1 x2 x3 x4 b5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 x4 t x6 = deltaX t x1 x6 x2 x4 x3 := fun t => by
    unfold deltaX
    ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx2 h5l h5h hlo hhi

theorem deltaX_ge_var6 {a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx3 : 0 ≤ x3) (h6l : a6 ≤ x6) (h6h : x6 ≤ b6)
    (hlo : M ≤ deltaX x1 x2 x3 x4 x5 a6) (hhi : M ≤ deltaX x1 x2 x3 x4 x5 b6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 x4 x5 t = deltaX t x1 x5 x3 x4 x2 := fun t => by
    unfold deltaX
    ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx3 h6l h6h hlo hhi

/-- 64-corner lower bound for `deltaX` on any non-negative 6D box. -/
theorem deltaX_ge_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      M ≤ deltaX c1 c2 c3 c4 c5 c6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have step6 : ∀ c1 c2 c3 c4 c5, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      c3 ∈ ({a3, b3} : Set ℝ) → c4 ∈ ({a4, b4} : Set ℝ) → c5 ∈ ({a5, b5} : Set ℝ) →
      0 ≤ c3 → M ≤ deltaX c1 c2 c3 c4 c5 x6 := fun c1 c2 c3 c4 c5 hc1 hc2 hc3 hc4 hc5 h3p =>
    deltaX_ge_var6 h3p h6.1 h6.2 (hcor c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 a6 (by simp))
      (hcor c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 b6 (by simp))
  have step5 : ∀ c1 c2 c3 c4, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      c3 ∈ ({a3, b3} : Set ℝ) → c4 ∈ ({a4, b4} : Set ℝ) →
      0 ≤ c2 → 0 ≤ c3 → M ≤ deltaX c1 c2 c3 c4 x5 x6 := fun c1 c2 c3 c4 hc1 hc2 hc3 hc4 h2p h3p =>
    deltaX_ge_var5 h2p h5.1 h5.2 (step6 c1 c2 c3 c4 a5 hc1 hc2 hc3 hc4 (by simp) h3p)
      (step6 c1 c2 c3 c4 b5 hc1 hc2 hc3 hc4 (by simp) h3p)
  have step4 : ∀ c1 c2 c3, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) → c3 ∈ ({a3, b3} : Set
    ℝ) →
      0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → M ≤ deltaX c1 c2 c3 x4 x5 x6 := fun c1 c2 c3 hc1 hc2 hc3 h1p h2p
        h3p =>
    deltaX_ge_var4 h1p h4.1 h4.2 (step5 c1 c2 c3 a4 hc1 hc2 hc3 (by simp) h2p h3p)
      (step5 c1 c2 c3 b4 hc1 hc2 hc3 (by simp) h2p h3p)
  have h1b : 0 ≤ b1 := le_trans ha1 (le_trans h1.1 h1.2)
  have h2b : 0 ≤ b2 := le_trans ha2 (le_trans h2.1 h2.2)
  have h3b : 0 ≤ b3 := le_trans ha3 (le_trans h3.1 h3.2)
  have step3 : ∀ c1 c2, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      0 ≤ c1 → 0 ≤ c2 → M ≤ deltaX c1 c2 x3 x4 x5 x6 := fun c1 c2 hc1 hc2 h1p h2p =>
    deltaX_ge_var3 (le_trans ha6 h6.1) h3.1 h3.2
      (step4 c1 c2 a3 hc1 hc2 (by simp) h1p h2p ha3)
      (step4 c1 c2 b3 hc1 hc2 (by simp) h1p h2p h3b)
  have step2 : ∀ c1, c1 ∈ ({a1, b1} : Set ℝ) → 0 ≤ c1 → M ≤ deltaX c1 x2 x3 x4 x5 x6 := fun c1 hc1
    h1p =>
    deltaX_ge_var2 (le_trans ha5 h5.1) h2.1 h2.2
      (step3 c1 a2 hc1 (by simp) h1p ha2)
      (step3 c1 b2 hc1 (by simp) h1p h2b)
  exact deltaX_ge_var1 (le_trans ha4 h4.1) h1.1 h1.2
    (step2 a1 (by simp) ha1) (step2 b1 (by simp) h1b)

/-! ## 3. 64-Corner Lower Bound & 32-Corner Upper Bound for `deltaX4` -/

theorem deltaX4_ge_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      M ≤ deltaX4 c1 c2 c3 c4 c5 c6) :
    M ≤ deltaX4 x1 x2 x3 x4 x5 x6 := by
  -- Concave in x1 (`-x1^2`), affine in x2, x3, x4, x5, x6!
  have g1 : ∀ y2 y3 y4 y5 y6, M ≤ deltaX4 a1 y2 y3 y4 y5 y6 → M ≤ deltaX4 b1 y2 y3 y4 y5 y6 →
      M ≤ deltaX4 x1 y2 y3 y4 y5 y6 := fun y2 y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 t y2 y3 y4 y5 y6 = (-1) * t * t + (y2 + y3 - 2 * y4 + y5 + y6) * t + (-y2
      * y3 + y2 * y5 + y3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact concave_quad_ge (by norm_num) h1.1 h1.2 hlo hhi
  have g2 : ∀ y3 y4 y5 y6, M ≤ deltaX4 x1 a2 y3 y4 y5 y6 → M ≤ deltaX4 x1 b2 y3 y4 y5 y6 →
      M ≤ deltaX4 x1 x2 y3 y4 y5 y6 := fun y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 t y3 y4 y5 y6 = (x1 - y3 + y5) * t + (x1 * (-x1 + y3 - y4 + y5 + y6) -
      x1 * y4 + y3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h2.1 h2.2 hlo hhi
  have g3 : ∀ y4 y5 y6, M ≤ deltaX4 x1 x2 a3 y4 y5 y6 → M ≤ deltaX4 x1 x2 b3 y4 y5 y6 →
      M ≤ deltaX4 x1 x2 x3 y4 y5 y6 := fun y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 t y4 y5 y6 = (x1 - x2 + y6) * t + (x1 * (-x1 + x2 - y4 + y5 + y6) -
      x1 * y4 + x2 * y5 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h3.1 h3.2 hlo hhi
  have g4 : ∀ y5 y6, M ≤ deltaX4 x1 x2 x3 a4 y5 y6 → M ≤ deltaX4 x1 x2 x3 b4 y5 y6 →
      M ≤ deltaX4 x1 x2 x3 x4 y5 y6 := fun y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 t y5 y6 = (-2 * x1) * t + (x1 * (-x1 + x2 + x3 + y5 + y6) - x2 *
      x3 + x2 * y5 + x3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h4.1 h4.2 hlo hhi
  have g5 : ∀ y6, M ≤ deltaX4 x1 x2 x3 x4 a5 y6 → M ≤ deltaX4 x1 x2 x3 x4 b5 y6 →
      M ≤ deltaX4 x1 x2 x3 x4 x5 y6 := fun y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 t y6 = (x1 + x2 - y6) * t + (x1 * (-x1 + x2 + x3 - x4 + y6) -
      x2 * x3 - x1 * x4 + x3 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h5.1 h5.2 hlo hhi
  have g6 : M ≤ deltaX4 x1 x2 x3 x4 x5 a6 → M ≤ deltaX4 x1 x2 x3 x4 x5 b6 →
      M ≤ deltaX4 x1 x2 x3 x4 x5 x6 := fun hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 x5 t = (x1 + x3 - x5) * t + (x1 * (-x1 + x2 + x3 - x4 + x5) -
      x2 * x3 - x1 * x4 + x2 * x5) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h6.1 h6.2 hlo hhi
  have hL : ∀ {a b : ℝ}, a ∈ ({a, b} : Set ℝ) := fun {a b} => Set.mem_insert a {b}
  have hR : ∀ {a b : ℝ}, b ∈ ({a, b} : Set ℝ) := fun {a b} => Set.mem_insert_of_mem a
    (Set.mem_singleton b)
  have s1 : ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ), ∀ c4 ∈ ({a4, b4} : Set ℝ),
      ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ), M ≤ deltaX4 x1 c2 c3 c4 c5 c6 :=
    fun c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6 =>
      g1 c2 c3 c4 c5 c6 (hcor a1 hL c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6)
        (hcor b1 hR c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6)
  have s2 : ∀ c3 ∈ ({a3, b3} : Set ℝ), ∀ c4 ∈ ({a4, b4} : Set ℝ),
      ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ), M ≤ deltaX4 x1 x2 c3 c4 c5 c6 :=
    fun c3 hc3 c4 hc4 c5 hc5 c6 hc6 =>
      g2 c3 c4 c5 c6 (s1 a2 hL c3 hc3 c4 hc4 c5 hc5 c6 hc6) (s1 b2 hR c3 hc3 c4 hc4 c5 hc5 c6 hc6)
  have s3 : ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      M ≤ deltaX4 x1 x2 x3 c4 c5 c6 :=
    fun c4 hc4 c5 hc5 c6 hc6 =>
      g3 c4 c5 c6 (s2 a3 hL c4 hc4 c5 hc5 c6 hc6) (s2 b3 hR c4 hc4 c5 hc5 c6 hc6)
  have s4 : ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ), M ≤ deltaX4 x1 x2 x3 x4 c5 c6 :=
    fun c5 hc5 c6 hc6 => g4 c5 c6 (s3 a4 hL c5 hc5 c6 hc6) (s3 b4 hR c5 hc5 c6 hc6)
  have s5 : ∀ c6 ∈ ({a6, b6} : Set ℝ), M ≤ deltaX4 x1 x2 x3 x4 x5 c6 :=
    fun c6 hc6 => g5 c6 (s4 a5 hL c6 hc6) (s4 b5 hR c6 hc6)
  exact g6 (s5 a6 hL) (s5 b6 hR)

/-- Upper bound for `deltaX4`: affine in `x2..x6`, quadratic `-x1^2 + B*x1 + C ≤ C + B^2/4` or
monotone in `x1`! Since `-x1^2 + (x2+x3-2*x4+x5+x6)*x1` is bounded above by replacing `-x1^2`
with `-a1^2 - 2*a1*(x1 - a1)` (tangent line at `a1`!), which IS affine in ALL 6 variables! -/
theorem deltaX4_le_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 c1 c2 c3 c4 c5 c6 + (c1 - a1) * (c1 - a1) ≤ M) :
    deltaX4 x1 x2 x3 x4 x5 x6 ≤ M := by
  have htan : deltaX4 x1 x2 x3 x4 x5 x6 ≤ deltaX4 x1 x2 x3 x4 x5 x6 + (x1 - a1) * (x1 - a1) :=
    le_add_of_nonneg_right (mul_self_nonneg _)
  refine le_trans htan ?_
  -- `L(x1..x6) := deltaX4(x1..x6) + (x1 - a1)^2` is AFFINE in ALL 6 variables!
  have f1 : ∀ y2 y3 y4 y5 y6, deltaX4 a1 y2 y3 y4 y5 y6 + (a1 - a1)*(a1 - a1) ≤ M →
      deltaX4 b1 y2 y3 y4 y5 y6 + (b1 - a1)*(b1 - a1) ≤ M →
      deltaX4 x1 y2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y2 y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 t y2 y3 y4 y5 y6 + (t - a1)*(t - a1) =
        (y2 + y3 - 2*y4 + y5 + y6 - 2*a1) * t + (a1*a1 - y2*y3 + y2*y5 + y3*y6 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h1.1 h1.2 hlo hhi
  have f2 : ∀ y3 y4 y5 y6, deltaX4 x1 a2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 b2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 t y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) =
        (x1 - y3 + y5) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + y3 - y4 + y5 + y6) - x1*y4 + y3*y6 -
          y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h2.1 h2.2 hlo hhi
  have f3 : ∀ y4 y5 y6, deltaX4 x1 x2 a3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 b3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 t y4 y5 y6 + (x1 - a1)*(x1 - a1) =
        (x1 - x2 + y6) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 - y4 + y5 + y6) - x1*y4 + x2*y5 -
          y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h3.1 h3.2 hlo hhi
  have f4 : ∀ y5 y6, deltaX4 x1 x2 x3 a4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 b4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 t y5 y6 + (x1 - a1)*(x1 - a1) =
        (-2*x1) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 + y5 + y6) - x2*x3 + x2*y5 + x3*y6 -
          y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h4.1 h4.2 hlo hhi
  have f5 : ∀ y6, deltaX4 x1 x2 x3 x4 a5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 b5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 t y6 + (x1 - a1)*(x1 - a1) =
        (x1 + x2 - y6) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 - x4 + y6) - x2*x3 - x1*x4 +
          x3*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h5.1 h5.2 hlo hhi
  have f6 : deltaX4 x1 x2 x3 x4 x5 a6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 b6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 x6 + (x1 - a1)*(x1 - a1) ≤ M := fun hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 x5 t + (x1 - a1)*(x1 - a1) =
        (x1 + x3 - x5) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 - x4 + x5) - x2*x3 - x1*x4 +
          x2*x5) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h6.1 h6.2 hlo hhi
  have hL : ∀ {a b : ℝ}, a ∈ ({a, b} : Set ℝ) := fun {a b} => Set.mem_insert a {b}
  have hR : ∀ {a b : ℝ}, b ∈ ({a, b} : Set ℝ) := fun {a b} => Set.mem_insert_of_mem a
    (Set.mem_singleton b)
  have s1 : ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ), ∀ c4 ∈ ({a4, b4} : Set ℝ),
      ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 c2 c3 c4 c5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6 =>
      f1 c2 c3 c4 c5 c6 (hcor a1 hL c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6)
        (hcor b1 hR c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6)
  have s2 : ∀ c3 ∈ ({a3, b3} : Set ℝ), ∀ c4 ∈ ({a4, b4} : Set ℝ),
      ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 x2 c3 c4 c5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c3 hc3 c4 hc4 c5 hc5 c6 hc6 =>
      f2 c3 c4 c5 c6 (s1 a2 hL c3 hc3 c4 hc4 c5 hc5 c6 hc6) (s1 b2 hR c3 hc3 c4 hc4 c5 hc5 c6 hc6)
  have s3 : ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 x2 x3 c4 c5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c4 hc4 c5 hc5 c6 hc6 =>
      f3 c4 c5 c6 (s2 a3 hL c4 hc4 c5 hc5 c6 hc6) (s2 b3 hR c4 hc4 c5 hc5 c6 hc6)
  have s4 : ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 x2 x3 x4 c5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c5 hc5 c6 hc6 => f4 c5 c6 (s3 a4 hL c5 hc5 c6 hc6) (s3 b4 hR c5 hc5 c6 hc6)
  have s5 : ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 x2 x3 x4 x5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c6 hc6 => f5 c6 (s4 a5 hL c6 hc6) (s4 b5 hR c6 hc6)
  exact f6 (s5 a6 hL) (s5 b6 hR)

/-! ## 4. Concrete Bounds on `RM3b`, `RM5`, `gamma3f`, and `Box B` -/

/-- Convenience: `a ≤ y ≤ b` (`0 ≤ a`) implies `a^2 ≤ y*y ≤ b^2`. -/
theorem sq_mem_of_bounds {a b y : ℝ} (ha : 0 ≤ a) (h1 : a ≤ y) (h2 : y ≤ b) :
    a * a ≤ y * y ∧ y * y ≤ b * b :=
  have hy : 0 ≤ y := le_trans ha h1
  ⟨mul_le_mul h1 h1 ha hy, mul_le_mul h2 h2 hy (le_trans hy h2)⟩

private theorem sq_mem_q {a b c d y : ℝ} (ha : 0 ≤ a) (h1 : a ≤ y) (h2 : y ≤ b)
    (hc : c ≤ a * a) (hd : b * b ≤ d) : c ≤ y * y ∧ y * y ≤ d :=
  let hs := sq_mem_of_bounds ha h1 h2
  ⟨le_trans hc hs.1, le_trans hs.2 hd⟩

private def deltaXI (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private def deltaX4I (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
    x1 * (-x1 + x2 + x3 - x4 + x5 + x6)

private def check64I (f : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ) (bound : ℤ)
    (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : ℤ) : Bool :=
  [l1, u1].all fun c1 => [l2, u2].all fun c2 => [l3, u3].all fun c3 =>
  [l4, u4].all fun c4 => [l5, u5].all fun c5 => [l6, u6].all fun c6 =>
    decide (bound ≤ f c1 c2 c3 c4 c5 c6)

private def check64UpperI (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M : ℤ) : Bool :=
  [l1, u1].all fun c1 => [l2, u2].all fun c2 => [l3, u3].all fun c3 =>
  [l4, u4].all fun c4 => [l5, u5].all fun c5 => [l6, u6].all fun c6 =>
    decide (deltaX4I c1 c2 c3 c4 c5 c6 + (c1 - l1) * (c1 - l1) ≤ M)

private theorem pair_mem_int {d : ℝ} {l u : ℤ} {c : ℝ}
    (hc : c ∈ ({(l : ℝ) / d, (u : ℝ) / d} : Set ℝ)) :
    ∃ k ∈ ([l, u] : List ℤ), c = (k : ℝ) / d := by
  rcases hc with rfl | rfl
  · exact ⟨l, by simp, rfl⟩
  · exact ⟨u, by simp, rfl⟩

private theorem deltaXI_cast (d : ℝ) (hd : d ≠ 0) (c1 c2 c3 c4 c5 c6 : ℤ) :
    deltaX (c1 / d) (c2 / d) (c3 / d) (c4 / d) (c5 / d) (c6 / d) =
      (deltaXI c1 c2 c3 c4 c5 c6 : ℝ) / d ^ 3 := by
  unfold deltaX deltaXI; push_cast; field_simp [hd]

private theorem deltaX4I_cast (d : ℝ) (hd : d ≠ 0) (c1 c2 c3 c4 c5 c6 : ℤ) :
    deltaX4 (c1 / d) (c2 / d) (c3 / d) (c4 / d) (c5 / d) (c6 / d) =
      (deltaX4I c1 c2 c3 c4 c5 c6 : ℝ) / d ^ 2 := by
  unfold deltaX4 deltaX4I; push_cast; field_simp [hd]

private theorem deltaX_ge_of_check64I {d : ℕ} (hd_pos : 0 < d)
    {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M : ℤ}
    (hn1 : 0 ≤ l1) (hn2 : 0 ≤ l2) (hn3 : 0 ≤ l3)
    (hn4 : 0 ≤ l4) (hn5 : 0 ≤ l5) (hn6 : 0 ≤ l6)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (l1 : ℝ) / d ≤ x1 ∧ x1 ≤ (u1 : ℝ) / d)
    (h2 : (l2 : ℝ) / d ≤ x2 ∧ x2 ≤ (u2 : ℝ) / d)
    (h3 : (l3 : ℝ) / d ≤ x3 ∧ x3 ≤ (u3 : ℝ) / d)
    (h4 : (l4 : ℝ) / d ≤ x4 ∧ x4 ≤ (u4 : ℝ) / d)
    (h5 : (l5 : ℝ) / d ≤ x5 ∧ x5 ≤ (u5 : ℝ) / d)
    (h6 : (l6 : ℝ) / d ≤ x6 ∧ x6 ≤ (u6 : ℝ) / d)
    (hchk : check64I deltaXI M l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 = true) :
    (M : ℝ) / (d : ℝ) ^ 3 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  refine deltaX_ge_of_64corners
    (div_nonneg (Int.cast_nonneg hn1) hd.le)
    (div_nonneg (Int.cast_nonneg hn2) hd.le)
    (div_nonneg (Int.cast_nonneg hn3) hd.le)
    (div_nonneg (Int.cast_nonneg hn4) hd.le)
    (div_nonneg (Int.cast_nonneg hn5) hd.le)
    (div_nonneg (Int.cast_nonneg hn6) hd.le)
    h1 h2 h3 h4 h5 h6 ?_
  intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
  obtain ⟨k1, hk1, rfl⟩ := pair_mem_int hc1
  obtain ⟨k2, hk2, rfl⟩ := pair_mem_int hc2
  obtain ⟨k3, hk3, rfl⟩ := pair_mem_int hc3
  obtain ⟨k4, hk4, rfl⟩ := pair_mem_int hc4
  obtain ⟨k5, hk5, rfl⟩ := pair_mem_int hc5
  obtain ⟨k6, hk6, rfl⟩ := pair_mem_int hc6
  simp only [check64I, List.all_eq_true, decide_eq_true_eq] at hchk
  rw [deltaXI_cast d hd.ne']
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hchk k1 hk1 k2 hk2 k3 hk3 k4 hk4 k5 hk5 k6
    hk6))
    (pow_nonneg hd.le 3)

private theorem deltaX4_ge_of_check64I {d : ℕ} (hd_pos : 0 < d)
    {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M : ℤ}
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (l1 : ℝ) / d ≤ x1 ∧ x1 ≤ (u1 : ℝ) / d)
    (h2 : (l2 : ℝ) / d ≤ x2 ∧ x2 ≤ (u2 : ℝ) / d)
    (h3 : (l3 : ℝ) / d ≤ x3 ∧ x3 ≤ (u3 : ℝ) / d)
    (h4 : (l4 : ℝ) / d ≤ x4 ∧ x4 ≤ (u4 : ℝ) / d)
    (h5 : (l5 : ℝ) / d ≤ x5 ∧ x5 ≤ (u5 : ℝ) / d)
    (h6 : (l6 : ℝ) / d ≤ x6 ∧ x6 ≤ (u6 : ℝ) / d)
    (hchk : check64I deltaX4I M l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 = true) :
    (M : ℝ) / (d : ℝ) ^ 2 ≤ deltaX4 x1 x2 x3 x4 x5 x6 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  refine deltaX4_ge_of_64corners h1 h2 h3 h4 h5 h6 ?_
  intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
  obtain ⟨k1, hk1, rfl⟩ := pair_mem_int hc1
  obtain ⟨k2, hk2, rfl⟩ := pair_mem_int hc2
  obtain ⟨k3, hk3, rfl⟩ := pair_mem_int hc3
  obtain ⟨k4, hk4, rfl⟩ := pair_mem_int hc4
  obtain ⟨k5, hk5, rfl⟩ := pair_mem_int hc5
  obtain ⟨k6, hk6, rfl⟩ := pair_mem_int hc6
  simp only [check64I, List.all_eq_true, decide_eq_true_eq] at hchk
  rw [deltaX4I_cast d hd.ne']
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hchk k1 hk1 k2 hk2 k3 hk3 k4 hk4 k5 hk5 k6
    hk6))
    (pow_nonneg hd.le 2)

private theorem deltaX4_le_of_check64I {d : ℕ} (hd_pos : 0 < d)
    {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M : ℤ}
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (l1 : ℝ) / d ≤ x1 ∧ x1 ≤ (u1 : ℝ) / d)
    (h2 : (l2 : ℝ) / d ≤ x2 ∧ x2 ≤ (u2 : ℝ) / d)
    (h3 : (l3 : ℝ) / d ≤ x3 ∧ x3 ≤ (u3 : ℝ) / d)
    (h4 : (l4 : ℝ) / d ≤ x4 ∧ x4 ≤ (u4 : ℝ) / d)
    (h5 : (l5 : ℝ) / d ≤ x5 ∧ x5 ≤ (u5 : ℝ) / d)
    (h6 : (l6 : ℝ) / d ≤ x6 ∧ x6 ≤ (u6 : ℝ) / d)
    (hchk : check64UpperI l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M = true) :
    deltaX4 x1 x2 x3 x4 x5 x6 ≤ (M : ℝ) / (d : ℝ) ^ 2 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  refine deltaX4_le_of_64corners h1 h2 h3 h4 h5 h6 ?_
  intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
  obtain ⟨k1, hk1, rfl⟩ := pair_mem_int hc1
  obtain ⟨k2, hk2, rfl⟩ := pair_mem_int hc2
  obtain ⟨k3, hk3, rfl⟩ := pair_mem_int hc3
  obtain ⟨k4, hk4, rfl⟩ := pair_mem_int hc4
  obtain ⟨k5, hk5, rfl⟩ := pair_mem_int hc5
  obtain ⟨k6, hk6, rfl⟩ := pair_mem_int hc6
  simp only [check64UpperI, List.all_eq_true, decide_eq_true_eq] at hchk
  rw [deltaX4I_cast d hd.ne']
  have hsq : ((k1 : ℝ) / d - (l1 : ℝ) / d) * ((k1 : ℝ) / d - (l1 : ℝ) / d) =
      (((k1 - l1) * (k1 - l1) : ℤ) : ℝ) / (d : ℝ) ^ 2 := by
    push_cast; field_simp [hd.ne']
  rw [hsq, ← add_div]
  have hle : (deltaX4I k1 k2 k3 k4 k5 k6 : ℝ) + (((k1 - l1) * (k1 - l1) : ℤ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hchk k1 hk1 k2 hk2 k3 hk3 k4 hk4 k5 hk5 k6 hk6
  exact div_le_div_of_nonneg_right hle (pow_nonneg hd.le 2)

/-- On `RM3b` (`[2.4635, 2.6508] × [2, 2.46352] × [2.4635, 2.828427125] × [2, 2.46352]³`):
`169 < deltaXY x` and `dihRatio k x < 1` for ALL `k : Fin 6`! -/
theorem rm3b_delta_and_dih (x : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 246352 / 100000)
    (h2 : (24635 / 10000 : ℝ) ≤ x 2 ∧ x 2 ≤ 2828427125 / 1000000000)
    (h3 : (2 : ℝ) ≤ x 3 ∧ x 3 ≤ 246352 / 100000)
    (h4 : (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) :
    169 < deltaXY x ∧ ∀ k : Fin 6, dihRatio k x < 1 := by
  have hx0 : ((606 : ℤ) : ℝ) / (100 : ℕ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ ((703 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h0.1 h0.2 (by norm_num) (by norm_num)
  have hx1 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h1.1 h1.2 (by norm_num) (by norm_num)
  have hx2 : ((606 : ℤ) : ℝ) / (100 : ℕ) ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ ((801 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h2.1 h2.2 (by norm_num) (by norm_num)
  have hx3 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h3.1 h3.2 (by norm_num) (by norm_num)
  have hx4 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h4.1 h4.2 (by norm_num) (by norm_num)
  have hx5 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h5.1 h5.2 (by norm_num) (by norm_num)
  have hD : (170 : ℝ) ≤ deltaXY x := by
    have hD' := deltaX_ge_of_check64I (d := 100) (M := 170000000) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hx0 hx1 hx2 hx3 hx4 hx5 (by decide +kernel)
    unfold deltaXY
    linarith [show ((170000000 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ^ 3 = 170 by norm_num]
  refine ⟨by linarith, fun k => ?_⟩
  have hsd : (13 : ℝ) < Real.sqrt (deltaXY x) := by
    rw [show (13 : ℝ) = Real.sqrt 169 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hpos : ∀ i : Fin 6, (2 : ℝ) ≤ x i := fun i => by
    match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith
  have hden : (52 : ℝ) < x (restDihPerm k.val 0) * (2 * Real.sqrt (deltaXY x)) := by
    have := hpos (restDihPerm k.val 0)
    have hmul : (2 : ℝ) * (2 * 13) < x (restDihPerm k.val 0) * (2 * Real.sqrt (deltaXY x)) :=
      mul_lt_mul' this (by linarith) (by norm_num) (by linarith)
    linarith
  have hdx : (-40 : ℝ) ≤ deltaX4 (x (restDihPerm k.val 0) * x (restDihPerm k.val 0))
      (x (restDihPerm k.val 1) * x (restDihPerm k.val 1)) (x (restDihPerm k.val 2) * x (restDihPerm
        k.val 2))
      (x (restDihPerm k.val 3) * x (restDihPerm k.val 3)) (x (restDihPerm k.val 4) * x (restDihPerm
        k.val 4))
      (x (restDihPerm k.val 5) * x (restDihPerm k.val 5)) := by
    have hM : (-40 : ℝ) ≤ ((-400000 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ^ 2 := by norm_num
    match k with
    | 0 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx0 hx1
      hx2 hx3 hx4 hx5 (by decide +kernel))
    | 1 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx1 hx2
      hx0 hx4 hx5 hx3 (by decide +kernel))
    | 2 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx2 hx0
      hx1 hx5 hx3 hx4 (by decide +kernel))
    | 3 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx3 hx2
      hx4 hx0 hx5 hx1 (by decide +kernel))
    | 4 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx4 hx0
      hx5 hx1 hx3 hx2 (by decide +kernel))
    | 5 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx5 hx0
      hx4 hx2 hx3 hx1 (by decide +kernel))
  unfold dihRatio
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

/-- On `RM5` (`[2.4635, 2.6508] × [2, 2.52] × [2, 2.46352] × [2.6508, 2.828427125] × [2,
2.46352]²`):
`50 < deltaXY x`, `-1 < dihRatio k x` for `k ∈ {0, 3}`, and `dihRatio k x < 1` for `k ∈ {1, 2, 4,
5}`! -/
theorem rm5_delta_and_dih (x : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 63 / 25)
    (h2 : (2 : ℝ) ≤ x 2 ∧ x 2 ≤ 246352 / 100000)
    (h3 : (6627 / 2500 : ℝ) ≤ x 3 ∧ x 3 ≤ 2828427125 / 1000000000)
    (h4 : (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) :
    50 < deltaXY x ∧
    ∀ k : Fin 6, if vec6 true false false true false false k then -1 < dihRatio k x else dihRatio k
      x < 1 := by
  have hx0 : ((6068 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ ((7027 : ℤ) : ℝ) / (1000 : ℕ)
    :=
    sq_mem_q (by norm_num) h0.1 h0.2 (by norm_num) (by norm_num)
  have hx1 : ((4000 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ ((6351 : ℤ) : ℝ) / (1000 : ℕ)
    :=
    sq_mem_q (by norm_num) h1.1 h1.2 (by norm_num) (by norm_num)
  have hx2 : ((4000 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ ((6069 : ℤ) : ℝ) / (1000 : ℕ)
    :=
    sq_mem_q (by norm_num) h2.1 h2.2 (by norm_num) (by norm_num)
  have hx3 : ((7026 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ ((8001 : ℤ) : ℝ) / (1000 : ℕ)
    :=
    sq_mem_q (by norm_num) h3.1 h3.2 (by norm_num) (by norm_num)
  have hx4 : ((4000 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ ((6069 : ℤ) : ℝ) / (1000 : ℕ)
    :=
    sq_mem_q (by norm_num) h4.1 h4.2 (by norm_num) (by norm_num)
  have hx5 : ((4000 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ ((6069 : ℤ) : ℝ) / (1000 : ℕ)
    :=
    sq_mem_q (by norm_num) h5.1 h5.2 (by norm_num) (by norm_num)
  have hD54 : (54 : ℝ) ≤ deltaXY x := by
    have hD' := deltaX_ge_of_check64I (d := 1000) (M := 54000000000) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hx0 hx1 hx2 hx3 hx4 hx5 (by decide +kernel)
    unfold deltaXY
    linarith [show ((54000000000 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ^ 3 = 54 by norm_num]
  have hsd54 : (734 / 100 : ℝ) < Real.sqrt (deltaXY x) := by
    rw [show (734 / 100 : ℝ) = Real.sqrt (538756 / 10000) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hD54])
  refine ⟨by linarith only [hD54], fun k => ?_⟩
  fin_cases k
  · -- Bound the numerator by 30 and the denominator below by 35.
    simp only [vec6, ↓reduceIte]
    have hden : (35 : ℝ) < x 0 * (2 * Real.sqrt (deltaXY x)) := by
      have hmul : (24635 / 10000 : ℝ) * (2 * (734 / 100)) < x 0 * (2 * Real.sqrt (deltaXY x)) :=
        mul_lt_mul' h0.1 (by linarith only [hsd54]) (by norm_num) (by linarith only [h0.1])
      linarith only [hmul]
    have hdx : deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) ≤ 30
      := by
      have h := deltaX4_le_of_check64I (d := 1000) (M := 30000000) (by decide) hx0 hx1 hx2 hx3 hx4
        hx5 (by decide +kernel)
      linarith [show ((30000000 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ^ 2 = 30 by norm_num]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, lt_div_iff₀ (by linarith only [hden])]; linarith only [hden, hdx]
  · -- k = 1: dx4_1 > 0 => dihRatio 1 x < 0 < 1
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 1 * (2 * Real.sqrt (deltaXY x)) :=
      mul_pos (by linarith only [h1.1]) (by linarith only [hsd54])
    have hdx : (0 : ℝ) ≤ deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 *
      x 3) := by
      have h := deltaX4_ge_of_check64I (d := 1000) (M := 0) (by decide) hx1 hx2 hx0 hx4 hx5 hx3
        (by decide +kernel)
      simpa using h
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith only [hden, hdx]
  · -- k = 2: dx4_2 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 2 * (2 * Real.sqrt (deltaXY x)) :=
      mul_pos (by linarith only [h2.1]) (by linarith only [hsd54])
    have hdx : (0 : ℝ) ≤ deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 *
      x 4) := by
      have h := deltaX4_ge_of_check64I (d := 1000) (M := 0) (by decide) hx2 hx0 hx1 hx5 hx3 hx4
        (by decide +kernel)
      simpa using h
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith only [hden, hdx]
  · -- k = 3: 2 * 2.6508 * 7.34 = 38.91 > 38.8
    simp only [vec6, ↓reduceIte]
    have hden : (389 / 10 : ℝ) < x 3 * (2 * Real.sqrt (deltaXY x)) := by
      have hmul : (6627 / 2500 : ℝ) * (2 * (734 / 100)) < x 3 * (2 * Real.sqrt (deltaXY x)) :=
        mul_lt_mul' h3.1 (by linarith only [hsd54]) (by norm_num) (by linarith only [h3.1])
      linarith only [hmul]
    have hdx : deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) ≤ 388
      / 10 := by
      have h := deltaX4_le_of_check64I (d := 1000) (M := 38800000) (by decide) hx3 hx2 hx4 hx0 hx5
        hx1 (by decide +kernel)
      linarith [show ((38800000 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ^ 2 = 388 / 10 by norm_num]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, lt_div_iff₀ (by linarith only [hden])]; linarith only [hden, hdx]
  · -- k = 4: dx4_4 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 4 * (2 * Real.sqrt (deltaXY x)) :=
      mul_pos (by linarith only [h4.1]) (by linarith only [hsd54])
    have hdx : (0 : ℝ) ≤ deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 *
      x 2) := by
      have h := deltaX4_ge_of_check64I (d := 1000) (M := 0) (by decide) hx4 hx0 hx5 hx1 hx3 hx2
        (by decide +kernel)
      simpa using h
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith only [hden, hdx]
  · -- k = 5: dx4_5 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 5 * (2 * Real.sqrt (deltaXY x)) :=
      mul_pos (by linarith only [h5.1]) (by linarith only [hsd54])
    have hdx : (0 : ℝ) ≤ deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 *
      x 1) := by
      have h := deltaX4_ge_of_check64I (d := 1000) (M := 0) (by decide) hx5 hx0 hx4 hx2 hx3 hx1
        (by decide +kernel)
      simpa using h
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith only [hden, hdx]

private theorem fin6_m (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

private theorem box_shared_m {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let Y0 := ziInfA y0 box.w.w0; let Y1 := ziInfA y1 box.w.w1; let Y2 := ziInfA y2 box.w.w2
    let Y3 := ziInfA y3 box.w.w3; let Y4 := ziInfA y4 box.w.w4; let Y5 := ziInfA y5 box.w.w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    let S := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
    let y10 := siDblK (siDblK (siMul56K Y1 Y0))
    let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
    let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1))
    let y32 := siDblK (siDblK (siMul56K Y3 Y2))
    let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1))
    let y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
    let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1))
    let y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3))
    let y54 := siDblK (siDblK (siMul56K Y5 Y4))
    (∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i)) ∧
    (∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5)
      (boxMidV2 b i * boxMidV2 b i)) ∧
    (∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i)) ∧
    siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2
      +
      boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5) ∧
    (∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54)
      ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) := by
  dsimp only
  have hb := mkSBox56_ok hv
  have hy : ∀ i : Fin 6, siMem ((mkSBox56 b).c.get i) (boxMidV2 b i) := hb.c_mem
  have hY : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (ziInfA ((mkSBox56 b).c.get i) ((mkSBox56
    b).w.get i)) (ξ i) :=
    fun ξ hξ i => siMem_ziInfA (hb.c_mem i) (sBoxOk_delta_bound hb hξ i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hy 0
    · exact hy 1
    · exact hy 2
    · exact hy 3
    · exact hy 4
    · exact hy 5
  · intro i; rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_mul56K (hy 0) (hy 0)
    · exact siMem_mul56K (hy 1) (hy 1)
    · exact siMem_mul56K (hy 2) (hy 2)
    · exact siMem_mul56K (hy 3) (hy 3)
    · exact siMem_mul56K (hy 4) (hy 4)
    · exact siMem_mul56K (hy 5) (hy 5)
  · intro ξ hξ i; rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_mul56K (hY ξ hξ 0) (hY ξ hξ 0)
    · exact siMem_mul56K (hY ξ hξ 1) (hY ξ hξ 1)
    · exact siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 2)
    · exact siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 3)
    · exact siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 4)
    · exact siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 5)
  · exact siMem_addK (siMem_addK (siMem_addK (siMem_mul56K (hy 0) (hy 0)) (siMem_mul56K (hy 1) (hy
    1)))
      (siMem_mul56K (hy 2) (hy 2)))
      (siMem_addK (siMem_addK (siMem_mul56K (hy 3) (hy 3)) (siMem_mul56K (hy 4) (hy 4)))
        (siMem_mul56K (hy 5) (hy 5)))
      |> fun h => by
        rw [show boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2
          b 2 +
            boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5
              =
            ((boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b
              2) +
            (boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b
              5)) by ring]
        exact h
  · intro ξ hξ i j hji
    rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_m j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | (exfalso; omega)
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 1) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 3)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 3)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 4)))

theorem evalDeltaPosAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    AEncl b deltaXY (evalDeltaPosAJ (mkSBox56 b)) := by
  obtain ⟨hy, hx, hX, hS, hY⟩ := box_shared_m hv
  have hdx0 := mkDx0A_encl hv hy hx hX hS hY
  have hdx1 := mkDx1A_encl hv hy hx hX hS hY
  have hdx2 := mkDx2A_encl hv hy hx hX hS hY
  have hdx3 := mkDx3A_encl hv hy hx hX hS hY
  have hdx4 := mkDx4A_encl hv hy hx hX hS hY
  have hdx5 := mkDx5A_encl hv hy hx hX hS hY
  exact mkDeltaA_encl hv hy hx hX (fun i => by
    rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hdx0.v_mem | exact hdx1.v_mem | exact hdx2.v_mem |
        exact hdx3.v_mem | exact hdx4.v_mem | exact hdx5.v_mem) hY

/-- Interpret a residual certificate DAG as the real function it bounds. -/
noncomputable def MastersAnalyticSpec.target : MastersAnalyticSpec → (Fin 6 → ℝ) → ℝ
  | .rad2Gt2 => rhoSub8DeltaY
  | .deltaPos => deltaXY
  | .deriv axis cfg => restDerivTarget axis cfg
  | .gamma4 cfg => restGamma4Target cfg

private theorem checkMastersLeaf_sound {root cur : CBox6} (hsub : ∀ x, (tBox cur).mem x → (tBox
  root).mem x)
    (sp : MastersAnalyticSpec)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (leaf : RestTree) (hchk : checkMastersLeaf sp cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < sp.target x := by
  have hcheck_encl : ∀ {tags : Nat} {sqrts : List QR} {A : AJ},
      boxValidB cur.lo cur.hi = true → sp.eval tags sqrts (mkSBox56 cur) = some A →
      AEncl cur sp.target A := fun {tags} {sqrts} {A} hv he => by
    cases sp with
    | rad2Gt2 => cases he
    | deltaPos => cases he; exact evalDeltaPosAJ_encl hv
    | deriv axis cfg =>
      exact evalRestDerivAJ_encl hv axis cfg tags sqrts
        (fun x hx => hpos x (hsub x ((boxMemV2_iff_tBox cur x).mp hx)))
        (fun x hx => hdel x (hsub x ((boxMemV2_iff_tBox cur x).mp hx))) he
    | gamma4 cfg =>
      exact evalRestGamma4AJ_encl hv cfg tags sqrts
        (fun x hx => hpos x (hsub x ((boxMemV2_iff_tBox cur x).mp hx)))
        (fun x hx => hdel x (hsub x ((boxMemV2_iff_tBox cur x).mp hx))) he
  cases leaf with
  | k2t tags sqrts =>
    unfold checkMastersLeaf at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases he : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [he] at hchk; cases hchk
      | some A =>
        rw [he] at hchk
        exact fun x hx => sSlackOk56_pos (mkSBox56_ok hv) (hcheck_encl hv he).toSActiveEncl hchk x
          ((boxMemV2_iff_tBox cur x).mpr hx)
  | quad tags sqrts =>
    unfold checkMastersLeaf at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases he : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [he] at hchk; cases hchk
      | some A =>
        rw [he] at hchk
        exact fun x hx => sCheckQuadCert56_pos hv (hcheck_encl hv he).toSActiveEncl hchk x hx
  | dualChol tags sqrts lam =>
    unfold checkMastersLeaf at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases he : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [he] at hchk; cases hchk
      | some A =>
        rw [he] at hchk
        exact fun x hx => sCheckDualChol56_pos hv (hcheck_encl hv he).toSActiveEncl lam hchk x hx
  | _ => cases hchk

private theorem rhoSub8DeltaY_pos_of_rad2Gt2 {x : Fin 6 → ℝ}
    (hdel : 0 < deltaXY x) (hrad : yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) :
    0 < rhoSub8DeltaY x := by
  unfold yOfX rad2X at hrad; unfold deltaXY at hdel
  rw [gt_iff_lt, lt_div_iff₀ (by linarith)] at hrad
  unfold rhoSub8DeltaY rhoSub8Delta; linarith

private theorem qrVal_le_of_qrToQ_le {a b : QR} (h : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ)) :
    (qrVal a : ℝ) ≤ (qrVal b : ℝ) := by
  have h1 : qrToQ a ≤ qrToQ b := by exact_mod_cast h
  have h2 : a.le b = true := (qrVal_le a b).mpr (by simpa [qrVal, qrToQ_def] using h1)
  exact_mod_cast (qrVal_le a b).mp h2

private theorem restBoxDom_mono_m {b1 b2 : CBox6} (hdom : RestBoxDom b1)
    (hle : ∀ i : Fin 6, (qrToQ (b1.lo i) : ℝ) ≤ (qrToQ (b2.lo i) : ℝ)) :
    RestBoxDom b2 :=
  ⟨le_trans hdom.1 (qrVal_le_of_qrToQ_le (hle 0)),
   fun i => le_trans (hdom.2 i) (qrVal_le_of_qrToQ_le (hle i))⟩

theorem checkMastersTree_sound (specs : List MastersAnalyticSpec) (root : CBox6)
    (hrad_mem : .rad2Gt2 ∈ specs)
    (_hbdom : RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (tree : RestTree) :
    ∀ cur, (∀ x, (tBox cur).mem x → (tBox root).mem x) → RestBoxDom cur →
      checkMastersTree specs cur tree = true →
      ∀ x, (tBox cur).mem x → RestCornerDom x → ∃ sp ∈ specs, 0 < sp.target x := by
  induction tree with
  | k2t tags sqrts =>
    intro cur hsub _ hchk x hx _; unfold checkMastersTree at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; have hm := List.mem_of_getElem? h0
      exact ⟨sp, hm, checkMastersLeaf_sound hsub sp hpos hdel _ hchk x hx⟩
  | quad tags sqrts =>
    intro cur hsub _ hchk x hx _; unfold checkMastersTree at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; have hm := List.mem_of_getElem? h0
      exact ⟨sp, hm, checkMastersLeaf_sound hsub sp hpos hdel _ hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro cur hsub _ hchk x hx _; unfold checkMastersTree at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; have hm := List.mem_of_getElem? h0
      exact ⟨sp, hm, checkMastersLeaf_sound hsub sp hpos hdel _ hchk x hx⟩
  | corner cg =>
    intro cur hsub hbd hchk x hx hcdom
    cases cg with
    | rad2Gt2 =>
      unfold checkMastersTree at hchk; rw [Bool.and_eq_true] at hchk
      have hrad := checkCornerGuardB_sound .rad2Gt2 cur x hcdom hbd hx hchk.2
      exact ⟨.rad2Gt2, hrad_mem, rhoSub8DeltaY_pos_of_rad2Gt2 (hdel x (hsub x hx)) hrad⟩
    | _ => cases hchk
  | disj idx leaf =>
    intro cur hsub _ hchk x hx _; unfold checkMastersTree at hchk
    cases hi : specs[idx]? with
    | none => rw [hi] at hchk; cases hchk
    | some sp =>
      rw [hi] at hchk; have hm := List.mem_of_getElem? hi
      exact ⟨sp, hm, checkMastersLeaf_sound hsub sp hpos hdel _ hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro cur hsub hbd hchk x hx hcdom; unfold checkMastersTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hc, hl⟩, hr⟩ := hchk
    have hlo_c : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp hc.1
    have hhi_c : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp hc.2
    have hlo : ∀ b : CBox6, ∀ j : Fin 6, (((tBox b).lo j).toQ : ℝ) = (qrToQ (b.lo j) : ℝ) := fun b j
      => by simp [tBox, qrToQ_def]
    have hhi : ∀ b : CBox6, ∀ j : Fin 6, (((tBox b).hi j).toQ : ℝ) = (qrToQ (b.hi j) : ℝ) := fun b j
      => by simp [tBox, qrToQ_def]
    have hLsub : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox cur).mem y := fun y hy i => by
      rw [hlo, hhi]
      have hyi := hy i
      change (((tBox (boxSplitLeft cur dim cut)).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox (boxSplitLeft cur
        dim cut)).hi i).toQ : ℝ) at hyi
      rw [hlo, hhi] at hyi
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitLeft, ↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hhi_c⟩
      · simp only [boxSplitLeft, hi, ↓reduceIte] at hyi; exact hyi
    have hRsub : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox cur).mem y := fun y hy i =>
      by
      rw [hlo, hhi]
      have hyi := hy i
      change (((tBox (boxSplitRight cur dim cut)).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox (boxSplitRight
        cur dim cut)).hi i).toQ : ℝ) at hyi
      rw [hlo, hhi] at hyi
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitRight, ↓reduceIte] at hyi; exact ⟨le_trans hlo_c hyi.1, hyi.2⟩
      · simp only [boxSplitRight, hi, ↓reduceIte] at hyi; exact hyi
    rcases le_total (x dim) (qrToQ cut : ℝ) with hle | hge
    · refine ihl _ (fun y hy => hsub y (hLsub y hy)) (restBoxDom_mono_m hbd (fun i => by simp
      [boxSplitLeft])) hl x (fun i => ?_) hcdom
      rw [hlo, hhi]
      have hxi := hx i
      change (((tBox cur).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox cur).hi i).toQ : ℝ) at hxi; rw [hlo, hhi]
        at hxi
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitLeft, ↓reduceIte]; exact ⟨hxi.1, hle⟩
      · simp only [boxSplitLeft, hi, ↓reduceIte]; exact hxi
    · refine ihr _ (fun y hy => hsub y (hRsub y hy)) (restBoxDom_mono_m hbd (fun i => by
        by_cases hi : i = dim
        · subst hi; simp only [boxSplitRight, ↓reduceIte]; exact hlo_c
        · simp only [boxSplitRight, hi, ↓reduceIte]; exact le_rfl)) hr x (fun i => ?_) hcdom
      rw [hlo, hhi]
      have hxi := hx i
      change (((tBox cur).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox cur).hi i).toQ : ℝ) at hxi; rw [hlo, hhi]
        at hxi
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitRight, ↓reduceIte]; exact ⟨hge, hxi.2⟩
      · simp only [boxSplitRight, hi, ↓reduceIte]; exact hxi
  | _ => intro _ _ _ hchk; cases hchk

/-- Equivalence lemma: `schlafliTarget axis lmMask x = restDerivTarget axis ⟨⟨1,1⟩, lmMask, ⟨0,0⟩,
⟨0,0⟩, false⟩ x`. -/
theorem schlafliTarget_eq_restDerivTarget (axis : Fin 6) (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) :
    schlafliTarget axis lmMask x = restDerivTarget axis ⟨⟨1, 1⟩, lmMask, ⟨0, 0⟩, ⟨0, 0⟩, false⟩ x :=
      by
  let c : Fin 6 → ℝ := fun k => -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1
    / Real.pi)
  have hg : (qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 := by rw [qrToQ_def]; norm_num
  have hb : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by rw [qrToQ_def]; norm_num
  have hc : ∀ k : Fin 6, restDerivCoef ⟨⟨1, 1⟩, lmMask, ⟨0, 0⟩, ⟨0, 0⟩, false⟩ k x = c k := fun k =>
    by
    unfold restDerivCoef; rw [hg, hb]; dsimp only [c]
    simp only [add_zero, ite_self]
    by_cases hlm : lmMask k = true <;> simp [hlm] <;> ring
  have hc_def : ∀ k : Fin 6, -(1 / 2 : ℝ) * (if lmMask k = true then gchi0R + x k * gchi1R else 4 *
    mm1 / Real.pi) = c k :=
    fun _ => rfl
  have hup : ∀ a b d : ℝ, upsX a b d = -a*a - b*b - d*d + 2*a*b + 2*a*d + 2*b*d := fun _ _ _ => by
    unfold upsX; ring
  unfold schlafliTarget restDerivTarget
  simp only [hc, hc_def, hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
  rcases fin6_m axis with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [schlafliAxisTable, fin6Of, Fin.val_zero, Fin.val_one, Fin.val_two];
     simp only [show ((3 : Fin 6) : Nat) = 3 from rfl, show ((4 : Fin 6) : Nat) = 4 from rfl,
       show ((5 : Fin 6) : Nat) = 5 from rfl,
       show (⟨0 % 6, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1 % 6, by omega⟩ : Fin 6) = 1 from rfl,
       show (⟨2 % 6, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3 % 6, by omega⟩ : Fin 6) = 3 from rfl,
       show (⟨4 % 6, by omega⟩ : Fin 6) = 4 from rfl,
       show (⟨5 % 6, by omega⟩ : Fin 6) = 5 from rfl, hup];
     split_ifs <;> ring)

/-- Equivalence lemma: `gamma4DivTarget 2 (-57/10000) x = restGamma4F ⟨⟨1,1⟩, lmMask, ⟨0,0⟩,
⟨-57,9999⟩, false⟩ x`. -/
theorem gamma4DivTarget_eq_restGamma4F (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) :
    gamma4DivTarget 2 (-57 / 10000 : ℝ) x = restGamma4F ⟨⟨1, 1⟩, lmMask, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩
      x := by
  unfold gamma4DivTarget restGamma4F
  rw [show (qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 by rw [qrToQ_def]; norm_num,
      show (qrToQ ⟨0, 0⟩ : ℝ) = 0 by rw [qrToQ_def]; norm_num,
      show (qrToQ ⟨-57, 9999⟩ : ℝ) = -57 / 10000 by rw [qrToQ_def]; norm_num]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
  ring

end Kepler.Nli.Masters

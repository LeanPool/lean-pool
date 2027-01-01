/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-!
# Deterministic estimates for reduced strip costs

The norm and the supporting form are compared in the planar slope chart.
The same coercive estimate applies to both orders of traversal.
-/

public section

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPLattice

private theorem reg_pt2_add (a x b y : ℝ) :
    pt2 (a + b) (x + y) = pt2 a x + pt2 b y := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i
    rfl

private theorem reg_pt2_smul (c a x : ℝ) : pt2 (c * a) (c * x) = c • pt2 a x := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> rfl

private theorem reg_point_sub_vtx (a a' x y : ℤ) :
    point (vtx a' y) - point (vtx a x) = pt2 ((a' : ℝ) - a) ((y : ℝ) - x) := by
  rw [← point_sub]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact Int.cast_sub _ _
  · ext i
    fin_cases i
    exact Int.cast_sub _ _

private theorem reg_norm_pt2_upper (a x : ℝ) : ‖pt2 a x‖ ≤ |a| + |x| := by
  have hsq : ‖pt2 a x‖ ^ 2 = a ^ 2 + x ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [pt2, Real.norm_eq_abs, sq_abs]
  rw [← sq_abs a, ← sq_abs x] at hsq
  have h := mul_nonneg (abs_nonneg a) (abs_nonneg x)
  nlinarith only [hsq, h, norm_nonneg (pt2 a x), abs_nonneg a, abs_nonneg x]

theorem reg_vtx_norm_sub_le (a a' x y : ℤ) :
    ‖point (vtx a' y) - point (vtx a x)‖ ≤ |(a' : ℝ) - a| + |(y : ℝ) - x| := by
  rw [reg_point_sub_vtx]
  exact reg_norm_pt2_upper _ _

theorem regLinear_vtx (μ : PtNorm 1) (t b : ℝ) (a a' x y : ℤ) :
    regLinear μ t b (vtx a x) (vtx a' y) =
      (slopeCost μ t - b * t) * ((a' : ℝ) - a) + b * ((y : ℝ) - x) := by
  simp only [regLinear, scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, vtx, Int.cast_sub]
  ring

private theorem reg_support_pt2_pos (μ : PtNorm 1) (t b : ℝ)
    (hb : ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u)
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (slopeCost μ t - b * t) * a + b * x ≤ μ.val (pt2 a x) := by
  have h := mul_le_mul_of_nonneg_left (hb (x / a)) ha.le
  have hp : pt2 a x = a • pt2 1 (x / a) := by
    rw [← reg_pt2_smul, mul_one, show a * (x / a) = x by field_simp]
  rw [hp, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha]
  change _ ≤ a * slopeCost μ (x / a)
  calc
    _ = a * (slopeCost μ t + b * (x / a - t)) := by field_simp; ring
    _ ≤ _ := h

/-- An affine support of the slope chart gives a support of the planar norm. -/
theorem regLinear_le_timeConstant (μ : PtNorm 1) (t b : ℝ)
    (hb : ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u)
    (a a' x y : ℤ) :
    regLinear μ t b (vtx a x) (vtx a' y) ≤ μ.val (point (vtx a' y) - point (vtx a x)) := by
  rw [regLinear_vtx, reg_point_sub_vtx]
  generalize (a' : ℝ) - a = d
  generalize (y : ℝ) - x = z
  let r := |d| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hdr : 0 < d + r := by dsimp [r]; linarith only [neg_le_abs d]
  have h := reg_support_pt2_pos μ t b hb hdr (z + r * t)
  rw [reg_pt2_add] at h
  have hnorm := map_add_le_add μ.val (pt2 d z) (pt2 r (r * t))
  have hray : μ.val (pt2 r (r * t)) = r * slopeCost μ t := by
    rw [show pt2 r (r * t) = r • pt2 1 t by rw [← reg_pt2_smul, mul_one],
      map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr]
    rfl
  rw [hray] at hnorm
  linarith only [h, hnorm]

/-- The subtracted linear cost, in forward order even for backward traversal. -/
@[expose] noncomputable def regForwardCharge (μ : PtNorm 1) (t b : ℝ)
    (a a' x y : ℤ) : ℝ :=
  if a ≤ a' then regLinear μ t b (vtx a x) (vtx a' y)
    else regLinear μ t b (vtx a' y) (vtx a x)

theorem regForwardCharge_abs_le (μ : PtNorm 1) (t b : ℝ) (a a' x y : ℤ) :
    |regForwardCharge μ t b a a' x y| ≤
      |slopeCost μ t - b * t| * |(a' : ℝ) - a| + |b| * |(y : ℝ) - x| := by
  have h (c d : ℝ) :
      |(slopeCost μ t - b * t) * c + b * d| ≤
        |slopeCost μ t - b * t| * |c| + |b| * |d| := by
    simpa only [abs_mul] using abs_add_le ((slopeCost μ t - b * t) * c) (b * d)
  by_cases ha : a ≤ a'
  · rw [regForwardCharge, ite_eq_left ha, regLinear_vtx]
    exact h _ _
  · rw [regForwardCharge, ite_eq_right ha, regLinear_vtx, abs_sub_comm (a' : ℝ) a,
      abs_sub_comm (y : ℝ) x]
    exact h _ _

theorem reg_timeConstant_sub_charge_ge (μ : PtNorm 1) (t b κ : ℝ)
    (hb : |b| ≤ μ.val (pt2 0 1) - κ) (a a' x y : ℤ) :
    κ * |(y : ℝ) - x| -
      (μ.val (pt2 1 0) + |slopeCost μ t - b * t|) * |(a' : ℝ) - a| ≤
        μ.val (point (vtx a' y) - point (vtx a x)) - regForwardCharge μ t b a a' x y := by
  let d : ℝ := (a' : ℝ) - a
  let z : ℝ := (y : ℝ) - x
  have hs : pt2 0 z = pt2 d z + pt2 (-d) 0 := by
    rw [← reg_pt2_add, add_neg_cancel, add_zero]
  have h := map_add_le_add μ.val (pt2 d z) (pt2 (-d) 0)
  rw [← hs] at h
  rw [show pt2 0 z = z • pt2 0 1 by rw [← reg_pt2_smul, mul_zero, mul_one],
    show pt2 (-d) 0 = (-d) • pt2 1 0 by rw [← reg_pt2_smul, mul_one, mul_zero],
    map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at h
  have hc := (le_abs_self (regForwardCharge μ t b a a' x y)).trans
    (regForwardCharge_abs_le μ t b a a' x y)
  rw [reg_point_sub_vtx]
  change κ * |z| - _ ≤ μ.val (pt2 d z) - _
  change _ ≤ |slopeCost μ t - b * t| * |d| + |b| * |z| at hc
  nlinarith only [h, hc, mul_le_mul_of_nonneg_right hb (abs_nonneg z)]

theorem reg_strip_width_ge_two {a a' : ℤ} (ha : 2 ≤ |a' - a|) :
    min a a' + 2 ≤ max a a' := by
  rcases le_total a a' with h | h
  · rw [min_eq_left h, max_eq_right h]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha
    omega
  · rw [min_eq_right h, max_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at ha
    omega

theorem reg_vtx_mem_strip_left (a a' x : ℤ) : InStrip (min a a') (max a a') (vtx a x) :=
  ⟨min_le_left _ _, le_max_left _ _⟩

theorem reg_vtx_mem_strip_right (a a' y : ℤ) : InStrip (min a a') (max a a') (vtx a' y) :=
  ⟨min_le_right _ _, le_max_right _ _⟩

theorem regStripCost_eq_coe (μ : PtNorm 1) (t b : ℝ) {a a' : ℤ}
    (ha : 2 ≤ |a' - a|) (x y : ℤ) (ω : Config 1) :
    regStripCost μ t b a a' x y ω =
      (((stripTime (min a a') (max a a') ω (vtx a x) (vtx a' y)).toReal -
        regForwardCharge μ t b a a' x y : ℝ) : EReal) := by
  have h := stripTime_lt_top (reg_strip_width_ge_two ha) ω
    (reg_vtx_mem_strip_left a a' x) (reg_vtx_mem_strip_right a a' y)
  have hc := EReal.coe_toReal
    (x := (stripTime (min a a') (max a a') ω (vtx a x) (vtx a' y) : EReal)) (by simpa using h.ne)
    (by simp)
  rw [EReal.toReal_coe_ennreal] at hc
  rw [EReal.coe_sub, hc]
  by_cases hh : a ≤ a'
  · simp only [regStripCost, regForwardCharge, ite_eq_left hh]
  · simp only [regStripCost, regForwardCharge, ite_eq_right hh]

theorem reg_free_le_strip_real {a a' : ℤ} (ha : 2 ≤ |a' - a|) (x y : ℤ) (ω : Config 1) :
    (passageTime ω (vtx a x) (vtx a' y) : ℝ) ≤
      (stripTime (min a a') (max a a') ω (vtx a x) (vtx a' y)).toReal := by
  have h := stripTime_lt_top (reg_strip_width_ge_two ha) ω
    (reg_vtx_mem_strip_left a a' x) (reg_vtx_mem_strip_right a a' y)
  simpa only [ENNReal.coe_toReal] using
    ENNReal.toReal_mono h.ne (passageTime_le_stripTime _ _ ω _ _)

end FPPLattice

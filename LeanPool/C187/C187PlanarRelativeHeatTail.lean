/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoPositiveTime
public import Mathlib.Tactic

/-! Widening the exact planar Gaussian controls the positive-time spatial tail. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace C187.PassB

theorem relativeHeat_eq_double_time (u : KatoPlane) {s : ℝ} (hs : 0 < s) :
    relativeHeat s u =
      ENNReal.ofReal (2 * Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (8 * s))) *
        relativeHeat (2 * s) u := by
  unfold relativeHeat
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  have hfactor : (4 * Real.pi * s)⁻¹ = 2 * (4 * Real.pi * (2 * s))⁻¹ := by
    field_simp
  have hexp : Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (4 * s)) =
      Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (8 * s)) *
        Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (4 * (2 * s))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp; ring
  rw [hfactor, hexp]
  ring

private theorem sq_norm_planar_le_sumSq (u : KatoPlane) :
    ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖u.1‖ ‖u.2‖ with h | h
  · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The exact wide Gaussian controls the planar tail on any bounded time range. -/
theorem relativeHeat_tail_le_double_time {s T R : ℝ} (hs : 0 < s) (hsT : s ≤ T)
    (hR : 0 ≤ R) {u : KatoPlane} (hu : R ≤ ‖u‖) :
    relativeHeat s u ≤ ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / (8 * T))) *
      relativeHeat (2 * s) u := by
  rw [relativeHeat_eq_double_time u hs]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hratio : R ^ 2 / (8 * T) ≤ (u.1 ^ 2 + u.2 ^ 2) / (8 * s) := by
    calc
      _ ≤ R ^ 2 / (8 * s) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hsT (by norm_num))
      _ ≤ _ := div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ hR hu 2).trans (sq_norm_planar_le_sumSq u)) (by positivity)
  simpa only [neg_div] using neg_le_neg hratio

/-- Outside the same planar ball, the original heat row has an explicit
Gaussian tail factor times the absolute average under the doubled-time row. -/
theorem setLIntegral_relativeHeat_tail_le {v : KatoPlane → ℝ}
    {s T R : ℝ} (hs : 0 < s) (hsT : s ≤ T) (hR : 0 ≤ R) (a : KatoPlane) :
    (∫⁻ y in (closedBall a R)ᶜ, relativeHeat s (a - y) * ENNReal.ofReal |v y|) ≤
      ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / (8 * T))) * pairHeatAverage v (2 * s) a := by
  let c := ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / (8 * T)))
  let f (y : KatoPlane) := relativeHeat (2 * s) (a - y) * ENNReal.ofReal |v y|
  calc
    _ ≤ ∫⁻ y in (closedBall a R)ᶜ, c * f y := by
      apply setLIntegral_mono' measurableSet_closedBall.compl
      intro y hy
      have hr : R ≤ ‖a - y‖ := by
        have hlt : R < dist y a := lt_of_not_ge (fun h => hy (mem_closedBall.mpr h))
        exact hlt.le.trans_eq (by rw [dist_comm, dist_eq_norm])
      rw [show c * f y = (c * relativeHeat (2 * s) (a - y)) * ENNReal.ofReal |v y| by
        simp only [f, mul_assoc]]
      exact mul_le_mul_left (relativeHeat_tail_le_double_time hs hsT hR hr) _
    _ ≤ ∫⁻ y, c * f y := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' c f ENNReal.ofReal_ne_top

end C187.PassB

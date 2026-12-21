/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Probability.Distributions.Gaussian.Real
import LeanPool.KPZDirectedLandscape.Brownian.Extension.ProjectiveLimit

/-! The coordinate Brownian law and its fourth increment moment. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

private theorem wiener_exists_coordinate_law :
    ∃ P : ProbabilityMeasure (ℝ≥0 → ℝ),
      IsPreBrownianReal (fun t x => x t) (P : Measure (ℝ≥0 → ℝ)) := by
  obtain ⟨P, hP, _⟩ := existsUnique_projective_limit_probability_measure (E := fun _ : ℝ≥0 => ℝ)
    BrownianReal.projectiveFamily BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  refine ⟨P, ⟨fun I => ⟨?_, hP I⟩⟩⟩
  exact (Measurable.of_eval fun i : I => measurable_pi_apply (i : ℝ≥0)).aemeasurable

private def wienerFourthPower (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|x| ^ 4)

private theorem measurable_wienerFourthPower : Measurable wienerFourthPower := by
  unfold wienerFourthPower
  fun_prop

private theorem wiener_standard_fourth_moment_lt_top :
    (∫⁻ x, wienerFourthPower x ∂gaussianReal 0 1) < ∞ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (p := 4) (by norm_num) (by simp) (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
  have hp (x : ℝ) : wienerFourthPower x = ‖id x‖ₑ ^ (4 : ℝ≥0∞).toReal := by
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    rw [wienerFourthPower, ENNReal.ofReal_pow (abs_nonneg x), ← Real.norm_eq_abs, ofReal_norm]
    rfl
  simpa only [← hp] using h

private theorem wiener_gaussian_fourth_moment (v : ℝ≥0) :
    (∫⁻ x, wienerFourthPower x ∂gaussianReal 0 v) =
      ENNReal.ofReal ((v : ℝ) ^ 2) * (∫⁻ x, wienerFourthPower x ∂gaussianReal 0 1) := by
  by_cases hv : v = 0
  · simp [hv, gaussianReal_zero_var, lintegral_dirac, wienerFourthPower]
  let c := Real.sqrt (v : ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = (v : ℝ) := Real.sq_sqrt v.property
  have hvar : (NNReal.mk (c ^ 2) (sq_nonneg c)) = v := NNReal.eq hc2
  have hlaw : HasLaw (fun x : ℝ => c * x) (gaussianReal 0 v) (gaussianReal 0 1) :=
    ⟨(measurable_const.mul measurable_id).aemeasurable, by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one, hvar]⟩
  have hscale (x : ℝ) :
      wienerFourthPower (c * x) = ENNReal.ofReal ((v : ℝ) ^ 2) * wienerFourthPower x := by
    have hc4 : c ^ 4 = (v : ℝ) ^ 2 := by rw [← hc2]; ring
    simp only [wienerFourthPower, abs_mul, abs_of_nonneg hc, mul_pow, hc4,
      ENNReal.ofReal_mul (sq_nonneg (v : ℝ))]
  rw [← hlaw.lintegral_comp measurable_wienerFourthPower.aemeasurable]
  simp_rw [hscale]
  exact lintegral_const_mul _ measurable_wienerFourthPower

private theorem wiener_exists_fourth_increment_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) :
    ∃ A : ℝ≥0, ∀ s t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal (|X t ω - X s ω| ^ 4) ∂P) ≤
        ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2) := by
  let M := ∫⁻ x, wienerFourthPower x ∂gaussianReal 0 1
  refine ⟨M.toNNReal, fun s t => le_of_eq ?_⟩
  change (∫⁻ ω, wienerFourthPower (X t ω - X s ω) ∂P) = _
  have hincrement := (hX.hasLaw_sub t s).lintegral_comp measurable_wienerFourthPower.aemeasurable
  rw [Pi.sub_def] at hincrement
  rw [hincrement, wiener_gaussian_fourth_moment]
  change ENNReal.ofReal ((dist (t : ℝ) (s : ℝ)) ^ 2) * M =
    ENNReal.ofReal (M.toReal * ((t : ℝ) - (s : ℝ)) ^ 2)
  have hM : M ≠ ∞ := wiener_standard_fourth_moment_lt_top.ne
  rw [Real.dist_eq, sq_abs, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM]
  exact mul_comm _ _

end KPZDirectedLandscape.Brownian

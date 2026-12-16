/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Coupling
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Finw08
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The Hölder estimate supplies the window tail for the shifted and rescaled exit profile. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal

namespace FPPCurvature

theorem match_measurable_profileProcess (μ : PtNorm 1) (k m : ℕ) (t x : ℝ) (i : ℤ) :
    Measurable fun ω => profileProcess μ k m t x ω i :=
  ((match_measurable_exit (m * k ^ 19) (respTilt μ k t x) i).sub
    (match_measurable_exit (m * k ^ 19) (respTilt μ k t x) 0)).div_const _

private theorem match_holder_window_bound {Q w v : ℝ} (hQ : 0 < Q) (hw : 0 ≤ w) (hv : 0 ≤ v)
    {i : ℤ} (hi : |(i : ℝ)| ≤ w * Q ^ 2) :
    (v / 2) * (2 * (w * Q ^ 2)) ^ ((1 : ℝ) / 2 - 1 / 4) * |(i : ℝ)| ^ (1 / 4 : ℝ) ≤
      v * Real.sqrt w * Q := by
  let L := w * Q ^ 2
  have hL : 0 ≤ L := mul_nonneg hw (sq_nonneg _)
  have he : (2 * L) ^ (1 / 4 : ℝ) * (2 * L) ^ (1 / 4 : ℝ) = Real.sqrt (2 * L) := by
    rw [← Real.rpow_add' (by positivity) (by norm_num : (1 / 4 : ℝ) + 1 / 4 ≠ 0),
      Real.sqrt_eq_rpow]
    norm_num
  have hSQ : Real.sqrt (2 * L) ≤ 2 * Real.sqrt w * Q := by
    dsimp only [L]
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_mul hw,
      Real.sqrt_sq hQ.le]
    have h2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hI : |(i : ℝ)| ≤ 2 * L := hi.trans (by linarith only [hL])
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hI (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hC : (1 : ℝ) / 2 - 1 / 4 = 1 / 4 := by norm_num
  rw [hC]
  calc
    _ ≤ (v / 2) * (2 * L) ^ (1 / 4 : ℝ) * (2 * L) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (v / 2) * Real.sqrt (2 * L) := by rw [mul_assoc, he]
    _ ≤ (v / 2) * (2 * Real.sqrt w * Q) := mul_le_mul_of_nonneg_left hSQ (by positivity)
    _ = _ := by ring

/-- g:holder at exponent (1/4), expressed in joining-strip units. -/
theorem match_profileProcess_window_tail_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ ∀ k m : ℕ, 1 ≤ k → 2 ≤ m * k ^ 19 →
      ∀ t x tq : ℝ, |tq| ≤ 5 / 4 → deriv (slopeCost μ) tq = respTilt μ k t x →
      ∀ w : ℝ, 1 ≤ w → ∀ v : ℝ, 1 ≤ v →
        P {ω | ∃ i : ℤ, |(i : ℝ)| ≤ w * scaleW μ ((k : ℝ)^20) t ∧
          v * Real.sqrt w < |profileProcess μ k m t x ω i|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  obtain ⟨c, C, θ, hc, hC, hθ, hhold⟩ := profile_holder_of_useful F hU P hP μ hμ
    (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨κ, hκ, htilt⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  let c' := c / (2 : ℝ)^θ
  let C' := max C (Real.exp c)
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  refine ⟨C', c', θ, hC', (by dsimp only [c']; positivity), hθ, ?_⟩
  intro k m hk hN t x tq htq hq w hw v hv
  let N := m * k ^ 19
  let q := deriv (slopeCost μ) tq
  let Q := scaleR μ ((k : ℝ)^20) t
  let W := scaleW μ ((k : ℝ)^20) t
  let d := w * W
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ (pow_pos hkR 20) t).1
  have hW : W = Q ^ 2 := rfl
  have hd : 0 < d := mul_pos (zero_lt_one.trans_le hw) (hW.symm ▸ pow_pos hQ 2)
  have he (ω : Config 1) (i : ℤ) (hb : ⊥ < regFlat μ tq q 0 N i ω)
      (ht : regFlat μ tq q 0 N i ω < ⊤) :
      (corLinearExit 0 N q i ω).toReal =
        (regFlat μ tq q 0 N i ω).toReal + N * (slopeCost μ tq - q * tq) := by
    rw [corLinearExit_eq_regFlat_add μ tq q N (by omega),
      EReal.toReal_add ht.ne hb.ne' (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  have hAE := ae_all_iff.mpr fun i => rough_regFlat_ae_attained F hU P hP μ hμ tq q κ hκ
    (htilt tq htq) N hN i
  have hpow : c' * v ^ θ = c * (v / 2) ^ θ := by
    dsimp only [c']
    rw [Real.div_rpow (zero_le_one.trans hv) (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  by_cases hv₂ : 2 ≤ v
  · have hh := (hhold tq htq N (by omega) (-d) (2 * d) (by positivity)
      (v / 2) (by linarith only [hv₂])).2
    refine (measure_mono_ae ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hAE] with ω hall hmem
      obtain ⟨i, hi, hbig⟩ := hmem
      have hi' : |(i : ℝ)| ≤ d := hi
      have hi₀ : (i : ℝ) ≠ 0 := by
        intro hz
        have hiz : i = 0 := by exact_mod_cast hz
        subst i
        change v * Real.sqrt w < |profileProcess μ k m t x ω 0| at hbig
        simp only [profileProcess, sub_self, zero_div, abs_zero] at hbig
        exact (not_lt_of_ge (by positivity : 0 ≤ v * Real.sqrt w)) hbig
      refine ⟨(i : ℝ), ⟨(abs_le.mp hi').1, by linarith only [(abs_le.mp hi').2]⟩,
        (0 : ℝ), ⟨by linarith only [hd], by linarith only [hd]⟩, hi₀, ?_⟩
      change v * Real.sqrt w <
        |((corLinearExit 0 N (respTilt μ k t x) i ω).toReal -
          (corLinearExit 0 N (respTilt μ k t x) 0 ω).toReal) / Q| at hbig
      rw [← hq, abs_div, abs_of_pos hQ] at hbig
      have hb := (lt_div_iff₀ hQ).mp hbig
      rw [he ω i (hall i).1 (hall i).2.1, he ω 0 (hall 0).1 (hall 0).2.1,
        add_sub_add_right_eq_sub] at hb
      rw [linInterp_intCast, ← Int.cast_zero (R := ℝ), linInterp_intCast, Int.cast_zero, sub_zero]
      exact lt_of_le_of_lt (by
        rw [show d = w * Q^2 by dsimp only [d]; rw [hW]]
        change |(i : ℝ)| ≤ w * W at hi
        rw [hW] at hi
        exact match_holder_window_bound hQ (zero_le_one.trans hw) (zero_le_one.trans hv) hi) hb
    · rw [hpow]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · have hp : (v / 2) ^ θ ≤ 1 :=
      Real.rpow_le_one (by positivity) (by linarith only [le_of_not_ge hv₂]) hθ.le
    calc
      _ ≤ P univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [hpow]
        calc
          _ = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by
            linarith only [mul_le_mul_of_nonneg_left hp hc.le])) (Real.exp_nonneg _) hC'.le)

end FPPCurvature

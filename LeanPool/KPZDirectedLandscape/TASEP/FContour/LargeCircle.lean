/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Termwise circle integration for Laurent monomials with a summable radial bound. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem hasSum_schutz_circle_integral {ι : Type*} [Countable ι] {r : ℝ} (hr : 0 < r)
    (a : ι → ℂ) (e : ι → ℤ) (f : ℂ → ℂ)
    (hbound : Summable fun i => ‖a i‖ * r ^ e i)
    (hs : ∀ z : ℂ, ‖z‖ = r → HasSum (fun i => a i * z ^ e i) (f z)) :
    HasSum (fun i => ∮ z in C(0, r), a i * z ^ e i) (∮ z in C(0, r), f z) := by
  simp only [circleIntegral_def_Icc]
  refine MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun i _ => r * (‖a i‖ * r ^ e i)) (fun i => ?_) (fun i => ?_) ?_ ?_ ?_
  · have hc : Continuous (circleMap 0 r) := continuous_circleMap _ _
    have hz : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := by
      intro θ h
      have hn := norm_circleMap_zero r θ
      rw [h, norm_zero, abs_of_pos hr] at hn
      exact hr.ne' hn.symm
    rw [show (fun θ : ℝ => deriv (circleMap 0 r) θ • (a i * circleMap 0 r θ ^ e i)) =
        fun θ => (circleMap 0 r θ * Complex.I) * (a i * circleMap 0 r θ ^ e i) by
      funext θ
      rw [deriv_circleMap, smul_eq_mul]]
    exact ((hc.mul continuous_const).mul
      (continuous_const.mul (hc.zpow₀ (e i) (fun θ => Or.inl (hz θ))))).aestronglyMeasurable
  · exact Eventually.of_forall fun θ => by
      simp only [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, abs_of_pos hr,
        Complex.norm_I, mul_one, Complex.norm_zpow, le_refl]
  · exact Eventually.of_forall fun _ => hbound.mul_left r
  · exact integrableOn_const (measure_Icc_lt_top.ne)
  · exact Eventually.of_forall fun θ => (hs _ (by rw [norm_circleMap_zero, abs_of_pos
    hr])).const_smul _

open Classical in
theorem schutz_circle_integral_monomial {r : ℝ} (hr : 0 < r) (a : ℂ) (e : ℤ) :
    (∮ z in C(0, r), a * z ^ e) / (2 * Real.pi * Complex.I) =
      if e = -1 then a else 0 := by
  rw [circleIntegral.integral_const_mul]
  have hunit : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  split_ifs with he
  · subst e
    simp only [zpow_neg_one]
    have hinv : (∮ z in C(0, r), z⁻¹) = 2 * Real.pi * Complex.I := by
      simpa only [sub_zero] using circleIntegral.integral_sub_center_inv 0 hr.ne'
    rw [hinv, mul_div_cancel_right₀ _ hunit]
  · have hz := circleIntegral.integral_sub_zpow_of_ne he (0 : ℂ) (0 : ℂ) r
    rw [show (∮ z in C(0, r), z ^ e) = 0 by simpa only [sub_zero] using hz, mul_zero, zero_div]

end KPZDirectedLandscape.TASEP

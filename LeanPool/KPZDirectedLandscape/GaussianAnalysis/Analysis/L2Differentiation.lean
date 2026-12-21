/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # L² differentiation from a Taylor bound; [BI-3.1], [BI-5.2]. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace GaussianAnalysis

/-- A common finite-measure support and a quadratic remainder give an L² derivative;
used for the frozen-path translations in [BI-3.1]. -/
theorem hasDerivAt_L2_of_finite_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℝ → Lp ℝ 2 μ)
    (D : Lp ℝ 2 μ) (y C : ℝ) (K : Set α) (hK : MeasurableSet K) (hKfinite : μ K < ⊤)
    (hb : ∀ᶠ t in 𝓝 y, ∀ᵐ x ∂μ,
      ‖(F t - F y - (t - y) • D) x‖ ≤
        C * ‖t - y‖ ^ 2 * K.indicator (fun _ => (1 : ℝ)) x) :
    HasDerivAt F D y := by
  -- Compare the remainder with the L² indicator of the common support.
  have hi : MemLp (K.indicator (fun _ => (1 : ℝ))) 2 μ :=
    memLp_indicator_const 2 hK.nullMeasurableSet 1 (Or.inr hKfinite.ne)
  let I := hi.toLp (K.indicator (fun _ => (1 : ℝ)))
  have hn : ∀ᶠ t in 𝓝 y, ‖F t - F y - (t - y) • D‖ ≤ C * ‖t - y‖ ^ 2 * ‖I‖ := by
    filter_upwards [hb] with t ht
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht, MemLp.coeFn_toLp hi] with x hx hI
    change _ ≤ _ * ‖hi.toLp _ x‖
    rw [hI]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)]
      using hx
  -- Dividing the quadratic estimate by the increment gives a vanishing error.
  rw [hasDerivAt_iff_tendsto]
  have hlim : Filter.Tendsto (fun t : ℝ => C * ‖I‖ * ‖t - y‖) (𝓝 y) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => C * ‖I‖ * ‖t - y‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hh.tendsto y
  apply squeeze_zero' (Eventually.of_forall (fun t => mul_nonneg
    (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) _ hlim
  filter_upwards [hn] with t ht
  calc
    _ ≤ ‖t - y‖⁻¹ * (C * ‖t - y‖ ^ 2 * ‖I‖) :=
      mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (norm_nonneg _))
    _ ≤ C * ‖I‖ * ‖t - y‖ := by
      by_cases hz : t - y = 0
      · simp only [hz, norm_zero, inv_zero, zero_mul, mul_zero, le_refl]
      · have hh : ‖t - y‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        field_simp
        ring_nf
        exact le_refl _

end GaussianAnalysis

/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11PhysicalShortTime

/-! Incorporating the energy shift and the ground term in the integrated
short-time estimate without separating their large-time integrals. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

theorem groundSubtracted_heat_short_abs_bound (q : ℝ → ℝ) (c a : ℝ) {E δ : ℝ}
    (hE : 0 ≤ E) :
    (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |Real.exp (t * E) * q t - c * a|) ≤
      ENNReal.ofReal (Real.exp (δ * E)) * (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |q t|) +
      ENNReal.ofReal (δ * |c * a|) := by
  let U (t : ℝ) := ENNReal.ofReal (Real.exp (δ * E)) * ENNReal.ofReal |q t|
  let C : ℝ≥0∞ := ENNReal.ofReal |c * a|
  have hEstimate (t : ℝ) (ht : t ∈ Ioc 0 δ) :
      ENNReal.ofReal |Real.exp (t * E) * q t - c * a| ≤ U t + C := by
    have hExp : Real.exp (t * E) ≤ Real.exp (δ * E) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hE)
    have hAbs : |Real.exp (t * E) * q t - c * a| ≤ Real.exp (δ * E) * |q t| + |c * a| := by
      calc
        _ ≤ |Real.exp (t * E) * q t| + |c * a| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact add_le_add (mul_le_mul_of_nonneg_right hExp (abs_nonneg _)) le_rfl
    dsimp only [U, C]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hAbs
  calc
    _ ≤ ∫⁻ t in Ioc 0 δ, U t + C := setLIntegral_mono' measurableSet_Ioc hEstimate
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      dsimp only [U, C]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 2
      ring

end C187.PassB

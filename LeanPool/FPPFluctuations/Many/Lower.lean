/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.Record.Basic

/-!
# A uniform envelope bound from the polynomial lower bound

Above length `h^100`, the polynomial lower bound makes the envelope at least
`c * h^5`. This yields the second assertion of Corollary `many` (growth.tex l.490).
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Many

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The uniform envelope bound of Corollary `many`, given the conclusion of Proposition `polylower`.
-/
theorem le_envelope_of_condS_of_polylower (X : Setting.{u} 1)
    (hlow : ∃ c n₀ : ℝ, 0 < c ∧ ∀ n : ℝ, n₀ ≤ n → c * n ^ ((1 : ℝ) / 20) ≤ qScale X n) :
    ∀ K : ℝ, ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h → ∀ s : ℝ, h ^ (100 : ℝ) ≤ s → K * h ≤ envelope X s := by
  obtain ⟨c, n₀, hc, hlow⟩ := hlow
  intro K
  refine ⟨max (max 1 n₀) (K / c), ?_⟩
  intro h hh s hs
  have hh₁ : 1 ≤ h := (le_max_left 1 n₀).trans ((le_max_left _ _).trans hh)
  have hh₀ : 0 ≤ h := zero_le_one.trans hh₁
  have hn : n₀ ≤ h := (le_max_right 1 n₀).trans ((le_max_left _ _).trans hh)
  have hhs : h ≤ s := by
    have hhpow := Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num : (1 : ℝ) ≤ 100)
    rw [Real.rpow_one] at hhpow
    exact hhpow.trans hs
  have hK : K ≤ c * h := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hh)
  have hp : h ^ (5 : ℝ) ≤ s ^ ((1 : ℝ) / 20) := by
    rw [show (5 : ℝ) = 100 * (1 / 20) by norm_num, Real.rpow_mul hh₀]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hh₀ _) hs (by norm_num)
  calc
    K * h ≤ c * h * h := mul_le_mul_of_nonneg_right hK hh₀
    _ = c * h ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      pow_two, mul_assoc]
    _ ≤ c * h ^ (5 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num)) hc.le
    _ ≤ c * s ^ ((1 : ℝ) / 20) := mul_le_mul_of_nonneg_left hp hc.le
    _ ≤ qScale X s := hlow s (hn.trans hhs)
    _ ≤ envelope X s := qScale_le_envelope X (hh₁.trans hhs)

end FPPFluctuations.Many

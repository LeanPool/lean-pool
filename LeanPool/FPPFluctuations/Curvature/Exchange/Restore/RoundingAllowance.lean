/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Absorb the two old option displacements and the new lattice rounding into the hole error. -/

public section

namespace FPPCurvature

/-- The two option displacements and the rounded exit are small enough to use the same
endpoint-continuity parameter as the trim corrections. -/
theorem restore_hole_rounding_allowance {δ h transverseWidth d A M : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hhδ : h ≤ δ) (hW : 0 < transverseWidth)
    (hunit : 1 ≤ h * transverseWidth) (hdisp : d ≤ h * transverseWidth)
    (hA : 0 ≤ A) (hM : 6 * A + 3 ≤ M) :
    let v := δ ^ (1 / 20 : ℝ)
    let E := (6 * A + 2) * v
    3 * (A * ((2 : ℝ) ^ (1 / 20 : ℝ) * v)) + 2 * (d / transverseWidth) ≤ E ∧
    E + 1 / (2 * transverseWidth) ≤ M * v := by
  intro v E
  have hδv : δ ≤ v := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (by norm_num) (by norm_num)
  have hv : 0 ≤ v := Real.rpow_nonneg hδ _
  have hh := hhδ.trans hδv
  have hd : d / transverseWidth ≤ v := ((div_le_iff₀ hW).mpr hdisp).trans hh
  have hround : 1 / (2 * transverseWidth) ≤ v := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh' := mul_le_mul_of_nonneg_right hh hW.le
    nlinarith only [hunit, hh']
  have h₂ : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hpow := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hv) hA
  refine ⟨?_, ?_⟩
  · change _ ≤ (6 * A + 2) * v
    linarith only [hpow, hd]
  · have hh' := mul_le_mul_of_nonneg_right hM hv
    change (6 * A + 2) * v + _ ≤ M * v
    linarith only [hround, hh']

/-- The sum of one trim's motion and the row's endpoint accuracy fits the common
endpoint-continuity parameter. -/
theorem restore_anchor_sum_rate {δ ε K A M : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (heδ : ε ≤ δ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hM : 2 * A + (1 + 4 * K) ≤ M) :
    let v := δ ^ (1 / 20 : ℝ)
    A * ((2 : ℝ) ^ (1 / 20 : ℝ) * v) + (ε + 2 * K * (2 * ε)) ≤ M * v := by
  intro v
  have hδv : δ ≤ v := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (by norm_num) (by norm_num)
  have hv : 0 ≤ v := Real.rpow_nonneg hδ _
  have h₂ : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hpow := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hv) hA
  have hrow := mul_le_mul_of_nonneg_left (heδ.trans hδv) (by positivity : 0 ≤ 1 + 4 * K)
  have hcoef := mul_le_mul_of_nonneg_right hM hv
  linarith only [hpow, hrow, hcoef]

end FPPCurvature

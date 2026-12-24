/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.Window
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.Stationarity
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.MixTail

/-! # U7m: the top-line increments are dominated by a mixture of drifted Brownian motions

Assembly of DAU24-PLAN §2.6. `u7mStatement` proves the author-approved mixture form of the
Dauvergne 2024 input (ruling R-U7), and `u7mWindowStatement` its version for windows starting at
any `a`. The mixing law is `mixMeasure / mixMeasure(ℝ)` on a Gibbs window `[-S, S]` with
`T = ℓ + 1` and `S` large. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Mixture

open PathLaws PathLaws.DL.Draft KPZIdentification.Dau24.Interface

/-- **U7m** (Dauvergne 2024, Corollary 1.3, mixture form, `k = 1`). -/
theorem u7mStatement : U7mStatement := by
  intro P hP ℓ hℓ
  have hT : (0 : ℝ) < ((ℓ + 1 : ℝ≥0) : ℝ) := by positivity
  obtain ⟨S, hS, hS0, hTS, hX⟩ := avoidRatio_fourth_moment hP hT
  obtain ⟨C, c, hC, hc, htail⟩ := mixMeasure_tail hP hS hS0.le hT hTS.le hX
  set m := mixMeasure P hS hS0.le hTS.le
  have hm1 : 1 ≤ m univ := one_le_mixMeasure_univ hP hS hS0.le hTS.le
  have hmt : m univ ≠ ∞ := (mixMeasure_univ_lt_top hS hS0.le hTS.le hX).ne
  have hm0 : m univ ≠ 0 := (zero_lt_one.trans_le hm1).ne'
  set q := Real.sqrt (((ℓ + 1 : ℝ≥0) : ℝ) / ((ℓ + 1 - ℓ : ℝ≥0) : ℝ))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨C + q * (m univ).toReal, c, by positivity, hc, (m univ)⁻¹ • m, ⟨?_⟩, ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hmt]
  · intro u hu
    rw [smul_apply, smul_eq_mul]
    calc (m univ)⁻¹ * m {σ | u < |σ|} ≤ 1 * m {σ | u < |σ|} :=
          mul_le_mul_left (ENNReal.inv_le_one.2 hm1) _
      _ = m {σ | u < |σ|} := one_mul _
      _ ≤ _ := (htail u hu).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (Real.exp_pos _).le))
  · intro U hU
    have hℓT : ℓ < ℓ + 1 := lt_add_of_pos_right ℓ one_pos
    refine (airyIncrementWindow_le_mix hP hS hS0.le hT hTS.le hℓT hU).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    calc ENNReal.ofReal q * ∫⁻ σ, driftedWienerWindowLaw ℓ σ U ∂m
        = ENNReal.ofReal (q * (m univ).toReal) *
            ((m univ)⁻¹ * ∫⁻ σ, driftedWienerWindowLaw ℓ σ U ∂m) := by
          rw [ENNReal.ofReal_mul hq, ENNReal.ofReal_toReal hmt, mul_assoc,
            ← mul_assoc (m univ), ENNReal.mul_inv_cancel hm0 hmt, one_mul]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hC.le)) _

/-- **U7m on an arbitrary window `[a, a + ℓ]`.** -/
theorem u7mWindowStatement : U7mWindowStatement :=
  u7mWindowStatement_of_u7mStatement u7mStatement

end KPZIdentification.Dau24.Mixture

end

/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Schur's test in `ℝ≥0∞`

For a measurable kernel `K ≥ 0` with `∫ K(x,z) dμ(z) ≤ M` and `∫ K(x,z) dμ(x) ≤ M`, and
`1 ≤ p < ∞`: `∫ (∫ K(x,z) g(z) dμ(z))^p dμ(x) ≤ M^p ∫ g^p dμ`. Used in Step 3 of the proof of
Lemma `ana-local-PI` ("by the two bounds (ana-K-bounds) and interpolation").
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace LiYau

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

theorem schur_one {K : α → α → ℝ≥0∞} (hK : Measurable (uncurry K)) {g : α → ℝ≥0∞}
    (hg : Measurable g) {M : ℝ≥0∞} (hcol : ∀ z, ∫⁻ x, K x z ∂μ ≤ M) :
    ∫⁻ x, ∫⁻ z, K x z * g z ∂μ ∂μ ≤ M * ∫⁻ z, g z ∂μ := by
  have hm : Measurable (uncurry fun x z => K x z * g z) := hK.mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc ∫⁻ z, ∫⁻ x, K x z * g z ∂μ ∂μ = ∫⁻ z, (∫⁻ x, K x z ∂μ) * g z ∂μ := by
        refine lintegral_congr fun z => ?_
        exact lintegral_mul_const _ (hK.comp (measurable_id.prodMk measurable_const))
    _ ≤ ∫⁻ z, M * g z ∂μ := lintegral_mono fun z => mul_le_mul' (hcol z) le_rfl
    _ = M * ∫⁻ z, g z ∂μ := lintegral_const_mul _ hg

/-- Schur's test. -/
theorem schur {K : α → α → ℝ≥0∞} (hK : Measurable (uncurry K)) {g : α → ℝ≥0∞}
    (hg : Measurable g) {M : ℝ≥0∞} (hrow : ∀ x, ∫⁻ z, K x z ∂μ ≤ M)
    (hcol : ∀ z, ∫⁻ x, K x z ∂μ ≤ M) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, (∫⁻ z, K x z * g z ∂μ) ^ p ∂μ ≤ M ^ p * ∫⁻ z, g z ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [ENNReal.rpow_one]; exact schur_one hK hg hcol
  set q : ℝ := (1 - p⁻¹)⁻¹ with hq
  have hp0 : 0 < p := by linarith
  have hpinv : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hq0 : 0 < q := inv_pos.mpr (by linarith)
  have hpq : q.HolderConjugate p := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [hq]; exact one_lt_inv₀ (by linarith) |>.mpr (by linarith [inv_pos.mpr hp0])
    · rw [hq, inv_inv]; ring
  have h1q : 1 / q = 1 - p⁻¹ := by rw [hq, one_div, inv_inv]
  have hsum : 1 / q + 1 / p = 1 := by rw [h1q, one_div]; ring
  have hpdq : 1 / q * p = p - 1 := by rw [h1q, sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']
  have hKx : ∀ x, Measurable (K x) := fun x => hK.comp (measurable_const.prodMk measurable_id)
  have hpt : ∀ x, (∫⁻ z, K x z * g z ∂μ) ^ p ≤ M ^ (p - 1) * ∫⁻ z, K x z * g z ^ p ∂μ := by
    intro x
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      ((hKx x).pow_const (1 / q)).aemeasurable (((hKx x).pow_const (1 / p)).mul hg).aemeasurable
    have e1 : ∀ z, K x z ^ (1 / q) * (K x z ^ (1 / p) * g z) = K x z * g z := by
      intro z
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / p) (one_div_pos.mpr hq0).le
        (one_div_pos.mpr hp0).le, hsum,
        ENNReal.rpow_one]
    have e2 : ∀ z, (K x z ^ (1 / q)) ^ q = K x z := by
      intro z
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have e3 : ∀ z, (K x z ^ (1 / p) * g z) ^ p = K x z * g z ^ p := by
      intro z
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, e1, e2, e3] at hH
    calc (∫⁻ z, K x z * g z ∂μ) ^ p
        ≤ ((∫⁻ z, K x z ∂μ) ^ (1 / q) * (∫⁻ z, K x z * g z ^ p ∂μ) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hH hp0.le
      _ = (∫⁻ z, K x z ∂μ) ^ (p - 1) * ∫⁻ z, K x z * g z ^ p ∂μ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            hpdq, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ M ^ (p - 1) * ∫⁻ z, K x z * g z ^ p ∂μ :=
          mul_le_mul' (ENNReal.rpow_le_rpow (hrow x) (by linarith)) le_rfl
  have hgp : Measurable fun z => g z ^ p := hg.pow_const p
  have hmeas : Measurable fun x => ∫⁻ z, K x z * g z ^ p ∂μ :=
    (hK.mul (hgp.comp measurable_snd)).lintegral_prod_right'
  calc ∫⁻ x, (∫⁻ z, K x z * g z ∂μ) ^ p ∂μ
      ≤ ∫⁻ x, M ^ (p - 1) * ∫⁻ z, K x z * g z ^ p ∂μ ∂μ := lintegral_mono hpt
    _ = M ^ (p - 1) * ∫⁻ x, ∫⁻ z, K x z * g z ^ p ∂μ ∂μ := lintegral_const_mul _ hmeas
    _ ≤ M ^ (p - 1) * (M * ∫⁻ z, g z ^ p ∂μ) := mul_le_mul' le_rfl (schur_one hK hgp hcol)
    _ = M ^ p * ∫⁻ z, g z ^ p ∂μ := by
        rw [← mul_assoc]
        congr 1
        conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg (x := M) (p - 1) 1 (by linarith) zero_le_one,
          ENNReal.rpow_one]

end LiYau

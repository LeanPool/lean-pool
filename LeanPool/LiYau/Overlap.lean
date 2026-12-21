/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Variance

/-!
# Proposition `semigroup-PI`, the averaging step (paper, Section 6.4, `sec:rev-iii`)

`avg_overlap`: if a kernel `q` on `U ⊇ B` has common mass `∫_U min(q(x,·),q(y,·)) ≥ 1/2` for
a.e. `x, y ∈ B`, then `∫_B (f - f_B)² ≤ 8 ∫_B ∫_U q(x,z) (f(x) - f(z))²`.
(The paper's constant is `4`, through the variance identity; Jensen's inequality costs a
factor `2` here.)
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

/-- `(a-b)² ≤ 2(a-c)² + 2(b-c)²` in `ℝ≥0∞`. -/
lemma ofReal_sq_triangle (a b c : ℝ) :
    ENNReal.ofReal ((a - b) ^ 2) ≤ 2 * ENNReal.ofReal ((a - c) ^ 2) +
      2 * ENNReal.ofReal ((b - c) ^ 2) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b - 2 * c)])

/-- **Averaging step of Proposition `semigroup-PI`.** -/
theorem avg_overlap {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {B U : Set α} (_hB : MeasurableSet B) (hB0 : μ B ≠ 0) (hBf : μ B ≠ ⊤)
    {q : α → α → ℝ≥0∞} (hq : Measurable (uncurry q))
    (hover : ∀ᵐ x ∂μ.restrict B, ∀ᵐ y ∂μ.restrict B,
      2⁻¹ ≤ ∫⁻ z in U, min (q x z) (q y z) ∂μ)
    {f : α → ℝ} (hfm : Measurable f) (hf : IntegrableOn f B μ) :
    ∫⁻ x in B, ENNReal.ofReal ((f x - ⨍ y in B, f y ∂μ) ^ 2) ∂μ ≤
      8 * ∫⁻ x in B, ∫⁻ z in U, q x z * ENNReal.ofReal ((f x - f z) ^ 2) ∂μ ∂μ := by
  set A : α → ℝ≥0∞ := fun x => ∫⁻ z in U, q x z * ENNReal.ofReal ((f x - f z) ^ 2) ∂μ with hA
  have hdm : Measurable (uncurry fun x z : α => ENNReal.ofReal ((f x - f z) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).pow_const 2)
  have hAm : Measurable A := (hq.mul hdm).lintegral_prod_right'
  have hqx : ∀ x, Measurable (q x) := fun x => hq.comp measurable_prodMk_left
  have hdx : ∀ x, Measurable fun z => ENNReal.ofReal ((f x - f z) ^ 2) := fun x =>
    ENNReal.measurable_ofReal.comp ((measurable_const.sub hfm).pow_const 2)
  -- (1) pointwise: `(f x - f y)² ≤ 4 A(x) + 4 A(y)`
  have hpt : ∀ᵐ x ∂μ.restrict B, ∀ᵐ y ∂μ.restrict B,
      ENNReal.ofReal ((f x - f y) ^ 2) ≤ 4 * A x + 4 * A y := by
    filter_upwards [hover] with x hx
    filter_upwards [hx] with y hy
    set d := ENNReal.ofReal ((f x - f y) ^ 2)
    have h1 : 2⁻¹ * d ≤ 2 * A x + 2 * A y := by
      calc 2⁻¹ * d ≤ (∫⁻ z in U, min (q x z) (q y z) ∂μ) * d := mul_le_mul' hy le_rfl
        _ = ∫⁻ z in U, min (q x z) (q y z) * d ∂μ := (lintegral_mul_const' _ _
            ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ z in U, (2 * (q x z * ENNReal.ofReal ((f x - f z) ^ 2)) +
              2 * (q y z * ENNReal.ofReal ((f y - f z) ^ 2))) ∂μ := by
            refine lintegral_mono fun z => ?_
            calc min (q x z) (q y z) * d ≤ min (q x z) (q y z) *
                  (2 * ENNReal.ofReal ((f x - f z) ^ 2) + 2 * ENNReal.ofReal ((f y - f z) ^ 2)) :=
                  mul_le_mul' le_rfl (ofReal_sq_triangle _ _ _)
              _ = 2 * (min (q x z) (q y z) * ENNReal.ofReal ((f x - f z) ^ 2)) +
                  2 * (min (q x z) (q y z) * ENNReal.ofReal ((f y - f z) ^ 2)) := by ring
              _ ≤ _ := by
                gcongr
                · exact min_le_left _ _
                · exact min_le_right _ _
        _ = 2 * A x + 2 * A y := by
            have hmx : Measurable fun z => 2 * (q x z * ENNReal.ofReal ((f x - f z) ^ 2)) :=
              ((hqx x).mul (hdx x)).const_mul 2
            rw [lintegral_add_left hmx,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    calc d = 2 * (2⁻¹ * d) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (2 * A x + 2 * A y) := mul_le_mul' le_rfl h1
      _ = 4 * A x + 4 * A y := by ring
  -- (2) double integral
  have hdouble : ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ ∂μ ≤
      μ B * (8 * ∫⁻ x in B, A x ∂μ) := by
    calc ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ ∂μ
        ≤ ∫⁻ x in B, ∫⁻ y in B, (4 * A x + 4 * A y) ∂μ ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt] with x hx
          exact lintegral_mono_ae hx
      _ = ∫⁻ x in B, (4 * A x * μ B + 4 * ∫⁻ y in B, A y ∂μ) ∂μ := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
            lintegral_const_mul _ hAm]
      _ = 4 * (∫⁻ x in B, A x ∂μ) * μ B + 4 * (∫⁻ y in B, A y ∂μ) * μ B := by
          rw [lintegral_add_left ((hAm.const_mul _).mul_const _), lintegral_const,
            Measure.restrict_apply_univ, lintegral_mul_const _ (hAm.const_mul _),
            lintegral_const_mul _ hAm]
      _ = μ B * (8 * ∫⁻ x in B, A x ∂μ) := by ring
  -- (3) Jensen: `(f x - f_B)² ≤ ⨍_B (f x - f y)²`
  have hjen : ∀ x, ENNReal.ofReal ((f x - ⨍ y in B, f y ∂μ) ^ 2) ≤
      (μ B)⁻¹ * ∫⁻ y in B, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ := by
    intro x
    have hμ : 0 < (μ B).toReal := ENNReal.toReal_pos hB0 hBf
    have hci : IntegrableOn (fun _ : α => f x) B μ := integrableOn_const hBf
    have hdi : IntegrableOn (fun y => |f x - f y|) B μ := (hci.sub hf).abs
    have e1 : f x - ⨍ y in B, f y ∂μ = (μ B).toReal⁻¹ * ∫ y in B, (f x - f y) ∂μ := by
      rw [setAverage_eq, smul_eq_mul, integral_sub hci hf, setIntegral_const, smul_eq_mul,
        measureReal_def]
      field_simp
    have h1 : |f x - ⨍ y in B, f y ∂μ| ≤ (μ B).toReal⁻¹ * ∫ y in B, |f x - f y| ∂μ := by
      rw [e1, abs_mul, abs_of_pos (inv_pos.2 hμ)]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_pos.2 hμ).le
    have h2 : ENNReal.ofReal ((μ B).toReal⁻¹ * ∫ y in B, |f x - f y| ∂μ) =
        ∫⁻ y in B, (μ B)⁻¹ * ENNReal.ofReal |f x - f y| ∂μ := by
      rw [ENNReal.ofReal_mul (inv_pos.2 hμ).le, ENNReal.ofReal_inv_of_pos hμ,
        ENNReal.ofReal_toReal hBf, ofReal_integral_eq_lintegral_ofReal hdi
          (ae_of_all _ fun y => abs_nonneg _), lintegral_const_mul' _ _
          (ENNReal.inv_ne_top.2 hB0)]
    have hmass : ∫⁻ _ in B, (μ B)⁻¹ ∂μ ≤ 1 := by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hB0 hBf]
    have hJ := lintegral_sq_le_of_mass (μ := μ.restrict B) (a := fun _ => (μ B)⁻¹)
      (g := fun y => ENNReal.ofReal |f x - f y|) measurable_const
      (ENNReal.measurable_ofReal.comp (measurable_const.sub hfm).abs) hmass
    have hsq : ∀ y, ENNReal.ofReal |f x - f y| ^ 2 = ENNReal.ofReal ((f x - f y) ^ 2) := by
      intro y; rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp only [hsq] at hJ
    calc ENNReal.ofReal ((f x - ⨍ y in B, f y ∂μ) ^ 2)
        = ENNReal.ofReal |f x - ⨍ y in B, f y ∂μ| ^ 2 := by
          rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ ≤ (∫⁻ y in B, (μ B)⁻¹ * ENNReal.ofReal |f x - f y| ∂μ) ^ 2 := by
          rw [← h2]; exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal h1) 2
      _ ≤ ∫⁻ y in B, (μ B)⁻¹ * ENNReal.ofReal ((f x - f y) ^ 2) ∂μ := hJ
      _ = _ := lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)
  calc ∫⁻ x in B, ENNReal.ofReal ((f x - ⨍ y in B, f y ∂μ) ^ 2) ∂μ
      ≤ ∫⁻ x in B, (μ B)⁻¹ * ∫⁻ y in B, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ ∂μ :=
        lintegral_mono hjen
    _ = (μ B)⁻¹ * ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)
    _ ≤ (μ B)⁻¹ * (μ B * (8 * ∫⁻ x in B, A x ∂μ)) := mul_le_mul' le_rfl hdouble
    _ = 8 * ∫⁻ x in B, A x ∂μ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hB0 hBf, one_mul]

end LiYau

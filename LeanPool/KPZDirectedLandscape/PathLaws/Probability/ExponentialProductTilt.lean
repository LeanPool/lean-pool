/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Exponential product tilt -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PathLaws

private theorem lintegral_fin_prod {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Separate one coordinate and apply Tonelli to the two factors.
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) (fun x => ∏ i, f i (x i))]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero]
    simp only [Fin.zero_succAbove, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, cast_eq]
    rw [lintegral_prod_mul (g := fun x : Fin n → ℝ => ∏ i, f i.succ (x i))
      (hf 0).aemeasurable
      ((Finset.measurable_prod _ (fun i _ =>
        (hf i.succ).comp (measurable_pi_apply i))).aemeasurable),
      ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ)]

/-- The one-coordinate density change used in EJS, `PLMId`. -/
theorem expMeasure_withDensity_rate (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    expMeasure b = (expMeasure a).withDensity
      (fun x => ENNReal.ofReal (b / a * Real.exp ((a - b) * x))) := by
  have hpdf : ∀ x : ℝ, exponentialPDF b x = exponentialPDF a x *
      ENNReal.ofReal (b / a * Real.exp ((a - b) * x)) := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_pos _).le)]
      congr 1
      calc
        b * Real.exp (-(b * x)) = b * Real.exp (-(a * x) + (a - b) * x) := by
          congr 2; ring
        _ = (a * Real.exp (-(a * x))) * (b / a * Real.exp ((a - b) * x)) := by
          rw [Real.exp_add]
          field_simp
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx),
        exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul]
  have hm : Measurable (fun x : ℝ =>
      ENNReal.ofReal (b / a * Real.exp ((a - b) * x))) := by fun_prop
  change volume.withDensity (exponentialPDF b) =
    (volume.withDensity (exponentialPDF a)).withDensity _
  rw [← withDensity_mul _ (by
    exact ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal a)) hm]
  congr 1
  funext x
  exact hpdf x

/-- Changing every rate in a finite exponential product, as used in EJS, `PLMId`.
The formula includes the empty product and imposes no order on the two positive rates. -/
theorem exponentialProduct_withDensity (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Measure.pi (fun _ : Fin n => expMeasure b) =
      (Measure.pi (fun _ : Fin n => expMeasure a)).withDensity
        (fun x => ENNReal.ofReal ((b / a) ^ n * Real.exp ((a - b) * ∑ i, x i))) := by
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hb
  let d : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (b / a * Real.exp ((a - b) * y))
  have hd : Measurable d := by dsimp [d]; fun_prop
  -- Multiply the coordinate density changes on each measurable rectangle.
  have hprod : Measure.pi (fun _ : Fin n => expMeasure b) =
      (Measure.pi (fun _ : Fin n => expMeasure a)).withDensity
        (fun x => ∏ i, d (x i)) := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
      lintegral_fin_prod _ (fun _ => d) (fun _ => hd)]
    apply Finset.prod_congr rfl
    intro i _
    rw [expMeasure_withDensity_rate a b ha hb, withDensity_apply _ (hs i)]
  -- The product of exponentials is the exponential of the sum.
  have hdprod (x : Fin n → ℝ) : (∏ i, d (x i)) =
      ENNReal.ofReal ((b / a) ^ n * Real.exp ((a - b) * ∑ i, x i)) := by
    dsimp [d]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      mul_nonneg (div_nonneg hb.le ha.le) (Real.exp_pos _).le)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
  rw [hprod]
  congr 1
  funext x
  exact hdprod x

/-- Nonnegative integration under the rate change in EJS, `PLMId`. -/
theorem lintegral_exponentialProduct_tilt (n : ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi (fun _ : Fin n => expMeasure b)) =
      ∫⁻ x, ENNReal.ofReal ((b / a) ^ n * Real.exp ((a - b) * ∑ i, x i)) * f x
        ∂Measure.pi (fun _ : Fin n => expMeasure a) := by
  rw [exponentialProduct_withDensity n a b ha hb]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf

end PathLaws

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BK.Quantile
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Inverse-CDF sampling of the one-coordinate conditional laws, with a measurable history. -/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped NNReal ENNReal

namespace FPPLattice

open AhlbergHoffman.Strict.BK AhlbergHoffman.R413.WeightedBK

variable {α : Type*} [MeasurableSpace α]

/-- Normalize a nonnegative density by its mass. -/
def intDensityLaw (μ : Measure α) (g : α → ℝ≥0∞) : Measure α :=
  (∫⁻ x, g x ∂μ)⁻¹ • μ.withDensity g

theorem int_lintegral_le_one (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) : ∫⁻ x, g x ∂μ ≤ 1 := by
  calc
    ∫⁻ x, g x ∂μ ≤ ∫⁻ _ : α, (1 : ℝ≥0∞) ∂μ := lintegral_mono hg
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

theorem int_density_law_probability (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) (hpos : (∫⁻ x, g x ∂μ) ≠ 0) :
    IsProbabilityMeasure (intDensityLaw μ g) := by
  have hfin := ((int_lintegral_le_one μ hg).trans_lt ENNReal.one_lt_top).ne
  refine ⟨?_⟩
  rw [intDensityLaw, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ENNReal.inv_mul_cancel hpos hfin]

private theorem density_law_Iic_ge (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (hanti : Antitone g)
    (hb : ∀ x, g x ≤ 1) (hpos : (∫⁻ x, g x ∂F) ≠ 0) (t : ℝ≥0) :
    F (Iic t) ≤ intDensityLaw F g (Iic t) := by
  let s := Iic t
  have hs : MeasurableSet s := measurableSet_Iic
  have hcross : F s * (∫⁻ y in sᶜ, g y ∂F) ≤
      F sᶜ * (∫⁻ x in s, g x ∂F) := by
    calc
      _ = ∫⁻ x in s, ∫⁻ y in sᶜ, g y ∂F ∂F := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ x in s, ∫⁻ _ in sᶜ, g x ∂F ∂F := by
        apply setLIntegral_mono' hs
        intro x hx
        apply setLIntegral_mono' hs.compl
        intro y hy
        exact hanti (hx.trans (le_of_not_ge hy))
      _ = _ := by
        simp_rw [lintegral_const, Measure.restrict_apply_univ, mul_comm _ (F sᶜ),
          lintegral_const_mul _ hg]
  have hmass : F s * (∫⁻ x, g x ∂F) ≤ ∫⁻ x in s, g x ∂F := by
    rw [← lintegral_add_compl g hs, mul_add]
    calc
      _ ≤ F s * (∫⁻ x in s, g x ∂F) + F sᶜ * (∫⁻ x in s, g x ∂F) :=
        add_le_add_right hcross _
      _ = _ := by rw [← add_mul, prob_add_prob_compl hs, one_mul]
  have hfin := ((int_lintegral_le_one F hb).trans_lt ENNReal.one_lt_top).ne
  rw [intDensityLaw, smul_apply, smul_eq_mul, withDensity_apply _ hs]
  calc
    F s = (∫⁻ x, g x ∂F)⁻¹ * (F s * ∫⁻ x, g x ∂F) := by
      rw [mul_comm (F s), ← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
    _ ≤ _ := by gcongr

/-- At histories of zero mass the transition is the original one-coordinate law. -/
def intNextLaw (F : Measure ℝ≥0) (g : α × ℝ≥0 → ℝ≥0∞) (x : α) : Measure ℝ≥0 :=
  if (∫⁻ v, g (x, v) ∂F) = 0 then F else intDensityLaw F (fun v => g (x, v))

/-- The transition sampled from the same uniform as the unconditioned coordinate. -/
def intNextSample (F : Measure ℝ≥0) (g : α × ℝ≥0 → ℝ≥0∞) (xu : α × ℝ≥0) : ℝ≥0 :=
  quantile (intNextLaw F g xu.1) xu.2

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F] {g : α × ℝ≥0 → ℝ≥0∞}

omit [MeasurableSpace α] in
theorem int_next_law_probability (hg : ∀ p, g p ≤ 1) (x : α) :
    IsProbabilityMeasure (intNextLaw F g x) := by
  unfold intNextLaw
  split_ifs with h
  · infer_instance
  · exact int_density_law_probability F (fun v => hg (x, v)) h

private theorem measurable_next_law_Iic (hg : Measurable g) (t : ℝ≥0) :
    Measurable fun x => intNextLaw F g x (Iic t) := by
  simp only [intNextLaw, apply_ite (fun μ : Measure ℝ≥0 => μ (Iic t)),
    intDensityLaw, smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iic]
  exact Measurable.ite (measurableSet_eq_fun hg.lintegral_prod_right' measurable_const)
    measurable_const (hg.lintegral_prod_right'.inv.mul
      (hg.lintegral_prod_right' (ν := F.restrict (Iic t))))

theorem int_measurable_next_sample (hg : Measurable g) (hb : ∀ p, g p ≤ 1) :
    Measurable (intNextSample F g) := by
  apply measurable_of_Iic
  intro t
  have heq : intNextSample F g ⁻¹' Iic t =
      {p : α × ℝ≥0 | (p.2 : ℝ) ≤ (intNextLaw F g p.1 (Iic t)).toReal} ∩
        Prod.snd ⁻¹' Iio 1 ∪ Prod.snd ⁻¹' Ici 1 := by
    ext p
    have := int_next_law_probability (F := F) hb p.1
    have hG : G (intNextLaw F g p.1) t = (intNextLaw F g p.1 (Iic t)).toReal := by
      rw [← ofReal_G, ENNReal.toReal_ofReal (G_nonneg _ _)]
    by_cases h : p.2 < 1
    · simp [intNextSample, h, not_le_of_gt h, quantile_le_iff, hG]
    · simp [intNextSample, quantile, h, le_of_not_gt h]
  rw [heq]
  exact ((measurableSet_le (measurable_coe_nnreal_real.comp measurable_snd)
    ((measurable_next_law_Iic hg t).ennreal_toReal.comp measurable_fst)).inter
    (measurable_snd measurableSet_Iio)).union (measurable_snd measurableSet_Ici)

omit [MeasurableSpace α] in
theorem int_next_sample_map (hb : ∀ p, g p ≤ 1) (x : α) :
    uniformLaw.map (fun u => intNextSample F g (x, u)) = intNextLaw F g x := by
  have := int_next_law_probability (F := F) hb x
  change uniformLaw.map (quantile (intNextLaw F g x)) = intNextLaw F g x
  exact map_quantile_uniformLaw (F := intNextLaw F g x)

theorem int_next_sample_le [Preorder α] (hg : Measurable g) (hb : ∀ p, g p ≤ 1)
    (ha : Antitone g) (x : α) {u : ℝ≥0} (hu : u < 1) :
    intNextSample F g (x, u) ≤ quantile F u := by
  have := int_next_law_probability (F := F) hb x
  apply (quantile_le_iff hu).mpr
  refine ((quantile_le_iff (F := F) hu).mp le_rfl).trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (G_nonneg _ _), ofReal_G, ofReal_G]
  unfold intNextLaw
  split_ifs with h
  · exact le_rfl
  · exact density_law_Iic_ge F (hg.comp (by fun_prop))
      (fun a b hab => ha ⟨le_rfl, hab⟩) (fun v => hb (x, v)) h _

end FPPLattice

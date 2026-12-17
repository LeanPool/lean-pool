/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.Moments.SubGaussian

/-! # Detector Hoeffding -/

@[expose] public section

namespace U1.OpenFace
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Conditional product-detector Hoeffding estimate on exactly the differing sites.
For fixed heat, align each ±1 detector coordinate with the true clean word. Only fresh
detector noises, not the heat corrections, are asserted independent. -/
theorem detector_hoeffding_contest (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1) (s : Finset ι) (hs : s.Nonempty) (δ : ℝ)
    (hd : 0 ≤ δ) (hE : δ * (s.card : ℝ) / 2 ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ) :
    μ.real {ω | (∑ i ∈ s, X i ω) ≤ 0} ≤ Real.exp (-δ ^ 2 * (s.card : ℝ) / 8) :=
  by
  let m (i : ι) := ∫ ω, X i ω ∂μ
  let Y (i : ι) (ω : Ω) := m i - X i ω
  have hy : iIndepFun Y μ :=
    hindep.comp (fun i x => m i - x) (fun i => measurable_const.sub measurable_id)
  have hG (i : ι) : HasSubgaussianMGF (Y i) 1 μ :=
    by
    have hh := (hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hb i)).neg
    have hc : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by norm_num
    rw [hc] at hh
    convert hh using 1
    funext ω
    change m i - X i ω = -(X i ω - m i)
    ring
  let ε := δ * (s.card : ℝ) / 2
  have he : 0 ≤ ε := by unfold ε; positivity
  have htail :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hy (c := fun _ => (1 : ℝ≥0)) (s := s)
      (fun i _ => hG i) he
  have hsub : {ω | (∑ i ∈ s, X i ω) ≤ 0} ⊆ {ω | ε ≤ ∑ i ∈ s, Y i ω} :=
    by
    intro ω hω
    have h : ∑ i ∈ s, X i ω ≤ 0 := hω
    change ε ≤ ∑ i ∈ s, (m i - X i ω)
    rw [sum_sub_distrib]
    change ε ≤ ∑ i ∈ s, m i at hE
    linarith only [h, hE]
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have heq : -ε ^ 2 / (2 * (s.card : ℝ)) = -δ ^ 2 * (s.card : ℝ) / 8 :=
    by
    unfold ε
    field_simp; ring
  simp only [sum_const, nsmul_eq_mul, mul_one, NNReal.coe_natCast] at htail
  rw [heq] at htail
  exact (measureReal_mono hsub).trans htail

/-- Total conditional detector mean with a fixed thermal pattern, at most a quarter bad.
This count is independent of how the thermal faults were correlated before conditioning. -/
theorem quarter_fault_mean {ι : Type*} (s : Finset ι) (bad : ι → Bool) (δ : ℝ) (hd : 0 ≤ δ)
    (hgood : 4 * (s.filter (fun i => bad i = true)).card ≤ s.card) :
    δ * (s.card : ℝ) / 2 ≤ ∑ i ∈ s, if bad i then -δ else δ :=
  by
  have h (i : ι) : (if bad i then -δ else δ) = δ - (if bad i = true then 2 * δ else 0) := by
    cases bad i <;> simp; ring
  simp_rw [h]
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hgood' : 4 * ((s.filter (fun i => bad i = true)).card : ℝ) ≤ s.card := by
    exact_mod_cast hgood
  nlinarith [mul_le_mul_of_nonneg_left hgood' hd]

/-- Exact detector exponent exp(-δ² w/8) on the good-heat event, with w differing
coordinates and their conditional means ±δ. -/
theorem good_heat_detector_contest (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1) (s : Finset ι) (hs : s.Nonempty) (δ : ℝ)
    (hd : 0 ≤ δ) (bad : ι → Bool)
    (hgood : 4 * (s.filter (fun i => bad i = true)).card ≤ s.card)
    (hmean : ∀ i ∈ s, (∫ ω, X i ω ∂μ) = if bad i then -δ else δ) :
    μ.real {ω | (∑ i ∈ s, X i ω) ≤ 0} ≤ Real.exp (-δ ^ 2 * (s.card : ℝ) / 8) :=
  by
  apply detector_hoeffding_contest μ X hm hindep hb s hs δ hd
  rw [sum_congr rfl hmean]
  exact quarter_fault_mean s bad δ hd hgood

end
end U1.OpenFace

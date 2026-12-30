/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Boxes
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.EfronStein.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.Independence.Integration

/-! Measurability and moment identities for predictable coefficients and fresh edges. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.EfronStein CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regPast_eq_coordinateSigma (i : ℤ) :
    regPast i = coordinateSigma (fun _ : Edge 1 => ℝ≥0) (regPastEdges i) := by
  rw [coordinateSigma_eq_iSup]
  exact iSup_subtype (p := (· ∈ regPastEdges i))

theorem regPast_mono {i j : ℤ} (h : i ≤ j) : regPast i ≤ regPast j := by
  rw [regPast_eq_coordinateSigma, regPast_eq_coordinateSigma]
  exact coordinateSigma_mono _ fun _ he z hz => (he z hz).trans h

theorem reg_past_measurable_apply {i : ℤ} {e : Edge 1} (he : e ∈ regPastEdges i) :
    Measurable[regPast i] (fun ω : Config 1 => ω e) :=
  measurable_iff_comap_le.mpr (le_iSup (fun d : regPastEdges i =>
    MeasurableSpace.comap (fun ω : Config 1 => ω d.val) inferInstance) ⟨e, he⟩)

/-- A past-measurable real function is unchanged when the past coordinates agree. -/
theorem reg_past_measurable_congr {i : ℤ} {f : Config 1 → ℝ}
    (hf : Measurable[regPast i] f) {ω η : Config 1}
    (h : ∀ e ∈ regPastEdges i, ω e = η e) : f ω = f η := by
  have hs : MeasurableSet[regPast i] (f ⁻¹' {f η}) := hf (measurableSet_singleton _)
  rw [regPast_eq_coordinateSigma] at hs
  obtain ⟨s, _, hs⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hres : (fun e : regPastEdges i => ω e) = fun e : regPastEdges i => η e :=
    funext fun e => h e e.property
  have heta : η ∈ f ⁻¹' {f η} := rfl
  rw [← hs] at heta
  have homega : ω ∈ f ⁻¹' {f η} := by
    rw [← hs]
    exact (show (fun e : regPastEdges i => ω e) ∈ s from hres.symm ▸ heta)
  exact homega

/-- Integrability of a product with an almost surely bounded measurable factor. -/
theorem reg_integrable_mul_of_norm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : AEStronglyMeasurable g P) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C) : Integrable (fun ω => f ω * g ω) P := by
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg) ?_
  filter_upwards [hC] with ω hw
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)

theorem reg_measurable_centeredValue (F : Measure ℝ≥0) (v : ℝ≥0) :
    Measurable (fun x => (Set.Ici v).indicator (fun _ => (1 : ℝ)) x - F.real (Set.Ici v)) :=
  (measurable_const.indicator measurableSet_Ici).sub measurable_const

theorem reg_norm_centeredWeight_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (v : ℝ≥0) (e : Edge 1) (ω : Config 1) : ‖regCenteredWeight F v e ω‖ ≤ 1 := by
  have h0 := ENNReal.toReal_nonneg (a := F (Ici v))
  have h1 : F.real (Ici v) ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := F) (s := Ici v))
  rw [Real.norm_eq_abs, abs_le]
  by_cases h : ω e ∈ Ici v
  · rw [regCenteredWeight, indicator_of_mem h]
    change 0 ≤ F.real (Ici v) at h0
    constructor <;> linarith
  · rw [regCenteredWeight, indicator_of_notMem h]
    change 0 ≤ F.real (Ici v) at h0
    constructor <;> linarith

theorem reg_measurable_centeredWeight (F : Measure ℝ≥0) (v : ℝ≥0) (e : Edge 1) :
    Measurable (regCenteredWeight F v e) :=
  (reg_measurable_centeredValue F v).comp (measurable_pi_apply e)

theorem reg_integrable_centeredWeight (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (v : ℝ≥0) (e : Edge 1) :
    Integrable (regCenteredWeight F v e) P :=
  (integrable_const (1 : ℝ)).mono' (reg_measurable_centeredWeight F v e).aestronglyMeasurable
    (ae_of_all _ (reg_norm_centeredWeight_le F v e))

theorem reg_integral_centeredWeight (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (v : ℝ≥0) (e : Edge 1) : (∫ ω, regCenteredWeight F v e ω ∂P) = 0 := by
  have h := (hP.2 e).integral_comp (reg_measurable_centeredValue F v).aestronglyMeasurable
  rw [show (∫ ω, regCenteredWeight F v e ω ∂P) =
    ∫ ω, ((fun x => (Set.Ici v).indicator (fun _ => (1 : ℝ)) x - F.real (Set.Ici v)) ∘
      (fun ω : Config 1 => ω e)) ω ∂P from rfl, h]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ici)
    (integrable_const _), integral_indicator measurableSet_Ici]
  simp

theorem reg_integral_centeredWeight_mul_eq_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (v : ℝ≥0) {e f : Edge 1} (hef : e ≠ f) :
    (∫ ω, regCenteredWeight F v e ω * regCenteredWeight F v f ω ∂P) = 0 := by
  have hi : IndepFun (regCenteredWeight F v e) (regCenteredWeight F v f) P :=
    (hP.1.indepFun hef).comp (reg_measurable_centeredValue F v)
    (reg_measurable_centeredValue F v)
  rw [hi.integral_fun_mul_eq_mul_integral
    (reg_measurable_centeredWeight F v e).aestronglyMeasurable
    (reg_measurable_centeredWeight F v f).aestronglyMeasurable,
    reg_integral_centeredWeight F P hP v e, zero_mul]

theorem reg_ae_norm_posterior_le (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {u v : Vertex 1} (γ : Config 1 → (latticeGraph 1).Walk u v)
    (hγ : ∀ w, MeasurableSet {ω | γ ω = w}) (i y : ℤ) :
    ∀ᵐ ω ∂P, ‖regPosterior P γ i y ω‖ ≤ 1 := by
  filter_upwards [(regPosterior_properties P γ hγ i y).2.1] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

theorem reg_stronglyMeasurable_varianceTest (F : Measure ℝ≥0) (P : Measure (Config 1))
    (μ : PtNorm 1) (η t : ℝ) (v : ℝ≥0) (n b : ℕ)
    (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)) (i : ℤ) :
    StronglyMeasurable[regPast (i + b)] (regVarianceTest F P μ η t v n b γ i) := by
  rw [show regVarianceTest F P μ η t v n b γ i = (fun ω =>
    ∑ y ∈ regHeights μ η n t i, regPosterior P γ i y ω *
      ∑ e ∈ regVarianceFinset i y b, regCenteredWeight F v e ω) from
    funext (reg_varianceTest_eq_sum F P μ η t v n b γ i)]
  refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
  apply (stronglyMeasurable_condExp.mono (regPast_mono (by omega))).mul
  refine Finset.stronglyMeasurable_fun_sum _ fun e he => ?_
  exact ((reg_measurable_centeredValue F v).comp
    (reg_past_measurable_apply (regVarianceEdges_subset_past i y b
      (reg_mem_varianceFinset.mp he)))).stronglyMeasurable

theorem reg_ae_norm_varianceTest_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1) (η t : ℝ) (v : ℝ≥0)
    (n b : ℕ) (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t))
    (hγ : ∀ w, MeasurableSet {ω | γ ω = w}) (i : ℤ) :
    ∀ᵐ ω ∂P, ‖regVarianceTest F P μ η t v n b γ i ω‖ ≤
      ∑ y ∈ regHeights μ η n t i, ((regVarianceFinset i y b).card : ℝ) := by
  have hp := (ae_all_iff (μ := P)).2 (fun y => reg_ae_norm_posterior_le P γ hγ i y)
  filter_upwards [hp] with ω hω
  rw [reg_varianceTest_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hω y)).trans ((norm_sum_le _ _).trans ?_)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := regVarianceFinset i y b) fun e _ =>
      reg_norm_centeredWeight_le F v e ω

end FPPLattice

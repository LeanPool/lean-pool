/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Native Levy Exponential -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

namespace C201.Levy

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → E}

/-- Complex exponential with the positive Gaussian compensator. -/
def compensated (W : ℝ≥0 → Ω → E) (θ : E) (t : ℝ≥0) (ω : Ω) : ℂ :=
  exp ((⟪W t ω, θ⟫ : ℂ) * I + ((‖θ‖ ^ 2 * (t : ℝ) / 2 : ℝ) : ℂ))

/-- Isotropic centered Gaussian of variance v, including zero variance. -/
abbrev incrementGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] (v : ℝ≥0) : Measure E :=
  (stdGaussian E).map (fun x ↦ Real.sqrt (v : ℝ) • x)

theorem charFun_incrementGaussian (v : ℝ≥0) (θ : E) :
    charFun (incrementGaussian E v) θ = exp (((-(‖θ‖ ^ 2 * (v : ℝ)) / 2 : ℝ) : ℂ)) := by
  rw [incrementGaussian, charFun_map_smul, charFun_stdGaussian, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  norm_cast
  rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
  ring

/-- Taking the character of the increment before conditioning gives the scalar
Gaussian characteristic function on the original filtration. -/
theorem condExp_increment_character (hw : Adapted F W)
    (hm : ∀ θ, Martingale (compensated W θ) F P) {s t : ℝ≥0} (hst : s ≤ t) (θ : E) :
    P[fun ω ↦ exp ((⟪W t ω - W s ω, θ⟫ : ℂ) * I) | F s] =ᵐ[P] fun _ ↦
      charFun (incrementGaussian E (t - s)) θ := by
  let g (ω : Ω) : ℂ := exp (-((⟪W s ω, θ⟫ : ℂ) * I) - ((‖θ‖ ^ 2 * (t : ℝ) / 2 : ℝ) : ℂ))
  have hws : Measurable[F s] (W s) := hw s
  have hg : StronglyMeasurable[F s] g := by
    apply Measurable.stronglyMeasurable
    dsimp [g]
    fun_prop
  have hb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1 := by
    filter_upwards with ω
    dsimp only [g]
    rw [norm_exp]
    apply Real.exp_le_one_iff.mpr
    simp only [sub_re, neg_re, mul_I_re, ofReal_im, neg_zero, ofReal_re, zero_sub]
    exact neg_nonpos.mpr (by positivity)
  have hp :=
    condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) (F.le s) hg
      ((hm θ).integrable t) 1 hb
  change
    P[fun ω ↦ g ω * compensated W θ t ω | F s] =ᵐ[P] fun ω ↦
      g ω * P[compensated W θ t | F s] ω at hp
  have hprod (ω : Ω) : g ω * compensated W θ t ω = exp ((⟪W t ω - W s ω, θ⟫ : ℂ) * I) := by
    dsimp only [g]
    rw [compensated, ← exp_add, inner_sub_left, ofReal_sub]
    congr 1
    ring
  simp only [hprod] at hp
  filter_upwards [hp, (hm θ).condExp_ae_eq hst] with ω hω hM
  rw [hω, hM]
  dsimp only [g]
  rw [compensated, ← exp_add, charFun_incrementGaussian, NNReal.coe_sub hst]
  congr 1
  push_cast
  ring

/-- The unnormalized conditional law avoids any exception for zero-measure past events. -/
theorem map_increment_restrict (hw : Adapted F W) (hm : ∀ θ, Martingale (compensated W θ) F P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (P.restrict A).map (fun ω ↦ W t ω - W s ω) = P A • incrementGaussian E (t - s) := by
  have hD : Measurable (fun ω ↦ W t ω - W s ω) :=
    ((hw t).mono (F.le t) le_rfl).sub ((hw s).mono (F.le s) le_rfl)
  let : IsFiniteMeasure (P A • incrementGaussian E (t - s)) :=
    (incrementGaussian E (t - s)).smul_finite (measure_ne_top _ _)
  apply Measure.ext_of_charFun
  funext θ
  have hb : Integrable (fun ω ↦ exp ((⟪W t ω - W s ω, θ⟫ : ℂ) * I)) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact
        ((show Continuous (fun x : E ↦ exp ((⟪x, θ⟫ : ℂ) * I)) by fun_prop).measurable.comp
            hD).aestronglyMeasurable
    filter_upwards with ω
    rw [norm_exp_ofReal_mul_I]
  rw [charFun_apply, integral_map hD.aemeasurable (by fun_prop)]
  rw [← setIntegral_condExp (F.le s) hb hA]
  rw [setIntegral_congr_ae (F.le s A hA)
      ((condExp_increment_character hw hm hst θ).mono (fun _ h _ ↦ h))]
  rw [setIntegral_const]
  simp only [charFun_apply, integral_smul_measure]
  rfl

theorem law_increment (hw : Adapted F W) (hm : ∀ θ, Martingale (compensated W θ) F P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ W t ω - W s ω) (incrementGaussian E (t - s)) P := by
  refine ⟨(((hw t).mono (F.le t) le_rfl).sub ((hw s).mono (F.le s) le_rfl)).aemeasurable, ?_⟩
  simpa using map_increment_restrict hw hm hst (A := univ) MeasurableSet.univ

theorem indep_increment_original (hw : Adapted F W)
    (hm : ∀ θ, Martingale (compensated W θ) F P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (F s) (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) P := by
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨C, hC, rfl⟩ := hB
  have hD : Measurable (fun ω ↦ W t ω - W s ω) :=
    ((hw t).mono (F.le t) le_rfl).sub ((hw s).mono (F.le s) le_rfl)
  have h := congrArg (fun μ : Measure E ↦ μ C) (map_increment_restrict hw hm hst hA)
  rw [Measure.map_apply hD hC, Measure.restrict_apply (hD hC), smul_apply, smul_eq_mul,
    inter_comm] at h
  have hc := congrArg (fun μ : Measure E ↦ μ C) (law_increment hw hm hst).map_eq
  rw [Measure.map_apply hD hC] at hc
  simpa only [hc] using h

end C201.Levy

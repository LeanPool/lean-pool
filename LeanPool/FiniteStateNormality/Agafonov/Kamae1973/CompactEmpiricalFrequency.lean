/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactBernoulliNormality
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Probability.ProductMeasure

/-!
# Empirical measures and continuity sets

Convergence of averages of continuous observables gives weak convergence of
the empirical probability measures. The portmanteau theorem then gives
convergence of frequencies for sets whose frontier has zero limiting mass.

Kamae (1973), Section 1, pp. 121–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

/-- The normalized empirical distribution of the first N points of a
sequence. This is the empirical orbit measure used in the portmanteau
argument of Kamae (1973), Section 1, pp. 121–124. -/
noncomputable def empiricalPointMeasure
    {Y : Type*} [MeasurableSpace Y] (y : ℕ → Y) (N : ℕ) : Measure Y :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range N, Measure.dirac (y i)

/-- Every empirical measure of positive length is a probability measure.
Kamae (1973), Section 1, pp. 121–124. -/
theorem empiricalPointMeasure_isProbabilityMeasure
    {Y : Type*} [MeasurableSpace Y] (y : ℕ → Y) {N : ℕ} (hN : N ≠ 0) :
    IsProbabilityMeasure (empiricalPointMeasure y N) := by
  constructor
  classical
  simpa [empiricalPointMeasure] using
    ENNReal.inv_mul_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N)

private theorem continuous_integrable_of_compact
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν]
    (F : Y → ℝ) (hF : Continuous F) :
    Integrable F ν :=
  BoundedContinuousFunction.integrable ν
    (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)

private theorem empiricalPointMeasure_integral
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (y : ℕ → Y) (N : ℕ) (F : Y → ℝ) (hF : Continuous F) :
    ∫ x, F x ∂empiricalPointMeasure y N =
      (∑ i ∈ Finset.range N, F (y i)) / (N : ℝ) := by
  have hInt : ∀ i ∈ Finset.range N,
      Integrable F (Measure.dirac (y i)) := by
    intro i hi
    let : IsProbabilityMeasure (Measure.dirac (y i)) :=
      Measure.dirac.isProbabilityMeasure
    exact continuous_integrable_of_compact
      (Measure.dirac (y i)) F hF
  calc
    ∫ x, F x ∂empiricalPointMeasure y N =
        ((N : ℝ≥0∞)⁻¹).toReal •
          ∑ i ∈ Finset.range N, ∫ x, F x ∂Measure.dirac (y i) := by
      rw [empiricalPointMeasure, integral_smul_measure,
        integral_finsetSum_measure hInt]
    _ = (N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, F (y i)) := by
      simp [ENNReal.toReal_inv, smul_eq_mul]
    _ = (∑ i ∈ Finset.range N, F (y i)) / (N : ℝ) := by
      rw [div_eq_mul_inv]
      ring

open Classical in
private theorem empiricalPointMeasure_apply
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (y : ℕ → Y) (N : ℕ) (E : Set Y) :
    empiricalPointMeasure y N E =
      (((Finset.range N).filter (fun i => y i ∈ E)).card : ℝ≥0∞) /
        (N : ℝ≥0∞) := by
  classical
  rw [empiricalPointMeasure, smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole, div_eq_mul_inv, mul_comm]

open Classical in
private theorem empiricalPointMeasure_apply_toReal
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (y : ℕ → Y) (N : ℕ) (E : Set Y) :
    (empiricalPointMeasure y N E).toReal =
      (((Finset.range N).filter (fun i => y i ∈ E)).card : ℝ) /
        (N : ℝ) := by
  rw [empiricalPointMeasure_apply]
  simp

private theorem empiricalPointMeasure_tendsto_probability
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (y : ℕ → Y)
    (hy : ∀ F : Y → ℝ, Continuous F →
      Tendsto
        (fun N : ℕ =>
          (∑ i ∈ Finset.range N, F (y i)) / (N : ℝ))
        atTop (𝓝 (∫ x, F x ∂μ))) :
    @Tendsto ℕ (ProbabilityMeasure Y)
      (fun N : ℕ =>
        (⟨empiricalPointMeasure y (N + 1),
          empiricalPointMeasure_isProbabilityMeasure y (Nat.succ_ne_zero N)⟩ :
          ProbabilityMeasure Y))
      atTop
      (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure Y)) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
    (μs := fun N : ℕ => (⟨empiricalPointMeasure y (N + 1),
      empiricalPointMeasure_isProbabilityMeasure y (Nat.succ_ne_zero N)⟩ :
        ProbabilityMeasure Y))
    (μ := (⟨μ, inferInstance⟩ : ProbabilityMeasure Y))).2 ?_
  intro f
  let F : Y → ℝ := fun x => f x
  have hF : Continuous F := f.continuous
  have hshift :
      Tendsto
        (fun N : ℕ =>
          (∑ i ∈ Finset.range (N + 1), F (y i)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (∫ x, F x ∂μ)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 (hy F hF)
  have hint : ∀ N : ℕ,
      (∑ i ∈ Finset.range (N + 1), F (y i)) / ((N + 1 : ℕ) : ℝ) =
        ∫ ω, f ω ∂empiricalPointMeasure y (N + 1) :=
    fun N => (empiricalPointMeasure_integral y (N + 1) F hF).symm
  exact Tendsto.congr hint hshift

open Classical in
/-- If the averages of every continuous observable converge to its integral,
then the empirical frequencies converge on every set with null frontier.
This is the continuity-set implication of the portmanteau theorem, applied
to empirical measures. Kamae (1973), Section 1, pp. 121–124. -/
theorem empiricalFrequency_tendsto_of_null_frontier
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (y : ℕ → Y)
    (hy : ∀ F : Y → ℝ, Continuous F →
      Tendsto
        (fun N : ℕ =>
          (∑ i ∈ Finset.range N, F (y i)) / (N : ℝ))
        atTop (𝓝 (∫ x, F x ∂μ)))
    (E : Set Y) (hE : μ (frontier E) = 0) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun i => y i ∈ E)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (μ E).toReal) := by
  let ν : ProbabilityMeasure Y := ⟨μ, inferInstance⟩
  let νs : ℕ → ProbabilityMeasure Y := fun N =>
    ⟨empiricalPointMeasure y (N + 1),
      empiricalPointMeasure_isProbabilityMeasure y (Nat.succ_ne_zero N)⟩
  have hν : Tendsto νs atTop (𝓝 ν) := by
    simpa [νs, ν] using empiricalPointMeasure_tendsto_probability μ y hy
  have hE' : (ν : Measure Y) (frontier E) = 0 := by
    simpa [ν] using hE
  have hport :
      Tendsto (fun N => (νs N : Measure Y) E) atTop (𝓝 (μ E)) := by
    simpa [ν] using
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        hν hE')
  have hreal :
      Tendsto (fun N => ((νs N : Measure Y) E).toReal) atTop
        (𝓝 (μ E).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ E)).comp hport
  have hshift :
      Tendsto
        (fun N : ℕ =>
          (((Finset.range (N + 1)).filter (fun i => y i ∈ E)).card : ℝ) /
            ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (μ E).toReal) := by
    simpa [νs, empiricalPointMeasure_apply_toReal] using hreal
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

open Classical in
/-- A compact-normal sequence has the expected limiting frequencies for
every finite-window set with null frontier under its Bernoulli marginal.
Kamae (1973), Section 1, pp. 121–124. -/
theorem compactNormal_windowFrequency_tendsto
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (ξ : ℕ → X) (hξ : IsCompactNormal P ξ) (r : ℕ)
    (E : Set (Fin r → X))
    (hE : Measure.pi (fun _ : Fin r => P) (frontier E) = 0) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun i => compactWindow ξ i r ∈ E)).card : ℝ) / (N : ℝ))
      atTop
      (𝓝 ((Measure.pi (fun _ : Fin r => P) E).toReal)) := by
  exact empiricalFrequency_tendsto_of_null_frontier
    (μ := Measure.pi (fun _ : Fin r => P))
    (y := fun i => compactWindow ξ i r)
    (hy := fun F hF => hξ r F hF)
    E hE

open Classical in
/-- A compact-collective sequence has the expected limiting frequencies
for every continuity set of the letter law.
Kamae (1973), Section 1, pp. 121–124. -/
theorem compactCollective_frequency_tendsto
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (ξ : ℕ → X) (τ : ℕ → ℕ)
    (hξ : IsCompactCollective P ξ τ)
    (E : Set X) (hE : P (frontier E) = 0) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun i => ξ (τ i) ∈ E)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (P E).toReal) := by
  exact empiricalFrequency_tendsto_of_null_frontier
    (μ := P)
    (y := fun i => ξ (τ i))
    (hy := fun F hF => hξ F hF)
    E hE

end Agafonov.Kamae1973

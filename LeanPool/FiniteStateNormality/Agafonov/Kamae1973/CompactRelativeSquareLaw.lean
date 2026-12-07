/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRelativeVariance
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SquareTimeStrongLaw
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost-sure square-time cancellation of centered relative windows

The linear second-moment estimate for centered finite windows implies that
their partial sums, divided by square time, converge to zero almost surely.
The probabilistic step is the square-time strong law of Kamae (1973),
Section 1, pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped BigOperators Topology

/-- The absolute value of a finite sum of centered windows is bounded by
the number of summands times a common bound for one window. -/
private theorem relativeCenteredFiniteSum_abs_le
    {X : Type*} [MetricSpace X]
    [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ)
    (B : ℝ)
    (hbound : ∀ i ω,
      |centeredRelativeWindow P q y r F i ω| ≤ B)
    (N : ℕ) (ω : ℕ → X) :
    |∑ i ∈ Finset.range N,
      centeredRelativeWindow P q y r F i ω| ≤ (N : ℝ) * B := by
  calc
    |∑ i ∈ Finset.range N,
        centeredRelativeWindow P q y r F i ω| ≤
      ∑ i ∈ Finset.range N,
        |centeredRelativeWindow P q y r F i ω| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, B := by
      apply Finset.sum_le_sum
      intro i hi
      exact hbound i ω
    _ = (N : ℝ) * B := by
      simp [Finset.sum_const]

/-- The square of a finite centered-window sum is integrable, since the
sum is measurable and bounded on the probability space. -/
private theorem relativeCenteredFiniteSum_square_integrable
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ i ω,
      |centeredRelativeWindow P q y r F i ω| ≤ B)
    (N : ℕ) :
    Integrable
      (fun ω : ℕ → X =>
        (∑ i ∈ Finset.range N,
          centeredRelativeWindow P q y r F i ω) ^ 2)
      (relativeBernoulliMeasure P q y) := by
  let μ := relativeBernoulliMeasure P q y
  let : IsProbabilityMeasure μ := relativeBernoulli_probability P q y
  let S : (ℕ → X) → ℝ := fun ω =>
    ∑ i ∈ Finset.range N, centeredRelativeWindow P q y r F i ω
  have hS : Integrable S μ := by
    dsimp [S]
    exact integrable_finsetSum (Finset.range N) (fun i hi =>
      centeredRelativeWindow_integrable P q y r i F hF)
  have hS_bound (ω : ℕ → X) : |S ω| ≤ (N : ℝ) * B := by
    simpa [S] using
      relativeCenteredFiniteSum_abs_le P q y r F B hbound N ω
  have hmul : Integrable (fun ω : ℕ → X => S ω * S ω) μ := by
    refine Integrable.of_bound
      (hS.aestronglyMeasurable.mul hS.aestronglyMeasurable)
      (((N : ℝ) * B) ^ 2)
      (Filter.Eventually.of_forall fun ω => ?_)
    calc
      ‖S ω * S ω‖ = |S ω| * |S ω| := by
        simp [Real.norm_eq_abs]
      _ ≤ ((N : ℝ) * B) * ((N : ℝ) * B) :=
        mul_le_mul (hS_bound ω) (hS_bound ω)
          (abs_nonneg _) (by positivity)
      _ = ((N : ℝ) * B) ^ 2 := by ring
  simpa [S, μ, pow_two] using hmul

/-- Almost surely, centered relative-window sums divided by square time
converge to zero. This is the square-time consequence of the linear
second-moment bound in Kamae (1973), Section 1, pp. 123–124. -/
theorem relativeCenteredSquareAverage_ae
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    ∀ᵐ ω ∂(relativeBernoulliMeasure P q y),
      Tendsto
        (fun k : ℕ =>
          (∑ i ∈ Finset.range (k * k),
            centeredRelativeWindow P q y r F i ω) /
            ((k * k : ℕ) : ℝ))
        atTop (𝓝 0) := by
  classical
  let μ := relativeBernoulliMeasure P q y
  let : IsProbabilityMeasure μ := relativeBernoulli_probability P q y
  obtain ⟨B, hB, hbound⟩ :=
    centeredRelativeWindow_uniformBound P q y r F hF
  obtain ⟨C, hC, hsecond⟩ :=
    relativeCenteredSum_secondMoment_le P q y r F hF
  let S : ℕ → (ℕ → X) → ℝ := fun N ω =>
    ∑ i ∈ Finset.range N, centeredRelativeWindow P q y r F i ω
  have hint : ∀ N : ℕ, Integrable (fun ω => S N ω ^ 2) μ := by
    intro N
    simpa [S, μ] using
      relativeCenteredFiniteSum_square_integrable
        P q y r F hF B hB hbound N
  have hCbound : ∀ N : ℕ,
      (∫ ω : ℕ → X, S N ω ^ 2 ∂μ) ≤ C * (N : ℝ) := by
    intro N
    simpa [S, μ] using hsecond N
  have hresult :=
    ae_tendsto_div_sq_of_secondMoment_le μ S hint C hCbound
  simpa [μ] using hresult


end Agafonov.Kamae1973

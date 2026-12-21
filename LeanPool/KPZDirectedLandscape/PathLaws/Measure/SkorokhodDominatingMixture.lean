/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A common dominating probability for the laws in a Skorokhod construction. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PathLaws

/-- A countable family of probabilities is dominated by one probability. The construction
uses `Measure.absolutelyContinuous_sum_right` and geometric weights. -/
theorem exists_probability_dominating_sequence
    {X : Type*} [MeasurableSpace X] (μ : ℕ → ProbabilityMeasure X) :
    ∃ ν : ProbabilityMeasure X, ∀ n, (μ n : Measure X) ≪ (ν : Measure X) := by
  let w : ℕ → ℝ≥0∞ := fun n => (2 : ℝ≥0∞)⁻¹ ^ (n + 1)
  -- The geometric weights have total mass one.
  have hw_sum : ∑' n, w n = 1 := by
    simp only [w]
    rw [ENNReal.tsum_geometric_add_one]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  -- Thus the sum of the weighted probability measures is a probability.
  have hmass :
      (Measure.sum (fun n => w n • (μ n : Measure X))) Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa using hw_sum
  let ν : ProbabilityMeasure X :=
    ⟨Measure.sum (fun n => w n • (μ n : Measure X)), ⟨hmass⟩⟩
  refine ⟨ν, fun n => ?_⟩
  change (μ n : Measure X) ≪
    Measure.sum (fun k => w k • (μ k : Measure X))
  -- Each positive weighted summand dominates its original law and is dominated by the sum.
  have hwn : w n ≠ 0 := by
    simp [w]
  exact Measure.absolutelyContinuous_sum_right n (Measure.absolutelyContinuous_smul hwn)

/-- Adjoining a limit law to a sequence in `exists_probability_dominating_sequence`
produces a common probability whose almost-everywhere properties hold for every law. -/
theorem exists_probability_dominating_limit_and_sequence
    {X : Type*} [MeasurableSpace X] (μ : ℕ → ProbabilityMeasure X)
    (μ₀ : ProbabilityMeasure X) :
    ∃ ν : ProbabilityMeasure X, ∀ p : X → Prop,
      (∀ᵐ x ∂(ν : Measure X), p x) →
        (∀ᵐ x ∂(μ₀ : Measure X), p x) ∧
          ∀ n, ∀ᵐ x ∂(μ n : Measure X), p x := by
  -- Place the limit at zero and the sequence at successor indices.
  let laws : ℕ → ProbabilityMeasure X := fun n => Nat.casesOn n μ₀ μ
  obtain ⟨ν, hν⟩ := exists_probability_dominating_sequence laws
  refine ⟨ν, fun p hp => ⟨?_, fun n => ?_⟩⟩
  · exact (hν 0).ae_le hp
  · exact (hν (n + 1)).ae_le hp

end PathLaws

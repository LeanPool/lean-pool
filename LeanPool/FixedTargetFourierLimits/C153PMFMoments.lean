/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Positivity

/-! Integrals and absolutely summable real moments of countable probability masses. -/

@[expose] public section

open MeasureTheory

namespace C153.PMFMoments

private theorem toMeasure_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) :
    p.toMeasure = Measure.sum (fun a => p a • Measure.dirac a) := by
  ext s hs
  rw [p.toMeasure_apply_eq_tsum _, Measure.sum_apply _ hs]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ s
  · simp [Measure.dirac_apply' _ hs, ha]
  · simp [Measure.dirac_apply' _ hs, ha]

/-- Point masses of a probability law sum to one as real numbers. -/
theorem hasSum_mass {α : Type*} (p : PMF α) : HasSum (fun a => (p a).toReal) 1 := by
  have h := ENNReal.hasSum_toReal p.tsum_coe_ne_top
  rwa [← ENNReal.tsum_toReal_eq (p.apply_ne_top), p.tsum_coe, ENNReal.toReal_one] at h

/-- The absolute-weighted PMF expectation is summable when its integrand is integrable. -/
theorem summable_abs_moment {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ)
    (hf : Integrable f p.toMeasure) : Summable (fun x => (p x).toReal * |f x|) := by
  rw [toMeasure_sum_dirac p] at hf
  simpa only [Real.norm_eq_abs] using hf.summable_of_dirac

/-- For a real variable with finite second moment, the first moment is integrable. -/
theorem integrable_of_sq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ)
    (hf : Integrable (fun a => f a ^ 2) p.toMeasure) : Integrable f p.toMeasure := by
  have hbound (x : α) : ‖f x‖ ≤ 1 + f x ^ 2 := by
    rw [Real.norm_eq_abs, ← sq_abs]
    nlinarith [sq_nonneg (|f x| - 1)]
  exact ((integrable_const (1 : ℝ)).add hf).mono'
    (measurable_of_countable f).aestronglyMeasurable (Filter.Eventually.of_forall hbound)

end C153.PMFMoments

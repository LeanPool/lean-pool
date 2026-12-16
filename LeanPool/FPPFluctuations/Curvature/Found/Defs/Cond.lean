/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Coordinate refills and conditioning on the exterior of a set. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

variable {ι : Type*}

/-- Replace exactly the coordinates in `S` (the hole) by those of `ξ`. -/
noncomputable def refill (S : Set ι) (x ξ : ι → ℝ≥0) : ι → ℝ≥0 := by
  classical
  exact fun i => if i ∈ S then ξ i else x i

/-- The conditional probability of `A` given the coordinates outside `S`, at the exterior of `x`:
the section integral over the hole coordinates under the product law (pl:4192, pl:4985). -/
noncomputable def condOutside (ν : ι → Measure ℝ≥0)
    (S : Set ι) (A : Set (ι → ℝ≥0)) (x : ι → ℝ≥0) : ℝ≥0∞ :=
  Measure.infinitePi ν {ξ | refill S x ξ ∈ A}

/-- The conditional expectation of a nonnegative function given the outside of `S`. -/
noncomputable def condOutsideLIntegral (ν : ι → Measure ℝ≥0)
    (S : Set ι) (f : (ι → ℝ≥0) → ℝ≥0∞) (x : ι → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ξ, f (refill S x ξ) ∂Measure.infinitePi ν

/-- A set of configurations is determined by the coordinates outside `S`. -/
def IsDeterminedOutside (S : Set ι) (B : Set (ι → ℝ≥0)) : Prop :=
  ∀ x y : ι → ℝ≥0, (∀ i ∉ S, x i = y i) → (x ∈ B ↔ y ∈ B)

theorem refill_apply_of_mem {S : Set ι} (x ξ : ι → ℝ≥0) {i : ι} (hi : i ∈ S) :
    refill S x ξ i = ξ i := by
  classical
  simp only [refill, ite_eq_left hi]

theorem refill_apply_of_notMem {S : Set ι} (x ξ : ι → ℝ≥0) {i : ι} (hi : i ∉ S) :
    refill S x ξ i = x i := by
  classical
  simp only [refill, ite_eq_right hi]

theorem measurable_refill (S : Set ι) :
    Measurable (fun q : (ι → ℝ≥0) × (ι → ℝ≥0) => refill S q.1 q.2) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ S
  · simpa only [refill_apply_of_mem _ _ hi] using measurable_snd.eval (a := i)
  · simpa only [refill_apply_of_notMem _ _ hi] using measurable_fst.eval (a := i)

end FPPCurvature

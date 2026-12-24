/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Event bounds control half the total variation between probability measures. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PathLaws

/-- A uniform bound on probability differences over measurable events bounds half
of the signed total variation mass, as used in `prop:m2mbasic(v)`. -/
theorem totalVariation_sub_div_two_le_of_apply_bound
    {E : Type*} [MeasurableSpace E] (Q R : ProbabilityMeasure E) (C : ℝ≥0∞)
    (h : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal (abs (((Q : Measure E) A).toReal -
        ((R : Measure E) A).toReal)) ≤ C) :
    ((Q : Measure E).toSignedMeasure -
      (R : Measure E).toSignedMeasure).totalVariation univ / 2 ≤ C := by
  let s := (Q : Measure E).toSignedMeasure - (R : Measure E).toSignedMeasure
  -- Express the event bound as a bound on the signed measure's extended norm.
  have hevent (A : Set E) (hA : MeasurableSet A) : ‖s A‖ₑ ≤ C := by
    simpa only [s, Measure.toSignedMeasure_sub_apply hA, measureReal_def,
      Real.eNorm_eq_ofReal_abs] using h A hA
  -- Approximate attainment of variation reduces its bound to one measurable event.
  have hvariation : s.variation univ ≤ 2 * C := by
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    obtain ⟨A, _, hA, haA⟩ :=
      s.exists_subset_lt_eNorm_apply_of_lt_variation MeasurableSet.univ ha
    have hmul : 2 * ‖s A‖ₑ ≤ 2 * C := by
      gcongr
      exact hevent A hA
    exact (haA.trans_le hmul).le
  -- Translate signed variation to total variation and divide by two.
  rw [SignedMeasure.totalVariation_eq_variation]
  exact (ENNReal.div_le_iff' (by norm_num) (by norm_num)).2 hvariation

end PathLaws

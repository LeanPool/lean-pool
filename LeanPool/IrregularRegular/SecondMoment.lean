/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic

/-! The dependency-neighborhood second-moment bound used in Lemma 5.2. -/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace IrregularRegular

private theorem indicator_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    MemLp (A.indicator (1 : Ω → ℝ)) 2 μ :=
  (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet

/-- The covariance of the indicators of two events is bounded above by the
probability of the first event; no independence is needed for this bound. -/
theorem covariance_indicator_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[A.indicator (1 : Ω → ℝ), B.indicator (1 : Ω → ℝ); μ] ≤ μ.real A := by
  rw [covariance_eq_sub (indicator_memLp μ hA) (indicator_memLp μ hB),
    integral_indicator_one hA, integral_indicator_one hB]
  have hprod : A.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ) =
      (A ∩ B).indicator (1 : Ω → ℝ) := by
    funext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [Set.indicator, ha, hb]
  rw [hprod, integral_indicator_one (hA.inter hB)]
  exact (sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans
    (measureReal_mono Set.inter_subset_left)

/-- If the indicator at `i` is independent of those outside a set of at most `D`
indices, the variance of the number of occurring events is at most `D` times
its expectation. The index sets may include `i` itself. -/
theorem variance_count_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (dep : ι → Finset ι) (D : ℕ)
    (hD : ∀ i ∈ I, (dep i).card ≤ D)
    (hind : ∀ i ∈ I, ∀ j ∈ I, j ∉ dep i →
      (A i).indicator (1 : Ω → ℝ) ⟂ᵢ[μ] (A j).indicator (1 : Ω → ℝ)) :
    Var[fun ω => ∑ i ∈ I, (A i).indicator (1 : Ω → ℝ) ω; μ] ≤
      (D : ℝ) * ∑ i ∈ I, μ.real (A i) := by
  classical
  rw [variance_fun_sum' (fun i _ => indicator_memLp μ (hA i)), mul_sum]
  apply sum_le_sum
  intro i hi
  have hpt (j : ι) (hj : j ∈ I) :
      cov[(A i).indicator (1 : Ω → ℝ), (A j).indicator (1 : Ω → ℝ); μ] ≤
        if j ∈ dep i then μ.real (A i) else 0 := by
    split
    · exact covariance_indicator_le μ (hA i) (hA j)
    · exact ((hind i hi j hj ‹j ∉ dep i›).covariance_eq_zero
        (indicator_memLp μ (hA i)) (indicator_memLp μ (hA j))).le
  calc
    _ ≤ ∑ j ∈ I, (if j ∈ dep i then μ.real (A i) else 0) := sum_le_sum hpt
    _ ≤ _ := by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (card_le_card inter_subset_right).trans (hD i hi)) measureReal_nonneg

end IrregularRegular

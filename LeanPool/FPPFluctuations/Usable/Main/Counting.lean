/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Counting failed tests using their dyadic ranks. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FPPFluctuations.Usable

noncomputable section

open Classical in
/-- Each failed test contributes one to the count. -/
def usableFailureCount {ι Ω : Type*} (T : Finset ι) (E : ι → Set Ω) (ω : Ω) : ℕ :=
  (T.filter fun i => ω ∈ E i).card

theorem usable_failureCount_eq_sum {ι Ω : Type*} (T : Finset ι) (E : ι → Set Ω) (ω : Ω) :
    usableFailureCount T E ω = ∑ i ∈ T, (E i).indicator (fun _ => (1 : ℕ)) ω := by
  classical
  simp only [usableFailureCount, Finset.card_eq_sum_ones, Finset.sum_filter, Set.indicator]

theorem usable_measurable_failureCount {ι Ω : Type*} [MeasurableSpace Ω]
    (T : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ T, MeasurableSet (E i)) :
    Measurable (usableFailureCount T E) := by
  simp only [funext (usable_failureCount_eq_sum T E)]
  exact Finset.measurable_sum _ fun i hi => measurable_const.indicator (hE i hi)

theorem usable_lintegral_exp_failureCount {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i ∈ T, MeasurableSet (E i)) (rank : ι → ℕ)
    (hrank : Set.InjOn rank ↑T) {t : ℝ} (ht : 0 ≤ t) (ε : ℝ≥0∞)
    (htail : ∀ i ∈ T, ENNReal.ofReal (Real.exp (t * (rank i + 1))) * μ (E i) ≤ ε) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * usableFailureCount T E ω)) ∂μ) ≤
      1 + T.card * ε := by
  classical
  let W := fun i : ι => ENNReal.ofReal (Real.exp (t * (rank i + 1)))
  let F := fun i : ι => (E i).indicator (fun _ : Ω => W i)
  have hF : ∀ i ∈ T, Measurable (F i) := fun i hi => measurable_const.indicator (hE i hi)
  have hS : Measurable (fun ω => ∑ i ∈ T, F i ω) := Finset.measurable_sum _ hF
  have hp (ω : Ω) : ENNReal.ofReal (Real.exp (t * usableFailureCount T E ω)) ≤
      1 + ∑ i ∈ T, F i ω := by
    let B := T.filter fun i => ω ∈ E i
    change ENNReal.ofReal (Real.exp (t * B.card)) ≤ _
    by_cases hB : B.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image B rank hB
      have hTi := (Finset.mem_filter.mp hi).1
      have hc : B.card ≤ rank i + 1 := by
        rw [← Finset.card_range (rank i + 1)]
        apply Finset.card_le_card_of_injOn rank
        · intro a ha
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax a ha))
        · exact hrank.mono fun a ha => (Finset.mem_filter.mp ha).1
      have hWi : F i ω = W i := indicator_of_mem (Finset.mem_filter.mp hi).2 _
      apply le_trans _ (le_add_self : (∑ i ∈ T, F i ω) ≤ 1 + _)
      calc
        _ ≤ W i := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) ht))
        _ = F i ω := hWi.symm
        _ ≤ ∑ a ∈ T, F a ω := Finset.single_le_sum (f := fun a => F a ω)
          (fun _ _ => zero_le) hTi
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_self_add
  calc
    _ ≤ ∫⁻ ω, 1 + ∑ i ∈ T, F i ω ∂μ := lintegral_mono hp
    _ = 1 + ∑ i ∈ T, W i * μ (E i) := by
      rw [lintegral_add_right (fun _ => 1) hS, lintegral_const, measure_univ, mul_one,
        lintegral_finsetSum _ hF]
      congr 1
      exact Finset.sum_congr rfl fun i hi => lintegral_indicator_const (hE i hi) _
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ ∑ _ ∈ T, ε := Finset.sum_le_sum htail
        _ = _ := by simp

end

end FPPFluctuations.Usable

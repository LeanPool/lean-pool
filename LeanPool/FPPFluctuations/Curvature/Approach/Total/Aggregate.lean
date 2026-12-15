/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Integration
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Count
import LeanPool.FPPFluctuations.Curvature.Approach.Total.SumMoments

/-! The finite covering argument in the moment bound, with an exceptional set. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FPPCurvature

open Classical in
theorem encounter_cover_moment_root {Ω α ι β : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Finset ι) (A : Finset α) (E : Ω → Finset α) (hE : ∀ ω, E ω ⊆ A)
    (z : ι → α → β) (S : ι → β → Set Ω) (hS : ∀ r b, MeasurableSet (S r b))
    (M : ι → ℕ) (hM : ∀ r ∈ R, ∀ b, (A.filter fun o => z r o = b).card ≤ M r)
    (B : Set Ω)
    (hcover : ∀ ω ∉ B, ∀ o ∈ E ω, ∃ r ∈ R, ω ∈ S r (z r o))
    (j : ℕ) (hj : 1 ≤ j) (C : ℝ≥0∞)
    (hmoment : ∀ r ∈ R, (∫⁻ ω, (∑ b ∈ A.image (z r),
      (S r b).indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ j ∂P) ≤ C) :
    encounterMomentRoot P j (fun ω => ((E ω).card : ℝ≥0∞)) ≤
      (A.card : ℝ≥0∞) * P B ^ (1 / (j : ℝ)) +
        ∑ r ∈ R, (M r : ℝ≥0∞) * C ^ (1 / (j : ℝ)) := by
  let V (r : ι) (ω : Ω) : ℝ≥0∞ :=
    ∑ b ∈ A.image (z r), (S r b).indicator (fun _ => (1 : ℝ≥0∞)) ω
  let U (r : ι) (ω : Ω) : ℝ≥0∞ := (M r : ℝ≥0∞) * V r ω
  let Bad := (toMeasurable P B).indicator (fun _ => (A.card : ℝ≥0∞))
  have hVm (r : ι) : Measurable (V r) :=
    Finset.measurable_sum _ fun b _ => Measurable.indicator measurable_const (hS r b)
  have hUm (r : ι) : Measurable (U r) := measurable_const.mul (hVm r)
  have hBm : Measurable Bad := Measurable.indicator measurable_const (measurableSet_toMeasurable _
    _)
  have hsum : Measurable (∑ r ∈ R, U r) := by
    simp only [Finset.sum_fn]
    exact Finset.measurable_sum _ fun r _ => hUm r
  have hp : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp₀ : (0 : ℝ) < j := zero_lt_one.trans_le hp
  have hpt (ω : Ω) : ((E ω).card : ℝ≥0∞) ≤ (Bad + ∑ r ∈ R, U r) ω := by
    by_cases h : ω ∈ toMeasurable P B
    · have hcard : ((E ω).card : ℝ≥0∞) ≤ A.card := by exact_mod_cast Finset.card_le_card (hE ω)
      exact hcard.trans (by simp only [Pi.add_apply, Bad, indicator_of_mem h]; exact le_self_add)
    · have hnot : ω ∉ B := fun h' => h (subset_toMeasurable P B h')
      have hc := encounter_count_cover_le (E ω) R (fun r => A.image (z r)) z
        (fun r b => ω ∈ S r b) M
        (fun o ho => by
          obtain ⟨r, hr, hS⟩ := hcover ω hnot o ho
          exact ⟨r, hr, Finset.mem_image_of_mem (z r) (hE ω ho), hS⟩)
        (fun r hr b _ => (Finset.card_le_card
          (Finset.filter_subset_filter _ (hE ω))).trans (hM r hr b))
      have hc' : ((E ω).card : ℝ≥0∞) ≤
          ∑ r ∈ R, (M r : ℝ≥0∞) * (((A.image (z r)).filter fun b => ω ∈ S r b).card : ℝ≥0∞) := by
        exact_mod_cast hc
      simpa only [Pi.add_apply, Bad, indicator_of_notMem h, zero_add, Finset.sum_apply, U, V,
        encounter_test_count_eq_sum] using hc'
  refine (encounterMomentRoot_mono P hp₀ hpt).trans
    ((encounterMomentRoot_add_le P hp hBm hsum).trans ?_)
  rw [encounterMomentRoot_exception P hp₀ _ (measurableSet_toMeasurable _ _), measure_toMeasurable]
  refine add_le_add_right (le_trans (encounterMomentRoot_sum_le P hp R U hUm) ?_) _
  refine Finset.sum_le_sum fun r hr => ?_
  dsimp only [U]
  rw [encounterMomentRoot_const_mul P hp₀ _ (hVm r)]
  refine mul_le_mul' le_rfl ?_
  exact ENNReal.rpow_le_rpow (by simpa only [← ENNReal.rpow_natCast] using hmoment r hr)
    (one_div_nonneg.mpr hp₀.le)

end FPPCurvature

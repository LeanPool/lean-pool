/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Averaging
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import Mathlib.Tactic.Linarith

/-! Combine old-weight failures, joint replacement failures, and exterior probabilities. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open Classical in
/-- Apply the refill averaging estimate after discarding shell-test and layer-end exceptions.
The input bounds are per fine location. -/
theorem resample_measure_failures_le {ι : Type*} (ν : ι → Measure ℝ≥0)
    [∀ e, IsProbabilityMeasure (ν e)]
    (R : Finset ℕ) (H : ℕ → Set ι) (G : ℕ → Set (ι → ℝ≥0))
    (Old Test : ℕ → (ι → ℝ≥0) → Prop) (End : Set (ι → ℝ≥0))
    (hG : ∀ j ∈ R, MeasurableSet (G j)) (hEnd : MeasurableSet End)
    (hgood : ∀ j ∈ R, ∀ x ∈ End, Test j x → Old j x ∧ x ∈ G j)
    {δ : ℝ} (hδ : 0 < δ) {E F : ℝ≥0∞}
    (hE : Measure.infinitePi ν Endᶜ ≤ E)
    (hF : Measure.infinitePi ν {x | (δ / 40) * (R.card : ℝ) <
      ((R.filter fun j => ¬ Test j x).card : ℝ)} ≤ F)
    (hjoint : ((Measure.infinitePi ν).prod (Measure.infinitePi ν)) {q |
      (δ / 40) * (R.card : ℝ) < ((R.filter fun j => ¬ Test j (refill (H j) q.1 q.2)).card : ℝ)} ≤ F)
      :
    Measure.infinitePi ν {x | δ * (R.card : ℝ) <
        ((R.filter fun j => ¬ (Old j x ∧ x ∈ G j ∧
          ENNReal.ofReal (9 / 10) ≤ condOutside ν (H j) (G j) x)).card : ℝ)} ≤
      (E + F) + (ENNReal.ofReal (δ / 40))⁻¹ * (F + (R.card : ℝ≥0∞) * E) := by
  let P := Measure.infinitePi ν
  let U := {x | (δ / 40) * (R.card : ℝ) < ((R.filter fun j => ¬ Test j x).card : ℝ)}
  let V := {x | (δ / 2) * (R.card : ℝ) <
      ((R.filter fun j => condOutside ν (H j) (G j) x < ENNReal.ofReal (9 / 10)).card : ℝ)}
  let J := {q : (ι → ℝ≥0) × (ι → ℝ≥0) |
    (δ / 40) * (R.card : ℝ) < ((R.filter fun j => ¬ Test j (refill (H j) q.1 q.2)).card : ℝ)}
  let A (j : ℕ) : Set ((ι → ℝ≥0) × (ι → ℝ≥0)) :=
    (fun q => refill (H j) q.1 q.2) ⁻¹' Endᶜ
  have hcover : {x | δ * (R.card : ℝ) <
        ((R.filter fun j => ¬ (Old j x ∧ x ∈ G j ∧
          ENNReal.ofReal (9 / 10) ≤ condOutside ν (H j) (G j) x)).card : ℝ)} ⊆
      Endᶜ ∪ U ∪ V := by
    intro x hx
    by_contra h
    simp only [mem_union, not_or] at h
    obtain ⟨⟨hxE, hxU⟩, hxV⟩ := h
    change x ∉ Endᶜ at hxE
    have hend : x ∈ End := of_not_not hxE
    change ¬ (δ / 40) * (R.card : ℝ) < ((R.filter fun j => ¬ Test j x).card : ℝ) at hxU
    change ¬ (δ / 2) * (R.card : ℝ) <
      ((R.filter fun j => condOutside ν (H j) (G j) x < ENNReal.ofReal (9 / 10)).card : ℝ) at hxV
    have hsub : (R.filter fun j => ¬ (Old j x ∧ x ∈ G j ∧
          ENNReal.ofReal (9 / 10) ≤ condOutside ν (H j) (G j) x)) ⊆
        (R.filter fun j => ¬ Test j x) ∪
          (R.filter fun j => condOutside ν (H j) (G j) x < ENNReal.ofReal (9 / 10)) := by
      intro j hj
      obtain ⟨hjR, hjbad⟩ := Finset.mem_filter.mp hj
      apply Finset.mem_union.mpr
      by_cases hjT : Test j x
      · obtain ⟨hold, hG'⟩ := hgood j hjR x hend hjT
        exact Or.inr (Finset.mem_filter.mpr ⟨hjR, lt_of_not_ge fun hcond => hjbad ⟨hold, hG',
        hcond⟩⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hjR, hjT⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    have hc' : (((R.filter fun j => ¬ (Old j x ∧ x ∈ G j ∧
          ENNReal.ofReal (9 / 10) ≤ condOutside ν (H j) (G j) x)).card : ℕ) : ℝ) ≤
        ((R.filter fun j => ¬ Test j x).card : ℝ) +
          ((R.filter fun j => condOutside ν (H j) (G j) x < ENNReal.ofReal (9 / 10)).card : ℝ) :=
      by exact_mod_cast hc
    change δ * (R.card : ℝ) < _ at hx
    nlinarith only [hc', hx, le_of_not_gt hxU, le_of_not_gt hxV,
      mul_nonneg hδ.le (Nat.cast_nonneg R.card)]
  have hjcover : {q : (ι → ℝ≥0) × (ι → ℝ≥0) | (δ / 40) * (R.card : ℝ) <
        ((R.filter fun j => refill (H j) q.1 q.2 ∉ G j).card : ℝ)} ⊆ J ∪ ⋃ j ∈ R, A j := by
    intro q hq
    by_contra h
    simp only [mem_union, not_or] at h
    obtain ⟨hqJ, hqA⟩ := h
    have hj (j : ℕ) (hj : j ∈ R) : refill (H j) q.1 q.2 ∈ End := by
      by_contra he
      exact hqA (mem_iUnion₂.mpr ⟨j, hj, he⟩)
    have hc : (R.filter fun j => refill (H j) q.1 q.2 ∉ G j) ⊆
        (R.filter fun j => ¬ Test j (refill (H j) q.1 q.2)) := by
      intro j hj'
      obtain ⟨hjR, hjG⟩ := Finset.mem_filter.mp hj'
      exact Finset.mem_filter.mpr ⟨hjR, fun ht => hjG (hgood j hjR _ (hj j hjR) ht).2⟩
    apply hqJ
    change (δ / 40) * (R.card : ℝ) < ((R.filter fun j => ¬ Test j (refill (H j) q.1 q.2)).card : ℝ)
    exact hq.trans_le (Nat.cast_le.mpr (Finset.card_le_card hc))
  have hJ : (P.prod P) (J ∪ ⋃ j ∈ R, A j) ≤ F + (R.card : ℝ≥0∞) * E := by
    refine (measure_union_le _ _).trans (add_le_add hjoint ?_)
    calc
      _ ≤ ∑ j ∈ R, (P.prod P) (A j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ R, E := Finset.sum_le_sum fun j _ =>
        ((measurePreserving_refill ν (H j)).measure_preimage hEnd.compl.nullMeasurableSet).trans_le
        hE
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hV : P V ≤ (ENNReal.ofReal (δ / 40))⁻¹ * (F + (R.card : ℝ≥0∞) * E) := by
    have hh := resample_measure_conditional_failures_le ν R H G hG (δ := δ / 2) (by positivity)
    rw [show δ / 2 / 20 = δ / 40 by ring] at hh
    exact hh.trans (mul_le_mul_right ((measure_mono hjcover).trans hJ) _)
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hE hF)) hV))

end FPPCurvature

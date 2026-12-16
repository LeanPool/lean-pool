/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-! Transfer a joint bound on the number of failed refills to an exterior probability bound
(pl:4167–4169). -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open Classical in
/-- If too many holes have conditional failure probability above `1/10`, then a common fresh
field fails in more than a `δ / 20` fraction of holes with probability at least `δ / 20`. -/
theorem resample_measure_conditional_failures_le {ι J : Type*}
    (ν : ι → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)]
    (R : Finset J) (S : J → Set ι) (G : J → Set (ι → ℝ≥0))
    (hG : ∀ j ∈ R, MeasurableSet (G j)) {δ : ℝ} (hδ : 0 < δ) :
    Measure.infinitePi ν
      {x | δ * (R.card : ℝ) <
        ((R.filter fun j => condOutside ν (S j) (G j) x < ENNReal.ofReal (9 / 10)).card : ℝ)} ≤
      (ENNReal.ofReal (δ / 20))⁻¹ *
        ((Measure.infinitePi ν).prod (Measure.infinitePi ν))
          {q : (ι → ℝ≥0) × (ι → ℝ≥0) | (δ / 20) * (R.card : ℝ) <
            ((R.filter fun j => refill (S j) q.1 q.2 ∉ G j).card : ℝ)} := by
  let P := Measure.infinitePi ν
  let A (j : J) : Set ((ι → ℝ≥0) × (ι → ℝ≥0)) :=
    (fun q => refill (S j) q.1 q.2) ⁻¹' (G j)ᶜ
  let N (q : (ι → ℝ≥0) × (ι → ℝ≥0)) : ℝ≥0∞ :=
    ((R.filter fun j => q ∈ A j).card : ℕ)
  let d := ENNReal.ofReal (δ / 20)
  let B := {q | d * (R.card : ℝ≥0∞) < N q}
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hN_eq q : N q = ∑ j ∈ R, (A j).indicator (fun _ => (1 : ℝ≥0∞)) q :=
    encounter_test_count_eq_sum R A q
  have hA j (hj : j ∈ R) : MeasurableSet (A j) := (measurable_refill (S j)) (hG j hj).compl
  have hN : Measurable N := by
    rw [show N = _ from funext hN_eq]
    exact Finset.measurable_sum R fun j hj => measurable_const.indicator (hA j hj)
  have hB : MeasurableSet B := measurableSet_lt measurable_const hN
  have hB_eq :
      B = {q : (ι → ℝ≥0) × (ι → ℝ≥0) | (δ / 20) * (R.card : ℝ) <
            ((R.filter fun j => refill (S j) q.1 q.2 ∉ G j).card : ℝ)} := by
    ext q
    change d * (R.card : ℝ≥0∞) < N q ↔ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have he : N q = ((R.filter fun j => refill (S j) q.1 q.2 ∉ G j).card : ℝ≥0∞) := by
      unfold N
      congr 3
    rw [he, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    rfl
  rw [← hB_eq]
  let E := {x | δ * (R.card : ℝ) <
        ((R.filter fun j => condOutside ν (S j) (G j) x < ENNReal.ofReal (9 / 10)).card : ℝ)}
  have hsection (x : ι → ℝ≥0) (hx : x ∈ E) : d ≤ P (Prod.mk x ⁻¹' B) := by
    let bad := R.filter fun j => condOutside ν (S j) (G j) x < ENNReal.ofReal (9 / 10)
    change δ * (R.card : ℝ) < (bad.card : ℝ) at hx
    have hc : (R.card : ℝ≥0∞) ≠ 0 := by
      intro h
      have hR : R.card = 0 := by exact_mod_cast h
      have hb : bad.card = 0 := Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans_eq hR)
      rw [hR, hb, Nat.cast_zero, mul_zero] at hx
      exact (lt_irrefl 0 hx)
    have hmean : d * (R.card : ℝ≥0∞) + d * (R.card : ℝ≥0∞) ≤
        ∫⁻ ξ, N (x, ξ) ∂P := by
      calc
        _ ≤ (bad.card : ℝ≥0∞) * ENNReal.ofReal (1 / 10) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [d] at *
          nlinarith only [hx]
        _ ≤ ∑ j ∈ R, P (Prod.mk x ⁻¹' A j) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine (Finset.sum_le_sum (s := bad) fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
          have h := (Finset.mem_filter.mp hj).2
          have hm : MeasurableSet {ξ | refill (S j) x ξ ∈ G j} :=
            ((measurable_refill (S j)).comp measurable_prodMk_left) (hG j (Finset.mem_filter.mp
            hj).1)
          change P {ξ | refill (S j) x ξ ∈ G j} < ENNReal.ofReal (9 / 10) at h
          change ENNReal.ofReal (1 / 10) ≤ P ({ξ | refill (S j) x ξ ∈ G j}ᶜ)
          rw [measure_compl hm (measure_ne_top P _), measure_univ]
          refine le_trans ?_ (tsub_le_tsub_left h.le _)
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 9 / 10)]
          norm_num
        _ = _ := by
          simp_rw [hN_eq]
          rw [lintegral_finsetSum]
          · refine Finset.sum_congr rfl fun j hj => ?_
            simpa only [one_mul] using
              (lintegral_indicator_const_comp (μ := P) (f := Prod.mk x)
                measurable_prodMk_left (hA j hj) (1 : ℝ≥0∞)).symm
          · exact fun j hj => (measurable_const.indicator (hA j hj)).comp measurable_prodMk_left
    have hupper : (∫⁻ ξ, N (x, ξ) ∂P) ≤
        d * (R.card : ℝ≥0∞) + (R.card : ℝ≥0∞) * P (Prod.mk x ⁻¹' B) := by
      calc
        _ ≤ ∫⁻ ξ, d * (R.card : ℝ≥0∞) +
            (Prod.mk x ⁻¹' B).indicator (fun _ => (R.card : ℝ≥0∞)) ξ ∂P := by
          apply lintegral_mono
          intro ξ
          dsimp only
          by_cases h : (x, ξ) ∈ B
          · rw [indicator_of_mem (show ξ ∈ Prod.mk x ⁻¹' B from h)]
            exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (le_add_self)
          · rw [indicator_of_notMem (show ξ ∉ Prod.mk x ⁻¹' B from h), add_zero]
            exact le_of_not_gt h
        _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_const (measurable_prodMk_left hB)]
    have hbnd := hmean.trans hupper
    have hfin : d * (R.card : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.natCast_ne_top _)
    have h := (ENNReal.add_le_add_iff_left hfin).mp hbnd
    exact (ENNReal.mul_le_mul_iff_right hc (ENNReal.natCast_ne_top _)).mp
      (by simpa only [mul_comm (R.card : ℝ≥0∞)] using h)
  have hpoint (x : ι → ℝ≥0) : E.indicator (fun _ => d) x ≤ P (Prod.mk x ⁻¹' B) := by
    by_cases hx : x ∈ E
    · simpa only [indicator_of_mem hx] using hsection x hx
    · simp only [indicator_of_notMem hx, zero_le]
  have hE : MeasurableSet E := by
    let K (j : J) := {x | condOutside ν (S j) (G j) x < ENNReal.ofReal (9 / 10)}
    have hK j (hj : j ∈ R) : MeasurableSet (K j) :=
      measurableSet_lt (measurable_condOutside ν _ (hG j hj)) measurable_const
    have heq : E = {x | ENNReal.ofReal (δ * R.card) <
        ∑ j ∈ R, (K j).indicator (fun _ => (1 : ℝ≥0∞)) x} := by
      ext x
      change _ ↔ ENNReal.ofReal (δ * R.card) < ∑ j ∈ R, (K j).indicator (fun _ => 1) x
      rw [← encounter_test_count_eq_sum R K x, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
      apply Iff.of_eq
      simp only [E, mem_ofPred_eq]
      congr 3
      ext j
      simp only [Finset.mem_filter, K, mem_ofPred_eq]
    rw [heq]
    exact measurableSet_lt measurable_const
      (Finset.measurable_sum R fun j hj => measurable_const.indicator (hK j hj))
  have h : d * P E ≤ (P.prod P) B := by
    rw [Measure.prod_apply hB, ← lintegral_indicator_const hE (c := d)]
    exact lintegral_mono hpoint
  calc
    P E = d⁻¹ * (d * P E) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hd ENNReal.ofReal_ne_top,
    one_mul]
    _ ≤ _ := mul_le_mul_right h _

end FPPCurvature

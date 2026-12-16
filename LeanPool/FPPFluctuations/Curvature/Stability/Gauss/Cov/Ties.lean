/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.MeasureTheory.Measure.Prod

/-! Distinct locations have distinct objective values almost surely. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem gridCoeff_exists_ne {K : ℕ} {i i' : ℤ}
    (hi : |i| ≤ (K : ℤ)) (hi' : |i'| ≤ (K : ℤ)) (hne : i ≠ i') :
    ∃ j : GridEdge K, gridCoeff i j ≠ gridCoeff i' j := by
  have hlt : ∀ {l r : ℤ}, |l| ≤ (K : ℤ) → |r| ≤ (K : ℤ) → l < r →
      ∃ j : GridEdge K, gridCoeff l j ≠ gridCoeff r j := by
    intro l r hl hr h
    let j : GridEdge K := ⟨l, Finset.mem_Ico.mpr
      ⟨(abs_le.mp hl).1, h.trans_le (abs_le.mp hr).2⟩⟩
    refine ⟨j, ?_⟩
    change gridCoeff l l ≠ gridCoeff r l
    by_cases hz : 0 ≤ l
    · simp [gridCoeff, hz, h, not_lt.mpr hz]
    · have hneg : l < 0 := lt_of_not_ge hz
      simp [gridCoeff, hz, hneg, not_le.mpr h]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt hi hi' h
  · obtain ⟨j, hj⟩ := hlt hi' hi h
    exact ⟨j, hj.symm⟩

private theorem ae_gridWalk_diff_ne {K : ℕ} (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) (ha : a ≠ 0)
    {i i' : ℤ} (hi : |i| ≤ (K : ℤ)) (hi' : |i'| ≤ (K : ℤ)) (hne : i ≠ i') (b : ℝ) :
    ∀ᵐ ξ ∂gaussIncrLaw (GridEdge K) v, a * (gridWalk ξ i - gridWalk ξ i') ≠ b := by
  let w : GridEdge K → ℝ := fun j => a * (gridCoeff i j - gridCoeff i' j)
  obtain ⟨j, hj⟩ := gridCoeff_exists_ne hi hi' hne
  have hw : w j ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hj)
  have hpos : 0 < ∑ j, w j ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hw⟩
  let σ := Real.toNNReal (∑ j, w j ^ 2) * v
  have : NullSingletonClass (gaussianReal 0 σ) :=
    nullSingletonClass_gaussianReal (mul_ne_zero (ne_of_gt (Real.toNNReal_pos.mpr hpos)) hv)
  have hl := hasLaw_sum_mul_gaussIncrLaw (GridEdge K) v w
  have hnull : ∀ᵐ x ∂gaussianReal 0 σ, x ≠ b := by
    simpa only [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton b :
      gaussianReal 0 σ {b} = 0)
  have hb : Measurable fun x : ℝ => x ≠ b :=
    measurableSet_setOfPred.mp (measurableSet_singleton b).compl
  have hp := (hl.ae_iff hb).mpr hnull
  refine hp.mono fun ξ hξ => ?_
  change (∑ j, w j * ξ j) ≠ b at hξ
  convert hξ using 1
  simp only [gridWalk, ← Finset.sum_sub_distrib, Finset.mul_sum, w, sub_mul, mul_assoc]

theorem ae_unique_max_prod_gaussIncrLaw {α : Type*} [MeasurableSpace α] (P : Measure α)
    (K : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) (ha : a ≠ 0)
    (c : α → ℤ → ℝ) (hc : ∀ i, Measurable fun ω => c ω i) (S : Finset ℤ)
    (hS : ∀ i ∈ S, |i| ≤ (K : ℤ)) :
    ∀ᵐ z ∂(P.prod (gaussIncrLaw (GridEdge K) v)), ∀ i ∈ S, ∀ i' ∈ S,
      (∀ l ∈ S, c z.1 l + a * gridWalk z.2 l ≤ c z.1 i + a * gridWalk z.2 i) →
      (∀ l ∈ S, c z.1 l + a * gridWalk z.2 l ≤ c z.1 i' + a * gridWalk z.2 i') → i = i' := by
  have hp (i : ℤ) (hi : i ∈ S) (i' : ℤ) (hi' : i' ∈ S) :
      ∀ᵐ z ∂(P.prod (gaussIncrLaw (GridEdge K) v)),
        i ≠ i' → a * (gridWalk z.2 i - gridWalk z.2 i') ≠ c z.1 i' - c z.1 i := by
    by_cases h : i = i'
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    · suffices he : ∀ᵐ z ∂(P.prod (gaussIncrLaw (GridEdge K) v)),
          a * (gridWalk z.2 i - gridWalk z.2 i') ≠ c z.1 i' - c z.1 i from
        he.mono fun _ he' _ => he'
      apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · exact Eventually.of_forall fun ω =>
          ae_gridWalk_diff_ne v hv a ha (hS i hi) (hS i' hi') h (c ω i' - c ω i)
      · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have hall := (eventually_all_finset S).mpr fun i hi =>
    (eventually_all_finset S).mpr fun i' hi' => hp i hi i' hi'
  filter_upwards [hall] with z hz i hi i' hi' hmax hmax'
  by_contra hne
  apply hz i hi i' hi' hne
  linarith only [hmax i' hi', hmax' i hi]

end FPPCurvature

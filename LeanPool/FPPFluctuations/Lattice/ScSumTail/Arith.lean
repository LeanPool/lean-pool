/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Deterministic exponent bound for the scales-chain grid

The terms with scaled threshold at most one contribute linearly. On the other
terms, the sum of square roots controls the square root of the total threshold.
-/

public section

namespace FPPLattice

open Finset

private theorem sc_sumtail_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  have ha₂ := Real.sq_sqrt ha
  have hb₂ := Real.sq_sqrt hb
  have hab := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  nlinarith only [ha₂, hb₂, hab]

private theorem sc_sumtail_sqrt_sum_le {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) :
    Real.sqrt (∑ i ∈ S, u i) ≤ ∑ i ∈ S, Real.sqrt (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Real.sqrt_zero, le_refl]
  | @insert i T hi ih =>
    have hT : ∀ j ∈ T, 0 ≤ u j := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sc_sumtail_sqrt_add_le (hu i (Finset.mem_insert_self i T))
      (Finset.sum_nonneg hT)).trans (add_le_add_right (ih hT) _)

/-- If the thresholds sum to at least `d / 2`, the total linear–square-root
cost is bounded below at the square-root scale. -/
theorem sc_sumtail_exponent_le_sum {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    {z ρ d : ℝ} (hz : 1 ≤ z) (hρ : 0 ≤ ρ) (hd : 0 < d)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hsum : d / 2 ≤ ∑ i ∈ S, u i) :
    min (d / 4) (Real.sqrt (d / 4)) * z ^ (ρ / 2) ≤
      ∑ i ∈ S, min (z ^ ρ * u i) (Real.sqrt (z ^ ρ * u i)) := by
  classical
  let a := z ^ ρ
  let b := z ^ (ρ / 2)
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have ha : 0 ≤ a := Real.rpow_nonneg hz₀ _
  have hb : 0 ≤ b := Real.rpow_nonneg hz₀ _
  have hba : b ≤ a := Real.rpow_le_rpow_of_exponent_le hz (by linarith only [hρ])
  have hsqrt : Real.sqrt a = b := by
    dsimp only [a, b]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz₀, mul_one_div]
  let small := S.filter (fun i => a * u i ≤ 1)
  let large := S.filter (fun i => ¬a * u i ≤ 1)
  let cost (i : ι) := min (a * u i) (Real.sqrt (a * u i))
  have hcost (i : ι) (hi : i ∈ S) : 0 ≤ cost i :=
    le_min (mul_nonneg ha (hu i hi)) (Real.sqrt_nonneg _)
  have hsmall : small ⊆ S := filter_subset _ _
  have hlarge : large ⊆ S := filter_subset _ _
  change min (d / 4) (Real.sqrt (d / 4)) * b ≤ ∑ i ∈ S, cost i
  by_cases h : d / 4 ≤ ∑ i ∈ small, u i
  · have hlinear (i : ι) (hi : i ∈ small) : cost i = a * u i :=
      min_eq_left (Real.le_sqrt_self_iff.mpr (Finset.mem_filter.mp hi).2)
    calc
      _ ≤ (d / 4) * b := mul_le_mul_of_nonneg_right (min_le_left _ _) hb
      _ ≤ (d / 4) * a := mul_le_mul_of_nonneg_left hba (by positivity)
      _ ≤ (∑ i ∈ small, u i) * a := mul_le_mul_of_nonneg_right h ha
      _ = ∑ i ∈ small, cost i := by
        rw [mul_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => (hlinear i hi).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsmall (fun i hi _ => hcost i hi)
  · have hsplit : (∑ i ∈ small, u i) + (∑ i ∈ large, u i) = ∑ i ∈ S, u i :=
      Finset.sum_filter_add_sum_filter_not S (fun i => a * u i ≤ 1) u
    have hhalf : d / 4 ≤ ∑ i ∈ large, u i := by
      linarith only [hsplit, hsum, lt_of_not_ge h]
    have hroot (i : ι) (hi : i ∈ large) : cost i = b * Real.sqrt (u i) := by
      have hi₁ : 1 ≤ a * u i := (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      dsimp only [cost]
      rw [min_eq_right (Real.sqrt_le_self_iff.mpr (Or.inr hi₁)), Real.sqrt_mul ha, hsqrt]
    calc
      _ ≤ Real.sqrt (d / 4) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb
      _ ≤ Real.sqrt (∑ i ∈ large, u i) * b :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhalf) hb
      _ ≤ (∑ i ∈ large, Real.sqrt (u i)) * b :=
        mul_le_mul_of_nonneg_right
          (sc_sumtail_sqrt_sum_le large u (fun i hi => hu i (hlarge hi))) hb
      _ = ∑ i ∈ large, cost i := by
        rw [mul_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => (hroot i hi).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hlarge (fun i hi _ => hcost i hi)

end FPPLattice

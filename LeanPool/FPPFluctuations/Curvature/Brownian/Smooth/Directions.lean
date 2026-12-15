/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law

/-! The walk coefficients of the Gaussian directions on the central and exterior edges. -/

@[expose] public section

namespace FPPCurvature

open scoped BigOperators

theorem smooth_gridWalk_add {K : ℕ} (a b : GridEdge K → ℝ) (i : ℤ) :
    gridWalk (a + b) i = gridWalk a i + gridWalk b i := by
  simp only [gridWalk, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem smooth_gridWalk_sub {K : ℕ} (a b : GridEdge K → ℝ) (i : ℤ) :
    gridWalk (a - b) i = gridWalk a i - gridWalk b i := by
  simp only [gridWalk, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem smooth_gridWalk_monotone {K : ℕ} (a : GridEdge K → ℝ) (ha : ∀ j, 0 ≤ a j) :
    Monotone (gridWalk a) := by
  intro i i' hii'
  unfold gridWalk
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (ha j)
  unfold gridCoeff
  split_ifs <;> norm_num <;> omega

/-- Indicator of the central edges of a Gaussian increment window. -/
noncomputable def smoothCentralEdges {K : ℕ} (L : ℕ) (j : GridEdge K) : ℝ :=
  if j.val ∈ Finset.Ico (-(L : ℤ)) (L : ℤ) then 1 else 0

theorem smooth_centralEdges_nonneg {K : ℕ} (L : ℕ) (j : GridEdge K) :
    0 ≤ smoothCentralEdges L j := by unfold smoothCentralEdges; split_ifs <;> norm_num

theorem smooth_centralEdges_le_one {K : ℕ} (L : ℕ) (j : GridEdge K) :
    smoothCentralEdges L j ≤ 1 := by unfold smoothCentralEdges; split_ifs <;> norm_num

theorem smooth_sum_centralEdges_sq {K L : ℕ} (hLK : L ≤ K) :
    ∑ j : GridEdge K, smoothCentralEdges L j ^ 2 = 2 * (L : ℝ) := by
  have hs : Finset.Ico (-(L : ℤ)) (L : ℤ) ⊆ Finset.Ico (-(K : ℤ)) (K : ℤ) := by
    intro i hi
    have h := Finset.mem_Ico.mp hi
    have hLK' : (L : ℤ) ≤ K := by exact_mod_cast hLK
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have he : (Finset.univ.filter fun j : GridEdge K =>
      j.val ∈ Finset.Ico (-(L : ℤ)) (L : ℤ)).card =
      (Finset.Ico (-(L : ℤ)) (L : ℤ)).card := by
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j _ j' _ h
      exact Subtype.ext h
    · intro i hi
      exact ⟨⟨i, hs hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  classical
  simp only [smoothCentralEdges, apply_ite (fun x : ℝ => x ^ 2), one_pow, zero_pow (by decide : 2 ≠
    0)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, he, Int.card_Ico]
  have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg _
  have hc : ((L : ℤ) - -(L : ℤ)).toNat = 2 * L := by omega
  rw [hc, Nat.cast_mul, Nat.cast_ofNat]

theorem smooth_gridWalk_centralEdges {K L : ℕ} (hLK : L ≤ K) (i : ℤ) :
    gridWalk (K := K) (smoothCentralEdges L) i =
      (max (-(L : ℤ)) (min (L : ℤ) i) : ℤ) := by
  let j := max (-(L : ℤ)) (min (L : ℤ) i)
  have hj : |j| ≤ (K : ℤ) := by
    apply abs_le.mpr
    dsimp [j]
    have hLK' : (L : ℤ) ≤ K := by exact_mod_cast hLK
    omega
  have hconst := gridWalk_add_const (K := K) (0 : GridEdge K → ℝ) 1 j hj
  have hzero : gridWalk (K := K) 0 j = 0 := by simp [gridWalk]
  rw [zero_add, hzero, zero_add, one_mul] at hconst
  rw [← hconst]
  unfold gridWalk
  apply Finset.sum_congr rfl
  intro e _
  have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg _
  have h1 : (0 ≤ e.val ∧ e.val < j) ↔
      (0 ≤ e.val ∧ e.val < i) ∧ e.val ∈ Finset.Ico (-(L : ℤ)) (L : ℤ) := by
    rw [Finset.mem_Ico]
    dsimp [j]
    omega
  have h2 : (j ≤ e.val ∧ e.val < 0) ↔
      (i ≤ e.val ∧ e.val < 0) ∧ e.val ∈ Finset.Ico (-(L : ℤ)) (L : ℤ) := by
    rw [Finset.mem_Ico]
    dsimp [j]
    omega
  by_cases hm : e.val ∈ Finset.Ico (-(L : ℤ)) (L : ℤ)
  · simp only [gridCoeff, smoothCentralEdges, h1, h2, hm, and_true, ite_true, mul_one]
  · simp only [gridCoeff, smoothCentralEdges, h1, h2, hm, and_false, ite_false, zero_mul, mul_zero]

end FPPCurvature

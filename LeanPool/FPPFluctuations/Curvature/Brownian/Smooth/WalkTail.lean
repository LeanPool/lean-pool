/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Maximal
import Mathlib.Algebra.Order.Floor.Ring

/-! The maximal inequality for a finite two-sided walk, continued constantly beyond both ends. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem smooth_gridWalk_clamp {K : ℕ} (ξ : GridEdge K → ℝ) (i : ℤ) :
    gridWalk ξ (max (- (K : ℤ)) (min (K : ℤ) i)) = gridWalk ξ i := by
  unfold gridWalk
  apply Finset.sum_congr rfl
  intro j _
  have hj := Finset.mem_Ico.mp j.property
  congr 1
  unfold gridCoeff
  by_cases h : i ≤ (K : ℤ)
  · rw [min_eq_right h]
    by_cases h' : -(K : ℤ) ≤ i
    · rw [max_eq_right h']
    · rw [max_eq_left (le_of_not_ge h')]
      have hh : ¬ (0 ≤ j.val ∧ j.val < i) := by omega
      have hh' : ¬ (0 ≤ j.val ∧ j.val < -(K : ℤ)) := by omega
      have he : (i ≤ j.val ∧ j.val < 0) ↔ (-(K : ℤ) ≤ j.val ∧ j.val < 0) := by omega
      simp only [hh, hh', ite_false, he]
  · have h₀ : (0 : ℤ) ≤ K := Int.natCast_nonneg _
    rw [min_eq_left (le_of_not_ge h), max_eq_right (by omega)]
    have hh : ¬ (i ≤ j.val ∧ j.val < 0) := by omega
    have hh' : ¬ ((K : ℤ) ≤ j.val ∧ j.val < 0) := by omega
    have he : (0 ≤ j.val ∧ j.val < i) ↔ (0 ≤ j.val ∧ j.val < (K : ℤ)) := by omega
    simp only [hh, hh', ite_false, he]

private theorem smooth_abs_gridWalk_le_max (K k : ℕ) (ξ : GridEdge K → ℝ)
    (i : ℤ) (hi : |i| ≤ (k : ℤ)) :
    |gridWalk ξ i| ≤ gridWalkMax k ξ := by
  let j : ↥(Finset.Icc (-(k : ℤ)) (k : ℤ)) :=
    ⟨i, Finset.mem_Icc.mpr (abs_le.mp hi)⟩
  unfold gridWalkMax
  exact le_ciSup (Finite.bddAbove_range (fun j : ↥(Finset.Icc (-(k : ℤ)) (k : ℤ)) =>
    |gridWalk ξ j.val|)) j

theorem smooth_gauss_window_tail (K : ℕ) (hK : 1 ≤ K) {W σ C : ℝ} (hW : 1 ≤ W)
    (hσ : 0 < σ) (hσC : σ ≤ C) (w : ℝ) (hw : 1 ≤ w) (u : ℝ) (hu : 1 ≤ u) :
    gaussIncrLaw (GridEdge K) (Real.toNNReal (σ ^ 2 / W))
      {ξ | ∃ i : ℤ, |(i : ℝ)| ≤ w * W ∧ u * Real.sqrt w < |gridWalk ξ i|} ≤
      ENNReal.ofReal (4 * Real.exp (-(1 / (2 * C ^ 2) * u ^ (2 : ℝ)))) := by
  let l := ⌊w * W⌋₊
  let k := min K l
  let v := Real.toNNReal (σ ^ 2 / W)
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hC : 0 < C := hσ.trans_le hσC
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (div_pos (sq_pos_of_pos hσ) hW'))
  have hl : 1 ≤ l := (Nat.le_floor_iff (by positivity)).mpr (by
    exact_mod_cast (one_le_mul_of_one_le_of_one_le hw hW))
  have hk : 1 ≤ k := le_min hK hl
  have hkK : k ≤ K := min_le_left _ _
  have hkw : (k : ℝ) ≤ w * W := (by exact_mod_cast (min_le_right K l : k ≤ l) :
    (k : ℝ) ≤ l).trans (Nat.floor_le (by positivity))
  have hsub :
      {ξ : GridEdge K → ℝ | ∃ i : ℤ, |(i : ℝ)| ≤ w * W ∧ u * Real.sqrt w < |gridWalk ξ i|} ⊆
      {ξ | u * Real.sqrt w ≤ gridWalkMax k ξ} := by
    rintro ξ ⟨i, hi, hξ⟩
    let j := max (-(K : ℤ)) (min (K : ℤ) i)
    have hil : |i| ≤ (l : ℤ) := by
      have h : i.natAbs ≤ l := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hi)
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    have hjk : |j| ≤ (k : ℤ) := by
      apply abs_le.mpr
      dsimp [j, k]
      push_cast
      have hi' := abs_le.mp hil
      have hK' : (0 : ℤ) ≤ K := Int.natCast_nonneg _
      have hl' : (0 : ℤ) ≤ l := Int.natCast_nonneg _
      omega
    apply hξ.le.trans
    rw [← smooth_gridWalk_clamp ξ i]
    exact smooth_abs_gridWalk_le_max K k ξ j hjk
  refine (measure_mono hsub).trans ((gaussIncrLaw_gridWalkMax_ge_le K k hk hkK v hv _
    (by positivity)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  gcongr 1
  apply Real.exp_le_exp.mpr
  rw [Real.rpow_two, neg_div, neg_le_neg_iff, mul_pow, Real.sq_sqrt hw'.le]
  have hv' : (v : ℝ) = σ ^ 2 / W := Real.coe_toNNReal _ (by positivity)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hk)
  rw [hv']
  have hsq : σ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hσ.le hσC 2
  have hden : 2 * (k : ℝ) * (σ ^ 2 / W) ≤ 2 * C ^ 2 * w := by
    calc
      _ ≤ 2 * (w * W) * (σ ^ 2 / W) := by gcongr
      _ = 2 * σ ^ 2 * w := by field_simp
      _ ≤ _ := by gcongr
  calc
    1 / (2 * C ^ 2) * u ^ 2 = (u ^ 2 * w) / (2 * C ^ 2 * w) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end FPPCurvature

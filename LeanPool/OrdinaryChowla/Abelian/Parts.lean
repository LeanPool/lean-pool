/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A prefix form of discrete summation by parts

A smooth multiplier of bounded variation can be removed on one prefix.
We use the same estimate both for the recursive inverse Weyl bound and
to remove the smooth remainder from a synchronized logarithmic phase.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Abelian

theorem prefix_of_variation (a v : ℕ → ℂ) (N : ℕ) {V : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ 1)
    (hV : ∑ i ∈ range N, ‖v (i + 1) - v i‖ ≤ V) :
    ∃ m ≤ N, ‖∑ i ∈ range N, v i * a i‖ ≤
      (1 + V) * ‖∑ i ∈ range m, a i‖ := by
  let A (m : ℕ) := ∑ i ∈ range m, a i
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range (N + 1)) (fun m => ‖A m‖)
    (nonempty_range_iff.mpr (by omega))
  have hbound (j : ℕ) (hj : j ≤ N) : ‖A j‖ ≤ ‖A m‖ :=
    hmax j (mem_range.mpr (by omega))
  refine ⟨m, Nat.le_of_lt_succ (mem_range.mp hm), ?_⟩
  have hparts := sum_range_by_parts v a N
  simp only [smul_eq_mul] at hparts
  rw [hparts, add_mul, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (hbound N le_rfl)
  calc
    _ ≤ ∑ i ∈ range (N - 1), ‖(v (i + 1) - v i) * A (i + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (N - 1), ‖v (i + 1) - v i‖ * ‖A m‖ := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound _ (by have := mem_range.mp hi; omega))
        (norm_nonneg _)
    _ ≤ V * ‖A m‖ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hV) (norm_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _

theorem prefix_interval (a v : ℕ → ℂ) {l r : ℕ} {V : ℝ} (hl : l ≤ r)
    (hv : ∀ n, ‖v n‖ ≤ 1)
    (hV : ∑ i ∈ range (r - l), ‖v (l + (i + 1)) - v (l + i)‖ ≤ V) :
    ∃ t, l ≤ t ∧ t ≤ r ∧ ‖∑ i ∈ Ico l r, v i * a i‖ ≤
      (1 + V) * ‖∑ i ∈ Ico l t, a i‖ := by
  obtain ⟨m, hm, he⟩ := prefix_of_variation (fun i => a (l + i)) (fun i => v (l + i))
    (r - l) (fun i => hv _) hV
  refine ⟨l + m, by omega, by omega, ?_⟩
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact he

end Chowla.Abelian

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two finite summations in the obstruction argument (power.tex, lines 553–565). -/

public section

open scoped BigOperators

namespace FPPLattice

/-- Shifting a sum by (m) changes it only by the two boundary sums of length (m). -/
theorem pow_obstruct_sum_shift (f : ℤ → ℝ) (b : ℤ) (m r : ℕ) :
    (∑ q ∈ Finset.range r, (f (b + (q : ℤ) - m) - f (b + q))) =
      ∑ q ∈ Finset.range m, (f (b + (q : ℤ) - m) - f (b + (r : ℤ) + q - m)) := by
  let g (j : ℕ) := f (b + (j : ℤ) - m)
  have he (q : ℕ) : g (m + q) = f (b + q) := by
    dsimp [g]
    ring_nf
  have ht (q : ℕ) : g (r + q) = f (b + (r : ℤ) + q - m) := by
    dsimp [g]
    ring_nf
  have hsum := (Finset.sum_range_add g r m).symm.trans
    ((congrArg (fun N => ∑ j ∈ Finset.range N, g j) (Nat.add_comm r m)).trans
      (Finset.sum_range_add g m r))
  simp_rw [he, ht] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  change (∑ q ∈ Finset.range r, g q) - _ = (∑ q ∈ Finset.range m, g q) - _
  linarith only [hsum]

private theorem pow_obstruct_sum_abs_le {f : ℕ → ℝ} {M : ℝ} {r : ℕ}
    (h : ∀ q < r, |f q| ≤ M) :
    |∑ q ∈ Finset.range r, f q| ≤ (r : ℝ) * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun q hq => h q (Finset.mem_range.mp hq)) :
        ∑ q ∈ Finset.range r, |f q| ≤ ∑ _q ∈ Finset.range r, M))

/-- The shifted partial sums are uniformly bounded by the cost envelope on the enlarged window. -/
theorem pow_obstruct_abs_sum_shift_le (f : ℤ → ℝ) (b : ℤ) (m r : ℕ) (M : ℝ)
    (h : ∀ y : ℤ, b - m ≤ y → y < b + r → |f y| ≤ M) :
    |∑ q ∈ Finset.range r, (f (b + (q : ℤ) - m) - f (b + q))| ≤ 2 * m * M := by
  rw [pow_obstruct_sum_shift, Finset.sum_sub_distrib]
  have hl : ∀ q : ℕ, q < m → |f (b + (q : ℤ) - m)| ≤ M := by
    intro q hq
    apply h <;> omega
  have hr : ∀ q : ℕ, q < m → |f (b + (r : ℤ) + q - m)| ≤ M := by
    intro q hq
    apply h <;> omega
  apply (abs_sub _ _).trans
  linarith only [pow_obstruct_sum_abs_le hl, pow_obstruct_sum_abs_le hr]

/-- Abel summation for a bounded nondecreasing multiplier and bounded partial sums. -/
theorem pow_obstruct_abs_sum_mul_le {f g : ℕ → ℝ} {r : ℕ} {H M : ℝ}
    (hM : 0 ≤ M) (hmono : Monotone f) (hf : ∀ q, |f q| ≤ H)
    (hg : ∀ v ≤ r, |∑ q ∈ Finset.range v, g q| ≤ M) :
    |∑ q ∈ Finset.range r, f q * g q| ≤ 3 * H * M := by
  rw [show (∑ q ∈ Finset.range r, f q * g q) =
      f (r - 1) * (∑ q ∈ Finset.range r, g q) -
        ∑ q ∈ Finset.range (r - 1), (f (q + 1) - f q) * (∑ j ∈ Finset.range (q + 1), g j) by
    simpa only [smul_eq_mul] using Finset.sum_range_by_parts f g r]
  apply (abs_sub _ _).trans
  have h₁ : |f (r - 1) * (∑ q ∈ Finset.range r, g q)| ≤ H * M := by
    rw [abs_mul]
    exact mul_le_mul (hf _) (hg r le_rfl) (abs_nonneg _) ((abs_nonneg (f 0)).trans (hf 0))
  have h₂ : |∑ q ∈ Finset.range (r - 1),
      (f (q + 1) - f q) * (∑ j ∈ Finset.range (q + 1), g j)| ≤ 2 * H * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun q => (f (q + 1) - f
      q) * M) ?_).trans ?_)
    · intro q hq
      have hqr : q + 1 ≤ r := by have := Finset.mem_range.mp hq; omega
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ q)))]
      exact mul_le_mul_of_nonneg_left (hg _ hqr) (sub_nonneg.mpr (hmono (Nat.le_succ q)))
    · rw [← Finset.sum_mul, Finset.sum_range_sub]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [(abs_le.mp (hf (r - 1))).2, (abs_le.mp (hf 0)).1]) hM
  linarith only [h₁, h₂]

end FPPLattice

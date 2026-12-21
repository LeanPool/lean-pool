/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.RowOperations
import Mathlib.Probability.ConditionalProbability

/-! The boundary matrix is the chronological composition of the birth-row additions. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Only columns corresponding to already processed births have been filled in. -/
noncomputable def virtualRebasePrefix (N : ℕ) (U : ℤ) (k : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if j.val < k then virtualRebaseMatrix N U i j else (1 : Matrix (Fin N) (Fin N) ℝ) i j

open Classical in
/-- At the birth of n, add the indicated multiple of its row to each earlier row. -/
noncomputable def virtualBirthRowAddition {N : ℕ} (U : ℤ) (n : Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 + Matrix.of fun i j => if j = n then
    (if i < n then virtualRebaseMatrix N U i n else 0) else 0

open Classical in
private theorem virtual_rebase_eq_identity_entry {N : ℕ} (U : ℤ) {i j : Fin N}
    (h : j ≤ i) :
    virtualRebaseMatrix N U i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  rcases h.lt_or_eq with hlt | rfl
  · rw [virtual_rebase_matrix_below U hlt, Matrix.one_apply_ne hlt.ne.symm]
  · rw [virtual_rebase_matrix_diag, Matrix.one_apply_eq]

open Classical in
theorem virtual_rebase_prefix_zero (N : ℕ) (U : ℤ) : virtualRebasePrefix N U 0 = 1 := by
  ext i j
  simp only [virtualRebasePrefix, Matrix.of_apply, Nat.not_lt_zero, ite_false]

open Classical in
theorem virtual_rebase_prefix_end (N : ℕ) (U : ℤ) :
    virtualRebasePrefix N U N = virtualRebaseMatrix N U := by
  ext i j
  simp only [virtualRebasePrefix, Matrix.of_apply, ite_eq_left j.isLt]

open Classical in
/-- At this step the row used for the additions is still the corresponding identity row
in the prefix transformation. Hence only the new column of coefficients changes. -/
theorem virtual_rebase_prefix_step {N : ℕ} (U : ℤ) (n : Fin N) :
    virtualBirthRowAddition U n * virtualRebasePrefix N U n.val =
      virtualRebasePrefix N U (n.val + 1) := by
  have hrow (j : Fin N) :
      virtualRebasePrefix N U n.val n j = (1 : Matrix (Fin N) (Fin N) ℝ) n j := by
    change (if j.val < n.val then virtualRebaseMatrix N U n j else _) = _
    split
    · exact virtual_rebase_eq_identity_entry U (le_of_lt (by assumption))
    · rfl
  ext i j
  rw [virtualBirthRowAddition, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.mul_apply, Finset.sum_eq_single n]
  · rw [Matrix.of_apply, ite_eq_left rfl, hrow]
    by_cases hj : j = n
    · subst j
      simp only [virtualRebasePrefix, Matrix.of_apply, lt_irrefl, ite_false, Nat.lt_succ_self,
        ite_true, Matrix.one_apply_eq, mul_one]
      by_cases hi : i < n
      · rw [ite_eq_left hi, Matrix.one_apply_ne hi.ne, zero_add]
      · rw [ite_eq_right hi, add_zero, virtual_rebase_eq_identity_entry U (le_of_not_gt hi)]
    · rw [Matrix.one_apply_ne (Ne.symm hj), mul_zero, add_zero]
      have hlt : j.val < n.val ↔ j.val < n.val + 1 := by
        have hne : j.val ≠ n.val := fun he => hj (Fin.ext he)
        omega
      simp only [virtualRebasePrefix, Matrix.of_apply, hlt]
  · intro j' _ hj'
    rw [Matrix.of_apply, ite_eq_right hj', zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

end KPZDirectedLandscape.TASEP

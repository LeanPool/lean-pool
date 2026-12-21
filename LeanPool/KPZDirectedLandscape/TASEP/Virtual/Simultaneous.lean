/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.RowOperations
public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Recurrence
import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Recurrence3
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals2
import Mathlib.Probability.ConditionalProbability

/-! A single triangular rebase of all finite virtual-to-real blocks. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem virtual_polynomial_level_zero {N : ℕ} (i n : Fin N)
    (hn : n.val = 0) (U x : ℤ) :
    virtualPolynomial i n x = virtualPolynomial i n U := by
  rcases lt_trichotomy i n with h | rfl | h
  · change i.val < n.val at h
    omega
  · rw [virtual_polynomial_self, virtual_polynomial_self]
  · rw [virtual_polynomial_before_birth h, virtual_polynomial_before_birth h]

open Classical in
private theorem virtual_polynomial_backward_step {N : ℕ} (i m n : Fin N)
    (hmn : m.val + 1 = n.val) (z : ℤ) :
    virtualPolynomial i n (z - 1) - virtualPolynomial i n z = virtualPolynomial i m z := by
  by_cases hm : i ≤ m
  · have him : i.val ≤ m.val := hm
    have hn : i ≤ n := show i.val ≤ n.val by omega
    have hsub : n.val - i.val = (m.val - i.val).succ := by omega
    simp only [virtualPolynomial, ite_eq_left hn, ite_eq_left hm, hsub,
      Function.iterate_succ_apply', anchoredDifferenceInverse_sub]
  · have hmi : m < i := lt_of_not_ge hm
    have hval : m.val < i.val := hmi
    rw [virtual_polynomial_before_birth hmi]
    rcases lt_trichotomy i n with h | rfl | h
    · change i.val < n.val at h
      omega
    · rw [virtual_polynomial_self, virtual_polynomial_self, sub_self]
    · rw [virtual_polynomial_before_birth h, virtual_polynomial_before_birth h, sub_self]

open Classical in
/-- All columns of the inverse transfer use the same boundary coefficient matrix. -/
theorem virtual_rebase_matrix_mul_raw (N : ℕ) (L U : ℤ) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    (virtualRebaseMatrix N U * (rectangleB * D⁻¹) :
        Matrix (Fin N) (RectanglePoint N L U) ℝ) =
      Matrix.of fun i p => virtualPolynomial i p.1 p.2.val :=
  virtual_rebase_eq_boundary_mul virtualPolynomial
    (fun i n hn x => virtual_polynomial_level_zero i n hn U x) virtual_polynomial_backward_step

open Classical in
theorem virtual_simultaneous_rebase (N : ℕ) (L U : ℤ) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    ∃ R : Matrix (Fin N) (Fin N) ℝ,
      R.det = 1 ∧ (∀ i, R i i = 1) ∧ (∀ i j, j < i → R i j = 0) ∧
      ∀ (i : Fin N) (p : RectanglePoint N L U),
        ((R * (rectangleB * D⁻¹)) : Matrix (Fin N) (RectanglePoint N L U) ℝ) i p =
          virtualPolynomial i p.1 p.2.val := by
  refine ⟨virtualRebaseMatrix N U, virtual_rebase_matrix_det N U, virtual_rebase_matrix_diag U,
    fun _ _ h => virtual_rebase_matrix_below U h, ?_⟩
  intro i p
  exact congrArg (fun A : Matrix (Fin N) (RectanglePoint N L U) ℝ => A i p)
    (virtual_rebase_matrix_mul_raw N L U)

end KPZDirectedLandscape.TASEP

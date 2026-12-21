/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Recurrence2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.ConditionalProbability

/-! The boundary coefficients form a unit upper triangular matrix. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem virtual_polynomial_self {N : ℕ} (i : Fin N) (z : ℤ) :
    virtualPolynomial i i z = 1 := by
  simp only [virtualPolynomial, le_rfl, ite_true, Nat.sub_self, Function.iterate_zero, id_eq]

open Classical in
theorem virtual_polynomial_before_birth {N : ℕ} {i n : Fin N} (h : n < i) (z : ℤ) :
    virtualPolynomial i n z = 0 :=
  ite_eq_right (not_le_of_gt h)

open Classical in
/-- The coefficient of the raw row born at level n is the value at U in that column. -/
noncomputable def virtualRebaseMatrix (N : ℕ) (U : ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i n => virtualPolynomial i n U

open Classical in
theorem virtual_rebase_matrix_diag {N : ℕ} (U : ℤ) (i : Fin N) :
    virtualRebaseMatrix N U i i = 1 :=
  virtual_polynomial_self i U

open Classical in
theorem virtual_rebase_matrix_below {N : ℕ} (U : ℤ) {i j : Fin N} (h : j < i) :
    virtualRebaseMatrix N U i j = 0 :=
  virtual_polynomial_before_birth h U

open Classical in
theorem virtual_rebase_matrix_det (N : ℕ) (U : ℤ) :
    (virtualRebaseMatrix N U).det = 1 := by
  have htri : (virtualRebaseMatrix N U).IsUpperTriangular :=
    fun _ _ h => virtual_rebase_matrix_below U h
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [virtual_rebase_matrix_diag, Finset.prod_const_one]

end KPZDirectedLandscape.TASEP

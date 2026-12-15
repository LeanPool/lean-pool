/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! DRE10 direct local row cancellation. The arbitrary exterior propagator T
is retained until it cancels. Its invertibility is an explicit algebraic
hypothesis here; partial connected physics supplies that separately. -/

@[expose] public section

namespace CXS6106n.LocalRowCancellation
open Matrix
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]
variable {J I : Type*} [Fintype J] [DecidableEq J]

/-- No symmetry, positivity, exterior dimension, or global sensor star enters
this exact matrix cancellation. -/
theorem row_cancellation (D : Matrix I J K) (T : Matrix J J K) (s : J → K)
    (hT : T.det ≠ 0) :
    (D * T) * (diagonal s * T)⁻¹ = D * (diagonal s)⁻¹ := by
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_right T D (isUnit_iff_ne_zero.mpr hT)]

/-- The six directed rates arranged as the three local numerator rows. -/
def directedRows (f r : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![-f 0, r 0, 0; -f 1, 0, r 1; 0, -f 2, r 2]

theorem normalized_rows (f r s : Fin 3 → K) (T : Matrix (Fin 3) (Fin 3) K)
    (hT : T.det ≠ 0) (hs : ∀ i, s i ≠ 0) :
    (directedRows f r * T) * (diagonal s * T)⁻¹ =
      !![-f 0 / s 0, r 0 / s 1, 0;
         -f 1 / s 0, 0, r 1 / s 2;
         0, -f 2 / s 1, r 2 / s 2] := by
  have hd : (diagonal s)⁻¹ = diagonal (fun i => (s i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [hs]
  rw [row_cancellation _ _ _ hT, hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [directedRows, Matrix.mul_diagonal, div_eq_mul_inv]

/-- Equality of identified numerator blocks forces all six original directed
rates divided by their own sensor return, even for unrelated propagators. -/
theorem equal_blocks_normalized_rates
    (f r s f' r' s' : Fin 3 → K) (T T' : Matrix (Fin 3) (Fin 3) K)
    (hT : T.det ≠ 0) (hT' : T'.det ≠ 0)
    (hs : ∀ i, s i ≠ 0) (hs' : ∀ i, s' i ≠ 0)
    (hG : diagonal s' * T' = diagonal s * T)
    (hF : directedRows f' r' * T' = directedRows f r * T) :
    f' 0 / s' 0 = f 0 / s 0 ∧ r' 0 / s' 1 = r 0 / s 1 ∧
    f' 1 / s' 0 = f 1 / s 0 ∧ r' 1 / s' 2 = r 1 / s 2 ∧
    f' 2 / s' 1 = f 2 / s 1 ∧ r' 2 / s' 2 = r 2 / s 2 := by
  have hh : (directedRows f' r' * T') * (diagonal s' * T')⁻¹ =
      (directedRows f r * T) * (diagonal s * T)⁻¹ := by rw [hG,hF]
  rw [normalized_rows _ _ _ _ hT' hs', normalized_rows _ _ _ _ hT hs] at hh
  have h00 := congrFun (congrFun hh 0) 0
  have h01 := congrFun (congrFun hh 0) 1
  have h10 := congrFun (congrFun hh 1) 0
  have h12 := congrFun (congrFun hh 1) 2
  have h21 := congrFun (congrFun hh 2) 1
  have h22 := congrFun (congrFun hh 2) 2
  simp only [Fin.isValue, neg_div, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    neg_inj, cons_val_one, cons_val] at h00 h01 h10 h12 h21 h22
  exact ⟨h00,h01,h10,h12,h21,h22⟩

/-- Exact cancellation of the three return factors in the directed triangle. -/
theorem triangle_product_cancellation (f r s : Fin 3 → K)
    (hs : ∀ i, s i ≠ 0) :
    ((f 0 / s 0) * (f 2 / s 1) * (r 1 / s 2)) /
      ((r 0 / s 1) * (r 2 / s 2) * (f 1 / s 0)) =
        (f 0 * f 2 * r 1) / (r 0 * r 2 * f 1) := by
  simp only [div_mul_div_comm]
  field_simp [hs]

end
end CXS6106n.LocalRowCancellation

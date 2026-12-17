/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Spectral

/-! # The weighted frame operator in an arbitrary orthonormal basis -/

public section

namespace Lieb.Frame
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {n : ℕ} {V X : Mat n} {q : Fin n → ℝ}

/-- The weighted Gram operator induced by the rows of V. -/
@[expose] noncomputable def operator (V : Mat n) (q : Fin n → ℝ) : Mat n :=
  Vᴴ * diagonal (fun i => (q i : ℂ)) * V

theorem operator_psd (V : Mat n) (hq : ∀ i, 0 ≤ q i) : (operator V q).PosSemidef :=
  (PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hq i,rfl⟩)).conjTranspose_mul_mul_same V

theorem operator_apply (V : Mat n) (q : Fin n → ℝ) (i : Fin n) :
    ((operator V q) i i).re = ∑ j, q j * ‖V j i‖^2 := by
  rw [operator, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply, mul_comm (star _), mul_assoc, mul_comm (star _),
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem operator_conj (V U : Mat n) (q : Fin n → ℝ) :
    Uᴴ * operator V q * U = operator (V * U) q := by
  simp only [operator, conjTranspose_mul, Matrix.mul_assoc]

theorem operator_row (V : Mat n) (q : Fin n → ℝ) (i : Fin n) :
    row V (operator V q) i = load (V * Vᴴ) q i := by
  have h := operator_conj V Vᴴ q
  rw [conjTranspose_conjTranspose] at h
  rw [row, h, operator_apply, load]

theorem operator_trace (hd : ∀ i, (V * Vᴴ) i i = 1) (q : Fin n → ℝ) :
    (operator V q).trace.re = ∑ i, q i := by
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, operator_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  have he : ∑ j, ‖V i j‖^2 = 1 := by rw [← Phase.energy, row_energy V, hd, Complex.one_re]
  rw [he, mul_one]

theorem eigen_basis_diag (h : X.IsHermitian) (j : Fin n) :
    ((basis h)ᴴ * X * basis h) j j = (h.eigenvalues j : ℂ) := by
  have he : (basis h)ᴴ * X * basis h = diagonal (fun r => (h.eigenvalues r : ℂ)) := by
    conv_lhs => lhs; rhs; rw [spectral h]
    simp only [Matrix.mul_assoc, basis_left, Matrix.mul_one]
    rw [← Matrix.mul_assoc, basis_left, Matrix.one_mul]
  rw [he, diagonal_apply_eq]

theorem operator_eigen (V : Mat n) (q : Fin n → ℝ) (h : (operator V q).IsHermitian)
    (j : Fin n) : h.eigenvalues j = ∑ i, q i * ‖(V * basis h) i j‖^2 := by
  have he := congrArg Complex.re (eigen_basis_diag h j)
  rw [operator_conj, operator_apply, Complex.ofReal_re] at he
  exact he.symm

end Lieb.Frame

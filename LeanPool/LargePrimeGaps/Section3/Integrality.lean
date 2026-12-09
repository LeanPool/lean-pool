/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section3.Lemma31

/-!
# Lemma 3.2: integrality of the rational interpolation determinant

For integers `v_i`, `a_i` (`N = r₀ + r₁` rows) the rational interpolation determinant is
`Δ = det [v_i ^ α (α < r₀) | a_i v_i ^ γ (γ < r₁)]` (`interpMatSum` with blocks indexed by a sum
type, `interpMat` with rows and columns `Fin (r₀ + r₁)`).

* `det_interpMatSum_eq`: `Δ = sf(r₀ - 1) sf(r₁ - 1) det [C(v_i, α) | a_i C(v_i, γ)]`: right
  multiplication by the unitriangular matrix of coefficients of the falling factorials turns
  `x ^ α` into `α! C(x, α)`.
* `superfactorial_mul_dvd_det_interpMatSum`: `G = sf(r₀ - 1) sf(r₁ - 1)` divides `Δ`.
* `superfactorial_mul_le_abs_det_interpMat` (**Lemma 3.2**, in the form used by Theorem 3.3): if `Δ
  ≠ 0` then `G ≤ |Δ|`.
-/

@[expose] public section

namespace LargePrimeGaps

open Matrix

variable (d₀ d₁ : ℕ) (v a : Fin (d₀ + 1) ⊕ Fin (d₁ + 1) → ℤ)

/-- The rational interpolation matrix `[ v i ^ α | a i * v i ^ β ]`. -/
def interpMatSum : Matrix (Fin (d₀ + 1) ⊕ Fin (d₁ + 1)) (Fin (d₀ + 1) ⊕ Fin (d₁ + 1)) ℤ :=
  Matrix.of fun i j => Sum.elim (fun α : Fin (d₀ + 1) => v i ^ (α : ℕ))
    (fun β : Fin (d₁ + 1) => a i * v i ^ (β : ℕ)) j

/-- The same matrix in the integer-valued basis `C(x, α)`. -/
noncomputable def chooseMat :
    Matrix (Fin (d₀ + 1) ⊕ Fin (d₁ + 1)) (Fin (d₀ + 1) ⊕ Fin (d₁ + 1)) ℤ :=
  Matrix.of fun i j => Sum.elim (fun α : Fin (d₀ + 1) => Ring.choose (v i) (α : ℕ))
    (fun β : Fin (d₁ + 1) => a i * Ring.choose (v i) (β : ℕ)) j

/-- The diagonal of factorials. -/
def factorialDiag : Fin (d₀ + 1) ⊕ Fin (d₁ + 1) → ℤ :=
  Sum.elim (fun α : Fin (d₀ + 1) => (((α : ℕ).factorial : ℕ) : ℤ))
    (fun β : Fin (d₁ + 1) => (((β : ℕ).factorial : ℕ) : ℤ))

/-- Right multiplication by the block-diagonal matrix of falling-factorial coefficients turns
`interpMatSum` into `chooseMat` times the diagonal of factorials. -/
theorem interpMatSum_mul :
    interpMatSum d₀ d₁ v a * Matrix.fromBlocks (descCoeffMat d₀) 0 0 (descCoeffMat d₁) =
      chooseMat d₀ d₁ v a * Matrix.diagonal (factorialDiag d₀ d₁) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases j with α | β
  · simp only [interpMatSum, chooseMat, factorialDiag, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [descCoeffMat_eval]
    ring
  · simp only [interpMatSum, chooseMat, factorialDiag, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
    have h : ∀ β' : Fin (d₁ + 1), a i * v i ^ (β' : ℕ) * descCoeffMat d₁ β' β =
        a i * (v i ^ (β' : ℕ) * descCoeffMat d₁ β' β) := fun _ => by ring
    simp only [h]
    rw [← Finset.mul_sum, descCoeffMat_eval]
    ring

/-- The product of the factorial diagonal is `sf d₀ · sf d₁`. -/
theorem prod_factorialDiag :
    ∏ j, factorialDiag d₀ d₁ j = ((superfactorial d₀ * superfactorial d₁ : ℕ) : ℤ) := by
  rw [Fintype.prod_sum_type]
  simp only [factorialDiag, Sum.elim_inl, Sum.elim_inr, superfactorial]
  push_cast
  rw [Fin.prod_univ_eq_prod_range (fun j => ((j.factorial : ℕ) : ℤ)) (d₀ + 1),
    Fin.prod_univ_eq_prod_range (fun j => ((j.factorial : ℕ) : ℤ)) (d₁ + 1)]

/-- `Δ = sf d₀ * sf d₁ * det [ C(v i, α) | a i * C(v i, β) ]`. -/
theorem det_interpMatSum_eq :
    (interpMatSum d₀ d₁ v a).det = ((superfactorial d₀ * superfactorial d₁ : ℕ) : ℤ) *
        (chooseMat d₀ d₁ v a).det := by
  have h := congrArg Matrix.det (interpMatSum_mul d₀ d₁ v a)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, det_descCoeffMat,
    det_descCoeffMat,
    Matrix.det_diagonal, prod_factorialDiag] at h
  rw [mul_comm ((superfactorial d₀ * superfactorial d₁ : ℕ) : ℤ)]
  simpa using h

/-- **Arithmetic lower bound, divisibility form.** -/
theorem superfactorial_mul_dvd_det_interpMatSum :
    ((superfactorial d₀ * superfactorial d₁ : ℕ) : ℤ) ∣ (interpMatSum d₀ d₁ v a).det :=
  ⟨_, det_interpMatSum_eq d₀ d₁ v a⟩

/-- **Arithmetic lower bound.** A non-zero rational interpolation determinant has absolute
value at least `∏_{α ≤ d₀} α! * ∏_{β ≤ d₁} β!`. -/
theorem superfactorial_mul_le_abs_det_interpMatSum (h : (interpMatSum d₀ d₁ v a).det ≠ 0) :
    ((superfactorial d₀ * superfactorial d₁ : ℕ) : ℤ) ≤ |(interpMatSum d₀ d₁ v a).det| :=
  Int.le_of_dvd (abs_pos.2 h) ((dvd_abs _ _).2 (superfactorial_mul_dvd_det_interpMatSum d₀ d₁ v a))

/-- The rational interpolation matrix `[v i ^ α | a i * v i ^ γ]` with rows and columns
`Fin (r₀ + r₁)`; its determinant is `Δ` in the paper (§3.2). -/
def interpMat (r0 r1 : ℕ) (v a : Fin (r0 + r1) → ℤ) : Matrix (Fin (r0 + r1)) (Fin (r0 + r1)) ℤ :=
  of fun i j => if (j : ℕ) < r0 then v i ^ (j : ℕ) else a i * v i ^ ((j : ℕ) - r0)

/-- `interpMat` and `interpMatSum` have the same determinant (reindexing `Fin (r₀ + r₁) ≃ Fin r₀ ⊕
Fin r₁`). -/
theorem det_interpMat_eq (d0 d1 : ℕ) (v a : Fin (d0 + 1 + (d1 + 1)) → ℤ) :
    (interpMat (d0 + 1) (d1 + 1) v a).det =
      (interpMatSum d0 d1 (v ∘ finSumFinEquiv) (a ∘ finSumFinEquiv)).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv (interpMat (d0 + 1) (d1 + 1) v a)]
  congr 1
  ext i j
  rcases j with α | β
  · have := α.isLt
    simp only [interpMat, interpMatSum, submatrix_apply, of_apply, finSumFinEquiv_apply_left,
      Fin.val_castAdd, Sum.elim_inl, Function.comp]
    simp only [this, ↓reduceIte]
  · simp only [interpMat, interpMatSum, submatrix_apply, of_apply, finSumFinEquiv_apply_right,
      Fin.val_natAdd, Sum.elim_inr, Function.comp]
    have h : ¬ d0 + 1 + (β : ℕ) < d0 + 1 := by omega
    simp only [h, ↓reduceIte, Nat.add_sub_cancel_left]

/-- **Lemma 3.2** (integrality) for `interpMat`: `G ≤ |Δ|` if `Δ ≠ 0`. -/
theorem superfactorial_mul_le_abs_det_interpMat {r0 r1 : ℕ} (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1)
    (v a : Fin (r0 + r1) → ℤ)
    (h : (interpMat r0 r1 v a).det ≠ 0) :
    ((superfactorial (r0 - 1) * superfactorial (r1 - 1) : ℕ) : ℤ)
        ≤ |(interpMat r0 r1 v a).det| := by
  obtain ⟨d0, rfl⟩ : ∃ d0, r0 = d0 + 1 := ⟨r0 - 1, by omega⟩
  obtain ⟨d1, rfl⟩ : ∃ d1, r1 = d1 + 1 := ⟨r1 - 1, by omega⟩
  rw [det_interpMat_eq] at h ⊢
  simpa using superfactorial_mul_le_abs_det_interpMatSum d0 d1 _ _ h

end LargePrimeGaps

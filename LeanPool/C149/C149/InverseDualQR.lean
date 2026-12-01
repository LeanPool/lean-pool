/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.OrderedTriangular
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Finite complex QR factorization for the inverse-dual frame. -/

@[expose] public section


noncomputable section
open Matrix InnerProductSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

namespace C149.InverseDualQR

variable {n : ℕ}

/-- Full finite complex QR, constructed by Gram–Schmidt. No QR data are
assumed, and no nonzero-minor or distinct-eigenvalue condition is needed. -/
theorem exists_unitary_upper
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        R.IsUpperTriangular ∧ (U : Matrix _ _ ℂ) * R = A := by
  let f : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun j => WithLp.toLp 2 (A.col j)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) =
      Fintype.card (Fin (n + 1)) := by simp
  let b := gramSchmidtOrthonormalBasis hdim f
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  let U : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
    ⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_unitary b⟩
  let R := b.toBasis.toMatrix f
  refine ⟨U, R, gramSchmidtOrthonormalBasis_inv_isUpperTriangular hdim f, ?_⟩
  change e.toBasis.toMatrix b * b.toBasis.toMatrix f = A
  calc
    _ = e.toBasis.toMatrix f := Module.Basis.toMatrix_mul_toMatrix e.toBasis b.toBasis f
    _ = A := by ext i j; rfl

/-- Invertibility of the upper factor follows from invertibility of the
original matrix, after the constructive full QR above. -/
theorem exists_unitary_upper_isUnit
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : IsUnit A) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        R.IsUpperTriangular ∧ IsUnit R ∧ (U : Matrix _ _ ℂ) * R = A := by
  obtain ⟨U, R, htri, hQR⟩ := exists_unitary_upper A
  have hU : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ *
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := Unitary.coe_star_mul_self U
  have hR : R = (U : Matrix _ _ ℂ)ᴴ * A := by
    rw [← hQR, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  refine ⟨U, R, htri, ?_, hQR⟩
  rw [hR]
  exact ((Matrix.isUnit_conjTranspose _).mpr Unitary.isUnit_coe).mul hA

/-- A monotone diagonal's full low cutoff. Repeated entries are retained
together by the predicate, so every threshold defines an initial segment. -/
def cutoffProjection (lam : Fin (n + 1) → ℝ) (eps : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun i => if lam i ≤ eps then 1 else 0)

/-- Any upper triangular matrix preserves every full increasing-diagonal
low cutoff. This holds simultaneously for all thresholds. -/
lemma upper_preserves_cutoff
    (lam : Fin (n + 1) → ℝ) (hmono : Monotone lam)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hR : R.IsUpperTriangular)
    (eps : ℝ) :
    cutoffProjection lam eps * R * cutoffProjection lam eps =
      R * cutoffProjection lam eps := by
  ext i j
  by_cases hi : lam i ≤ eps
  · by_cases hj : lam j ≤ eps <;>
      simp [cutoffProjection, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  · by_cases hj : lam j ≤ eps
    · have hij : j < i := by
        by_contra hh
        have hji : i ≤ j := le_of_not_gt hh
        exact hi ((hmono hji).trans hj)
      have hz : R i j = 0 := hR hij
      simp [cutoffProjection, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, hz]
    · simp [cutoffProjection, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]


end C149.InverseDualQR

/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.Quantum.FiniteMatrix.Order

/-!
# Block-diagonal finite matrix operators

This module contains block-diagonal trace and positive-semidefinite order facts
for finite complex matrices.  The canonical SDP block algebra in Section 9 uses
these lemmas to compare the paper's block form with Mathlib's
`Matrix.blockDiagonal`.
-/

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder Matrix.Norms.Elementwise
open WithLp

namespace Matrix

/-- A block-diagonal matrix is the sum of its blocks tensored with the
coordinate projections on the block index. -/
theorem blockDiagonal_eq_sum_kronecker_diagonal {o m : Type*}
    [Fintype o] [DecidableEq o] [Finite m] (B : o → Matrix m m ℂ) :
    Matrix.blockDiagonal B =
      ∑ b : o, Matrix.kronecker (B b)
        (Matrix.diagonal fun c : o => if c = b then (1 : ℂ) else 0) := by
  classical
  let : Fintype m := Fintype.ofFinite m
  ext x y
  rcases x with ⟨i, bx⟩
  rcases y with ⟨j, cy⟩
  rw [Matrix.sum_apply]
  by_cases hxy : bx = cy
  · subst cy
    simp [Matrix.blockDiagonal_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  · simp [Matrix.blockDiagonal_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, hxy]

/-- `Matrix.blockDiagonal` as a linear map.

Mathlib provides `Matrix.blockDiagonalAddMonoidHom` and
`Matrix.blockDiagonal_smul`; this declaration packages these two facts in the
linear form needed by finite-dimensional block SDP arguments. -/
def blockDiagonalLinearMap (R : Type*) (m n o α : Type*)
    [Semiring R] [DecidableEq o] [AddCommMonoid α] [Module R α] :
    (o → Matrix m n α) →ₗ[R] Matrix (m × o) (n × o) α where
  toFun := Matrix.blockDiagonal
  map_add' := Matrix.blockDiagonal_add
  map_smul' := Matrix.blockDiagonal_smul

@[simp]
theorem blockDiagonalLinearMap_apply (R : Type*) (m n o α : Type*)
    [Semiring R] [DecidableEq o] [AddCommMonoid α] [Module R α]
    (B : o → Matrix m n α) :
    Matrix.blockDiagonalLinearMap R m n o α B = Matrix.blockDiagonal B :=
  rfl

/-- A block-diagonal complex matrix is positive semidefinite when all of its
diagonal blocks are positive semidefinite. -/
theorem blockDiagonal_nonneg {o m : Type*}
    [Finite o] [DecidableEq o] [Finite m]
    (B : o → Matrix m m ℂ) (hB : ∀ b, 0 ≤ B b) :
    0 ≤ Matrix.blockDiagonal B := by
  classical
  let : Fintype o := Fintype.ofFinite o
  let : Fintype m := Fintype.ofFinite m
  rw [Matrix.blockDiagonal_eq_sum_kronecker_diagonal B]
  exact Finset.sum_nonneg fun b _ =>
    MIPStarRE.Quantum.kronecker_nonneg (hB b) (by
      refine Matrix.nonneg_iff_posSemidef.mpr ?_
      exact Matrix.PosSemidef.diagonal <| by
        intro c
        by_cases hc : c = b <;> simp [hc])

/-- A block-diagonal complex matrix is positive semidefinite exactly when each
of its diagonal blocks is positive semidefinite. -/
theorem blockDiagonal_nonneg_iff {o m : Type*}
    [Finite o] [DecidableEq o] [Finite m]
    (B : o → Matrix m m ℂ) :
    0 ≤ Matrix.blockDiagonal B ↔ ∀ b, 0 ≤ B b := by
  classical
  let : Fintype o := Fintype.ofFinite o
  let : Fintype m := Fintype.ofFinite m
  constructor
  · intro hB b
    refine Matrix.nonneg_iff_posSemidef.mpr ?_
    let e : m → m × o := fun i => (i, b)
    have hsub :
        ((Matrix.blockDiagonal B).submatrix e e).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp hB).submatrix e
    have hEq : (Matrix.blockDiagonal B).submatrix e e = B b := by
      ext i j
      simp [e, Matrix.blockDiagonal_apply_eq]
    simpa [hEq] using hsub
  · exact Matrix.blockDiagonal_nonneg B

end Matrix

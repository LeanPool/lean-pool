/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import LeanPool.KPZDirectedLandscape.Fredholm.Hadamard.RowCoordinates

/-! Hadamard's inequality for the Fredholm series estimate at ls:705. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

/-- Hadamard's inequality in row form. -/
theorem norm_det_le_prod_row_norm {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) 𝕜) :
    ‖A.det‖ ≤ ∏ i, Real.sqrt (∑ j, ‖A i j‖ ^ 2) := by
  by_cases hk : k = 0
  · subst k
    simp only [Matrix.det_isEmpty, norm_one, Finset.univ_eq_empty, Finset.prod_empty, le_refl]
  by_cases hdep : ¬ LinearIndependent 𝕜 (hadamardEuclideanRow A)
  · have hrows : ¬ LinearIndependent 𝕜 (fun i ↦ A i) :=
      fun h ↦ hdep ((hadamard_euclideanRow_linearIndependent_iff A).mpr h)
    rw [Matrix.det_eq_zero_of_not_linearIndependent_rows hrows, norm_zero]
    exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  let rows := hadamardEuclideanRow A
  let standard := EuclideanSpace.basisFun (Fin k) 𝕜
  have dimension : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin k)) = Fintype.card (Fin k) :=
    finrank_euclideanSpace
  let orthogonal := InnerProductSpace.gramSchmidtOrthonormalBasis dimension rows
  have hchange :
      standard.toBasis.toMatrix orthogonal * orthogonal.toBasis.toMatrix rows = A.transpose :=
    (standard.toBasis.toMatrix_mul_toMatrix orthogonal.toBasis rows).trans
      (hadamard_euclideanRow_toMatrix A)
  have hdet : A.det = standard.toBasis.det orthogonal * orthogonal.toBasis.det rows := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul, hchange,
      Matrix.det_transpose]
  have hdiagonal : orthogonal.toBasis.det rows = ∏ i, inner 𝕜 (orthogonal i) (rows i) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_det dimension rows
  rw [hdet, norm_mul, standard.det_to_matrix_orthonormalBasis orthogonal, one_mul, hdiagonal,
    norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ?_
  intro i _
  simpa only [orthogonal.norm_eq_one, one_mul, rows, hadamard_norm_euclideanRow] using
    (norm_inner_le_norm (𝕜 := 𝕜) (orthogonal i) (rows i))

end KPZDirectedLandscape.Fredholm

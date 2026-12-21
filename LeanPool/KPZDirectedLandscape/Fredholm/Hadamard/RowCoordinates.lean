/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Basis

/-! Euclidean coordinates and norms of the rows of a square matrix. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}

/-- A matrix row viewed as a vector with the Euclidean norm. -/
noncomputable def hadamardEuclideanRow (A : Matrix (Fin k) (Fin k) 𝕜) (i : Fin k) :
    EuclideanSpace 𝕜 (Fin k) :=
  (WithLp.linearEquiv 2 𝕜 (Fin k → 𝕜)).symm (A i)

/-- The Euclidean realization preserves each entry of the row. -/
theorem hadamardEuclideanRow_apply (A : Matrix (Fin k) (Fin k) 𝕜) (i j : Fin k) :
    hadamardEuclideanRow A i j = A i j := by
  rw [hadamardEuclideanRow, WithLp.linearEquiv_symm_apply]
  rfl

/-- Linear independence is preserved by the Euclidean realization of the rows. -/
theorem hadamard_euclideanRow_linearIndependent_iff (A : Matrix (Fin k) (Fin k) 𝕜) :
    LinearIndependent 𝕜 (hadamardEuclideanRow A) ↔ LinearIndependent 𝕜 (fun i ↦ A i) := by
  let e := (WithLp.linearEquiv 2 𝕜 (Fin k → 𝕜)).symm
  exact e.toLinearMap.linearIndependent_iff_of_injOn e.injective.injOn

/-- Basis coordinate matrices store the vectors as columns, giving the transpose. -/
theorem hadamard_euclideanRow_toMatrix (A : Matrix (Fin k) (Fin k) 𝕜) :
    (EuclideanSpace.basisFun (Fin k) 𝕜).toBasis.toMatrix (hadamardEuclideanRow A) =
      A.transpose := by
  ext i j
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hadamardEuclideanRow_apply, Matrix.transpose_apply]

/-- The Euclidean norm of a realized row is the square root of the sum of squared entry norms. -/
theorem hadamard_norm_euclideanRow (A : Matrix (Fin k) (Fin k) 𝕜) (i : Fin k) :
    ‖hadamardEuclideanRow A i‖ = Real.sqrt (∑ j, ‖A i j‖ ^ 2) := by
  simp only [EuclideanSpace.norm_eq, hadamardEuclideanRow_apply]

end KPZDirectedLandscape.Fredholm

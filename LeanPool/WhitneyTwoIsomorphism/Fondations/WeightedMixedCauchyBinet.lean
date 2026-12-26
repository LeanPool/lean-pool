/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.WeightedCauchyBinet

/-! # Mixed weighted Cauchy-Binet — IX.J.3 -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {m n R : Type*}
/-- Mixed weighted Cauchy–Binet over an arbitrary commutative ring. -/
theorem det_mul_diagonal_mul_transpose_eq_sum_mixedIndexSubsets [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n R) (c : n → R) :
    (A * Matrix.diagonal c * Bᵀ).det =
      ∑ s : {s : Finset n // s.card = Fintype.card m},
        (A.submatrix id (subsetIndexMap s)).det *
        (B.submatrix id (subsetIndexMap s)).det * edgeSetWeight c s.val := by
  classical
  rw [det_mul_eq_sum_indexSubsets]
  apply Finset.sum_congr rfl
  intro s _
  have ht : (Bᵀ).submatrix (subsetIndexMap (m := m) s) id =
      (B.submatrix id (subsetIndexMap (m := m) s))ᵀ := rfl
  rw [submatrix_mul_diagonal_columns, ht, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal,
    prod_subsetIndexMap_eq_edgeSetWeight]
  ac_rfl

end Theorie.Reseaux

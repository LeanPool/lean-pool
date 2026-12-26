/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.FiniteEdgeWeights
public import LeanPool.WhitneyTwoIsomorphism.Fondations.CauchyBinetGram

/-! # Weighted Cauchy-Binet — IX.J.2 -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

section Matrices

variable {m n R : Type*}

section Semiring

variable [CommSemiring R]

/-- Column restriction commutes with diagonal weighting. -/
theorem submatrix_mul_diagonal_columns [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix m n R) (c : n → R)
    (f : m → n) :
    (A * Matrix.diagonal c).submatrix id f =
      A.submatrix id f * Matrix.diagonal (fun i => c (f i)) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, id_eq]

/-- The product over a selected enumeration equals the edge-set weight. -/
theorem prod_subsetIndexMap_eq_edgeSetWeight [Fintype m]
    (c : n → R) (s : {s : Finset n // s.card = Fintype.card m}) :
    (∏ i : m, c (subsetIndexMap s i)) = edgeSetWeight c s.val := by
  classical
  unfold edgeSetWeight
  refine Finset.prod_bij (fun i _ => subsetIndexMap s i) ?_ ?_ ?_ ?_
  · intro i _
    exact (subsetIndexEquiv s i).property
  · intro i _ j _ hij
    exact subsetIndexMap_injective s hij
  · intro j hj
    obtain ⟨i, hi⟩ := (subsetIndexEquiv (m := m) s).surjective ⟨j, hj⟩
    exact ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  · intros
    rfl

end Semiring

variable [CommRing R]

/-- Weighted Cauchy–Binet as a sum of squared minors. -/
theorem det_mul_diagonal_mul_transpose_eq_sum_indexSubsets
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (c : n → R) :
    (A * Matrix.diagonal c * Aᵀ).det =
      ∑ s : {s : Finset n // s.card = Fintype.card m},
        (A.submatrix id (subsetIndexMap s)).det ^ 2 * edgeSetWeight c s.val := by
  classical
  rw [det_mul_eq_sum_indexSubsets]
  apply Finset.sum_congr rfl
  intro s _
  have ht : (Aᵀ).submatrix (subsetIndexMap (m := m) s) id =
      (A.submatrix id (subsetIndexMap (m := m) s))ᵀ := rfl
  rw [submatrix_mul_diagonal_columns, ht, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal,
    prod_subsetIndexMap_eq_edgeSetWeight, pow_two]
  ac_rfl

/-- Weighted Cauchy–Binet without a chosen enumeration in the summand. -/
theorem det_mul_diagonal_mul_transpose_eq_sum_gramSubsets
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (c : n → R) :
    (A * Matrix.diagonal c * Aᵀ).det =
      ∑ s : {s : Finset n // s.card = Fintype.card m},
        ((A.submatrix id (Subtype.val : ↥s.val → n)) *
          (A.submatrix id (Subtype.val : ↥s.val → n))ᵀ).det *
            edgeSetWeight c s.val := by
  rw [det_mul_diagonal_mul_transpose_eq_sum_indexSubsets]
  apply Finset.sum_congr rfl
  intro s _
  rw [minor_sq_eq_gram_subset A s]

end Matrices

end Theorie.Reseaux

/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.CauchyBinet

/-! # Gram determinants from Cauchy–Binet

The square minors can be replaced by Gram determinants of column restrictions
indexed by the actual subset. This removes the chosen enumeration from the
summand and prepares the application to edge-indexed networks. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {m n R : Type*} [CommRing R]

/-- Cauchy–Binet for a Gram matrix, as a sum of squares of minors. -/
theorem det_mul_transpose_eq_sum_indexSubsets [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n R) :
    (A * Aᵀ).det = ∑ s : {s : Finset n // s.card = Fintype.card m},
      (A.submatrix id (subsetIndexMap (m := m) s)).det ^ 2 := by
  classical
  rw [det_mul_eq_sum_indexSubsets A Aᵀ]
  apply Finset.sum_congr rfl
  intro s _
  have ht : (Aᵀ).submatrix (subsetIndexMap (m := m) s) id =
      (A.submatrix id (subsetIndexMap (m := m) s))ᵀ := rfl
  rw [ht, Matrix.det_transpose, pow_two]

/-- The square of a minor is the Gram determinant of the actual column
    restriction, independently of the reference enumeration. -/
theorem minor_sq_eq_gram_subset [Fintype m] [DecidableEq m]
    (A : Matrix m n R) (s : {s : Finset n // s.card = Fintype.card m}) :
    (A.submatrix id (subsetIndexMap (m := m) s)).det ^ 2 =
      ((A.submatrix id (Subtype.val : ↥s.val → n)) *
        (A.submatrix id (Subtype.val : ↥s.val → n))ᵀ).det := by
  classical
  let P : Matrix m m R := A.submatrix id (subsetIndexMap (m := m) s)
  let Q : Matrix m ↥s.val R := A.submatrix id Subtype.val
  have h : P * Pᵀ = Q * Qᵀ := by
    ext i j
    change (∑ k : m, A i (subsetIndexMap (m := m) s k) *
        A j (subsetIndexMap (m := m) s k)) =
      ∑ k : ↥s.val, A i k.val * A j k.val
    let e := subsetIndexEquiv (m := m) s
    refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_univ _
    · intro k _ l _ hkl
      exact e.injective hkl
    · intro k _
      obtain ⟨l, hl⟩ := e.surjective k
      exact ⟨l, Finset.mem_univ _, hl⟩
    · intro k _
      rfl
  change P.det ^ 2 = (Q * Qᵀ).det
  rw [← h, Matrix.det_mul, Matrix.det_transpose, pow_two]

/-- Cauchy–Binet for Gram matrices without a reference enumeration in
    the summand. The subsets retain the actual column indices. -/
theorem det_mul_transpose_eq_sum_gramSubsets [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n R) :
    (A * Aᵀ).det = ∑ s : {s : Finset n // s.card = Fintype.card m},
      ((A.submatrix id (Subtype.val : ↥s.val → n)) *
        (A.submatrix id (Subtype.val : ↥s.val → n))ᵀ).det := by
  classical
  rw [det_mul_transpose_eq_sum_indexSubsets A]
  apply Finset.sum_congr rfl
  intro s _
  exact minor_sq_eq_gram_subset A s

end Theorie.Reseaux

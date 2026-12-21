/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Expansion of a determinant of a rectangular product into injective column selections. -/

namespace KPZDirectedLandscape.Fredholm.Binet

open scoped BigOperators

variable {R : Type*} [CommRing R] {k r : ℕ}

private theorem det_mul_sum_selections
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det =
      ∑ u : Fin k → Fin r, (∏ j, B (u j) j) * (A.submatrix id u).det := by
  let columnTerm : Fin k → Fin r → Fin k → R :=
    fun j a => B a j • fun i => A i a
  have hRows : (A * B).transpose = fun j => ∑ a, columnTerm j a := by
    ext j i
    simp only [Matrix.transpose_apply, Matrix.mul_apply, columnTerm, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  let D := (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap
  calc
    (A * B).det = D (fun j => ∑ a, columnTerm j a) := by
      rw [← Matrix.det_transpose (A * B)]
      change D ((A * B).transpose) = _
      rw [hRows]
    _ = ∑ u : Fin k → Fin r, D (fun j => columnTerm j (u j)) := D.map_sum columnTerm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        D (fun j => columnTerm j (u j)) =
            (∏ j, B (u j) j) * (A.submatrix id u).transpose.det :=
          D.map_smul_univ (fun j => B (u j) j) (A.submatrix id u).transpose
        _ = _ := by rw [Matrix.det_transpose]

theorem det_mul_sum_injective
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det =
      ∑ u : {u : Fin k → Fin r // Function.Injective u},
        (∏ j, B (u.val j) j) * (A.submatrix id u.val).det := by
  classical
  let summand (u : Fin k → Fin r) := (∏ j, B (u j) j) * (A.submatrix id u).det
  have hZero (u : Fin k → Fin r) (hu : ¬ Function.Injective u) : summand u = 0 := by
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, u i = u j ∧ i ≠ j := by
      simpa only [Function.Injective, not_forall, not_imp, exists_prop] using hu
    have hdet : (A.submatrix id u).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun x => congrArg (A x) hij)
    simp only [summand, hdet, mul_zero]
  calc
    (A * B).det = ∑ u : Fin k → Fin r, summand u := det_mul_sum_selections A B
    _ = ∑ u ∈ Finset.univ.filter Function.Injective, summand u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => hZero u ?_
      simpa only [Finset.mem_filter_univ] using hu
    _ = _ := Finset.sum_subtype (Finset.univ.filter Function.Injective)
      Finset.mem_filter_univ summand

end KPZDirectedLandscape.Fredholm.Binet

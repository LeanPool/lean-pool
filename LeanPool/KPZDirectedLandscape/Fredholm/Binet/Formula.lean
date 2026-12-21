/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import all LeanPool.KPZDirectedLandscape.Fredholm.Binet.Selections
import all LeanPool.KPZDirectedLandscape.Fredholm.Binet.Expansion

/-! The rectangular Cauchy–Binet formula over a commutative ring. -/

namespace KPZDirectedLandscape.Fredholm

open scoped BigOperators

private theorem sum_permuted_minors {R : Type*} [CommRing R] {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R)
    (e : Fin k → Fin r) :
    (∑ σ : Equiv.Perm (Fin k), (∏ j, B (e (σ j)) j) *
      (A.submatrix id (e ∘ σ)).det) =
      (A.submatrix id e).det * (B.submatrix e id).det := by
  rw [Matrix.det_apply' (B.submatrix e id), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hMinor : A.submatrix id (e ∘ σ) = (A.submatrix id e).submatrix id σ := rfl
  rw [hMinor, Matrix.det_permute']
  simp only [Matrix.submatrix_apply, id_eq]
  ac_rfl

public section

/-- The determinant of a rectangular product is the sum of products of
corresponding square minors. The sum is empty when `r < k`. -/
theorem det_mul_eq_sum_powersetCard {R : Type*} [CommRing R] {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det =
      ∑ s ∈ ((Finset.univ : Finset (Fin r)).powersetCard k).attach,
        let e := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
        (A.submatrix id e).det * (B.submatrix e id).det := by
  classical
  calc
    (A * B).det =
        ∑ u : {u : Fin k → Fin r // Function.Injective u},
          (∏ j, B (u.val j) j) * (A.submatrix id u.val).det :=
      Binet.det_mul_sum_injective A B
    _ = ∑ p : Binet.SelectedSet k r × Equiv.Perm (Fin k),
          (∏ j, B (Binet.sortedSelection p.1 (p.2 j)) j) *
            (A.submatrix id (Binet.sortedSelection p.1 ∘ p.2)).det := by
      symm
      refine Fintype.sum_equiv (Binet.selectionEquiv k r) _ _ ?_
      rintro ⟨s, σ⟩
      have hSelection : (Binet.selectionEquiv k r (s, σ)).val =
          Binet.sortedSelection s ∘ σ :=
        funext (Binet.selectionEquiv_apply s σ)
      rw [hSelection]
      rfl
    _ = ∑ s : Binet.SelectedSet k r,
          (A.submatrix id (Binet.sortedSelection s)).det *
            (B.submatrix (Binet.sortedSelection s) id).det := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => sum_permuted_minors A B (Binet.sortedSelection s)
    _ = _ := rfl

end

end KPZDirectedLandscape.Fredholm

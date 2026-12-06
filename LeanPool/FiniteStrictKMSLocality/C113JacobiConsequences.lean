/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JacobiFlow
public import Mathlib.Data.Fin.Tuple.Sort

/-! Consequences of positive ordered minors for arbitrary row and column selections. -/

@[expose] public section

open scoped Matrix
open NormedSpace

namespace C113Jacobi

/-- The full Jacobi flow has unit determinant, including at negative flow time. -/
theorem det_exp_smul_eq_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hzero : ∀ i j, ¬ Neighbor i j → A i j = 0) (t : ℝ) : (exp (t • A)).det = 1 := by
  let I : Ordered N N := ⟨id, strictMono_id⟩
  have hsingle (J : Ordered N N) : J = I := by
    apply Subtype.ext
    apply J.property.eq_of_range_eq strictMono_id
    rw [Set.range_eq_univ.mpr (Finite.surjective_of_injective J.property.injective), Set.range_id]
  have hdiag (i : Fin N) : A i i = 0 := hzero i i (by unfold Neighbor; omega)
  have hz : (additiveCompound A : Matrix (Ordered N N) (Ordered N N) ℝ) = 0 := by
    ext J K
    rw [hsingle J, hsingle K]
    simp [additiveCompound, hdiag]
  have he := minors_exp_smul (p := N) A hzero t
  rw [hz, smul_zero, exp_zero] at he
  have hi := congrArg (fun B : Matrix (Ordered N N) (Ordered N N) ℝ => B I I) he
  simpa [minors, I] using hi

/-- Permute independently to the increasing row and column orders. Thus the ordered-minor
condition ensures nonsingularity for any two injective coordinate lists. -/
theorem submatrix_det_ne_zero_of_ordered {ι F : Type*} [LinearOrder ι] [CommRing F] {p : ℕ}
    (A : Matrix ι ι F)
    (hordered : ∀ {I J : Fin p → ι}, StrictMono I → StrictMono J → (A.submatrix I J).det ≠ 0)
    {I J : Fin p → ι} (hI : Function.Injective I) (hJ : Function.Injective J) :
    (A.submatrix I J).det ≠ 0 := by
  let σ := Tuple.sort I
  let τ := Tuple.sort J
  have hσ : StrictMono (I ∘ σ) :=
    (Tuple.monotone_sort I).strictMono_of_injective (hI.comp σ.injective)
  have hτ : StrictMono (J ∘ τ) :=
    (Tuple.monotone_sort J).strictMono_of_injective (hJ.comp τ.injective)
  intro hz
  have he : ((A.submatrix I J).submatrix σ τ).det = 0 := by
    change (((A.submatrix I J).submatrix id τ).submatrix σ id).det = 0
    rw [Matrix.det_permute, Matrix.det_permute', hz, mul_zero, mul_zero]
  rw [Matrix.submatrix_submatrix] at he
  exact hordered hσ hτ he

/-- Selecting any distinct rows and distinct columns of the Jacobi exponential gives a
nonsingular square minor. Either list may be supplied in arbitrary order. -/
theorem exp_submatrix_det_ne_zero {N p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hzero : ∀ i j, ¬ Neighbor i j → A i j = 0)
    (hpos : ∀ i j, Neighbor i j → 0 < A i j) {I J : Fin p → Fin N}
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    ((exp A).submatrix I J).det ≠ 0 :=
  submatrix_det_ne_zero_of_ordered (exp A)
    (fun hR hC => (exp_ordered_minor_pos hzero hpos hR hC).ne') hI hJ

/-- Any equally sized list of distinct rows from the submatrix on distinct
columns is independent. -/
theorem exp_submatrix_linearIndependent_rows {N p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hzero : ∀ i j, ¬ Neighbor i j → A i j = 0)
    (hpos : ∀ i j, Neighbor i j → 0 < A i j) {I J : Fin p → Fin N}
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    LinearIndependent ℝ ((exp A).submatrix I J) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (exp_submatrix_det_ne_zero hzero hpos hI hJ)

end C113Jacobi

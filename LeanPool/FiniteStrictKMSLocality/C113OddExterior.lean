/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The exterior-power reduction for odd forbidden minors. -/

@[expose] public section

open Matrix Set Module
open scoped BigOperators

namespace C113

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The ordered tuple belonging to a fixed-size subset. -/
abbrev subsetOrder {p : ℕ} (s : powersetCard ι p) : Fin p ↪o ι := powersetCard.ofFinEmbEquiv.symm s

/-- Invertible coefficient matrices act injectively by their ordered minors in every degree. -/
theorem ordered_minors_detect {p : ℕ} (S : Matrix ι ι F) (hS : S.det ≠ 0)
    (a : powersetCard ι p → F)
    (h : ∀ u, ∑ j, (S.submatrix (subsetOrder u) (subsetOrder j)).det * a j = 0) :
    a = 0 := by
  classical
  let b := Pi.basisFun F ι
  let w := b.exteriorPower p
  let v := ∑ j, a j • w j
  have hentry (u j : powersetCard ι p) :
      w.repr (exteriorPower.map p S.mulVecLin (w j)) u =
        (S.submatrix (subsetOrder u) (subsetOrder j)).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
      exteriorPower.map_apply_ιMulti_family]
    simp only [b, exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti,
      Function.comp_apply, Basis.coord_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [← Matrix.det_transpose]
    rfl
  have hv : exteriorPower.map p S.mulVecLin v = 0 := by
    apply w.repr.injective
    ext u
    simpa only [v, map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
      hentry, mul_comm, map_zero, Finsupp.zero_apply] using h u
  have hinj := exteriorPower.map_injective_field (n := p) (f := S.mulVecLin) <|
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS))
  have vzero : v = 0 := hinj <| hv.trans (map_zero _).symm
  funext j
  have hj := congrArg (fun x => w.repr x j) vzero
  simpa [v, Finset.sum_apply', Basis.repr_self, Finsupp.single_apply, eq_comm] using hj

variable {l q p : ℕ}

/-- The prefix-swap determinant factors into the fixed prefix and the selected Schur minor. -/
theorem odd_prefix_minor
    (P : Matrix (Fin l) (Fin l) F) (B : Matrix (Fin l) (Fin q) F)
    (C : Matrix (Fin q) (Fin l) F) (D : Matrix (Fin q) (Fin q) F)
    (hP : P.det ≠ 0) (u j : Fin p → Fin q) :
    ((Matrix.fromBlocks P B C D).submatrix (Sum.map id u) (Sum.map id j)).det =
      P.det * ((D - C * P⁻¹ * B).submatrix u j).det := by
  let _ := P.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hP)
  rw [Matrix.fromBlocks_submatrix_sumMap, Matrix.submatrix_id_id, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv]
  congr 2

/-- The forbidden fixed-prefix outputs determine the entire odd input coefficient vector.
Rows and columns are placed with the prefix first. Reordering them contributes a nonzero sign. -/
theorem odd_prefix_forbidden_detect
    (P : Matrix (Fin l) (Fin l) F) (B : Matrix (Fin l) (Fin q) F)
    (C : Matrix (Fin q) (Fin l) F) (D : Matrix (Fin q) (Fin q) F)
    (hP : P.det ≠ 0) (hFull : (Matrix.fromBlocks P B C D).det ≠ 0)
    (a : powersetCard (Fin q) p → F)
    (h : ∀ u, ∑ j, ((Matrix.fromBlocks P B C D).submatrix
      (Sum.map id (subsetOrder u)) (Sum.map id (subsetOrder j))).det * a j = 0) :
    a = 0 := by
  let S := D - C * P⁻¹ * B
  have hS : S.det ≠ 0 := by
    have he := odd_prefix_minor (p := q) P B C D hP id id
    have he' : (Matrix.fromBlocks P B C D).det = P.det * S.det := by
      simpa only [Sum.map_id_id, Matrix.submatrix_id_id, S] using he
    intro hz
    exact hFull (by rw [he', hz, mul_zero])
  apply ordered_minors_detect S hS a
  intro u
  have hu := h u
  simp_rw [odd_prefix_minor P B C D hP, mul_assoc, ← Finset.mul_sum] at hu
  exact (mul_eq_zero.mp hu).resolve_left hP

end C113

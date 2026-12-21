/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Probability.ConditionalProbability

/-! The sign is obtained by closing each reference chain through its forced source. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- At the two edges incident to the source the weight is positive.
All edges between real points carry the minus sign of the transfer block. -/
def rectangleChainSign {m : ℕ} (i : Fin (m + 2)) : ℝ :=
  if i.val = 0 ∨ i.val + 1 = m + 2 then 1 else -1

open Classical in
theorem rectangle_chain_sign_mul_self {m : ℕ} (i : Fin (m + 2)) :
    rectangleChainSign i * rectangleChainSign i = 1 := by
  unfold rectangleChainSign
  split <;> norm_num

open Classical in
/-- A chain starts at its forced source and visits one point at every subsequent level. -/
abbrev RectangleChainIndex (N : ℕ) := (j : Fin N) × (Fin (N - (j.val + 1) + 2))

open Classical in
/-- The reference permutation on the disjoint chains. -/
def rectangleChainRotate (N : ℕ) : Equiv.Perm (RectangleChainIndex N) :=
  Equiv.sigmaCongrRight fun j => finRotate (N - (j.val + 1) + 2)

open Classical in
/-- A signed permutation matrix with its nonzero entry in column `σ i` of row `i`. -/
noncomputable def rectangleSignedPerm {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι)
    (d : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => if σ i = j then d i else 0

open Classical in
private theorem rectangle_signed_perm_det {ι : Type*} [DecidableEq ι] [Fintype ι]
    (σ : Equiv.Perm ι) (d : ι → ℝ) :
    (rectangleSignedPerm σ d).det = (Equiv.Perm.sign σ : ℝ) * ∏ i, d i := by
  have heq : rectangleSignedPerm σ d =
      Matrix.diagonal d * (1 : Matrix ι ι ℝ).submatrix σ id := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [rectangleSignedPerm, Matrix.one_apply, Matrix.diagonal_apply_eq]
    · intro k _ hki
      simp [Matrix.diagonal_apply_ne _ hki.symm]
    · simp
  rw [heq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Matrix.det_one, mul_one,
    mul_comm]

open Classical in
private theorem rectangle_chain_block_det (m : ℕ) :
    (rectangleSignedPerm (finRotate (m + 2)) rectangleChainSign).det = -1 := by
  have hprod : ∏ i : Fin (m + 2), rectangleChainSign i = (-1 : ℝ) ^ m := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have hzero : rectangleChainSign (0 : Fin (m + 2)) = 1 := by simp [rectangleChainSign]
    have hlast : rectangleChainSign (Fin.last m).succ = 1 := by simp [rectangleChainSign]
    have hmid (i : Fin m) : rectangleChainSign i.castSucc.succ = -1 := by
      unfold rectangleChainSign
      apply ite_eq_right
      simp only [Fin.val_succ, Fin.val_castSucc]
      have := i.isLt
      omega
    rw [hzero, hlast]
    simp only [hmid, one_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [rectangle_signed_perm_det, sign_finRotate, hprod]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  change (-1 : ℝ) ^ (m + 1) * (-1) ^ m = -1
  rw [pow_succ', mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

open Classical in
theorem rectangle_chain_matrix_det (N : ℕ) :
    (rectangleSignedPerm (rectangleChainRotate N)
      (fun i => rectangleChainSign i.snd)).det = (-1 : ℝ) ^ N := by
  classical
  let M := rectangleSignedPerm (rectangleChainRotate N) (fun i => rectangleChainSign i.snd)
  have ht : M.BlockTriangular Sigma.fst := by
    intro i j h
    apply ite_eq_right
    intro he
    have hh := congrArg Sigma.fst he
    exact h.ne hh.symm
  change M.det = _
  rw [ht.det_fintype]
  have hb (j : Fin N) : (M.toSquareBlock Sigma.fst j).det = -1 := by
    let e : Fin (N - (j.val + 1) + 2) ≃ {i : RectangleChainIndex N // i.fst = j} :=
      { toFun := fun i => ⟨⟨j, i⟩, rfl⟩
        invFun := fun i => i.property ▸ i.val.snd
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨⟨k, i⟩, rfl⟩; rfl }
    rw [← Matrix.det_submatrix_equiv_self e]
    refine Eq.trans (congrArg Matrix.det ?_) (rectangle_chain_block_det _)
    ext i k
    simp [M, e, Matrix.toSquareBlock_def, rectangleSignedPerm,
      rectangleChainRotate]
  simp only [hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

open Classical in
/-- Row matching and row signs can be taken out as a signed permutation matrix. -/
theorem rectangle_det_mul_signed_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (d : ι → ℝ) (hd : ∀ i, d i * d i = 1) :
    M.det = (rectangleSignedPerm σ d).det *
      ((Matrix.diagonal (d ∘ σ.symm) * M.submatrix σ.symm id)).det := by
  classical
  let D := Matrix.diagonal (d ∘ σ.symm) * M.submatrix σ.symm id
  have hM : M = rectangleSignedPerm σ d * D := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [D, rectangleSignedPerm, Matrix.diagonal_mul, ← mul_assoc, hd]
    · intro k _ hk
      simp [rectangleSignedPerm, Ne.symm hk]
    · simp
  exact (congrArg Matrix.det hM).trans (Matrix.det_mul _ _)

end KPZDirectedLandscape.TASEP

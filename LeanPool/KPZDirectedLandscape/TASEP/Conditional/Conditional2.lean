/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Conditional.Conditional
import LeanPool.KPZDirectedLandscape.TASEP.Conditional.Inversion2
import LeanPool.KPZDirectedLandscape.TASEP.Conditional.Void

/-!
# Correlation numerators for finite conditional signed ensembles

The signed principal-minor expansion of the restricted kernel is a sum
of void numerators. Boolean inclusion-exclusion retains the configurations
containing all designated sites.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem conditional_det_restrict_one_sub {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (M : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) (A : Finset γ) :
    ((1 - M).submatrix (fun a : A => Sum.inr a.val) (fun a : A => Sum.inr a.val)).det =
      ∑ B ∈ A.powerset, (-1 : ℝ) ^ B.card *
        (M.submatrix (fun b : B => Sum.inr b.val) (fun b : B => Sum.inr b.val)).det := by
  let e : A → β ⊕ γ := fun a => Sum.inr a.val
  have he : Function.Injective e := Sum.inr_injective.comp Subtype.val_injective
  change ((1 - M).submatrix e e).det = _
  change ((1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix e e - M.submatrix e e).det = _
  rw [Matrix.submatrix_one _ he, conditional_det_one_sub, ← conditional_sum_subtype_powerset A]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.card_map, Matrix.submatrix_submatrix]
  congr 1
  let eS := S.equivMap (Function.Embedding.subtype (· ∈ A))
  rw [← Matrix.det_submatrix_equiv_self eS]
  rfl

open Classical in
/-- The unnormalized weight of configurations containing the test set is
the normalizing determinant times the associated correlation minor. -/
theorem conditional_lensemble {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (L : Matrix (β ⊕ γ) (β ⊕ γ) ℝ)
    (A : Finset γ) (hL : (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L).det ≠ 0) :
    (∑ S ∈ Finset.univ.powerset with A ⊆ S, forcedMinor L S) =
      (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L).det *
        (Matrix.submatrix
          (1 - (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L)⁻¹)
          (fun a : A => Sum.inr a.val) (fun a : A => Sum.inr a.val)).det := by
  rw [conditional_det_restrict_one_sub, Finset.mul_sum,
    ← conditional_sum_void_weights A (forcedMinor L)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [conditional_lensemble_void L B hL]
  ac_rfl

end KPZDirectedLandscape.TASEP

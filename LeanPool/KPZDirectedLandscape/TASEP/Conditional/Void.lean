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
import LeanPool.KPZDirectedLandscape.TASEP.Minors.Jacobi2

/-!
# Void weights as complementary principal minors

On the sites outside the test set the optional identity is still the full
identity. Expanding it and applying complementary Jacobi gives the void sum.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem det_congr_decidableEq {ι : Type*} [Fintype ι]
    {d₁ d₂ : DecidableEq ι} {M N : Matrix ι ι ℝ} (h : M = N) :
    @Matrix.det ι d₁ _ _ _ M = @Matrix.det ι d₂ _ _ _ N := by
  rw [Subsingleton.elim d₁ d₂, h]

open Classical in
private theorem forcedMinor_optional_one_restrict {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (L : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) (C : Finset γ) :
    forcedMinor (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L) C =
      ∑ S ∈ C.powerset, forcedMinor L S := by
  let e : β ⊕ C → β ⊕ γ := Sum.elim Sum.inl (Sum.inr ∘ Subtype.val)
  let Lc := L.submatrix e e
  have hid : (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ)).submatrix e e =
      (Matrix.fromBlocks 0 0 0 (1 : Matrix C C ℝ)) := by
    have hone : (1 : Matrix γ γ ℝ).submatrix (fun a : C => a.val) (fun a : C => a.val) = 1 :=
      Matrix.submatrix_one _ Subtype.val_injective
    ext (i | i) (j | j)
    · rfl
    · rfl
    · rfl
    · exact congr_fun (congr_fun hone i) j
  have hdet :
      forcedMinor (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L) C =
        (Matrix.fromBlocks 0 0 0 (1 : Matrix C C ℝ) + Lc).det := by
    rw [forcedMinor]
    apply det_congr_decidableEq
    change (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ)).submatrix e e + Lc = _
    rw [hid]
  rw [hdet, conditional_det_add_optional_one, ← conditional_sum_subtype_powerset C]
  refine Finset.sum_congr rfl fun S _ => ?_
  let eS := (Equiv.refl β).sumCongr (S.equivMap (Function.Embedding.subtype _))
  let eT : β ⊕ (S.map (Function.Embedding.subtype (· ∈ C))) → β ⊕ γ :=
    Sum.elim Sum.inl (Sum.inr ∘ Subtype.val)
  let M := L.submatrix eT eT
  rw [forcedMinor, forcedMinor]
  calc
    _ = (M.submatrix eS eS).det := by
      apply det_congr_decidableEq
      ext (i | i) (j | j) <;> rfl
    _ = M.det := Matrix.det_submatrix_equiv_self eS M
    _ = _ := det_congr_decidableEq rfl

open Classical in
/-- The unnormalized weight of configurations avoiding the test set is
the normalizing determinant times the associated principal inverse minor. -/
theorem conditional_lensemble_void {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (L : Matrix (β ⊕ γ) (β ⊕ γ) ℝ)
    (A : Finset γ) (hL : (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L).det ≠ 0) :
    (∑ S ∈ Finset.univ.powerset with Disjoint S A, forcedMinor L S) =
      (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L).det *
        (((Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L)⁻¹).submatrix
          (fun a : A => Sum.inr a.val) (fun a : A => Sum.inr a.val)).det := by
  rw [det_mul_inv_optional_minor _ A hL, forcedMinor_optional_one_restrict]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]

end KPZDirectedLandscape.TASEP

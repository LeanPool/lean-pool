/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced
import LeanPool.KPZDirectedLandscape.TASEP.Minors.Complement2

/-!
# Matrix multiplication and complementary column selection

Left multiplication acts independently on the two classes of columns.
When the complement columns are identity columns, the determinant of the
mixed matrix is the principal minor on the selected sites.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- Left multiplication distributes over selection of columns. -/
theorem mul_optionalColumnMix {β γ R : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    [NonUnitalNonAssocSemiring R] (P L M : Matrix (β ⊕ γ) (β ⊕ γ) R) (A : Finset γ) :
    P * optionalColumnMix L M A = optionalColumnMix (P * L) (P * M) A := by
  ext i (j | j)
  · rfl
  · simp only [Matrix.mul_apply, optionalColumnMix, Matrix.of_apply]
    by_cases h : j ∈ A
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]

/-- Identity columns on the complement isolate the selected principal minor. -/
theorem det_optionalColumnMix_left_one {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (M : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) (A : Finset γ) :
    (optionalColumnMix 1 M A).det =
      (M.submatrix (fun a : A => Sum.inr a.val) (fun a : A => Sum.inr a.val)).det := by
  let e := optionalPrincipalEquiv β A
  let l := e ∘ Sum.inl
  let r := e ∘ Sum.inr
  have hzero : (1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix r l = 0 := by
    ext i j
    exact Matrix.one_apply_ne (fun h => Sum.inr_ne_inl (e.injective h))
  have hone : (1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix l l = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, l, Function.comp_apply,
      e.injective.eq_iff, Sum.inl.injEq]
  calc
    (optionalColumnMix 1 M A).det = ((optionalColumnMix 1 M A).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = (M.submatrix r r).det := by
      have hblocks := optionalColumnMix_submatrix (1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) M A
      change ((optionalColumnMix 1 M A).submatrix e e) =
        Matrix.fromBlocks ((1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix l l)
          (M.submatrix l r) ((1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix r l)
          (M.submatrix r r) at hblocks
      rw [hblocks, hzero, hone, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    _ = _ := rfl

end KPZDirectedLandscape.TASEP

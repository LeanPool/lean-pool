/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Complement
public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced

/-!
# Principal block decomposition for selected columns

Applying the same equivalence to both indices gives an ordinary block matrix.
Identity columns make the upper-right block zero and the lower-right block
the identity.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- After reindexing, the two block columns come from the corresponding
matrices in the column selection. -/
theorem optionalColumnMix_submatrix {β γ R : Type*} [Fintype γ] [DecidableEq γ]
    (L M : Matrix (β ⊕ γ) (β ⊕ γ) R) (A : Finset γ) :
    let e := optionalPrincipalEquiv β A
    let l := e ∘ Sum.inl
    let r := e ∘ Sum.inr
    (optionalColumnMix L M A).submatrix e e =
      Matrix.fromBlocks (L.submatrix l l) (M.submatrix l r)
        (L.submatrix r l) (M.submatrix r r) := by
  dsimp only
  have hleft (i : β ⊕ γ) (j : β ⊕ (Finset.univ \ A : Finset γ)) :
      optionalColumnMix L M A i (optionalPrincipalEquiv β A (Sum.inl j)) =
        L i (optionalPrincipalEquiv β A (Sum.inl j)) := by
    rcases j with b | a
    · simp [optionalColumnMix]
    · have ha : a.val ∉ A := (Finset.mem_sdiff.mp a.property).2
      simp [optionalColumnMix, ha]
  have hright (i : β ⊕ γ) (a : A) :
      optionalColumnMix L M A i (optionalPrincipalEquiv β A (Sum.inr a)) =
        M i (optionalPrincipalEquiv β A (Sum.inr a)) := by
    simp [optionalColumnMix, a.property]
  ext (i | i) (j | j)
  · exact hleft _ _
  · exact hright _ _
  · exact hleft _ _
  · exact hright _ _

open Classical in
/-- Replacing selected columns by identity columns leaves the complementary
principal minor. -/
theorem det_optionalColumnMix_one {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (L : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) (A : Finset γ) :
    (optionalColumnMix L 1 A).det = forcedMinor L (Finset.univ \ A) := by
  let e := optionalPrincipalEquiv β A
  let l := e ∘ Sum.inl
  let r := e ∘ Sum.inr
  have hzero : (1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix l r = 0 := by
    ext i j
    exact Matrix.one_apply_ne (fun h => Sum.inl_ne_inr (e.injective h))
  have hone : (1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix r r = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, r, Function.comp_apply,
      e.injective.eq_iff, Sum.inr.injEq]
  have hminor : (L.submatrix l l).det = forcedMinor L (Finset.univ \ A) := by
    have hl : l = Sum.elim Sum.inl (Sum.inr ∘ Subtype.val) := by
      funext i
      cases i <;> rfl
    rw [hl, forcedMinor]
    congr 1
  calc
    (optionalColumnMix L 1 A).det = ((optionalColumnMix L 1 A).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = (L.submatrix l l).det := by
      have hblocks := optionalColumnMix_submatrix L (1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) A
      change ((optionalColumnMix L 1 A).submatrix e e) =
        Matrix.fromBlocks (L.submatrix l l) ((1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix l r)
          (L.submatrix r l) ((1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix r r) at hblocks
      rw [hblocks, hzero, hone, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    _ = forcedMinor L (Finset.univ \ A) := hminor

end KPZDirectedLandscape.TASEP

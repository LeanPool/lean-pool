/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced
import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced3
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Optional identity and principal-minor sums

The landed diagonal expansion gives the sum over all optional configurations.
With an empty forced type it is the ordinary principal-minor expansion.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Adding the identity on the optional block gives the sum of all forced minors. -/
theorem conditional_det_add_optional_one {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (L : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) :
    (Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + L).det =
      ∑ S ∈ (Finset.univ : Finset γ).powerset, forcedMinor L S := by
  simpa only [Finset.mem_univ, ite_true, Matrix.diagonal_one, Finset.sdiff_self,
    Finset.empty_subset, Finset.filter_true] using
    det_add_optional_identity L (Finset.univ : Finset γ)

open Classical in
/-- Sum over subsets of a finite subtype by mapping them back to the ambient type. -/
theorem conditional_sum_subtype_powerset {γ : Type*}
    (A : Finset γ) (f : Finset γ → ℝ) :
    (∑ T ∈ (Finset.univ : Finset A).powerset, f (T.map (Function.Embedding.subtype _))) =
      ∑ B ∈ A.powerset, f B := by
  let e : A ↪ γ := Function.Embedding.subtype _
  have huniv : (Finset.univ : Finset A).image e = A := by
    ext a
    simp [e]
  have himage := Finset.powerset_image (s := (Finset.univ : Finset A)) (f := e)
  rw [huniv] at himage
  rw [himage, Finset.sum_image]
  · simp only [Finset.map_eq_image, e]
  · exact Finset.image_injOn_powerset_of_injOn e.injective.injOn

open Classical in
/-- Expanding a determinant after subtracting a matrix from the identity gives
its signed principal-minor sum. -/
theorem conditional_det_one_sub {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : Matrix γ γ ℝ) :
    (1 - M).det = ∑ S ∈ (Finset.univ : Finset γ).powerset,
      (-1 : ℝ) ^ S.card * (M.submatrix (fun s : S => s.val) (fun s : S => s.val)).det := by
  let e := Equiv.emptySum Empty γ
  let N := (-M).submatrix e e
  have hmatrix : (1 - M).submatrix e e =
      Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + N := by
    rw [sub_eq_add_neg]
    change (1 : Matrix γ γ ℝ).submatrix e e + N = _
    rw [Matrix.submatrix_one_equiv]
    congr 1
    ext (i | i) (j | j)
    · exact i.elim
    · exact i.elim
    · exact j.elim
    · simp only [Matrix.one_apply, Sum.inr.injEq, Matrix.fromBlocks_apply₂₂]
  rw [← Matrix.det_submatrix_equiv_self e, hmatrix, conditional_det_add_optional_one]
  refine Finset.sum_congr rfl fun S _ => ?_
  let eS := Equiv.emptySum Empty S
  let Mₛ := M.submatrix (fun s : S => s.val) (fun s : S => s.val)
  have hminor : forcedMinor N S = ((-Mₛ).submatrix eS eS).det := by
    rw [forcedMinor]
    have det_congr {d₁ d₂ : DecidableEq (Empty ⊕ S)}
        {A B : Matrix (Empty ⊕ S) (Empty ⊕ S) ℝ} (h : A = B) :
        @Matrix.det _ d₁ _ _ _ A = @Matrix.det _ d₂ _ _ _ B := by
      rw [Subsingleton.elim d₁ d₂, h]
    apply det_congr
    ext (i | i) (j | j)
    · exact i.elim
    · exact i.elim
    · exact j.elim
    · rfl
  rw [hminor, Matrix.det_submatrix_equiv_self, Matrix.det_neg, Fintype.card_coe]

end KPZDirectedLandscape.TASEP

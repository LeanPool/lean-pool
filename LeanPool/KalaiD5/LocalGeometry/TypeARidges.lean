/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces

/-!
# Ridges of the type `A = Δ₃ × [-1, 1]`

The four prism ridges of `A` meet pairwise in six distinct squares, the ridge census of `A` is
`2T + 4Pr`, and in a source every proper face strictly containing a square is a prism.

Write `f₀ K = (extremePoints ℝ (K : Set E)).ncard`. `CombEquiv.typeA_ridges` is proved exactly like
`CombEquiv.typeA_faces`: the four finite facts about pairs `(I, J)` of nonempty subsets of
`{0, …, 3}` and `{0, 1}` are proved by `decide` on `WithBot (PairFace 3 1)` (no `native_decide`),
and transported to a polytope of type `A` by a pair description of its face poset
(`exists_pairIso_of_combEquiv`, `rank_eq_rkB`, `ncard_extremePoints_eq_f0B`, `natCard_face_eq`);
an inclusion `C ≤ R` is read through the order isomorphism.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### The finite facts about pairs of subsets -/

section Finite

private theorem typeA_ridge_vertices :
    ∀ z : WithBot (PairFace 3 1), rkB z = 4 → f0B z = 4 ∨ f0B z = 6 := by decide

private theorem typeA_card_ridges_six :
    (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦ rkB z = 4 ∧ f0B z = 6).card = 4 := by
  decide

private theorem typeA_ridge_of_square :
    ∀ z w : WithBot (PairFace 3 1), rkB z = 3 → f0B z = 4 → z ≤ w → rkB w = 4 → f0B w = 6 := by
  decide

private theorem typeA_card_squares_in_ridge :
    ∀ w : WithBot (PairFace 3 1), rkB w = 4 → f0B w = 6 →
      (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦
        z ≤ w ∧ rkB z = 3 ∧ f0B z = 4).card = 3 := by decide

end Finite

namespace CombEquiv

/-- the faces of rank `4` (ridges) of a polytope `X` of type
`A = Δ₃ × Δ₁`. (a) Every ridge has `4` or `6` vertices, and exactly four have `6` (the prism
ridges); (b) every ridge containing a quadrilateral (a face of rank `3` with four vertices) has `6`
vertices; (c) every ridge with `6` vertices contains exactly three quadrilaterals. -/
theorem typeA_ridges (hX : PolytopeSet X) (hA : CombEquiv X (simplexModel 3 ×ˢ simplexModel 1)) :
    (∀ R : Face X, R.rank = 4 →
      (extremePoints ℝ (R : Set E)).ncard = 4 ∨ (extremePoints ℝ (R : Set E)).ncard = 6) ∧
    Nat.card {R : Face X // R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6} = 4 ∧
    (∀ C R : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C ≤ R →
      R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 6) ∧
    (∀ R : Face X, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 6 →
      Nat.card {C : Face X // C ≤ R ∧ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} =
        3) := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hX hA
  refine ⟨fun R hR ↦ ?_, ?_, fun C R hC hC4 hCR hR ↦ ?_, fun R hR hR6 ↦ ?_⟩
  · rw [ncard_extremePoints_eq_f0B hX h]
    rw [rank_eq_rkB h] at hR
    exact typeA_ridge_vertices _ hR
  · exact (natCard_face_eq hX h (fun _ a b ↦ a = 4 ∧ b = 6)).trans typeA_card_ridges_six
  · rw [rank_eq_rkB h] at hC hR
    rw [ncard_extremePoints_eq_f0B hX h] at hC4 ⊢
    exact typeA_ridge_of_square _ _ hC hC4 (Θ.monotone hCR) hR
  · have := natCard_face_eq hX h (fun z a b ↦ z ≤ Θ R ∧ a = 3 ∧ b = 4)
    simp only [Θ.le_iff_le] at this
    rw [this]
    rw [rank_eq_rkB h] at hR
    rw [ncard_extremePoints_eq_f0B hX h] at hR6
    exact typeA_card_squares_in_ridge _ hR hR6

end CombEquiv

end KalaiD5

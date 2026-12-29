/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.LocalGeometry.FullFacetBounds

/-!
# Transport at a facet with at most seven vertices

Write `V(F)` for `extremePoints ℝ F`.

* `CentralAt.two_mul_natCard_ridges_add_two_le_of_ncard_le_seven`: let `X` be a centred
  full-dimensional five-polytope and `F` a facet of `X` with `f₀(F) ≤ 7`. Then
  `2 (f₃(F) + 1) ≤ f₄(X)`.
  A facet `R` of `F` is a nonempty polytope of dimension `3`, so `|V(R)| ≥ 4`
  (`PolytopeSet.finrank_vectorSpan_add_one_le_ncard`), and `V(R) ⊆ V(F)`
  (`IsFaceOf.extremePoints_eq`). Two disjoint facets would give `8 ≤ f₀(F) ≤ 7`, so any two facets
  of `F` meet. The facets of `F` are ridges of `X` inside `F` (`Face.ofFace`), and
  `CentralAt.two_mul_card_add_one_le_natCard_facets`,
  applied to the set of all of them, gives the bound.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two facets of a polytope `F` with at most seven vertices meet: each has at least four vertices,
all of them vertices of `F`. -/
private theorem inter_nonempty_of_ncard_le_seven {F : Set E} (hF : PolytopeSet F)
    (h7 : (extremePoints ℝ F).ncard ≤ 7) (R R' : Face F) (hR : R.rank = 4) (hR' : R'.rank = 4) :
    ((R : Set E) ∩ (R' : Set E)).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hF
  have hRp' : PolytopeSet (R' : Set E) := R'.isFaceOf.polytopeSet hF
  have h4 : 4 ≤ (extremePoints ℝ (R : Set E)).ncard := by
    have := hRp.finrank_vectorSpan_add_one_le_ncard (Face.nonempty_of_rank_eq_add_one R (k := 3) hR)
    rw [R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR] at this
    exact this
  have h4' : 4 ≤ (extremePoints ℝ (R' : Set E)).ncard := by
    have := hRp'.finrank_vectorSpan_add_one_le_ncard
      (Face.nonempty_of_rank_eq_add_one R' (k := 3) hR')
    rw [R'.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR'] at this
    exact this
  have hsub : ∀ G : Face F, extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ F := fun G ↦ by
    have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ F :=
      G.isFaceOf.extremePoints_eq
    rw [h]
    exact inter_subset_right
  have hdisj : Disjoint (extremePoints ℝ (R : Set E)) (extremePoints ℝ (R' : Set E)) :=
    Set.disjoint_left.2 fun x hx hx' ↦
      (hne.subset ⟨extremePoints_subset hx, extremePoints_subset hx'⟩).elim
  have hu := ncard_union_eq hdisj hRp.extremePoints_finite hRp'.extremePoints_finite
  have hle := ncard_le_ncard (union_subset (hsub R) (hsub R')) hF.extremePoints_finite
  omega

/-- **The nonfull transport lemma**: a facet `F` of a centred full-dimensional five-polytope `X`
with
at most seven vertices has no two disjoint ridges, so `2 (f₃(F) + 1) ≤ f₄(X)`. -/
theorem CentralAt.two_mul_natCard_ridges_add_two_le_of_ncard_le_seven
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) {F : Face X} (hF : F.rank = 5)
    (h7 : (extremePoints ℝ (F : Set E)).ncard ≤ 7) :
    2 * (Nat.card {R : Face (F : Set E) // R.rank = 4} : ℤ) + 2 ≤ fv X 5 := by
  classical
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have := hFp.finite_face
  have := Fintype.ofFinite {R : Face (F : Set E) // R.rank = 4}
  have key := hc.two_mul_card_add_one_le_natCard_facets hX hfull (by omega) (by rwa [h5])
    ((Finset.univ : Finset {R : Face (F : Set E) // R.rank = 4}).image fun R ↦ F.ofFace R.val)
    ?_ ?_
  · have hi : Function.Injective fun R : {R : Face (F : Set E) // R.rank = 4} ↦ F.ofFace R.val :=
      (Face.ofFace_injective F).comp Subtype.val_injective
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, ← Nat.card_eq_fintype_card,
      h5] at key
    change _ ≤ ((Nat.card {K : Face X // K.rank = 5} : ℕ) : ℤ)
    exact_mod_cast (by omega : 2 * Nat.card {R : Face (F : Set E) // R.rank = 4} + 2 ≤ _)
  · intro R hR
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨by rw [Face.rank_ofFace, i.property, h5], (i.val).isFaceOf.isExtreme.subset⟩
  · intro R hR R' hR'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hR'
    exact inter_nonempty_of_ncard_le_seven hFp h7 i.val j.val i.property j.property

end KalaiD5

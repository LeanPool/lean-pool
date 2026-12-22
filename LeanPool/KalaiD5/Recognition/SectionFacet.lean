/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.LocalGeometry.FullSign
public import LeanPool.KalaiD5.Recognition.LowDimFour

/-!
# Facets with at least eighty-one faces

For a centred full-dimensional `5`-polytope `P` and a nonempty proper face `F`:
* `CentralAt.eighty_one_add_le_faceCount_of_isFaceOf`:
  `81 + 2 s(F) + 2 f₀(P) - 4 f₀(F) ≤ s(P)`. The central section `P ∩ ker g` of
  `CentralAt.exists_section_facet_bound` is a centred polytope of dimension `4`, so it has at least
  `3 ^ 4 = 81` nonempty faces;
* `CentralAt.isFullFacet_and_faceCount_eq_of_faceCount_le`: if `s(P) ≤ 243` and a facet `F` has
  `s(F) ≥ 81`, then `F` is a full facet and `s(F) = 81`. The bound above and
  `CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf` give `2 f₀(F) = f₀(P)` and `s(F) = 81`;
  then `V(F) ∪ V(-F)` is a disjoint subset of `V(P)` with `f₀(P)` elements, hence equal to `V(P)`.

All counts with a subtraction are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P F : Set E}

namespace CentralAt

/-- A full-dimensional set in a `5`-dimensional space spans a `5`-dimensional direction. -/
private theorem finrank_vectorSpan_eq_five (hfull : FullDim P) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ P) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- **Facets of a centred five-polytope**:
for a full-dimensional polytope `P` centred at `0` in a `5`-dimensional space and a nonempty proper
face `F`, `81 + 2 s(F) + 2 f₀(P) - 4 f₀(F) ≤ s(P)`. -/
theorem eighty_one_add_le_faceCount_of_isFaceOf (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hF : IsFaceOf F P) (hFne : F.Nonempty)
    (hFP : F ≠ P) :
    (81 : ℤ) + 2 * faceCount F + 2 * (Set.extremePoints ℝ P).ncard -
        4 * (Set.extremePoints ℝ F).ncard ≤ faceCount P := by
  obtain ⟨g, hg0, hgF, hbound⟩ := exists_section_facet_bound hP hc hF hFne hFP
  obtain ⟨x₀, hx₀⟩ := hFne
  have hx₀P : x₀ ∈ P := hF.isExtreme.1 hx₀
  -- the section is a centred polytope through `0`
  have hS : PolytopeSet (P ∩ {x | g x = 0}) := hP.polytopeSet_inter_hyperplane_of_forall_ne hg0
  have hcS : CentralAt 0 (P ∩ {x | g x = 0}) := hc.inter_ker g
  have h0S : (0 : E) ∈ P ∩ {x | g x = 0} :=
    ⟨CentralAt.center_mem hP.convex ⟨x₀, hx₀P⟩ hc, by simp⟩
  -- `P` crosses `ker g`, so the section has dimension `4`
  have hcross : (∃ x ∈ P, g x < 0) ∧ ∃ y ∈ P, 0 < g y :=
    ⟨⟨-x₀, hc.neg_mem hx₀P, by simpa using hgF x₀ hx₀⟩, x₀, hx₀P, hgF x₀ hx₀⟩
  have hdim := hP.finrank_vectorSpan_inter_hyperplane_add_one_of_forall_ne hcross
  have hspan := finrank_vectorSpan_eq_five hfull h5
  have h4 : finrank ℝ (vectorSpan ℝ (P ∩ {x | g x = 0})) = 4 := by omega
  have h81 : 81 ≤ faceCount (P ∩ {x | g x = 0}) := by
    have := CentralAt.three_pow_finrank_le_faceCount_of_finrank_le_four hS hcS ⟨0, h0S⟩ h4.le
    rwa [h4] at this
  have h81' : (81 : ℤ) ≤ faceCount (P ∩ {x | g x = 0}) := by exact_mod_cast h81
  linarith

/-- **A facet with half the vertices is full**: for a
full-dimensional polytope `X` centred at `0`, a facet `F` (a face of rank `dim E`) with
`2 f₀(F) = f₀(X)` is a full facet. `V(F) ∪ -V(F)` is a disjoint subset of `V(X)` with `f₀(X)`
elements, hence equal to `V(X)`. -/
theorem isFullFacet_of_two_mul_ncard_extremePoints_eq [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) {F : Face X}
    (hF : F.rank = finrank ℝ E)
    (h2 : 2 * (Set.extremePoints ℝ (F : Set E)).ncard = (Set.extremePoints ℝ X).ncard) :
    IsFullFacet F := by
  have hXne : X.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have := hfull
    simp [FullDim] at this
  have hFf : IsFaceOf (F : Set E) X := F.isFaceOf
  have hFP : (F : Set E) ≠ X := fun h ↦ by
    have hFne : (F : Set E).Nonempty := by rw [h]; exact hXne
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at this
    omega
  refine ⟨hF, ?_⟩
  -- `V(F) ∪ -V(F)` is a subset of `V(X)` with as many elements, so it is `V(X)`
  have hEq := Set.eq_of_subset_of_ncard_le (extremePoints_union_neg_subset_of_isFaceOf hc hFf)
    (by rw [ncard_extremePoints_union_neg_of_isFaceOf hX hc hFf hFP, h2])
    hX.extremePoints_finite
  intro w hw
  rw [← hEq] at hw
  rcases hw with hw | hw
  · exact Or.inl hw.1
  · exact Or.inr (by simpa using (show -w ∈ Set.extremePoints ℝ (F : Set E) from hw).1)

/-- **Facets with at least eighty-one faces**: for a full-dimensional polytope `P`
centred at `0` in a `5`-dimensional space with `s(P) ≤ 243`, every facet `F` (a face of rank `5`)
with `s(F) ≥ 81` is a full facet, and `s(F) = 81`. -/
theorem isFullFacet_and_faceCount_eq_of_faceCount_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {F : Face P} (hF5 : F.rank = 5)
    (h243 : faceCount P ≤ 243) (h81 : 81 ≤ faceCount (F : Set E)) :
    IsFullFacet F ∧ faceCount (F : Set E) = 81 := by
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF5]; omega
  have hFf : IsFaceOf (F : Set E) P := F.isFaceOf
  have hFP : (F : Set E) ≠ P := fun h ↦ by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    rw [h, finrank_vectorSpan_eq_five hfull h5] at this
    omega
  have hD := eighty_one_add_le_faceCount_of_isFaceOf hP hfull hc h5 hFf hFne hFP
  have hB := two_mul_ncard_extremePoints_le_of_isFaceOf hP hc hFf hFP
  have h243' : (faceCount P : ℤ) ≤ 243 := by exact_mod_cast h243
  have h81' : (81 : ℤ) ≤ faceCount (F : Set E) := by exact_mod_cast h81
  have hB' : (2 : ℤ) * (Set.extremePoints ℝ (F : Set E)).ncard ≤
      (Set.extremePoints ℝ P).ncard := by exact_mod_cast hB
  have hs : faceCount (F : Set E) = 81 := by omega
  have hn : 2 * (Set.extremePoints ℝ (F : Set E)).ncard = (Set.extremePoints ℝ P).ncard := by
    omega
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact ⟨isFullFacet_of_two_mul_ncard_extremePoints_eq hP hfull hc (by rw [hF5, h5]) hn, hs⟩

end CentralAt

end KalaiD5

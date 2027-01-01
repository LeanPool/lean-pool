/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Pyramid
public import LeanPool.KalaiD5.LocalGeometry.FullNormalForm
public import LeanPool.KalaiD5.LocalGeometry.FullSign
public import LeanPool.KalaiD5.Recognition.Factor

/-!
# Full joins

Let `P` be a full-dimensional polytope centred at `0` and `F` a facet of `P` that is a join
`F = conv (F₁ ∪ F₂)` with `dim F₁ + dim F₂ + 2 = dim E`. Throughout, `dim S` is
`finrank (vectorSpan S)`, so `dim ∅ = 0`.
* (1) `CentralAt.isCompl_span_of_facet_join`: the linear spans of `F₁` and `F₂` are complementary.
  Since `0` is a core point, the facet `F` is a level set `{φ = 1}` of a functional
  (`PolytopeSet.exists_dual_eq_level`), so for every nonempty `S ⊆ F`,
  `dim span S = dim aff S + 1` (`finrank_span_eq_finrank_vectorSpan_add_one`). Both `F₁` and `F₂`
  are nonempty, since otherwise `dim F` would be `dim E - 2`. The spans together contain `F`, whose
  span is `E`, and their dimensions add up to `dim E`.
* (2) `CentralAt.eq_convexHull_union_of_isFullFacet_join`: if `F` is full, then
  `P = conv (F ∪ -F) = conv (P₁ ∪ P₂)` with `Pᵢ = conv (Fᵢ ∪ -Fᵢ)`.
* (3) `CentralAt.two_hundred_forty_three_le_faceCount_of_isFullFacet_join`: in dimension five,
  `P` is the free sum of `P₁ ⊆ span F₁` and `P₂ ⊆ span F₂`, and the factor recognition
  `CentralAt.factor_of_isCompl` gives `243 ≤ s(P)`. `CentralAt.hanner_of_isFullFacet_join` is the
  Hanner clause: if moreover `s(P) = 243`, then `P` is Hanner.
* (4) `CentralAt.two_hundred_forty_three_le_faceCount_of_isFullFacet_isPyramid`: the case of a
  full pyramid, `F₁ = {a}` and `F₂ = R`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Dimension count for a facet join (used in (1) and (3)): both parts of a join
`F = conv (F₁ ∪ F₂)` of a facet with `dim F₁ + dim F₂ + 2 = dim E` are nonempty, their spans have
dimension one more than their affine dimensions, and the span of `F` is `E`. The facet is a level
set `{φ = 1}` (`PolytopeSet.exists_dual_eq_level`, `0` being a core point). -/
private theorem CentralAt.finrank_span_of_facet_join [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) {F : Face P}
    (hF : F.rank = finrank ℝ E) {F₁ F₂ : Set E} (hF12 : (F : Set E) = convexHull ℝ (F₁ ∪ F₂))
    (hdim : finrank ℝ (vectorSpan ℝ F₁) + finrank ℝ (vectorSpan ℝ F₂) + 2 = finrank ℝ E) :
    finrank ℝ (Submodule.span ℝ F₁) = finrank ℝ (vectorSpan ℝ F₁) + 1 ∧
      finrank ℝ (Submodule.span ℝ F₂) = finrank ℝ (vectorSpan ℝ F₂) + 1 ∧
      Submodule.span ℝ (F : Set E) = ⊤ := by
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← F.rank_eq_zero_iff]
    omega
  have hrF := F.rank_eq_finrank_vectorSpan_add_one hFne
  -- the facet is a proper face, hence a level set `{φ = 1}`
  have hFP : (F : Set E) ≠ P := fun hFP ↦ by
    rw [hrF, hFP, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at hF
    omega
  obtain ⟨φ, -, hFφ⟩ := hP.exists_dual_eq_level (hc.core_zero hP hfull) F.isFaceOf hFne hFP
  have hℓ : ∀ x ∈ (F : Set E), φ x = 1 := fun x hx ↦ (hFφ ▸ hx : x ∈ {x ∈ P | φ x = 1}).2
  have hsub : F₁ ∪ F₂ ⊆ F := hF12 ▸ subset_convexHull ℝ _
  have hvF : vectorSpan ℝ (F : Set E) = vectorSpan ℝ (F₁ ∪ F₂) := by
    rw [hF12, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  -- both parts are nonempty
  have hne : ∀ {S T : Set E}, (S ∪ T = F₁ ∪ F₂) →
      finrank ℝ (vectorSpan ℝ S) + finrank ℝ (vectorSpan ℝ T) + 2 = finrank ℝ E → S.Nonempty :=
    fun {S T} hST hd ↦ by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      rw [empty_union] at hST
      rw [hST, ← hvF] at hd
      rw [vectorSpan_empty, finrank_bot] at hd
      omega
  obtain ⟨x₁, hx₁⟩ : F₁.Nonempty := hne rfl hdim
  obtain ⟨x₂, hx₂⟩ : F₂.Nonempty := hne (union_comm _ _) (by omega)
  obtain ⟨x₀, hx₀⟩ := hFne
  refine ⟨finrank_span_eq_finrank_vectorSpan_add_one hx₁ fun x hx ↦ hℓ x (hsub (Or.inl hx)),
    finrank_span_eq_finrank_vectorSpan_add_one hx₂ fun x hx ↦ hℓ x (hsub (Or.inr hx)), ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_finrank_vectorSpan_add_one hx₀ hℓ]
  omega

/-- **Full joins, complementary spans**. If a facet `F` of a
full-dimensional polytope `P` centred at `0` is a join `F = conv (F₁ ∪ F₂)` with
`dim F₁ + dim F₂ + 2 = dim E`, then the linear spans of `F₁` and `F₂` are complementary. -/
theorem CentralAt.isCompl_span_of_facet_join [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) {F : Face P}
    (hF : F.rank = finrank ℝ E) {F₁ F₂ : Set E} (hF12 : (F : Set E) = convexHull ℝ (F₁ ∪ F₂))
    (hdim : finrank ℝ (vectorSpan ℝ F₁) + finrank ℝ (vectorSpan ℝ F₂) + 2 = finrank ℝ E) :
    IsCompl (Submodule.span ℝ F₁) (Submodule.span ℝ F₂) := by
  obtain ⟨h₁, h₂, htop⟩ := hc.finrank_span_of_facet_join hP hfull hF hF12 hdim
  have hsup : Submodule.span ℝ F₁ ⊔ Submodule.span ℝ F₂ = ⊤ := by
    rw [← Submodule.span_union, eq_top_iff, ← htop, hF12]
    exact Submodule.span_le.2 (convexHull_min Submodule.subset_span (Submodule.convex _))
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ F₁) (Submodule.span ℝ F₂)
  rw [hsup, finrank_top] at hfr
  refine ⟨disjoint_iff.2 (Submodule.finrank_eq_zero.1 (by omega)), codisjoint_iff.2 hsup⟩

/-- **Full joins, free-sum form**. If a full facet `F` of a
polytope `P` centred at `0` is `conv (F₁ ∪ F₂)`, then `P = conv (P₁ ∪ P₂)` with
`Pᵢ = conv (Fᵢ ∪ -Fᵢ)`. -/
theorem CentralAt.eq_convexHull_union_of_isFullFacet_join {P : Set E} (hP : PolytopeSet P)
    (hc : CentralAt 0 P) {F : Face P} (hF : IsFullFacet F) {F₁ F₂ : Set E}
    (hF12 : (F : Set E) = convexHull ℝ (F₁ ∪ F₂)) :
    P = convexHull ℝ (convexHull ℝ (F₁ ∪ -F₁) ∪ convexHull ℝ (F₂ ∪ -F₂)) := by
  have hP' := hc.eq_convexHull_union_neg_of_extremePoints_subset hP F.isFaceOf.isExtreme.subset hF.2
  change P = convexHull ℝ ((F : Set E) ∪ -(F : Set E)) at hP'
  rw [hP', hF12,
    ← convexHull_neg, convexHull_convexHull_union_left, convexHull_convexHull_union_right,
    convexHull_convexHull_union_left, convexHull_convexHull_union_right, union_neg]
  congr 1
  ext x
  simp only [mem_union]
  tauto

/-- `conv (A ∪ -A)` is a polytope for a polytope `A`. -/
theorem PolytopeSet.convexHull_union_neg {A : Set E} (hA : PolytopeSet A) :
    PolytopeSet (convexHull ℝ (A ∪ -A)) := by
  classical
  obtain ⟨S, rfl⟩ := hA
  refine ⟨S ∪ -S, ?_⟩
  rw [← convexHull_neg, convexHull_convexHull_union_left, convexHull_convexHull_union_right,
    Finset.coe_union, Finset.coe_neg]

/-- `conv (A ∪ -A)` lies in the linear span of `A`. -/
theorem convexHull_union_neg_subset_span (A : Set E) :
    convexHull ℝ (A ∪ -A) ⊆ (Submodule.span ℝ A : Set E) :=
  convexHull_min (union_subset Submodule.subset_span
    (Submodule.span_neg (R := ℝ) A ▸ Submodule.subset_span)) (Submodule.convex _)

/-- **Full joins, bound** (with `CentralAt.factor_of_isCompl`). A
centred centrally symmetric five-polytope with a full facet that is a nontrivial join
`conv (F₁ ∪ F₂)` of polytopes, `dim F₁ + dim F₂ = 3`, is the free sum of `conv (F₁ ∪ -F₁)` and
`conv (F₂ ∪ -F₂)` in complementary subspaces, so `243 ≤ s(P)`. Here `dim` is the dimension of the
vector span, with `dim ∅ = 0`, so the hypothesis excludes the trivial join `F₁ = ∅`. -/
theorem CentralAt.two_hundred_forty_three_le_faceCount_of_isFullFacet_join [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) {F : Face P} (hF : IsFullFacet F) {F₁ F₂ : Set E}
    (h₁ : PolytopeSet F₁) (h₂ : PolytopeSet F₂) (hF12 : (F : Set E) = convexHull ℝ (F₁ ∪ F₂))
    (hdim : finrank ℝ (vectorSpan ℝ F₁) + finrank ℝ (vectorSpan ℝ F₂) = 3) :
    243 ≤ faceCount P := by
  have hdim' : finrank ℝ (vectorSpan ℝ F₁) + finrank ℝ (vectorSpan ℝ F₂) + 2 = finrank ℝ E := by
    omega
  obtain ⟨hr₁, hr₂, -⟩ := hc.finrank_span_of_facet_join hP hfull hF.1 hF12 hdim'
  have hne : ∀ {V : Submodule ℝ E} {d : ℕ}, finrank ℝ V = d + 1 → V ≠ ⊥ := fun h hV ↦ by
    rw [hV, finrank_bot] at h
    omega
  exact (hc.factor_of_isCompl hP hfull h5 (hc.isCompl_span_of_facet_join hP hfull hF.1 hF12 hdim')
    (hne hr₁) (hne hr₂) h₁.convexHull_union_neg h₂.convexHull_union_neg
    (convexHull_union_neg_subset_span F₁) (convexHull_union_neg_subset_span F₂)
    (Or.inr (hc.eq_convexHull_union_of_isFullFacet_join hP hF hF12))).2.2

/-- **Full joins, Hanner form** (with `CentralAt.hanner_of_factor_of_isCompl`). In the setting of
`two_hundred_forty_three_le_faceCount_of_isFullFacet_join`, if moreover `s(P) = 243`, then `P` is a
geometric Hanner polytope. The proof is that of the bound form, with
`CentralAt.hanner_of_factor_of_isCompl` in place of `CentralAt.factor_of_isCompl`. -/
theorem CentralAt.hanner_of_isFullFacet_join [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) {F : Face P} (hF : IsFullFacet F) {F₁ F₂ : Set E}
    (h₁ : PolytopeSet F₁) (h₂ : PolytopeSet F₂) (hF12 : (F : Set E) = convexHull ℝ (F₁ ∪ F₂))
    (hdim : finrank ℝ (vectorSpan ℝ F₁) + finrank ℝ (vectorSpan ℝ F₂) = 3)
    (h243 : faceCount P = 243) : Hanner P := by
  have hdim' : finrank ℝ (vectorSpan ℝ F₁) + finrank ℝ (vectorSpan ℝ F₂) + 2 = finrank ℝ E := by
    omega
  obtain ⟨hr₁, hr₂, -⟩ := hc.finrank_span_of_facet_join hP hfull hF.1 hF12 hdim'
  have hne : ∀ {V : Submodule ℝ E} {d : ℕ}, finrank ℝ V = d + 1 → V ≠ ⊥ := fun h hV ↦ by
    rw [hV, finrank_bot] at h
    omega
  exact (hc.hanner_of_factor_of_isCompl hP hfull h5
    (hc.isCompl_span_of_facet_join hP hfull hF.1 hF12 hdim')
    (hne hr₁) (hne hr₂) h₁.convexHull_union_neg h₂.convexHull_union_neg
    (convexHull_union_neg_subset_span F₁) (convexHull_union_neg_subset_span F₂)
    (Or.inr (hc.eq_convexHull_union_of_isFullFacet_join hP hF hF12)) h243).2.2

/-- **No full pyramid below 243** (pyramid case). A centred centrally symmetric five-polytope with a
full facet that is a pyramid has at least `243` nonempty faces. -/
theorem CentralAt.two_hundred_forty_three_le_faceCount_of_isFullFacet_isPyramid
    [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {F : Face P} (hF : IsFullFacet F) {R : Set E}
    {a : E} (hpyr : IsPyramid (F : Set E) R a) : 243 ≤ faceCount P := by
  have hF12 : (F : Set E) = convexHull ℝ ({a} ∪ R) := by
    rw [← insert_eq]
    exact hpyr.eq_convexHull
  have hFne : (F : Set E).Nonempty := by
    rw [hF12]
    exact (singleton_nonempty a).mono (subset_union_left.trans (subset_convexHull ℝ _))
  have hr := F.rank_eq_finrank_vectorSpan_add_one hFne
  rw [hF.1, h5] at hr
  have hR : R.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [hF12, union_empty, convexHull_singleton, vectorSpan_singleton, finrank_bot] at hr
    omega
  rw [hpyr.finrank_vectorSpan hR] at hr
  refine hc.two_hundred_forty_three_le_faceCount_of_isFullFacet_join hP hfull h5 hF
    ⟨{a}, by simp⟩ hpyr.polytopeSet hF12 ?_
  rw [vectorSpan_singleton, finrank_bot]
  omega

end KalaiD5

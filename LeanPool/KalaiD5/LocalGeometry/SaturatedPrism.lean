/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces
public import LeanPool.KalaiD5.LocalGeometry.PrismPacketStacking
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorCounts
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorLink
public import LeanPool.KalaiD5.LocalGeometry.UnitFacetPolar
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# Saturated prism cores and `E₂`: polars of stacked prisms

* `PolytopeSet.exists_isStacking_of_saturated` (the saturated prism lemma (c)): a polytope `X` of
  dimension `4` with `f₀ = 8`, `f₁ = 19` and `f₃ = 9` (so `v = 3`, `u = 3`, `e = 4`) is obtained
  by stacking a vertex on a facet of a polytope of type `L = pyr¹ (Δ₂ × Δ₁)`.
  Step 1: a facet with seven vertices makes `X` a pyramid (`exists_isPyramid_of_ncard_add_one`),
  whose charge equals its facet surplus (`IsPyramid.charge_eq_facetSurplus`), but `u = 3 ≠ 4 = e`.
  Step 2: the ridge-moment sums (`finsum_ncard_extremePoints_ridges`,
  `finsum_natCard_rank_three_ridges`) give `∑_K (f₂(K) - f₀(K)) = 5 - z = -1 - g < 0` with
  `g = z - 6 ≥ 0` (`toricG2_eq_of_finrank_eq_four`, `toricG2_nonneg`), so some facet `R` has fewer
  facets than vertices, and it is a prism (`combEquiv_prism_of_natCard_facets_lt`).
  Step 3: `R` has two exterior vertices `x ≠ y`; the two exterior lemma (h)
  (`counts_of_prism_two_exterior`) gives `|U| = u = 3` and `e = u + 1`, so (g)
  (`isPyramid_polygonNeighbour_two_exterior`) makes the second facet through each square `Q` of
  `R` (`natCard_facets_ge_ridge`) a pyramid over `Q`, with five vertices
  (`IsPyramid.extremePoints_eq`). Step 4 is `exists_isStacking_of_prismPacket`.
* `PolytopeSet.exists_stackedPrism_polar_of_prismCore` (the reduced type floors lemma (c) input):
  for `(v, u, e) = (4, 2, 3)` the intrinsic polar `Y` of `exists_polar_combEquiv_signature`
  has `f₀(Y) = 8`, `u(Y) = u + v - e = 3` and `e(Y) = v = 4`, and the first declaration applies.
* `PolytopeSet.exists_stackedPrism_polar_of_E2` (the E2 lemma (a)): for `(v, u) = (4, 1)`,
  `signature_of_charge_eq_one_of_nine` gives `e = 2` and `z = 1`, so `Y` has
  `(v, u, z, e) = (2, 3, 7, 4)` and `exists_isStacking_typeE_of_signature_two_three_seven_four`
  applies.

Every hypothesis is a count of actual faces; none supplies a type, a facet or an incidence.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- A facet of a polytope of dimension `4` has fewer vertices than the polytope. -/
private theorem ncard_extremePoints_facet_lt (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {G : Face X} (hG : G.rank = 4) :
    (extremePoints ℝ (G : Set E)).ncard < (extremePoints ℝ X).ncard := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hlt : G < top := by
    refine (show G ≤ top from G.isFaceOf.isExtreme.subset).lt_of_ne fun h ↦ ?_
    have hne : X.Nonempty := by
      by_contra h'
      rw [not_nonempty_iff_eq_empty.1 h', vectorSpan_empty, finrank_bot] at h4
      omega
    have h5 : top.rank = 5 := by
      rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
      exact congrArg (· + 1) h4
    rw [h] at hG
    omega
  exact Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hlt) hX.extremePoints_finite

/-- **Part (c)** (Steps 1-4). A polytope `X` of dimension `4` with eight
vertices, `19` edges and nine facets (the counts of the signature `C₈ = (3, 3, 6, 4, 0)`) is
obtained by stacking a vertex `w` on a facet `G` of a polytope `Y` of type
`L = pyr¹ (Δ₂ × Δ₁)`: it is a realization of `F₁`. -/
theorem exists_isStacking_of_saturated (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (h19 : Nat.card {K : Face X // K.rank = 2} = 19)
    (h9 : Nat.card {K : Face X // K.rank = 4} = 9) :
    ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel 1 (simplexModel 2 ×ˢ simplexModel 1)) := by
  have := hX.finite_face
  have hu : charge X = 3 := by rw [charge, h19, h8]; norm_num
  have he : facetSurplus X = 4 := by rw [facetSurplus, h9]; norm_num
  have hv : vertexSurplus X = 3 := by rw [vertexSurplus, h8]; norm_num
  -- Step 1: no facet has seven vertices, as `X` is not a pyramid (`u ≠ e`)
  have h6 : ∀ K : Face X, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6 := by
    intro K hK
    have hlt := ncard_extremePoints_facet_lt hX h4 hK
    by_contra h7
    obtain ⟨a, -, -, R, hR⟩ :=
      hX.exists_isPyramid_of_ncard_add_one (G := K) (by rw [hK, h4]) (by omega)
    have h := hR.charge_eq_facetSurplus h4
    rw [hu, he] at h
    norm_num at h
  -- Step 2: the ridge moment `∑_K (f₂(K) - f₀(K)) = -1 - g` is negative
  obtain ⟨R, hR, hRlt⟩ : ∃ R : Face X, R.rank = 4 ∧
      Nat.card {K : Face (R : Set E) // K.rank = 3} < (extremePoints ℝ (R : Set E)).ncard := by
    by_contra! hcon
    have hsum : 0 ≤ ∑ᶠ K : {K : Face X // K.rank = 4},
        (((Nat.card {C : Face ((K : Face X) : Set E) // C.rank = 3} : ℤ) - 4) -
          (((extremePoints ℝ ((K : Face X) : Set E)).ncard : ℤ) - 4)) :=
      finsum_nonneg fun K ↦ by have := hcon K.val K.property; omega
    rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _),
      hX.finsum_natCard_rank_three_ridges h4, hX.finsum_ncard_extremePoints_ridges h4] at hsum
    have hg := hX.toricG2_nonneg (by omega)
    have hid := hX.toricG2_eq_of_finrank_eq_four h4
    rw [hv, hu, he] at hsum hid
    omega
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1) :=
    hRpoly.combEquiv_prism_of_natCard_facets_lt
      (R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR) (h6 R hR) hRlt
  -- Step 3: `R` has two exterior vertices `x ≠ y`, and its exterior links are saturated
  obtain ⟨-, hR6, -⟩ := hRP.prism_faces hRpoly
  have hsd := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ X) (R : Set E)
    hX.extremePoints_finite
  have hVR : extremePoints ℝ (R : Set E) = extremePoints ℝ X ∩ R :=
    R.isFaceOf.extremePoints_eq.trans (inter_comm _ _)
  rw [← hVR, hR6, h8] at hsd
  obtain ⟨x, y, hxy, hext⟩ :=
    Set.ncard_eq_two.1 (show (extremePoints ℝ X \ (R : Set E)).ncard = 2 by omega)
  have hxR : x ∉ (R : Set E) := by
    have hx : x ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext]; exact Or.inl rfl
    exact hx.2
  have hyR : y ∉ (R : Set E) := by
    have hy : y ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext]; exact Or.inr rfl
    exact hy.2
  obtain ⟨-, hcU, -⟩ := counts_of_prism_two_exterior hX h4 hR hxy hext hRP
  have hU : {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero fun h ↦ ?_
    rw [h, hu] at hcU
    norm_num at hcU
  have hsat : facetSurplus X = charge X + 1 := by rw [hu, he]; norm_num
  have hpyr := isPyramid_polygonNeighbour_two_exterior hX h4 hR hxy hext hsat hU
  -- the mate of each square of `R` is a pyramid over it, with five vertices
  have hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5 := by
    intro Q hQ hQ4 hQR
    obtain ⟨G, hQG, hG, hGR⟩ : ∃ G : Face X, Q ≤ G ∧ G.rank = 4 ∧ G ≠ R := by
      by_contra! hcon
      have h2 := natCard_facets_ge_ridge hX (k := 2) h4 Q hQ
      have h1 : Nat.card {F : Face X // Q ≤ F ∧ F.rank = 2 + 2} ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.2 ⟨fun F F' ↦
          Subtype.ext ((hcon F.val F.property.1 F.property.2).trans
              (hcon F'.val F'.property.1 F'.property.2).symm)⟩
      omega
    refine ⟨G, hG, hQG, hGR, ?_⟩
    have hfin := (Q.isFaceOf.polytopeSet hX).extremePoints_finite
    have hnot : ∀ {a : E}, a ∉ (R : Set E) → a ∉ extremePoints ℝ (Q : Set E) :=
      fun ha h ↦ ha (hQR (h.1))
    rcases hpyr G Q hG hGR hQ hQR hQG with h | h
    · rw [h.extremePoints_eq, ncard_insert_of_notMem (hnot hxR) hfin, hQ4]
    · rw [h.extremePoints_eq, ncard_insert_of_notMem (hnot hyR) hfin, hQ4]
  -- Step 4: the full prism packet at eight vertices is a stacking on type `L`
  exact hX.exists_isStacking_of_prismPacket h4 h8 hu.le hR hRP hpack

/-- **Part (c), the polar of a prism core** (with the saturated prism lemma (c)).
A polytope `X` of dimension `4` with `v = 4`, `u = 2` and `e = 3` (the prism-core signature;
`z = 3` and `g = 0` are not assumed) has an intrinsic polar `Y`, a polytope with core point `0`
and `X` combinatorially equivalent to `polar Y`, that is obtained by stacking a vertex on a facet of
a polytope `Y'` of type `L = pyr¹ (Δ₂ × Δ₁)`: `Y` is a realization of `F₁`. -/
theorem exists_stackedPrism_polar_of_prismCore (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 4) (hu : charge X = 2)
    (he : facetSurplus X = 3) :
    ∃ Y : Set (Module.Dual ℝ (vectorSpan ℝ X)), PolytopeSet Y ∧
      (∀ ℓ, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y) ∧ CombEquiv X (polar Y) ∧
      ∃ (Y' G : Set (Module.Dual ℝ (vectorSpan ℝ X))) (w : Module.Dual ℝ (vectorSpan ℝ X)),
        IsStacking Y Y' G w ∧ CombEquiv Y' (pyrModel 1 (simplexModel 2 ×ˢ simplexModel 1)) := by
  obtain ⟨Y, hY, hcore, hXY, hY4, -, hvY, heY, huY, -, -⟩ :=
    hX.exists_polar_combEquiv_signature h4
  rw [he] at hvY
  rw [hv] at heY
  rw [hu, hv, he] at huY
  refine ⟨Y, hY, hcore, hXY, hY.exists_isStacking_of_saturated hY4 ?_ ?_ ?_⟩
  · rw [vertexSurplus] at hvY
    omega
  · rw [charge] at huY
    rw [vertexSurplus] at hvY
    omega
  · rw [facetSurplus] at heY
    omega

/-- **Part (a)**. A polytope `X` of dimension `4` with `v = 4` and `u = 1` (so `X` has the
signature `E₂ = (4, 1, 1, 2, 0)`) has an intrinsic polar `Y`, a polytope with core point `0` and
`X` combinatorially equivalent to `polar Y`, that is obtained by stacking a vertex on a tetrahedral
facet of a polytope `Y'` of type `E = pyr² (Δ₁ × Δ₁)`: `Y` is a realization of `F₂`. -/
theorem exists_stackedPrism_polar_of_E2 (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 4) (hu : charge X = 1) :
    ∃ Y : Set (Module.Dual ℝ (vectorSpan ℝ X)), PolytopeSet Y ∧
      (∀ ℓ, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y) ∧ CombEquiv X (polar Y) ∧
      ∃ (Y' G : Set (Module.Dual ℝ (vectorSpan ℝ X))) (w : Module.Dual ℝ (vectorSpan ℝ X)),
        IsStacking Y Y' G w ∧ CombEquiv Y' (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) := by
  obtain ⟨he, hz, -⟩ := hX.signature_of_charge_eq_one_of_nine h4 hu hv
  obtain ⟨Y, hY, hcore, hXY, hY4, -, hvY, heY, huY, hzY, -⟩ :=
    hX.exists_polar_combEquiv_signature h4
  rw [he] at hvY
  rw [hv] at heY
  rw [hu, hv, he] at huY
  rw [hz, hv, he] at hzY
  exact ⟨Y, hY, hcore, hXY, hY.exists_isStacking_typeE_of_signature_two_three_seven_four hY4 hvY
    (by rw [huY]; norm_num) (by rw [hzY]; norm_num) heY⟩

end PolytopeSet

end KalaiD5

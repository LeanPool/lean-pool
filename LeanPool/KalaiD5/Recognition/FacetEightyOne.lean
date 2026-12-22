/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.PolarPolytope
public import LeanPool.KalaiD5.Hanner.Polar
public import LeanPool.KalaiD5.Hanner.Summands
public import LeanPool.KalaiD5.LocalGeometry.FullPrism
public import LeanPool.KalaiD5.Recognition.SectionFacet

/-!
# Facets with at least eighty-one faces make `P` Hanner

For a full-dimensional polytope `P` centred at `0` in a `5`-dimensional space with `s(P) ≤ 243`:

* `CentralAt.hanner_of_eighty_one_le_faceCount_facet` (i): a facet `F` with `s(F) ≥ 81` makes `P`
  Hanner. The facet is full with `s(F) = 81` (`isFullFacet_and_faceCount_eq_of_faceCount_le`), so
  `s(F - F) = s(P) - 162 ≤ 81` (`faceCount_of_isFullFacet`), while `F - F` is a centred
  `4`-dimensional polytope, hence `s(F - F) ≥ 81` with equality only for a Hanner polytope. Then
  `F = c + R` with `R = ½ (F - F)`, `P` is the prism `R + [-c, c]`, and
  `HannerIn.add_segment_of_le_ker` concludes;
* `CentralAt.hanner_of_eighty_one_le_faceCount_polar_facet` (ii): the same for a facet of the polar,
  by applying (i) to `P°` and `hanner_polar_iff`;
* `CentralAt.faceCount_facet_le_seventy_nine` and `CentralAt.faceCount_polar_facet_le_seventy_nine`
  (iii): if `P` is not Hanner, every facet of `P` and of `P°` has at most `79` nonempty faces,
  because `s` of a `4`-polytope is odd.

No hypothesis bounds a face count of `F`, `F - F` or `P°`, or supplies the Hanner property.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- The `5`-dimensional ambient space of a full-dimensional set has a `5`-dimensional direction. -/
private theorem finrank_vectorSpan_eq_five' (hfull : FullDim P) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ P) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- A facet (rank `5`) of a full-dimensional polytope in a `5`-dimensional space is not `P`. -/
private theorem coe_ne_of_rank_eq_five (hfull : FullDim P) (h5 : finrank ℝ E = 5) {F : Face P}
    (hF5 : F.rank = 5) (hFne : (F : Set E).Nonempty) : (F : Set E) ≠ P := fun h ↦ by
  have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  rw [h, finrank_vectorSpan_eq_five' hfull h5] at this
  omega

/-- **Facets with at least eighty-one faces, polytope side**: for a full-dimensional polytope `P`
centred at `0` in a `5`-dimensional space with `s(P) ≤ 243`, a facet `F` with `s(F) ≥ 81` makes `P`
a Hanner polytope. -/
theorem hanner_of_eighty_one_le_faceCount_facet [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF5 : F.rank = 5) (h81 : 81 ≤ faceCount (F : Set E)) : Hanner P := by
  obtain ⟨hFull, hs81⟩ :=
    isFullFacet_and_faceCount_eq_of_faceCount_le hP hfull hc h5 hF5 h243 h81
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF5]; omega
  have hFP := coe_ne_of_rank_eq_five hfull h5 hF5 hFne
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  -- `s(F - F) = 81`
  have hD : PolytopeSet ((F : Set E) - (F : Set E)) := hFpoly.sub hFpoly
  have hDc : CentralAt 0 ((F : Set E) - (F : Set E)) := centralAt_zero_sub_self _
  have hDne : ((F : Set E) - (F : Set E)).Nonempty := hFne.sub hFne
  have hrk := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  have h4 : finrank ℝ (vectorSpan ℝ ((F : Set E) - (F : Set E))) = 4 := by
    rw [vectorSpan_sub_self]; omega
  have hcount := faceCount_of_isFullFacet hP hc hfull hFull
  have hlow := three_pow_finrank_le_faceCount_of_finrank_le_four hD hDc hDne h4.le
  rw [h4] at hlow
  have hsD : faceCount ((F : Set E) - (F : Set E)) = 3 ^ finrank ℝ
      (vectorSpan ℝ ((F : Set E) - (F : Set E))) := by
    rw [h4]; omega
  have hDH := hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four hD hDc hDne h4.le hsD
  -- `F = c + R`, `R = ½ (F - F)`
  obtain ⟨c, hFc⟩ := hFpoly.exists_eq_vadd_of_hannerIn_sub_self hDH
  set R : Set E := (1 / 2 : ℝ) • ((F : Set E) - (F : Set E)) with hRdef
  have hRH := hDH.map ((1 / 2 : ℝ) • LinearMap.id : E →ₗ[ℝ] E)
    (by intro x y hxy; simpa using hxy)
  have himg : ((1 / 2 : ℝ) • LinearMap.id : E →ₗ[ℝ] E) '' ((F : Set E) - (F : Set E)) = R := by
    ext x
    simp [hRdef, Set.mem_smul_set]
  rw [himg] at hRH
  have hneg : -R = R := by
    have hR0 := hRH.centralAt
    ext x
    exact ⟨fun hx ↦ by simpa using hR0.neg_mem (Set.mem_neg.1 hx),
      fun hx ↦ Set.mem_neg.2 (hR0.neg_mem hx)⟩
  -- the facet functional
  obtain ⟨φ, -, hFφ⟩ := hP.exists_dual_eq_level (core_zero hP hfull hc) F.isFaceOf hFne hFP
  obtain ⟨hφc, hφr, -⟩ :=
    exists_linearEquiv_prism_of_isFullFacet hP hc hFull hneg hFc hfull hFφ
  have hPeq := eq_add_segment_of_isFullFacet hP hc hFull hneg hFc
  have hle : Submodule.map ((1 / 2 : ℝ) • LinearMap.id : E →ₗ[ℝ] E) (Submodule.span ℝ
      ((F : Set E) - (F : Set E))) ≤ LinearMap.ker φ := by
    rw [← hRH.span_eq]
    exact Submodule.span_le.2 fun r hr ↦ hφr r hr
  have hfin := hRH.add_segment_of_le_ker hle hφc
  rw [← hPeq] at hfin
  -- the span is everything
  have hspan : Submodule.span ℝ P = ⊤ := by
    have h0 : (0 : E) ∈ P := hc.center_mem hP.convex hfull.nonempty
    rw [eq_top_iff, ← vectorSpan_eq_top_of_core (core_zero hP hfull hc), vectorSpan_def]
    exact Submodule.span_le.2 fun x ⟨a, ha, b, hb, hx⟩ ↦
      hx ▸ Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have heq := hfin.span_eq
  rw [hspan] at heq
  rw [Hanner, heq]
  exact hfin

/-- **Facets with at least eighty-one faces, polar side**:
under the hypotheses of (i), a facet `G` of the polar `P°` with `s(G) ≥ 81` makes `P` a Hanner
polytope. -/
theorem hanner_of_eighty_one_le_faceCount_polar_facet [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    {G : Face (polar P)} (hG5 : G.rank = 5)
    (h81 : 81 ≤ faceCount (G : Set (Module.Dual ℝ E))) : Hanner P := by
  have h0 := core_zero hP hfull hc
  have hPol := hP.polytopeSet_polar h0
  have hH : Hanner (polar P) :=
    hanner_of_eighty_one_le_faceCount_facet hPol hP.fullDim_polar (centralAt_polar hc)
      (by rw [Subspace.dual_finrank_eq, h5]) (by rwa [faceCount_polar hP hfull hc]) hG5 h81
  exact (hanner_polar_iff hP (hc.center_mem hP.convex hfull.nonempty)).1 hH

/-- **Facets have at most seventy-nine faces, polytope side**: if `P` is not Hanner, every facet `F`
of `P` has `s(F) ≤ 79`. -/
theorem faceCount_facet_le_seventy_nine [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    (hnot : ¬ Hanner P) {F : Face P} (hF5 : F.rank = 5) : faceCount (F : Set E) ≤ 79 := by
  have h80 : faceCount (F : Set E) < 81 := by
    by_contra h
    exact hnot (hanner_of_eighty_one_le_faceCount_facet hP hfull hc h5 h243 hF5 (not_lt.1 h))
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF5]; omega
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    omega
  have := PolytopeSet.faceCount_eq_of_finrank_eq_four (F.isFaceOf.polytopeSet hP) h4
  change (faceCount (F : Set E) : ℤ) = _ at this
  omega

/-- **Facets have at most seventy-nine faces, polar side**: if `P` is not Hanner, every facet `G` of
`P°` has `s(G) ≤ 79`. -/
theorem faceCount_polar_facet_le_seventy_nine [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    (hnot : ¬ Hanner P) {G : Face (polar P)} (hG5 : G.rank = 5) :
    faceCount (G : Set (Module.Dual ℝ E)) ≤ 79 := by
  have h80 : faceCount (G : Set (Module.Dual ℝ E)) < 81 := by
    by_contra h
    exact hnot (hanner_of_eighty_one_le_faceCount_polar_facet hP hfull hc h5 h243 hG5
      (not_lt.1 h))
  have hPol := hP.polytopeSet_polar (core_zero hP hfull hc)
  have hGne : (G : Set (Module.Dual ℝ E)).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hG5]; omega
  have h4 : finrank ℝ (vectorSpan ℝ (G : Set (Module.Dual ℝ E))) = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one G hGne
    omega
  have := PolytopeSet.faceCount_eq_of_finrank_eq_four (G.isFaceOf.polytopeSet hPol) h4
  change (faceCount (G : Set (Module.Dual ℝ E)) : ℤ) = _ at this
  omega

end CentralAt

end KalaiD5

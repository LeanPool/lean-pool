/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullFacetBounds
public import LeanPool.KalaiD5.LocalGeometry.P0Antipodes
public import LeanPool.KalaiD5.LocalGeometry.PairedSquarePrimal

/-!
# The `P₀`-polar four-polytope: `26` strict pairs, and a full facet gives `s ≥ 247`

* `PolytopeSet.twenty_six_le_natCard_isStrictlyAntipodal_of_P0_polar` (c): a nonpyramidal
  four-polytope `X` with signature `(v, u, z, e) = (2, 3, 4, 3)` has at least `26` ordered strictly
  antipodal pairs. Pass to intrinsic coordinates with core point `0`
  (`PolytopeSet.exists_injective_core_preimage`), take the polar `Y` of the preimage `H`, which has
  signature `P₀` and is nonpyramidal, read off the data (PQ) for `H` by `polar_census_of_P0`, and
  apply
  `PolytopeSet.twenty_six_le_natCard_isStrictlyAntipodal_of_pairedSquare`.
* `CentralAt.two_hundred_forty_seven_le_faceCount_of_isFullFacet_P0_polar` (d): if such a polytope
  is a full facet of a centrally symmetric five-polytope `Q` centred at `0`, then `f₁(Q) ≥ 60`,
  `f₄(Q) ≥ 18` and `s(Q) ≥ 247`, from the full-facet edge identity, the facet bound and the
  full-face
  stress bound, rounded up by `faceCount_mod_four`.

No hypothesis is a list, a count of strict pairs, a bound or an incidence of the table.
-/

@[expose] public section

open Set Module

namespace KalaiD5

section transport

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  (T : W →ᵃ[ℝ] E) (hT : Function.Injective T) (S : Set W)

include hT

private theorem vertexSurplus_image' : vertexSurplus (T '' S) = vertexSurplus S := by
  rw [vertexSurplus, vertexSurplus, extremePoints_image_of_injective T hT,
    ncard_image_of_injective _ hT]

private theorem facetSurplus_image' : facetSurplus (T '' S) = facetSurplus S := by
  rw [facetSurplus, facetSurplus, natCard_rank_image_of_injective T hT S 4]

private theorem charge_image' : charge (T '' S) = charge S := by
  rw [charge, charge, natCard_rank_image_of_injective T hT S 2,
    extremePoints_image_of_injective T hT, ncard_image_of_injective _ hT]

private theorem flagDefect_image' : flagDefect (T '' S) = flagDefect S := by
  rw [flagDefect, flagDefect, natCard_flag_pair_image_of_injective T hT S 1 4,
    natCard_rank_image_of_injective T hT S 2, extremePoints_image_of_injective T hT,
    ncard_image_of_injective _ hT]

end transport

/-- **Part (c).** A nonpyramidal polytope `X` of dimension `4` with signature
`(v, u, z, e) = (2, 3, 4, 3)` has at least `26` ordered strictly antipodal pairs, that is, at least
thirteen unordered ones. Its polar preimage has signature `P₀`, so it is the polytope of
the paired square seventeen lemma. -/
theorem PolytopeSet.twenty_six_le_natCard_isStrictlyAntipodal_of_P0_polar
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 2)
    (hu : charge X = 3) (hz : flagDefect X = 4) (he : facetSurplus X = 3)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    26 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  have hne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h4
    omega
  obtain ⟨T, hT, himage, hH, h0⟩ := hX.exists_injective_core_preimage hne
  set H := T ⁻¹' X with hHdef
  have h0H : (0 : vectorSpan ℝ X) ∈ H := by
    obtain ⟨t, ht, htx⟩ := h0 0
    simpa using htx
  have hcore : ∀ x : vectorSpan ℝ X, ∃ t : ℝ, 0 < t ∧ (0 : vectorSpan ℝ X) + t • x ∈ H := by
    simpa using h0
  have hsub : (fun y ↦ y - (0 : vectorSpan ℝ X)) '' H = H := by simp
  have hvH : vertexSurplus H = 2 := by rw [← vertexSurplus_image' T hT, himage, hv]
  have huH : charge H = 3 := by rw [← charge_image' T hT, himage, hu]
  have hzH : flagDefect H = 4 := by rw [← flagDefect_image' T hT, himage, hz]
  have heH : facetSurplus H = 3 := by rw [← facetSurplus_image' T hT, himage, he]
  have hY := hH.polytopeSet_polar h0
  have hY0 := hH.core_polar
  have hY4 : finrank ℝ (vectorSpan ℝ (polar H)) = 4 := by
    rw [vectorSpan_eq_top_of_core hY0, finrank_top, Subspace.dual_finrank_eq, h4]
  have hvY : vertexSurplus (polar H) = 3 := by
    have := PolytopeSet.vertexSurplus_polar_sub h4 hH hcore; rw [hsub] at this; rw [this, heH]
  have heY : facetSurplus (polar H) = 2 := by
    have := PolytopeSet.facetSurplus_polar_sub h4 hH hcore; rw [hsub] at this; rw [this, hvH]
  have huY : charge (polar H) = 2 := by
    have := PolytopeSet.charge_polar_sub h4 hH hcore; rw [hsub] at this; rw [this, huH, hvH, heH]
    norm_num
  have hzY : flagDefect (polar H) = 1 := by
    have := PolytopeSet.flagDefect_polar_sub h4 hH hcore; rw [hsub] at this
    rw [this, hzH, hvH, heH]; norm_num
  have eXH : CombEquiv X H := by
    simpa only [himage] using (combEquiv_image_of_injective T hT H).symm
  have eH : CombEquiv H (polar (polar H)) := by
    rw [hH.polar_polar h0H]
    exact combEquiv_image_of_injective (Module.evalEquiv ℝ (vectorSpan ℝ X)).toLinearMap.toAffineMap
      (Module.evalEquiv ℝ (vectorSpan ℝ X)).injective _
  -- the polar `Y = polar H` is not a pyramid: its facets have `β_w + 4 ≤ 6` vertices
  have hnpY : ∀ (R : Set (Module.Dual ℝ (vectorSpan ℝ X))) (a : Module.Dual ℝ (vectorSpan ℝ X)),
      ¬ IsPyramid (polar H) R a := by
    intro R a hRa
    obtain ⟨Φ, -, -, -, hsurj, -, hΦ⟩ :=
      hX.exists_vertexFacets_of_combEquiv_polar h4 hY hY0 (eXH.trans eH)
    have hext := hRa.extremePoints_eq
    have haR : a ∉ extremePoints ℝ R := fun h ↦
      hRa.notMem_affineSpan (subset_affineSpan ℝ R (extremePoints_subset h))
    have hRfin : (extremePoints ℝ R).Finite := hRa.polytopeSet.extremePoints_finite
    have h8 : (extremePoints ℝ (polar H)).ncard = 8 := by
      have := hvY; rw [vertexSurplus] at this; omega
    have h7 : (extremePoints ℝ R).ncard = 7 := by
      rw [hext, ncard_insert_of_notMem haR hRfin] at h8; omega
    have hRne : R.Nonempty := by
      by_contra hR0
      rw [not_nonempty_iff_eq_empty] at hR0
      rw [hR0, extremePoints_empty, ncard_empty] at h7
      omega
    have hdim := hRa.finrank_vectorSpan hRne
    let G : Face (polar H) := ⟨R, hRa.isFaceOf⟩
    have hGr : G.rank = 4 := by
      have := G.rank_eq_finrank_vectorSpan_add_one hRne
      rw [this]
      change finrank ℝ (vectorSpan ℝ R) + 1 = 4
      omega
    obtain ⟨w, hw, hΦw⟩ := hsurj G hGr
    obtain ⟨-, hcount, -, -⟩ := hΦ w hw
    rw [hΦw] at hcount
    change ((extremePoints ℝ R).ncard : ℤ) = _ at hcount
    rw [h7] at hcount
    obtain ⟨R', hR'⟩ :=
      (hX.facetExcess_eq_facetSurplus_iff h4 hw).1 (by rw [he]; push_cast at hcount; omega)
    exact hnp R' w hR'
  obtain ⟨-, hH7, hH17, hS, hZ, hT', Q₁, Q₂, C, hQ₁, hQ₂, hQne, hS₁, hS₂, hC, hC4, hC₁, hC₂⟩ :=
    hY.polar_census_of_P0 hY4 hvY huY hzY heY hnpY hH h0 (CombEquiv.refl _)
  have := hH.twenty_six_le_natCard_isStrictlyAntipodal_of_pairedSquare h0 h4 hH7 hH17 hQ₁ hQ₂
    hQne hS₁ hS₂ hC hC4 hC₁ hC₂ hS hZ hT'
  rwa [← natCard_isStrictlyAntipodal_image T hT H, himage] at this

/-- **Part (d).** If a nonpyramidal four-polytope `F` with signature
`(v, u, z, e) = (2, 3, 4, 3)` is a full facet of a centrally symmetric five-polytope `Q` centred at
`0`, then `Q` has at least `60` edges and `18` facets, hence `s(Q) ≥ 247`. -/
theorem CentralAt.two_hundred_forty_seven_le_faceCount_of_isFullFacet_P0_polar {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5) {F : Face Q}
    (hF : IsFullFacet F) (hv : vertexSurplus (F : Set E) = 2) (hu : charge (F : Set E) = 3)
    (hz : flagDefect (F : Set E) = 4) (he : facetSurplus (F : Set E) = 3)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    60 ≤ Nat.card {K : Face Q // K.rank = 2} ∧ 18 ≤ Nat.card {K : Face Q // K.rank = 5} ∧
      247 ≤ faceCount Q := by
  classical
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have hpairs := hFpoly.twenty_six_le_natCard_isStrictlyAntipodal_of_P0_polar h4 hv hu hz he hnp
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have h7 : (extremePoints ℝ (F : Set E)).ncard = 7 := by simp only [vertexSurplus] at hv; omega
  have h17 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 17 := by
    simp only [charge, vertexSurplus] at hu hv; omega
  have h8 : Nat.card {K : Face (F : Set E) // K.rank = 4} = 8 := by
    simp only [facetSurplus] at he; omega
  have hsF := hFpoly.faceCount_eq_of_finrank_eq_four h4
  have := hFpoly.finite_face
  have : Fintype {K : Face (F : Set E) // K.rank = 4} := Fintype.ofFinite _
  -- the eight facets of `F`, as ridges of `Q`
  let Y : Finset (Face Q) :=
    Finset.univ.image fun K : {K : Face (F : Set E) // K.rank = 4} ↦ F.ofFace K.val
  have hYcard : Y.card = 8 := by
    rw [Finset.card_image_of_injective, Finset.card_univ, ← Nat.card_eq_fintype_card, h8]
    intro K K' h
    have h' := congrArg (fun R : Face Q ↦ (R : Set E)) h
    simp only [Face.coe_ofFace] at h'
    exact Subtype.ext (SetLike.coe_injective h')
  have hvert : ∀ K : Face (F : Set E), K.rank = 4 → 4 ≤ (extremePoints ℝ (K : Set E)).ncard := by
    intro K hK
    have h3 := Face.finrank_vectorSpan_of_rank_eq_add_one K (k := 3) hK
    have hKne : (K : Set E).Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]; omega
    have := (K.isFaceOf.polytopeSet hFpoly :
      PolytopeSet (K : Set E)).finrank_vectorSpan_add_one_le_ncard hKne
    omega
  have hY : ∀ R ∈ Y, R.rank + 1 = finrank ℝ E ∧ R ≤ F := by
    intro R hR
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 hR
    refine ⟨by rw [Face.rank_ofFace, K.property, h5], fun x hx ↦ K.val.isFaceOf.isExtreme.subset hx⟩
  -- any two of them share a vertex: `4 + 4 > 7`
  have hYY : ∀ R ∈ Y, ∀ R' ∈ Y, ((R : Set E) ∩ (R' : Set E)).Nonempty := by
    intro R hR R' hR'
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨K', -, rfl⟩ := Finset.mem_image.1 hR'
    have hK := hvert K.val K.property
    have hK' := hvert K'.val K'.property
    have hsubK : extremePoints ℝ (K.val : Set E) ⊆ extremePoints ℝ (F : Set E) :=
      K.val.isFaceOf.isExtreme.extremePoints_subset_extremePoints
    have hsubK' : extremePoints ℝ (K'.val : Set E) ⊆ extremePoints ℝ (F : Set E) :=
      K'.val.isFaceOf.isExtreme.extremePoints_subset_extremePoints
    have hfin := hFpoly.extremePoints_finite
    have hu7 := ncard_le_ncard (union_subset hsubK hsubK') hfin
    have hui := ncard_union_add_ncard_inter (extremePoints ℝ (K.val : Set E))
      (extremePoints ℝ (K'.val : Set E)) (hfin.subset hsubK) (hfin.subset hsubK')
    obtain ⟨x, hx⟩ :
        (extremePoints ℝ (K.val : Set E) ∩ extremePoints ℝ (K'.val : Set E)).Nonempty := by
      rw [← ncard_pos ((hfin.subset hsubK).inter_of_left _)]; omega
    simp only [Face.coe_ofFace]
    exact ⟨x, extremePoints_subset hx.1, extremePoints_subset hx.2⟩
  have hm := hc.two_mul_card_add_one_le_natCard_facets hQ hfull (by omega) hF.1 Y hY hYY
  rw [hYcard, h5] at hm
  have hst := hc.full_face_stress_bound hQ hfull hF h5
  have hd5 : finrank ℝ (vectorSpan ℝ Q) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hQ hfull), finrank_top, h5]
  have hmod := hc.faceCount_mod_four hQ hd5
  refine ⟨by omega, by omega, ?_⟩
  omega

end KalaiD5

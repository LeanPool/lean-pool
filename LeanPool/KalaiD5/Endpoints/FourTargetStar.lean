/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceGeometry
public import LeanPool.KalaiD5.Endpoints.SourceNeighbours
public import LeanPool.KalaiD5.Endpoints.SourceSquares
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.LocalGeometry.PrismMateFaces
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.LocalGeometry.TypeARidges
public import LeanPool.KalaiD5.Rigidity.FacetStress

/-!
# The four-target star of a source that selects a `K₄`

Parts (a) and (c) (first sentence) of the four-target star; the counting part is in
`KalaiD5.Endpoints.FourTargetStarCount`.

Notation: `mk = Quotient.mk _`, `A = simplexModel 3 ×ˢ simplexModel 1`,
`Pr = simplexModel 2 ×ˢ simplexModel 1` and `f₀ K = (extremePoints ℝ (K : Set E)).ncard`.
`X` is a full-dimensional five-polytope centred at `0` with `f₀ X = 18`, and `F` is a facet of
type `A` that selects a `K₄` (`SelectsK4`).

* (a) `CentralAt.eq_of_combEquiv_prism_of_selectsK4`: a ridge `R ≤ F` with six vertices and a
  facet `G ≠ F` through `R` contain no prism ridge `K ≤ G` other than `R`. The ridge `R` has
  type `Pr` (`PolytopeSet.combEquiv_prism_of_le_typeA`), every square of `R` is capped inside `G`
  by a ridge with five vertices (`CentralAt.ncard_extremePoints_qpRidge` and
  `Face.ncard_Ioo_eq_two`), and `f₀ G ≤ 9`; then
  `PolytopeSet.eq_of_prism_of_capped_of_le` applies.
* (c), first sentence `CentralAt.not_isPrismAdjacent_of_selectsK4`: a source pair `π ≠ mk F` is
  not prism-adjacent to `mk F` or to any prism neighbour `ν` of `mk F`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- The antipode `-G` of a face of `X`, for `X` centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

/-- The antipode of a facet. -/
private def negRk (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    {G : Face X // G.rank = 5} :=
  ⟨negFace hc G.val, (Face.rank_eq_of_coe_eq_neg rfl).trans G.property⟩

private theorem mk_negRk (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    Quotient.mk (antipodalSetoid X 5) (negRk hc G) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- Two facets of one antipodal pair are equal or antipodal. -/
private theorem coe_eq_or_eq_neg {G H : {G : Face X // G.rank = 5}}
    (h : Quotient.mk (antipodalSetoid X 5) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-! ### (a): the only prism of a target -/

/-- **Four-target star (a)**: let `F` be a facet of type `A` that selects a `K₄`, `R ≤ F` a
ridge with six vertices and `G ≠ F` the other facet through `R`. Then every ridge `K ≤ G` of type
`Pr` is `R`. -/
theorem CentralAt.eq_of_combEquiv_prism_of_selectsK4 (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    {R G : Face X} (hR : R.rank = 4) (hRF : R ≤ F) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hG : G.rank = 5) (hRG : R ≤ G) (hGF : G ≠ F) {K : Face X} (hK : K.rank = 4) (hKG : K ≤ G)
    (hKP : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)) : K = R := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hGX : (G : Set E) ≠ X := G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega)
  have h9 : (extremePoints ℝ (G : Set E)).ncard ≤ 9 := by
    have h := CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf hX hc G.isFaceOf hGX
    have he : (extremePoints ℝ (G : Set E)).ncard = (extremePoints ℝ G.carrier).ncard := rfl
    omega
  have hRP := hX.combEquiv_prism_of_le_typeA hA hR hRF hR6
  have hFG : (F : Set E) ∩ G = R :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by omega) (by omega) hGF.symm
  refine hX.eq_of_prism_of_capped_of_le hG h9 hR hRG hRP (fun Q hQ hQ4 hQR ↦ ?_) hK hKG hKP
  have hQF : Q ≤ F := hQR.trans hRF
  have hq : facetMult X (Q : Set E) = 3 := hK4 Q hQ hQ4 hQF
  obtain ⟨hcard, hmid⟩ := Face.ncard_Ioo_eq_two hX (hQR.trans hRG) (by omega : G.rank = Q.rank + 2)
  obtain ⟨Y, hY, hYR⟩ : ∃ Y ∈ Ioo Q G, Y ≠ R := by
    by_contra! h
    have hsub : Ioo Q G ⊆ {R} := fun Y hY ↦ h Y hY
    have := ncard_le_ncard hsub (finite_singleton R)
    rw [ncard_singleton] at this
    omega
  have hYr : Y.rank = 4 := by have := hmid Y hY; omega
  have hYF : ¬ Y ≤ F := fun hYF ↦ by
    have hYR' : Y ≤ R := fun x hx ↦ by
      change x ∈ (R : Set E)
      rw [← hFG]
      exact ⟨hYF hx, hY.2.le hx⟩
    exact hYR (hYR'.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega)
  exact ⟨Y, hYr, hY.1.le, hY.2.le, hYR,
    CentralAt.ncard_extremePoints_qpRidge hX hfull hc h5 h18 hF hA hQ hQ4 hQF hq hYr hY.1.le hYF⟩

/-! ### (c), first sentence: no prism-adjacency to the star -/

/-- **Four-target star (c), first sentence**: let `F` be a facet of type `A` that selects a
`K₄`, `π ≠ mk F` a source pair and `ν` a node of the star of `F` (`ν = mk F` or a prism neighbour
of `mk F`). Then `π` is not prism-adjacent to `ν`. -/
theorem CentralAt.not_isPrismAdjacent_of_selectsK4 (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    {π ν : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπF : π ≠ Quotient.mk _ ⟨F, hF⟩)
    (hν : ν = Quotient.mk _ ⟨F, hF⟩ ∨ IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) ν) :
    ¬ IsPrismAdjacent π ν := by
  -- the target nodes of `F` are not source pairs
  have htgt : ∀ ν', IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) ν' → ¬ IsSourcePair ν' := by
    intro ν' h hs
    obtain ⟨R, G, hR, hRF, hR6, hRG, hGF, rfl⟩ :=
      (CentralAt.isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 h
    have hGA := (CentralAt.isSourcePair_mk_iff G).1 hs
    obtain ⟨R₀, rfl⟩ := Face.exists_ofFace_eq F R hRF
    have h3 := (CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hA).2.2.2 R₀ hR hR6
    obtain ⟨⟨⟨C₀, hC₀R, hC₀, hC₀4⟩⟩, -⟩ := Nat.card_pos_iff.1 (by rw [h3]; norm_num)
    have hCF : F.ofFace C₀ ≤ F := C₀.isFaceOf.isExtreme.subset
    have hCR : F.ofFace C₀ ≤ F.ofFace R₀ := hC₀R
    exact hGF (CentralAt.eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 hF hA hC₀ hC₀4
      hCF (hK4 _ hC₀ hC₀4 hCF) G.property (hCR.trans hRG) hGA)
  intro hπν
  rcases hν with rfl | hν
  · exact htgt π hπν.symm hπ
  obtain ⟨H, rfl⟩ := Quotient.exists_rep π
  have hHA := (CentralAt.isSourcePair_mk_iff H).1 hπ
  obtain ⟨R', G', hR', hR'H, hR'6, hR'G', hG'H, hG'ν⟩ :=
    (CentralAt.isPrismAdjacent_mk_iff hX hfull hc h5 H.property _).1 hπν
  obtain ⟨R, G, hR, hRF, hR6, hRG, hGF, rfl⟩ :=
    (CentralAt.isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 hν
  -- a source `H'` through a six-vertex ridge `K ≤ G` with `H' ≠ G` is `F`
  have key : ∀ (H' K : Face X), H'.rank = 5 →
      CombEquiv (H' : Set E) (simplexModel 3 ×ˢ simplexModel 1) → K.rank = 4 → K ≤ H' →
      (extremePoints ℝ (K : Set E)).ncard = 6 → K ≤ G.val → H' ≠ G.val → H' = F := by
    intro H' K hH' hH'A hK hKH' hK6 hKG hH'G
    have hKP := hX.combEquiv_prism_of_le_typeA hH'A hK hKH' hK6
    obtain rfl := CentralAt.eq_of_combEquiv_prism_of_selectsK4 hX hfull hc h5 h18 hF hA hK4 hR hRF
      hR6 G.property hRG hGF hK hKG hKP
    by_contra hH'F
    obtain ⟨G₀, -, huniq⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull (by omega) (F := F)
      (R := K) (hF.trans h5.symm) (by rw [h5]; omega) hRF
    exact hH'G ((huniq H' ⟨hH'.trans h5.symm, hKH', hH'F⟩).trans
      (huniq G.val ⟨G.property.trans h5.symm, hRG, hGF⟩).symm)
  rcases coe_eq_or_eq_neg hG'ν with h | h
  · have hG'G : G'.val = G.val := SetLike.coe_injective h
    have hHF := key H.val R' H.property hHA hR' hR'H hR'6 (hG'G ▸
        hR'G') (fun e ↦ hG'H (hG'G.trans e.symm))
    exact hπF (congrArg _ (Subtype.ext hHF))
  · have hnH : CombEquiv ((negRk hc H).val : Set E) (simplexModel 3 ×ˢ simplexModel 1) :=
      (CentralAt.isSourcePair_mk_iff (negRk hc H)).1 (by rw [mk_negRk]; exact hπ)
    have hHF := key (negRk hc H).val (negFace hc R') (negRk hc H).property hnH
      ((Face.rank_eq_of_coe_eq_neg rfl).trans hR') (fun x hx ↦ hR'H hx) (by
        change (extremePoints ℝ (-(R' : Set E))).ncard = 6
        rw [extremePoints_neg, Set.ncard_neg, hR'6]) (fun x hx ↦ by
        have hx' : -x ∈ (G'.val : Set E) := hR'G' hx
        rw [h] at hx'
        simpa using hx') (fun e ↦ hG'H (by
        apply SetLike.coe_injective
        rw [h, ← e]
        change -(-(H.val : Set E)) = H.val
        exact neg_neg _))
    apply hπF
    rw [← mk_negRk hc H]
    exact congrArg _ (Subtype.ext hHF)

end KalaiD5

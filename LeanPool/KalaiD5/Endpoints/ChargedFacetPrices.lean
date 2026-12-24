/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.ReducedShore
public import LeanPool.KalaiD5.LocalGeometry.FullFacetVertices
public import LeanPool.KalaiD5.LocalGeometry.NineChargeTwoAntipodes
public import LeanPool.KalaiD5.LocalGeometry.NineChargeTwoSignatures
public import LeanPool.KalaiD5.LocalGeometry.ReducedPalette
public import LeanPool.KalaiD5.LocalGeometry.StressPrices
public import LeanPool.KalaiD5.Recognition.SectionFacet

/-!
# Charged-facet prices, clauses (a), (a′), (b) and (b′)

Charged facet prices, clauses (a), (a′), (b) and (b′).

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space with
`f₀(X) = 18` and `f₁(X) ≤ 62`, reduced (`IsReducedShore`), none of whose full facets is a pyramid.
Clauses (a′) and (b′) use the case `g = 1` of the nine-vertex edge floor (NA1,
`sixty_four_le_natCard_edges_of_isFullFacet_nine_of_toricG2_eq_one`) only:
* `CentralAt.signature_of_isFullFacet_of_charge_eq_two` (a′): a full facet of charge two has
  `(e, z, g) = (2, 0, 0)`;
* `CentralAt.vertexSurplus_add_toricG2_le_two_mul_charge` (b′): a charged facet has `v + g ≤ 2 u`.

Clauses (a) and (b) use both cases of the edge floor (NA2,
`sixty_four_le_natCard_edges_of_isFullFacet_nine`):
* `CentralAt.three_le_charge_of_isFullFacet` (a): a full facet has charge at least three;
* `CentralAt.charged_facet_prices` (b): a charged facet has `v ≤ u + 1`, `v ≤ e + 1`,
  `g ≤ u - 1` and `e + v ≤ 2u + 1`.

All quantities are integers. The private helper `facet_facts` records that a facet of an
eighteen-vertex shore is a four-polytope with `v ≤ 4`, full if `v = 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A facet of an eighteen-vertex shore is a four-polytope with `v ≤ 4`, full if `v = 4`. -/
private theorem facet_facts (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X}
    (hF : F.rank = 5) :
    PolytopeSet (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 ∧
      vertexSurplus (F : Set E) ≤ 4 ∧ (vertexSurplus (F : Set E) = 4 → IsFullFacet F) := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have h2 : 2 * (extremePoints ℝ (F : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
    two_mul_ncard_extremePoints_le_of_isFaceOf hX hc F.isFaceOf fun h ↦ by
      change (F : Set E) = X at h
      rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at h4
      omega
  refine ⟨hFP, h4, by simp only [vertexSurplus]; omega, fun hv ↦ ?_⟩
  exact isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5])
    (by simp only [vertexSurplus] at hv; omega)

/-- **Charged facet prices (a′).** A full facet of charge two of a reduced eighteen-vertex
shore with at most `62` edges, none of whose full facets is a pyramid, has the signature
`(4, 2, 0, 2, 0)`: `e = 2`, `z = 0`, `g = 0`. Uses NA1 only. -/
theorem signature_of_isFullFacet_of_charge_eq_two (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hfF : IsFullFacet F) (hu : charge (F : Set E) = 2) :
    facetSurplus (F : Set E) = 2 ∧ flagDefect (F : Set E) = 0 ∧ toricG2 (F : Set E) = 0 := by
  have hF : F.rank = 5 := by rw [hfF.1, h5]
  obtain ⟨hFP, h4, -, -⟩ := facet_facts hX hfull hc h5 h18 hF
  have hv : vertexSurplus (F : Set E) = 4 := by
    have := ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hfF
    simp only [vertexSurplus]
    omega
  obtain ⟨-, -, hH6, hPC⟩ := hred F hF
  rcases hFP.signature_of_charge_eq_two_of_nine h4 hv hu with ⟨he, hz, hg | hg⟩ | h | h
  · exact ⟨he, by rw [hz, hg], hg⟩
  · exfalso
    have h9 : (extremePoints ℝ (F : Set E)).ncard = 9 := by
      simp only [vertexSurplus] at hv; omega
    have h20 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 20 := by
      simp only [charge] at hu; omega
    have h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} = 7 := by
      simp only [facetSurplus] at he; omega
    have := sixty_four_le_natCard_edges_of_isFullFacet_nine_of_toricG2_eq_one hX hc hfull h5
      hfF h9 h20 h7 (hpyr F hfF) hg
    simp only [fv] at h62
    omega
  · exact absurd h hH6
  · exact absurd h hPC

/-- **Charged facet prices (b′).** Every charged facet of a reduced eighteen-vertex shore
with at most `62` edges, none of whose full facets is a pyramid, satisfies `v + g ≤ 2 u`, the
incidence–stress price. Uses NA1 only. -/
theorem vertexSurplus_add_toricG2_le_two_mul_charge (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : F.rank = 5) (hu : 0 < charge (F : Set E)) :
    vertexSurplus (F : Set E) + toricG2 (F : Set E) ≤ 2 * charge (F : Set E) := by
  obtain ⟨hFP, h4, hv4, hfull4⟩ := facet_facts hX hfull hc h5 h18 hF
  have hg := hFP.toricG2_le_charge_sub_one_of_nine h4 hv4 hu
  obtain ⟨-, hE2, -, -⟩ := hred F hF
  have h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9 := by
    simp only [vertexSurplus] at hv4; omega
  by_cases hu1 : charge (F : Set E) = 1
  · rcases hFP.reduced_palette_of_charge_eq_one h4 h9 hE2 hu1 with
      ⟨-, hv, -, -, hg'⟩ | ⟨-, hv, -, -, hg'⟩ <;> omega
  by_cases hv : vertexSurplus (F : Set E) = 4 ∧ charge (F : Set E) = 2
  · obtain ⟨-, -, hg0⟩ := signature_of_isFullFacet_of_charge_eq_two hX hfull hc h5 h18 h62
      hred hpyr (hfull4 hv.1) hv.2
    omega
  · omega

/-- **Charged facet prices (a), the full-charge gap.** Every full facet of a reduced
eighteen-vertex shore with at most `62` edges, none of whose full facets is a pyramid, has charge
at least three. Uses NA2. -/
theorem three_le_charge_of_isFullFacet (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hfF : IsFullFacet F) : 3 ≤ charge (F : Set E) := by
  have hF : F.rank = 5 := by rw [hfF.1, h5]
  obtain ⟨hFP, h4, hv4, -⟩ := facet_facts hX hfull hc h5 h18 hF
  have hv : vertexSurplus (F : Set E) = 4 := by
    have := ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hfF
    simp only [vertexSurplus]
    omega
  have hu0 := hFP.charge_nonneg_of_finrank_eq_four h4
  obtain ⟨hD, hE2, -, -⟩ := hred F hF
  have h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9 := by
    simp only [vertexSurplus] at hv4; omega
  by_contra hlt
  rcases (by omega : charge (F : Set E) = 0 ∨ charge (F : Set E) = 1 ∨
      charge (F : Set E) = 2) with h0 | h1 | h2
  · rcases hFP.reduced_palette_of_charge_eq_zero h4 h9 hD h0 with
      ⟨-, hv', -⟩ | ⟨-, hv', -⟩ <;> omega
  · rcases hFP.reduced_palette_of_charge_eq_one h4 h9 hE2 h1 with
      ⟨-, hv', -⟩ | ⟨-, hv', -⟩ <;> omega
  · obtain ⟨he, -, -⟩ := signature_of_isFullFacet_of_charge_eq_two hX hfull hc h5 h18 h62 hred
      hpyr hfF h2
    have h9' : (extremePoints ℝ (F : Set E)).ncard = 9 := by
      simp only [vertexSurplus] at hv; omega
    have h20 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 20 := by
      simp only [charge] at h2; omega
    have h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} = 7 := by
      simp only [facetSurplus] at he; omega
    have := sixty_four_le_natCard_edges_of_isFullFacet_nine hX hc hfull h5 hfF h9' h20 h7
      (hpyr F hfF)
    simp only [fv] at h62
    omega

/-- **Charged facet prices (b), the local prices.** Every charged facet of a reduced
eighteen-vertex shore with at most `62` edges, none of whose full facets is a pyramid, satisfies
`v ≤ u + 1`, `v ≤ e + 1`, `g ≤ u - 1` and `e + v ≤ 2u + 1`. Uses NA2 through
`three_le_charge_of_isFullFacet`. -/
theorem charged_facet_prices (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : F.rank = 5) (hu : 0 < charge (F : Set E)) :
    vertexSurplus (F : Set E) ≤ charge (F : Set E) + 1 ∧
      vertexSurplus (F : Set E) ≤ facetSurplus (F : Set E) + 1 ∧
      toricG2 (F : Set E) ≤ charge (F : Set E) - 1 ∧
      facetSurplus (F : Set E) + vertexSurplus (F : Set E) ≤ 2 * charge (F : Set E) + 1 := by
  obtain ⟨hFP, h4, hv4, hfull4⟩ := facet_facts hX hfull hc h5 h18 hF
  have hg := hFP.toricG2_le_charge_sub_one_of_nine h4 hv4 hu
  have hid := hFP.toricG2_eq_of_finrank_eq_four h4
  have hz := hFP.flagDefect_nonneg h4
  have he0 := hFP.facetSurplus_nonneg h4
  have hg0 := hFP.toricG2_nonneg (by omega)
  have hpack := hFP.disjointFacetPairs_add_le_charge h4
  have hd : (0 : ℤ) ≤ (disjointFacetPairs (F : Set E) : ℤ) := by positivity
  obtain ⟨-, hE2, hH6, hPC⟩ := hred F hF
  have h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9 := by
    simp only [vertexSurplus] at hv4; omega
  by_cases hu1 : charge (F : Set E) = 1
  · rcases hFP.reduced_palette_of_charge_eq_one h4 h9 hE2 hu1 with
      ⟨-, hv, -, he, hg'⟩ | ⟨-, hv, -, he, hg'⟩ <;> omega
  have hgap : vertexSurplus (F : Set E) = 4 → 3 ≤ charge (F : Set E) := fun hv ↦
    three_le_charge_of_isFullFacet hX hfull hc h5 h18 h62 hred hpyr (hfull4 hv)
  have hup : 3 * facetSurplus (F : Set E) + vertexSurplus (F : Set E) ≤
      5 * charge (F : Set E) := by
    rcases hFP.upgrade_price_cases h4 hv4 (by omega) with h | h | h
    · exact h
    · exact absurd h hH6
    · exact absurd h hPC
  have hvu : vertexSurplus (F : Set E) ≤ charge (F : Set E) + 1 ∧
      2 * vertexSurplus (F : Set E) ≤ charge (F : Set E) + 5 := by
    by_cases hv : vertexSurplus (F : Set E) = 4
    · have := hgap hv; omega
    · omega
  refine ⟨hvu.1, ?_, hg, by omega⟩
  rcases (by omega : facetSurplus (F : Set E) ≤ 2 ∨ 3 ≤ facetSurplus (F : Set E)) with he2 | he3
  · have : facetSurplus (F : Set E) * (facetSurplus (F : Set E) + 1) ≤ 6 := by nlinarith
    omega
  · omega

end CentralAt

end KalaiD5

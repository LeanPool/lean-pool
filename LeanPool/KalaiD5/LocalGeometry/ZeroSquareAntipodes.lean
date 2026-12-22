/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.LabelledFacetZeroSets
public import LeanPool.KalaiD5.LocalGeometry.ZeroSquarePolarFacets
public import LeanPool.KalaiD5.LocalGeometry.ZeroSquareStructure

/-!
# Strict antipodal pairs at the zero square-cost floor, and `f₁(Q) ≥ 66`

A four-polytope `F` with `f₀ = 8`, `f₁ = 20`, `f₃ = 8` and at most five vertices in every facet
has its facets labelled so that the vertex label sets are the members of
`zeroSquarePolarFacets` (`exists_zeroSquarePolarFacets_labelling`).

* `PolytopeSet.twenty_six_le_natCard_isStrictlyAntipodal_of_zeroSquare` (a): `F` has at least `26`
  ordered strictly antipodal pairs, from the labelled zero-set family
  (`exists_labelled_zeroSet_family_of_facets`, with `n = 8`) and the finite count
  `twenty_six_le_labelledOmitPairs_zeroSquarePolarFacets`.
* `CentralAt.sixty_six_le_natCard_edges_of_isFullFacet_zeroSquare` (b): such a full facet `F` of a
  centrally symmetric five-polytope `Q` centred at `0` forces `f₁(Q) ≥ 2 · 20 + 26 = 66`, by the
  full-difference identity (`CentralAt.natCard_edges_of_isFullFacet`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **(a)**: a four-polytope with eight vertices, twenty `2`-faces,
eight facets and at most five vertices in every facet has at least `26` ordered strictly antipodal
pairs of vertices. -/
theorem PolytopeSet.twenty_six_le_natCard_isStrictlyAntipodal_of_zeroSquare {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hn8 : (extremePoints ℝ X).ncard = 8) (h20 : Nat.card {K : Face X // K.rank = 2} = 20)
    (hf8 : Nat.card {K : Face X // K.rank = 4} = 8)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) :
    26 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  obtain ⟨τ, hτ, hτr, hτs, hL⟩ := hX.exists_zeroSquarePolarFacets_labelling h4 hn8 h20 hf8 hcap
  obtain ⟨𝓙, h4', hne, hdisj, hb, -, hcount⟩ :=
    hX.exists_labelled_zeroSet_family_of_facets h4 (by norm_num) hτ hτr hτs hL
  exact (twenty_six_le_labelledOmitPairs_zeroSquarePolarFacets 𝓙 (by omega) hne hdisj hb).trans
    hcount

/-- **(b)**: a full facet `F` of a centrally symmetric five-polytope
`Q` centred at `0`, with `f(F) = (8, 20, 20, 8)` and at most five vertices in every facet, forces
`f₁(Q) ≥ 66`. -/
theorem CentralAt.sixty_six_le_natCard_edges_of_isFullFacet_zeroSquare {Q : Set E}
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5)
    {F : Face Q} (hF : IsFullFacet F) (hn8 : (extremePoints ℝ (F : Set E)).ncard = 8)
    (h20 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 20)
    (hf8 : Nat.card {K : Face (F : Set E) // K.rank = 4} = 8)
    (hcap : ∀ G : Face (F : Set E), G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) :
    66 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs := hFpoly.twenty_six_le_natCard_isStrictlyAntipodal_of_zeroSquare h4 hn8 h20 hf8 hcap
  omega

end KalaiD5

/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.LabelledZeroSets
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareSeventeenFacets

/-!
# Paired-square moments: strict antipodal pairs of the polar of the paired-square polytope

Let `H` be a four-dimensional polytope with core point `0`, seven vertices, seventeen `2`-faces and
the facet data (PQ) of the paired square structure lemma: two facets of kind S sharing their square
base, one of kind Z and five tetrahedra.
* `twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_paired_square`: a polytope `X'`
  combinatorially equivalent to `polar H` has at least `28` ordered strictly antipodal pairs
  (that is, fourteen unordered pairs). The proof labels the vertices of `H` by `Fin 7` with the
  facet table `pairedSquareFacets` (`exists_pairedSquareFacets_labelling`), pulls the zero-set
  family of the polar back to labels (`exists_labelled_zeroSet_family_of_combEquiv_polar`) and
  concludes with `twenty_eight_le_labelledOmitPairs_pairedSquareFacets`.

Part (a), the exact counts, gets no declaration: on the list they are `labelledOmitPairs` values
checked by `decide` inside PL.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **Part (b).** Let `H` be a polytope of dimension `4` with core point
`0`, seven vertices, seventeen `2`-faces and the face data (PQ) (`Q₁ ≠ Q₂` facets with five vertices
and five facets each, sharing a square `C`; two facets of kind S, one of kind Z and five
tetrahedra). Then every polytope `X'` combinatorially equivalent to `polar H` has at least `28`
ordered strictly antipodal pairs. -/
theorem twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_paired_square
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    (h7 : (extremePoints ℝ H).ncard = 7) (h17 : Nat.card {K : Face H // K.rank = 2} = 17)
    {Q₁ Q₂ C : Face H} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set W)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set W) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set W)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set W) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set W)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂)
    (hS : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
      Nat.card {K : Face (G : Set W) // K.rank = 2} = 8} = 2)
    (hZ : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
      Nat.card {K : Face (G : Set W) // K.rank = 2} = 9} = 1)
    (hT : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 4} = 5)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X' : Set E}
    (hX' : PolytopeSet X') (hX'H : CombEquiv X' (polar H)) :
    28 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X' p.1 p.2} := by
  classical
  have h4 : finrank ℝ (vectorSpan ℝ H) = 4 := by rw [vectorSpan_eq_top_of_core h0, finrank_top, hW]
  obtain ⟨σ, hσ, hr, hL⟩ := hH.exists_pairedSquareFacets_labelling h4 h7 h17 hQ₁ hQ₂ hne hS₁ hS₂
    hC hC4 hC₁ hC₂ hS hZ hT
  obtain ⟨𝓙, h3, hne', hdisj, hb, hc, hcount⟩ :=
    exists_labelled_zeroSet_family_of_combEquiv_polar hH h0 hW hσ hr hL hX' hX'H
  exact (twenty_eight_le_labelledOmitPairs_pairedSquareFacets 𝓙 h3 hne' hdisj hb hc).trans hcount

end KalaiD5

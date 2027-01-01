/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FourSquarePyramidTable
public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.LabelledZeroSets
public import LeanPool.KalaiD5.LocalGeometry.SevenFacetPolarCensus
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge

/-!
# The `P₁` polar census, strict antipodal pairs, and `f₁(Q) ≥ 64`

A four-polytope `X` with signature `P₁` (`v = 3`, `u = 2`, `z = 2`, `e = 2`) is never a pyramid.

* `PolytopeSet.polar_census_of_P1` (c): `X` is nonpyramidal (the toric `g₂` of a pyramid is `0`,
  while for `P₁` it is positive), and any polar preimage `Y` has `7` vertices, exactly four facets
  with five vertices and eight `2`-faces, exactly four tetrahedral facets, and no other facets.
* `PolytopeSet.twenty_eight_le_natCard_isStrictlyAntipodal_of_P1` (a): `X` has at least `28`
  ordered strictly antipodal pairs, via the four-square-pyramid labelling of the polar preimage.
* `CentralAt.sixty_four_le_natCard_edges_of_isFullFacet_P1` (b): a full `P₁` facet `F` of a
  centrally symmetric five-polytope `Q` forces `f₁(Q) ≥ 2 · 18 + 28 = 64`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **The four-square-pyramid proposition (c), the polar census at `P₁`.** A four-polytope `X` with
signature `P₁`
(`vertexSurplus X = 3`, `charge X = 2`, `flagDefect X = 2`, `facetSurplus X = 2`) is nonpyramidal;
every polar preimage `Y` of `X` spans a four-dimensional space, has `7` vertices, exactly four
facets with five vertices and eight `2`-faces, exactly four facets with four vertices, and
every facet has four vertices, or five vertices and eight `2`-faces. -/
theorem polar_census_of_P1 (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hv : vertexSurplus X = 3) (hu : charge X = 2) (hz : flagDefect X = 2)
    (he : facetSurplus X = 2) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {Y : Set V} (hY : PolytopeSet Y) (h0 : ∀ ℓ : V, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y)
    (hXY : CombEquiv X (polar Y)) :
    (∀ (R : Set E) (a : E), ¬ IsPyramid X R a) ∧ finrank ℝ V = 4 ∧
      finrank ℝ (vectorSpan ℝ Y) = 4 ∧ (extremePoints ℝ Y).ncard = 7 ∧
      Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
        Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} = 4 ∧
      Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 4} = 4 ∧
      ∀ G : Face Y, G.rank = 4 → (extremePoints ℝ (G : Set V)).ncard = 4 ∨
        ((extremePoints ℝ (G : Set V)).ncard = 5 ∧
          Nat.card {K : Face (G : Set V) // K.rank = 2} = 8) := by
  have hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a := fun R a hp ↦ by
    have h1 := hp.toricG2_eq_zero h4
    have h2 := hX.toricG2_eq_of_finrank_eq_four h4
    rw [hv, he, hz, hu] at h2
    omega
  obtain ⟨hd, hY7, -, hcap, hT, hS, hZ, -, -⟩ :=
    hX.polar_census_of_facetSurplus_le_two h4 he.le hnp hY h0 hXY
  have hf3 : Nat.card {K : Face X // K.rank = 4} = 7 := by
    have : (Nat.card {K : Face X // K.rank = 4} : ℤ) = 7 := by unfold facetSurplus at he; omega
    exact_mod_cast this
  have hV : finrank ℝ V = 4 := by
    rw [← finrank_top ℝ V, ← vectorSpan_eq_top_of_core h0, hd]
  refine ⟨hnp, hV, hd, hY7.trans hf3, ?_, ?_, fun G hG ↦ ?_⟩
  · have : (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
        Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} : ℤ) = 4 := by rw [hS, hz]; norm_num
    exact_mod_cast this
  · have : (Nat.card {G : Face Y // G.rank = 4 ∧
        (extremePoints ℝ (G : Set V)).ncard = 4} : ℤ) = 4 := by
      rw [hT, hu, hz]; unfold vertexSurplus at hv; omega
    exact_mod_cast this
  · have hGp : PolytopeSet (G : Set V) := G.isFaceOf.polytopeSet hY
    have h3 : finrank ℝ (vectorSpan ℝ (G : Set V)) = 3 :=
      Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG
    have hlow := hGp.finrank_vectorSpan_add_one_le_ncard
      (Face.nonempty_of_rank_eq_add_one G (k := 3) hG)
    have hup := hcap G hG
    rw [h3] at hlow
    rcases (show (extremePoints ℝ (G : Set V)).ncard = 4 ∨
        (extremePoints ℝ (G : Set V)).ncard = 5 by omega) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases (five_vertex_counts hGp h3 h).1 with ⟨h8, -⟩ | ⟨h9, -⟩
      · exact h8
      · exfalso
        have hZ0 : (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
            Nat.card {K : Face (G : Set V) // K.rank = 2} = 9} : ℤ) = 0 := by
          rw [hZ, hu, hz]; norm_num
        have := hY.finite_face
        have hpos : 0 < Nat.card {G : Face Y // G.rank = 4 ∧
            (extremePoints ℝ (G : Set V)).ncard = 5 ∧
            Nat.card {K : Face (G : Set V) // K.rank = 2} = 9} :=
          @Nat.card_pos _ ⟨⟨G, hG, h, h9⟩⟩ _
        omega

variable [FiniteDimensional ℝ E]

/-- **The four-square-pyramid strict theorem (a).** A four-polytope `X` with signature `P₁` has at
least `28`
ordered strictly antipodal pairs, that is, at least fourteen unordered ones. -/
theorem twenty_eight_le_natCard_isStrictlyAntipodal_of_P1 (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 3) (hu : charge X = 2)
    (hz : flagDefect X = 2) (he : facetSurplus X = 2) :
    28 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  obtain ⟨Y, hY, h0, hXY, -⟩ := hX.exists_polar_combEquiv_signature h4
  obtain ⟨-, hW, hd, hY7, hS, -, hTS⟩ := hX.polar_census_of_P1 h4 hv hu hz he hY h0 hXY
  obtain ⟨σ, hσ, hr, -, hL⟩ := hY.exists_fourSquarePyramidFacets_labelling hd hY7 hS hTS
  obtain ⟨𝓙, h3, hne, hdisj, hb, hc, hcount⟩ :=
    exists_labelled_zeroSet_family_of_combEquiv_polar hY h0 hW hσ hr hL hX hXY
  exact (twenty_eight_le_labelledOmitPairs_fourSquarePyramidFacets 𝓙 h3 hne hdisj hb hc).trans
    hcount

end PolytopeSet

variable [FiniteDimensional ℝ E]

/-- **The four-square-pyramid strict theorem (b).** If a four-polytope `F` with signature `P₁` is a
full facet of a
centrally symmetric five-polytope `Q` centred at `0`, then `Q` has at least `64` edges:
`f₁(Q) = 2 · 18 + a(F) ≥ 36 + 28`. -/
theorem CentralAt.sixty_four_le_natCard_edges_of_isFullFacet_P1 {Q : Set E}
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5)
    {F : Face Q} (hF : IsFullFacet F) (hv : vertexSurplus (F : Set E) = 3)
    (hu : charge (F : Set E) = 2) (hz : flagDefect (F : Set E) = 2)
    (he : facetSurplus (F : Set E) = 2) :
    64 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs := hFpoly.twenty_eight_le_natCard_isStrictlyAntipodal_of_P1 h4 hv hu hz he
  have h18 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 18 := by
    simp only [charge, vertexSurplus] at hu hv; omega
  omega

end KalaiD5

/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.NinePolarCensus
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareCovers
public import LeanPool.KalaiD5.LocalGeometry.SparsePolarMoments

/-!
# The nine-vertex charge-two edge floor

Let `F` be a four-polytope with `(f₀, f₁, f₃) = (9, 20, 7)` that is not a pyramid (`f₂ = 18` follows
by `euler_four` and is not a hypothesis).
* `PolytopeSet.twenty_four_le_natCard_isStrictlyAntipodal_of_nine` (a): `F` has at least `24`
  ordered strictly antipodal pairs, with no `toricG2` hypothesis. The intrinsic polar `Y` and the
  census `polar_census_of_nine` give `g ∈ {0, 1}`; at `g = 1` the `g = 1` theorem below applies; at
  `g = 0` the facets of `Y` have four vertices or five vertices and nine edges (the cap, the lower
  bound `finrank_vectorSpan_add_one_le_ncard`, `five_vertex_counts` and `#S = 0`), and
  `thirty_two_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_sparse` gives `32 ≥ 24`.
* `CentralAt.sixty_four_le_natCard_edges_of_isFullFacet_nine` (b): if `F` is a full facet of
  a centrally symmetric five-polytope `Q` centred at `0`, then `f₁(Q) ≥ 64`.

The `g = 1` forms, with the extra hypothesis `toricG2 F = 1`, are additional
declarations:
* `PolytopeSet.twenty_four_le_natCard_isStrictlyAntipodal_of_nine_of_toricG2_eq_one`: `F` has at
  least `24` ordered strictly antipodal pairs. The proof takes the intrinsic polar `Y` of
  `exists_polar_combEquiv_signature`, reads off `f₀(Y) = 7`, `f₁(Y) = 18`, the dimension and
  the two square-pyramid facets with a common square from `polar_census_of_nine` at `g = 1`,
  and concludes with `twenty_four_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_shared_base`.
* `CentralAt.sixty_four_le_natCard_edges_of_isFullFacet_nine_of_toricG2_eq_one`: if `F` is a full
  facet of a centrally symmetric five-polytope `Q` centred at `0`, then `f₁(Q) ≥ 64`, by
  `CentralAt.natCard_edges_of_isFullFacet`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **Part (a), case `g = 1`.** A nonpyramidal four-polytope `X` with
nine vertices, twenty edges, seven facets and `toricG2 X = 1` has at least `24` ordered strictly
antipodal vertex pairs (twelve unordered pairs). -/
theorem PolytopeSet.twenty_four_le_natCard_isStrictlyAntipodal_of_nine_of_toricG2_eq_one
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard = 9)
    (h20 : Nat.card {K : Face X // K.rank = 2} = 20) (h7 : Nat.card {K : Face X // K.rank = 4} = 7)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) (hg : toricG2 X = 1) :
    24 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  obtain ⟨Y, hY, h0, hXY, -⟩ := hX.exists_polar_combEquiv_signature h4
  obtain ⟨-, -, hd, hY7, hY18, -, -, -, -, hSB, -⟩ :=
    PolytopeSet.polar_census_of_nine hX h4 h9 h20 h7 hnp hY h0 hXY
  obtain ⟨Q₁, Q₂, C, hQ₁, hQ₂, hne, hS₁, hS₂, hC, hC4, hC₁, hC₂⟩ := hSB hg
  have hW : finrank ℝ (Module.Dual ℝ (vectorSpan ℝ X)) = 4 := by
    rw [← finrank_top ℝ, ← vectorSpan_eq_top_of_core h0, hd]
  exact twenty_four_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_shared_base hY h0 hW hY7
    hY18 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁ hC₂ hX hXY

/-- **Part (a).** A nonpyramidal four-polytope `X` with nine vertices,
twenty edges and seven facets has at least `24` ordered strictly antipodal vertex pairs (twelve
unordered pairs). At `toricG2 X = 1` the floor `24` comes from the shared-base route; at
`toricG2 X = 0` the facets of the intrinsic polar are seven tetrahedra and two bipyramids, and the
sparse route gives `32 ≥ 24`. -/
theorem PolytopeSet.twenty_four_le_natCard_isStrictlyAntipodal_of_nine
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard = 9)
    (h20 : Nat.card {K : Face X // K.rank = 2} = 20) (h7 : Nat.card {K : Face X // K.rank = 4} = 7)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    24 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  obtain ⟨Y, hY, h0, hXY, -⟩ := hX.exists_polar_combEquiv_signature h4
  obtain ⟨hg01, -, hd, hY7, hY18, hcap, -, hS, hZ, -, -⟩ :=
    PolytopeSet.polar_census_of_nine hX h4 h9 h20 h7 hnp hY h0 hXY
  rcases hg01 with hg | hg
  · have hW : finrank ℝ (Module.Dual ℝ (vectorSpan ℝ X)) = 4 := by
      rw [← finrank_top ℝ, ← vectorSpan_eq_top_of_core h0, hd]
    have hS0 : Nat.card {G : Face Y // G.rank = 4 ∧
        (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
        Nat.card {K : Face (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 8} = 0 := by
      rw [hg] at hS
      exact_mod_cast (by omega : (Nat.card {G : Face Y // G.rank = 4 ∧
        (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
        Nat.card {K : Face (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 8} : ℤ) = 0)
    have hTZ : ∀ G : Face Y, G.rank = 4 →
        (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 4 ∨
          ((extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
            Nat.card {K : Face (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 9) := by
      intro G hG
      have := hY.finite_face
      have hGp : PolytopeSet (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) :=
        G.isFaceOf.polytopeSet hY
      have hG3 := G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG
      have hge := finrank_vectorSpan_add_one_le_ncard hGp
        (Face.nonempty_of_rank_eq_add_one G (k := 3) hG)
      have hle := hcap G hG
      by_cases h5 : (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5
      · rcases (five_vertex_counts hGp hG3 h5).1 with ⟨h8, -⟩ | ⟨h9', -⟩
        · exfalso
          have hpos : 0 < Nat.card {G : Face Y // G.rank = 4 ∧
              (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
              Nat.card {K : Face (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 8} :=
            Nat.card_pos_iff.2 ⟨⟨⟨G, hG, h5, h8⟩⟩, Subtype.finite⟩
          omega
        · exact Or.inr ⟨h5, h9'⟩
      · exact Or.inl (by omega)
    have hζ : Nat.card {G : Face Y // G.rank = 4 ∧
        (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
        Nat.card {K : Face (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 9} = 2 := by
      rw [hg] at hZ
      exact_mod_cast (by omega : (Nat.card {G : Face Y // G.rank = 4 ∧
        (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
        Nat.card {K : Face (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 9} : ℤ) = 2)
    exact (by norm_num : 24 ≤ 32).trans
      (thirty_two_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_sparse hY h0 hW hY7 hY18 hTZ
        (Or.inl hζ) hX hXY)
  · exact hX.twenty_four_le_natCard_isStrictlyAntipodal_of_nine_of_toricG2_eq_one h4 h9 h20 h7
      hnp hg

/-- **Part (b), case `g = 1`.** If `F` is a full facet of a centrally
symmetric five-polytope `Q` centred at `0`, `F` has face vector `(9, ·, ·, 7)` with twenty edges, is
not a pyramid and `toricG2 F = 1`, then `f₁(Q) ≥ 64`. -/
theorem CentralAt.sixty_four_le_natCard_edges_of_isFullFacet_nine_of_toricG2_eq_one {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5) {F : Face Q}
    (hF : IsFullFacet F) (h9 : (extremePoints ℝ (F : Set E)).ncard = 9)
    (h20 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 20)
    (h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} = 7)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) (hg : toricG2 (F : Set E) = 1) :
    64 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs :=
    hFpoly.twenty_four_le_natCard_isStrictlyAntipodal_of_nine_of_toricG2_eq_one h4 h9 h20 h7 hnp hg
  omega

/-- **Part (b).** If `F` is a full facet of a centrally symmetric
five-polytope `Q` centred at `0`, `F` has face vector `(9, 20, ·, 7)` and is not a pyramid, then
`f₁(Q) ≥ 64`. -/
theorem CentralAt.sixty_four_le_natCard_edges_of_isFullFacet_nine {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5) {F : Face Q}
    (hF : IsFullFacet F) (h9 : (extremePoints ℝ (F : Set E)).ncard = 9)
    (h20 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 20)
    (h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} = 7)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    64 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs := hFpoly.twenty_four_le_natCard_isStrictlyAntipodal_of_nine h4 h9 h20 h7 hnp
  omega

end KalaiD5

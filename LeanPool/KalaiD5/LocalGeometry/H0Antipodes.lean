/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.SevenFacetPolarCensus
public import LeanPool.KalaiD5.LocalGeometry.SparsePolarMoments
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge

/-!
# The `H₀` edge floor

Let `X` be a four-polytope with signature `H₀ = (v, u, z, e) = (3, 3, 0, 2)`. There is no
nonpyramidality hypothesis: a four-dimensional pyramid has `u = e`
(`IsPyramid.charge_eq_facetSurplus`), and here `u = 3 ≠ 2 = e`; this is proved inline.
* `PolytopeSet.thirty_two_le_natCard_isStrictlyAntipodal_of_H0` (b): `X` has at least `32` ordered
  strictly antipodal pairs. The proof takes the intrinsic polar `Y` of
  `exists_polar_combEquiv_signature`, reads off `f₀(Y) = 7`, `f₁(Y) = 18` and the facet
  types (TZ) with `ζ = 3` from `polar_census_of_facetSurplus_le_two` at `z = 0`, and
  concludes with `thirty_two_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_sparse`.
* `CentralAt.seventy_le_natCard_edges_of_isFullFacet_H0` (c): if a full facet `F` of a centrally
  symmetric five-polytope `Q` centred at `0` has signature `H₀`, then `f₁(Q) ≥ 70`, by
  `CentralAt.natCard_edges_of_isFullFacet` with `f₁(F) = 19`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **Part (a), the face numbers.** A four-polytope with `v = u = 3` has
`f₀ = 8` and `f₁ = 19`. -/
private theorem H0_counts {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hv : vertexSurplus X = 3) (hu : charge X = 3) :
    (extremePoints ℝ X).ncard = 8 ∧ Nat.card {K : Face X // K.rank = 2} = 19 := by
  have h1 : (extremePoints ℝ X).ncard = 8 := by
    have : ((extremePoints ℝ X).ncard : ℤ) = 8 := by unfold vertexSurplus at hv; omega
    exact_mod_cast this
  refine ⟨h1, ?_⟩
  have : (Nat.card {K : Face X // K.rank = 2} : ℤ) = 19 := by
    unfold charge at hu
    have : ((extremePoints ℝ X).ncard : ℤ) = 8 := by exact_mod_cast h1
    omega
  exact_mod_cast this

/-- **Part (b).** A four-polytope `X` with signature `H₀ = (3, 3, 0, 2)` has at least
`32` ordered strictly antipodal pairs (sixteen unordered pairs). -/
theorem PolytopeSet.thirty_two_le_natCard_isStrictlyAntipodal_of_H0
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 3)
    (hu : charge X = 3) (hz : flagDefect X = 0) (he : facetSurplus X = 2) :
    32 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  have hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a := fun R a hp ↦ by
    have := hp.charge_eq_facetSurplus h4
    omega
  obtain ⟨hf0, hf1⟩ := H0_counts hv hu
  obtain ⟨Y, hY, h0, hXY, -⟩ := hX.exists_polar_combEquiv_signature h4
  obtain ⟨hd, hY7, hY18, -, -, -, hζ, -, hTZ⟩ :=
    hX.polar_census_of_facetSurplus_le_two h4 he.le hnp hY h0 hXY
  have hW : finrank ℝ (Module.Dual ℝ (vectorSpan ℝ X)) = 4 := by
    rw [← finrank_top ℝ, ← vectorSpan_eq_top_of_core h0, hd]
  have hf3 : Nat.card {K : Face X // K.rank = 4} = 7 := by
    have : (Nat.card {K : Face X // K.rank = 4} : ℤ) = 7 := by
      unfold facetSurplus at he; omega
    exact_mod_cast this
  have heul := euler_four hX h4
  rw [hX.natCard_rank_eq_one, hf0, hf1, hf3] at heul
  have hf2 : Nat.card {K : Face X // K.rank = 3} = 18 := by push_cast at heul; omega
  have hY18' : Nat.card {K : Face Y // K.rank = 2} = 18 := hY18.trans hf2
  have hζ3 : (Nat.card {G : Face Y // G.rank = 4 ∧
      (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
      Nat.card {K : Face (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 9} : ℤ) =
        3 := by
    rw [hζ, hu, hz]; norm_num
  exact thirty_two_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_sparse hY h0 hW
    (hY7.trans hf3) hY18' (hTZ hz) (Or.inr (by exact_mod_cast hζ3)) hX hXY

/-- **Part (c).** If a full facet `F` of a centrally symmetric five-polytope `Q`
centred at `0` has signature `H₀ = (3, 3, 0, 2)`, then `f₁(Q) ≥ 70`. -/
theorem CentralAt.seventy_le_natCard_edges_of_isFullFacet_H0
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {Q : Set E}
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5)
    {F : Face Q} (hF : IsFullFacet F) (hv : vertexSurplus (F : Set E) = 3)
    (hu : charge (F : Set E) = 3) (hz : flagDefect (F : Set E) = 0)
    (he : facetSurplus (F : Set E) = 2) :
    70 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs := hFpoly.thirty_two_le_natCard_isStrictlyAntipodal_of_H0 h4 hv hu hz he
  have h19 := (H0_counts hv hu).2
  change Nat.card {K : Face Q // K.rank = 2} =
    2 * Nat.card {K : Face (F : Set E) // K.rank = 2} + _ at hedges
  omega

end KalaiD5

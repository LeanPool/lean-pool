/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareCovers
public import LeanPool.KalaiD5.LocalGeometry.SevenFacetPolarCensus
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.Recognition.SectionFacet
public import LeanPool.KalaiD5.Rigidity.FacetStress

/-!
# The full unit-stress exclusion

Let `X` be a four-polytope with signature `(v, u, z, e) = (5, 1, 1, 2)`, so that `g = 1`. There
is no
nonpyramidality hypothesis: a four-dimensional pyramid has `u = e`
(`IsPyramid.charge_eq_facetSurplus`), and here `u = 1 ≠ 2 = e`. The face numbers
`(f₀, f₁, f₂, f₃) = (10, 21, 18, 7)` of part (a) are proved in a private lemma and inline.
* `PolytopeSet.twenty_four_le_natCard_isStrictlyAntipodal_of_unitStress` (b): `X` has at least `24`
  ordered strictly antipodal pairs. The proof takes the intrinsic polar `Y` of
  `exists_polar_combEquiv_signature`, reads off `f₀(Y) = 7`, `f₁(Y) = 18` and the two square
  pyramids with a common base from `polar_census_of_facetSurplus_le_two` at `z = 1`, and
  concludes with `twenty_four_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_shared_base`.
* `CentralAt.sixty_six_le_natCard_edges_of_isFullFacet_unitStress` (c): if a full facet `F` of a
  centrally symmetric five-polytope `Q` centred at `0` has this signature, then `f₁(Q) ≥ 66`, by
  `CentralAt.natCard_edges_of_isFullFacet` with `f₁(F) = 21`.
* `CentralAt.toricG2_eq_zero_of_charge_eq_one` (d): if `f₀(Q) ≤ 20` and `f₁(Q) ≤ 65`, every facet of
  `Q` with charge one has `g = 0`. Otherwise `g > 0`, so the signature is `(5, 1, 1, 2)`
  (`signature_of_charge_eq_one_of_toricG2_pos`), `F` is a full facet by
  `CentralAt.isFullFacet_of_two_mul_ncard_extremePoints_eq`, and (c) gives `f₁(Q) ≥ 66`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **(a), the face numbers.** A four-polytope with `v = 5`, `u = 1`, `e = 2` has
`f₀ = 10`, `f₁ = 21` and `f₃ = 7`. -/
private theorem unitStress_counts (hv : vertexSurplus X = 5) (hu : charge X = 1)
    (he : facetSurplus X = 2) :
    (extremePoints ℝ X).ncard = 10 ∧ Nat.card {K : Face X // K.rank = 2} = 21 ∧
      Nat.card {K : Face X // K.rank = 4} = 7 := by
  have h1 : (extremePoints ℝ X).ncard = 10 := by
    have : ((extremePoints ℝ X).ncard : ℤ) = 10 := by unfold vertexSurplus at hv; omega
    exact_mod_cast this
  refine ⟨h1, ?_, ?_⟩
  · have : (Nat.card {K : Face X // K.rank = 2} : ℤ) = 21 := by
      unfold charge at hu
      have : ((extremePoints ℝ X).ncard : ℤ) = 10 := by exact_mod_cast h1
      omega
    exact_mod_cast this
  · have : (Nat.card {K : Face X // K.rank = 4} : ℤ) = 7 := by unfold facetSurplus at he; omega
    exact_mod_cast this

/-- **(b).** A four-polytope `X` with signature `(v, u, z, e) = (5, 1, 1, 2)` has at least
`24` ordered strictly antipodal pairs (twelve unordered pairs). -/
theorem PolytopeSet.twenty_four_le_natCard_isStrictlyAntipodal_of_unitStress
    [FiniteDimensional ℝ E] (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hv : vertexSurplus X = 5) (hu : charge X = 1) (hz : flagDefect X = 1)
    (he : facetSurplus X = 2) :
    24 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  have hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a := fun R a hp ↦ by
    have := hp.charge_eq_facetSurplus h4
    omega
  obtain ⟨hf0, hf1, hf3⟩ := unitStress_counts hv hu he
  obtain ⟨Y, hY, h0, hXY, -⟩ := hX.exists_polar_combEquiv_signature h4
  obtain ⟨hd, hY7, hY18, -, -, -, -, hSB, -⟩ :=
    hX.polar_census_of_facetSurplus_le_two h4 he.le hnp hY h0 hXY
  have hW : finrank ℝ (Module.Dual ℝ (vectorSpan ℝ X)) = 4 := by
    rw [← finrank_top ℝ, ← vectorSpan_eq_top_of_core h0, hd]
  have heul := euler_four hX h4
  rw [hX.natCard_rank_eq_one, hf0, hf1, hf3] at heul
  have hf2 : Nat.card {K : Face X // K.rank = 3} = 18 := by push_cast at heul; omega
  obtain ⟨Q₁, Q₂, C, hQ₁, hQ₂, hne, hS₁, hS₂, hC, hC4, hC₁, hC₂⟩ := hSB hz
  exact twenty_four_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_shared_base hY h0 hW
    (hY7.trans hf3) (hY18.trans hf2) hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁ hC₂ hX hXY

/-- **(c).** If a full facet `F` of a centrally symmetric five-polytope `Q` centred at `0`
has signature `(v, u, z, e) = (5, 1, 1, 2)`, then `f₁(Q) ≥ 66`. -/
theorem CentralAt.sixty_six_le_natCard_edges_of_isFullFacet_unitStress
    [FiniteDimensional ℝ E] {Q : Set E} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) (h5 : finrank ℝ E = 5) {F : Face Q} (hF : IsFullFacet F)
    (hv : vertexSurplus (F : Set E) = 5) (hu : charge (F : Set E) = 1)
    (hz : flagDefect (F : Set E) = 1) (he : facetSurplus (F : Set E) = 2) :
    66 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs :=
    hFpoly.twenty_four_le_natCard_isStrictlyAntipodal_of_unitStress h4 hv hu hz he
  have h21 := (unitStress_counts hv hu he).2.1
  change Nat.card {K : Face Q // K.rank = 2} =
    2 * Nat.card {K : Face (F : Set E) // K.rank = 2} + _ at hedges
  omega

/-- **(d), the consumer form.** Let `Q` be a centrally symmetric full-dimensional
five-polytope centred at `0` with `f₀(Q) ≤ 20` and `f₁(Q) ≤ 65`. Every facet `F` of `Q` with charge
one has `g(F) = 0`; in particular no facet has signature `(5, 1, 1, 2, 1)`. -/
theorem CentralAt.toricG2_eq_zero_of_charge_eq_one [FiniteDimensional ℝ E] {Q : Set E}
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ Q).ncard ≤ 20) (h66 : Nat.card {K : Face Q // K.rank = 2} < 66)
    {F : Face Q} (hF : F.rank = 5) (hu : charge (F : Set E) = 1) :
    toricG2 (F : Set E) = 0 := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (k := 4) hF
  have hd : finrank ℝ (vectorSpan ℝ Q) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFQ := F.coe_ne_of_rank_eq_finrank (hF.trans hd.symm) (by omega)
  have h2F : 2 * (extremePoints ℝ (F : Set E)).ncard ≤ (extremePoints ℝ Q).ncard :=
    hc.two_mul_ncard_extremePoints_le_of_isFaceOf hQ F.isFaceOf hFQ
  have hg0 := hFpoly.toricG2_nonneg (by omega)
  by_contra hg
  have hv5 : vertexSurplus (F : Set E) ≤ 5 := by unfold vertexSurplus; omega
  obtain ⟨hv, hz, he, -⟩ := hFpoly.signature_of_charge_eq_one_of_toricG2_pos h4 hv5 hu
    (lt_of_le_of_ne hg0 (Ne.symm hg))
  have hf0 := (unitStress_counts hv hu he).1
  have hfullF : IsFullFacet F :=
    hc.isFullFacet_of_two_mul_ncard_extremePoints_eq hQ hfull (hF.trans h5.symm) (by omega)
  have := hc.sixty_six_le_natCard_edges_of_isFullFacet_unitStress hQ hfull h5 hfullF hv hu hz he
  omega

end KalaiD5

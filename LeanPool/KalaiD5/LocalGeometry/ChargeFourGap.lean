/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Counting.LocalPolar
public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.LocalGeometry.EightFacetPackingGap
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.LocalGeometry.SquarePyramidApex

/-!
# The charge-four stress gap

A polytope `X` of dimension `4` with at most eight vertices and charge `u = 4` has `g ≤ 1`; in
particular no four-polytope has signature `(v, u, z, e, g) = (3, 4, 4, 3, 2)`.

* `PolytopeSet.not_signature_three_four_four_three_two` (Step 5): the packing bound
  (`disjointFacetPairs_add_le_max`) is an equality in its charge form, so all eight vertices have
  label `(1, 1)` (`ncard_label_of_packing_charge_eq`). In the intrinsic polar `Y`
  (`exists_polar_vertexFacets`) the eight facets `Φ w` are square pyramids; the ridge sums
  (`finsum_ncard_extremePoints_ridges`, `finsum_natCard_rank_three_ridges`) and
  `toricG2_eq_of_finrank_eq_four` give `Y` the signature `(3, 4, 4, 3, 2)`, so all labels of `Y`
  are `(1, 1)` as well, against `not_squarePyramid_facets_and_figures` (QA3).
* `PolytopeSet.toricG2_le_one_of_charge_eq_four`: if `g ≥ 2`, Step 1 (the local bounds lemma (b),
  (d))
  gives `v = 3` and `g = 2`; Step 2 (`toricG2_eq_of_finrank_eq_four`, the charge packing bound and
  `z ≤ 3 u`) gives `z = 3 e - 5` with `3 ≤ e ≤ 5`. The case `e = 5` has a polar of charge `2` and
  `z = 4` (`exists_polar_signature`, `flagDefect_le_three_or_of_charge_eq_two`), `e = 4` is
  `not_signature_three_four_seven_four_two`, and `e = 3` is Step 5.

The only hypotheses are `PolytopeSet X` and `finrank ℝ (vectorSpan ℝ X) = 4`; the second result
also assumes the vertex cap and the charge, both counts of actual faces.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **Step 5 of the charge four gap corollary, the labels**: a polytope of dimension `4` with
signature
`(v, u, z, e, g) = (3, 4, 4, 3, 2)` has every vertex of label `(1, 1)`. The packing bound
`D + 2 g + 2 max(u, z) ≤ e (e + 1)` forces `D = 0` and equality in its charge form, so `2 z = 8`
vertices have label `(1, 1)` (`ncard_label_of_packing_charge_eq`), and there are `v + 5 = 8`
vertices. -/
private theorem labels_of_signature_three_four_four_three_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 3) (hu : charge X = 4)
    (hz : flagDefect X = 4) (he : facetSurplus X = 3) (hg : toricG2 X = 2) :
    ∀ w ∈ extremePoints ℝ X, degreeExcess X w = 1 ∧ facetExcess X w = 1 := by
  have hmax := hX.disjointFacetPairs_add_le_max h4
  rw [hu, hz, he, hg, max_self] at hmax
  have heq : (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * charge X =
      facetSurplus X * (facetSurplus X + 1) := by
    have h0 : (0 : ℤ) ≤ disjointFacetPairs X := Int.natCast_nonneg _
    rw [hu, he, hg]
    omega
  have hS := (hX.ncard_label_of_packing_charge_eq h4 heq).1
  rw [hz] at hS
  have hV : (extremePoints ℝ X).ncard = 8 := by
    unfold vertexSurplus at hv
    omega
  have hsub : {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)} ⊆
      extremePoints ℝ X := fun w hw ↦ hw.1
  have hSV := Set.eq_of_subset_of_ncard_le hsub (by omega) hX.extremePoints_finite
  intro w hw
  rw [← hSV] at hw
  simpa only [Prod.mk.injEq] using hw.2

/-- **The charge four gap corollary, Step 5**: no polytope of dimension `4` has signature
`(v, u, z, e, g) = (3, 4, 4, 3, 2)`. All its vertices have label `(1, 1)`, so in the intrinsic
polar `Y` (`exists_polar_vertexFacets`) the eight facets `Φ w` are square pyramids (`5` vertices,
`5` facets). The ridge sums of `Y` (`finsum_ncard_extremePoints_ridges`,
`finsum_natCard_rank_three_ridges`) then give `Y` the signature `(3, 4, 4, 3, 2)`, so all vertices
of `Y` have label `(1, 1)` too, contradicting `not_squarePyramid_facets_and_figures` (QA3). -/
theorem not_signature_three_four_four_three_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ¬ (vertexSurplus X = 3 ∧ charge X = 4 ∧ flagDefect X = 4 ∧ facetSurplus X = 3 ∧
      toricG2 X = 2) := by
  classical
  rintro ⟨hv, hu, hz, he, hg⟩
  have hlab := labels_of_signature_three_four_four_three_two hX h4 hv hu hz he hg
  obtain ⟨Y, Φ, hY, hYd, hY8, hsurj, hinj, hfac, -⟩ := hX.exists_polar_vertexFacets h4
  -- every facet of `Y` is a square pyramid
  have hsq : ∀ G : Face Y, G.rank = 4 →
      (extremePoints ℝ (G : Set (Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
        Nat.card {K : Face (G : Set (Dual ℝ (vectorSpan ℝ X))) // K.rank = 3} = 5 := by
    intro G hG
    obtain ⟨w, hw, rfl⟩ := hsurj G hG
    obtain ⟨-, h0, -, h3⟩ := hfac w hw
    obtain ⟨hα, hβ⟩ := hlab w hw
    constructor <;> omega
  -- `Y` has eight vertices and eight facets
  have hvY : vertexSurplus Y = 3 := by
    unfold facetSurplus at he
    rw [vertexSurplus, hY8]
    omega
  have hf3 : Nat.card {H : Face Y // H.rank = 4} = 8 := by
    have himg : {H : Face Y | H.rank = 4} = Φ '' extremePoints ℝ X := by
      ext H
      refine ⟨fun hH ↦ ?_, ?_⟩
      · obtain ⟨w, hw, rfl⟩ := hsurj H hH
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact (hfac w hw).1
    have hV : (extremePoints ℝ X).ncard = 8 := by
      unfold vertexSurplus at hv
      omega
    change Nat.card ↥{H : Face Y | H.rank = 4} = 8
    rw [Nat.card_coe_set_eq, himg, Set.InjOn.ncard_image hinj, hV]
  have heY : facetSurplus Y = 3 := by
    rw [facetSurplus, hf3]
    norm_num
  -- the ridge sums of `Y`: each of its eight facets contributes `1`
  have := hY.finite_face
  have := Fintype.ofFinite {H : Face Y // H.rank = 4}
  have hsum : ∀ c : {H : Face Y // H.rank = 4} → ℤ, (∀ H, c H = 1) → ∑ᶠ H, c H = 8 := by
    intro c hc
    rw [finsum_congr hc, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hf3]
    norm_num
  have h0 := hY.finsum_ncard_extremePoints_ridges hYd
  rw [hsum _ fun H ↦ by have := (hsq H.val H.property).1; omega] at h0
  have h2 := hY.finsum_natCard_rank_three_ridges hYd
  rw [hsum _ fun H ↦ by have := (hsq H.val H.property).2; omega] at h2
  have hgY := hY.toricG2_eq_of_finrank_eq_four hYd
  rw [hvY, heY] at h0 h2 hgY
  have huY : charge Y = 4 := by omega
  have hzY : flagDefect Y = 4 := by omega
  have hgY' : toricG2 Y = 2 := by omega
  exact hY.not_squarePyramid_facets_and_figures hYd
    ⟨hsq, labels_of_signature_three_four_four_three_two hY hYd hvY huY hzY heY hgY'⟩

/-- **The charge four gap corollary**: a polytope `X` of dimension `4` with at most eight vertices
and
charge `u = 4` has `g ≤ 1`. If `g ≥ 2`, then `v = 3` and `g = 2` (Step 1, the local bounds lemma (b)
and (d)), and `z = 3 e - 5` with `3 ≤ e ≤ 5` (Step 2, the charge
packing bound and `z ≤ 3 u`). At `e = 5` the intrinsic polar has `(u, z) = (2, 4)`, against
the charge two gap lemma (Step 3); `e = 4` is `not_signature_three_four_seven_four_two` (Step 4) and
`e = 3` is `not_signature_three_four_four_three_two` (Step 5). -/
theorem toricG2_le_one_of_charge_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    (hu : charge X = 4) : toricG2 X ≤ 1 := by
  by_contra hg
  push Not at hg
  -- Step 1: `v = 3` and `g = 2`
  have hv0 := hX.vertexSurplus_nonneg h4
  have hv3 : vertexSurplus X ≤ 3 := by
    unfold vertexSurplus
    omega
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hd := hX.two_mul_toricG2_le_of_finrank_eq_four h4
  rw [hu] at hb
  have hv : vertexSurplus X = 3 := by
    rcases (show vertexSurplus X = 0 ∨ vertexSurplus X = 1 ∨ vertexSurplus X = 2 ∨
        vertexSurplus X = 3 by omega) with h | h | h | h <;>
      rw [h] at hb hd <;> omega
  rw [hv] at hb
  have hg2 : toricG2 X = 2 := by omega
  -- Step 2: `z = 3 e - 5` and `3 ≤ e ≤ 5`
  have hgz := hX.toricG2_eq_of_finrank_eq_four h4
  rw [hv, hu, hg2] at hgz
  have hpack := hX.disjointFacetPairs_add_le_charge h4
  rw [hu, hg2] at hpack
  have hD : (0 : ℤ) ≤ disjointFacetPairs X := Int.natCast_nonneg _
  have he0 := hX.facetSurplus_nonneg h4
  have he3 : 3 ≤ facetSurplus X := by nlinarith
  have hz3 := hX.flagDefect_le_three_mul_charge h4
  rw [hu] at hz3
  rcases (show facetSurplus X = 3 ∨ facetSurplus X = 4 ∨ facetSurplus X = 5 by omega) with
    he | he | he
  · -- Step 5
    exact hX.not_signature_three_four_four_three_two h4 ⟨hv, hu, by omega, he, hg2⟩
  · -- Step 4
    exact hX.not_signature_three_four_seven_four_two h4 ⟨hv, hu, by omega, he, hg2⟩
  · -- Step 3: the intrinsic polar has charge `2` and `z = 4`
    obtain ⟨Y, hY, hYd, -, -, -, huY, hzY, -⟩ := hX.exists_polar_signature h4
    rw [hu, hv, he] at huY
    rw [hv, he] at hzY
    rcases hY.flagDefect_le_three_or_of_charge_eq_two hYd (by omega) with h | ⟨h, -⟩ <;> omega

end PolytopeSet

end KalaiD5

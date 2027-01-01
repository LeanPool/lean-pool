/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.LocalGeometry.ChargeFourGap
public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.LocalGeometry.SmallFacetEdges
public import LeanPool.KalaiD5.LocalGeometry.TetrahedralIncidence

/-!
# The twenty-edge floor: a sparse four-polytope

The matching bound and the ambient clause `r = 8` are treated elsewhere.

Hypotheses (SP): `X` is a polytope of dimension `4` with eight vertices, at most twenty edges
(faces of rank `2`) and every facet with at most five vertices. With `u = charge X`,
`g = toricG2 X`, `z = flagDefect X`, `e = facetSurplus X`, and `#T`, `#S`, `#Z` the numbers of
tetrahedral, square-pyramidal and bipyramidal facets:
* `signature_of_sparse` (a): `f₁ = 20`, `u = 4`, `g = 0` and `z = 3 e - 7`;
* `eight_le_natCard_facets_of_sparse`, `natCard_facets_le_ten_of_sparse` (b): `8 ≤ f₃ ≤ 10`;
* `natCard_facetKinds_of_sparse` (c): `#S = 4`, `#Z = 5 - e` and `#T = 2 e - 4`.

All comparisons are in `ℤ`. Part (a) is `vertexSurplus_add_one_le_charge_of_le_nine`,
`toricG2_le_one_of_charge_eq_four`, the weight identity `natCard_tetrahedra_add_two_mul_bipyramids`
and the edge floor `twenty_two_le_natCard_edges_of_le_three`. Part (b) is the packing bound
`disjointFacetPairs_add_le_charge` and the difference moment
`finsum_natCard_rank_three_sub_ncard_ridges`. Part (c) counts the facets by kind (the facet
`R` has `θ(R) = f₂(R) - f₀(R)` equal to the indicator of kind `Z`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

variable {X : Set E}

/-- A facet (face of rank `4`) of a four-polytope is a nonempty polytope of dimension `3`. -/
private theorem finrank_facet_eq_three (hX : PolytopeSet X)
    {R : Face X} (hR : R.rank = 4) :
    PolytopeSet (R : Set E) ∧ (R : Set E).Nonempty ∧
      finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 := by
  have hne : (R : Set E).Nonempty := by
    refine Set.ne_empty_iff_nonempty.1 fun h ↦ ?_
    have := (Face.rank_eq_zero_iff R).2 h
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one R hne
  exact ⟨R.isFaceOf.polytopeSet hX, hne, by omega⟩

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hn8 : (V X).ncard = 8) (h20 : Nat.card {K : Face X // K.rank = 2} ≤ 20)
  (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)

include hX h4 hn8 h20 hcap

/-- A four-polytope with eight vertices, at most twenty edges
and facets of at most five vertices has `f₁ = 20`, `u = 4`, `g = 0` and `z = 3 e - 7`. By
`vertexSurplus_add_one_le_charge_of_le_nine`, `u ≥ 4`, so `f₁ = 20`; `g ≤ 1`
(`toricG2_le_one_of_charge_eq_four`); `#T + 2 #Z = 6 - 3 g`, and `g = 1` would give
`1 ≤ #T + 2 #Z ≤ 3`, hence `f₁ ≥ 22` (`twenty_two_le_natCard_edges_of_le_three`). -/
theorem signature_of_sparse :
    Nat.card {K : Face X // K.rank = 2} = 20 ∧ charge X = 4 ∧ toricG2 X = 0 ∧
      flagDefect X = 3 * facetSurplus X - 7 := by
  have hv : vertexSurplus X = 3 := by simp [vertexSurplus, hn8]
  have hch : charge X = (Nat.card {K : Face X // K.rank = 2} : ℤ) - 16 := by
    change _ - 2 * ((V X).ncard : ℤ) = _
    rw [hn8]
    norm_num
  have hu := hX.vertexSurplus_add_one_le_charge_of_le_nine h4 hcap (by omega) (by omega)
  have hu4 : charge X = 4 := by omega
  have hg1 := hX.toricG2_le_one_of_charge_eq_four h4 hn8.le hu4
  have hg0 := hX.toricG2_nonneg (by omega : 3 ≤ finrank ℝ (vectorSpan ℝ X))
  have ha := hX.natCard_tetrahedra_add_two_mul_bipyramids h4 hcap
  have hg : toricG2 X = 0 := by
    by_contra hne
    have hg1' : toricG2 X = 1 := by omega
    rw [hv, hu4, hg1'] at ha
    have h13 := hX.twenty_two_le_natCard_edges_of_le_three h4 hcap (by
      refine ⟨?_, ?_⟩ <;> omega) hn8
    omega
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  refine ⟨by omega, hu4, hg, ?_⟩
  omega

omit hn8 h20 hcap in
/-- The packing bound `g + u = 4 ≤ C(e + 1, 2)` gives `3 ≤ e` for `u = 4`, `g = 0`. -/
private theorem three_le_facetSurplus_of_sparse (h : charge X = 4) (hg : toricG2 X = 0) :
    3 ≤ facetSurplus X := by
  have hp := hX.disjointFacetPairs_add_le_charge h4
  have hD : (0 : ℤ) ≤ disjointFacetPairs X := Int.natCast_nonneg _
  have he := hX.facetSurplus_nonneg h4
  rw [h, hg] at hp
  by_contra hlt
  nlinarith

omit h20 in
/-- The difference moment is nonnegative under (cap): `e ≤ 5` for `u = 4`, `g = 0`. -/
private theorem facetSurplus_le_five_of_sparse (h : charge X = 4) (hg : toricG2 X = 0) :
    facetSurplus X ≤ 5 := by
  have hs := hX.finsum_natCard_rank_three_sub_ncard_ridges h4
  have hnn : 0 ≤ ∑ᶠ S : {S : Face X // S.rank = 4},
      ((Nat.card {K : Face (S : Set E) // K.rank = 3} : ℤ) - (V (S : Set E)).ncard) := by
    refine finsum_nonneg fun S ↦ ?_
    obtain ⟨hP, -, h3⟩ := finrank_facet_eq_three hX S.property
    have := hP.ncard_le_natCard_rank_three_of_ncard_le_five h3 (hcap S S.property)
    omega
  have hv : vertexSurplus X = 3 := by simp [vertexSurplus, hn8]
  rw [hs, h, hg, hv] at hnn
  omega

/-- **Lower bound**: `8 ≤ f₃`, by the packing bound
`g + u = 4 ≤ C(e + 1, 2)`. -/
theorem eight_le_natCard_facets_of_sparse : 8 ≤ Nat.card {G : Face X // G.rank = 4} := by
  obtain ⟨-, hu, hg, -⟩ := signature_of_sparse hX h4 hn8 h20 hcap
  have := three_le_facetSurplus_of_sparse hX h4 hu hg
  unfold facetSurplus at this
  omega

/-- **Upper bound**: `f₃ ≤ 10`, by the difference moment
`∑_S θ(S) = 5 - e` with `θ(S) ≥ 0` for each facet `S` (a polytope with at most five vertices). -/
theorem natCard_facets_le_ten_of_sparse : Nat.card {G : Face X // G.rank = 4} ≤ 10 := by
  obtain ⟨-, hu, hg, -⟩ := signature_of_sparse hX h4 hn8 h20 hcap
  have := facetSurplus_le_five_of_sparse hX h4 hn8 hcap hu hg
  unfold facetSurplus at this
  omega

omit h4 hn8 h20 in
/-- A facet of a sparse four-polytope is of exactly one of the kinds `T`, `S`, `Z`, and
`θ(R) = f₂(R) - f₀(R)` is the indicator of kind `Z`. A tetrahedron has `C(4, 3) = 4` faces of rank
`3` (`natCard_rank_eq_choose`); a facet with five vertices has `(f₁, f₂) = (8, 5)` or `(9, 6)`
(`five_vertex_counts`). -/
private theorem kind_indicators {R : Face X} (hR : R.rank = 4) :
    ((if (V (R : Set E)).ncard = 4 then 1 else 0 : ℤ) +
        (if (V (R : Set E)).ncard = 5 ∧ Nat.card {K : Face (R : Set E) // K.rank = 2} = 8
          then 1 else 0) +
        (if (V (R : Set E)).ncard = 5 ∧ Nat.card {K : Face (R : Set E) // K.rank = 2} = 9
          then 1 else 0) = 1) ∧
      ((Nat.card {K : Face (R : Set E) // K.rank = 3} : ℤ) - (V (R : Set E)).ncard =
        (if (V (R : Set E)).ncard = 5 ∧ Nat.card {K : Face (R : Set E) // K.rank = 2} = 9
          then 1 else 0)) := by
  obtain ⟨hP, hne, h3⟩ := finrank_facet_eq_three hX hR
  have hlow := hP.finrank_vectorSpan_add_one_le_ncard hne
  have hup := hcap R hR
  rw [h3] at hlow
  by_cases h4' : (V (R : Set E)).ncard = 4
  · have h := hP.natCard_rank_eq_choose (by omega : (V (R : Set E)).ncard =
      finrank ℝ (vectorSpan ℝ (R : Set E)) + 1) 3
    rw [h3] at h
    norm_num [Nat.choose] at h
    simp [h4', h]
  · have h5 : (V (R : Set E)).ncard = 5 := by omega
    obtain ⟨hf, -, -⟩ := five_vertex_counts hP h3 h5
    rcases hf with ⟨h2, h3'⟩ | ⟨h2, h3'⟩ <;> simp [h5, h2, h3']

omit hX h4 hn8 h20 hcap in
/-- Counting the facets satisfying `p` as the indicator sum over the facets. -/
private theorem natCard_facets_and_eq_sum (p : Face X → Prop) [DecidablePred p]
    [Fintype {R : Face X // R.rank = 4}] :
    (Nat.card {G : Face X // G.rank = 4 ∧ p G} : ℤ) =
      ∑ R : {R : Face X // R.rank = 4}, if p R then (1 : ℤ) else 0 := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun G : Face X ↦ G.rank = 4) p),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

/-- The facets of a sparse four-polytope are `4` square
pyramids, `5 - e` bipyramids and `2 e - 4` tetrahedra. The kinds partition the `e + 5` facets, the
difference moment `∑_S θ(S) = 5 - e` counts the bipyramids, and `#T + 2 #Z = 6` by (a). -/
theorem natCard_facetKinds_of_sparse :
    (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} : ℤ) = 4 ∧
      (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} : ℤ) = 5 - facetSurplus X ∧
      (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} : ℤ) =
        2 * facetSurplus X - 4 := by
  classical
  obtain ⟨-, hu, hg, -⟩ := signature_of_sparse hX h4 hn8 h20 hcap
  have hfin := hX.finite_face
  have := Fintype.ofFinite {R : Face X // R.rank = 4}
  have hv : vertexSurplus X = 3 := by simp [vertexSurplus, hn8]
  have hT := natCard_facets_and_eq_sum (X := X) fun G ↦ (V (G : Set E)).ncard = 4
  have hS := natCard_facets_and_eq_sum (X := X) fun G ↦ (V (G : Set E)).ncard = 5 ∧
    Nat.card {K : Face (G : Set E) // K.rank = 2} = 8
  have hZ := natCard_facets_and_eq_sum (X := X) fun G ↦ (V (G : Set E)).ncard = 5 ∧
    Nat.card {K : Face (G : Set E) // K.rank = 2} = 9
  have hmom := hX.finsum_natCard_rank_three_sub_ncard_ridges h4
  have hT' := hX.natCard_tetrahedra_add_two_mul_bipyramids h4 hcap
  rw [finsum_eq_sum_of_fintype] at hmom
  have hsum : ∑ R : {R : Face X // R.rank = 4},
        ((Nat.card {K : Face (R : Set E) // K.rank = 3} : ℤ) - (V (R : Set E)).ncard) =
      ∑ R : {R : Face X // R.rank = 4}, if (V (R : Set E)).ncard = 5 ∧
        Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun R _ ↦ (kind_indicators hX hcap R.property).2
  have hone : ∑ R : {R : Face X // R.rank = 4}, ((if (V (R : Set E)).ncard = 4 then 1 else 0 : ℤ) +
        (if (V (R : Set E)).ncard = 5 ∧ Nat.card {K : Face (R : Set E) // K.rank = 2} = 8
          then 1 else 0) +
        (if (V (R : Set E)).ncard = 5 ∧ Nat.card {K : Face (R : Set E) // K.rank = 2} = 9
          then 1 else 0)) = Fintype.card {R : Face X // R.rank = 4} := by
    rw [Fintype.card, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun R _ ↦ by simpa using (kind_indicators hX hcap R.property).1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hT, ← hS, ← hZ] at hone
  have hcard : ((Fintype.card {R : Face X // R.rank = 4} : ℕ) : ℤ) = facetSurplus X + 5 := by
    rw [facetSurplus, ← Nat.card_eq_fintype_card]
    ring
  rw [hsum, ← hZ, hu, hg, hv] at hmom
  rw [hu, hg, hv] at hT'
  omega

end PolytopeSet

end KalaiD5

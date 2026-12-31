/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.TetrahedralIncidence
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# Small facets and edge counts

`V(S)` is `extremePoints ℝ S`; `u = charge X`, `v = vertexSurplus X`, `g = toricG2 X`. Let `X` be a
`4`-polytope. Under `hcap` (every facet has at most five vertices), `#T` is the number of facets
with four vertices (tetrahedra) and `#Z` the number of facets with five vertices and nine edges
(bipyramids).
* `natCard_tetrahedra_add_two_mul_bipyramids` (a): `#T + 2 #Z = 5 + 4 u - 5 v - 3 g` in `ℤ`. Each
  facet `R` has the weight `1 - 3 a_R + 2 b_R` equal to `[R is T] + 2 [R is Z]`
  (`weight_eq`), and the weights sum by the ridge moments.
* `vertexSurplus_add_one_le_charge_of_le_nine` (b): with `7 ≤ f₀ ≤ 9`, `v + 1 ≤ u`, i.e.
  `f₁ ≥ 3 f₀ - 4`.
* `ncard_extremePoints_facet_le_five_of_seven` and `three_le_charge_of_seven` (d): a seven-vertex
  four-polytope that is not a pyramid has facets with at most five vertices and `u ≥ 3`.
Part (c) holds in every dimension and is `exists_isPyramid_of_ncard_add_one`
(`KalaiD5.Geometry.FewFacets`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

variable {X : Set E}

/-! ### Part (a): the weight of a facet -/

/-- The weight `1 - 3 a_R + 2 b_R` of a facet `R` of a four-polytope all of whose facets have at
most five vertices is `[R is T] + 2 [R is Z]`. A tetrahedron
has `C(4, 3) = 4` faces of rank `3` (`natCard_rank_eq_choose`); a facet with five vertices has
`(f₁, f₂) = (8, 5)` or `(9, 6)` (`five_vertex_counts`). -/
private theorem weight_eq (hX : PolytopeSet X)
    (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5) {R : Face X} (hR : R.rank = 4) :
    (1 : ℤ) - 3 * (((V (R : Set E)).ncard : ℤ) - 4) +
        2 * ((Nat.card {K : Face (R : Set E) // K.rank = 3} : ℤ) - 4) =
      (if (V (R : Set E)).ncard = 4 then 1 else 0) +
        2 * (if (V (R : Set E)).ncard = 5 ∧
          Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 then 1 else 0) := by
  have hP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hne : (R : Set E).Nonempty := by
    refine Set.ne_empty_iff_nonempty.1 fun h ↦ ?_
    have := (Face.rank_eq_zero_iff R).2 h
    omega
  have h3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one R hne
    omega
  have hlow := hP.finrank_vectorSpan_add_one_le_ncard hne
  have hup := hcap R hR
  rw [h3] at hlow
  by_cases h4 : (V (R : Set E)).ncard = 4
  · have h := hP.natCard_rank_eq_choose (by omega : (V (R : Set E)).ncard =
      finrank ℝ (vectorSpan ℝ (R : Set E)) + 1) 3
    rw [h3] at h
    norm_num [Nat.choose] at h
    simp [h4, h]
  · have h5 : (V (R : Set E)).ncard = 5 := by omega
    obtain ⟨hf, -, -⟩ := five_vertex_counts hP h3 h5
    rcases hf with ⟨h2, h3'⟩ | ⟨h2, h3'⟩
    · simp [h5, h2, h3']
    · simp [h5, h2, h3']

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)

include hX h4 hcap

omit h4 in
/-- Counting the facets by kind: the facets with four vertices, and those with five vertices and
nine edges, as the indicator sum of the weights. -/
private theorem natCard_tetrahedra_add_two_mul_eq_finsum :
    ((Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} : ℤ) +
        2 * Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9}) =
      ∑ᶠ R : {R : Face X // R.rank = 4}, ((1 : ℤ) - 3 * (((V ((R : Face X) : Set
        E)).ncard : ℤ) - 4) +
        2 * ((Nat.card {K : Face ((R : Face X) : Set E) // K.rank = 3} : ℤ) - 4)) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {R : Face X // R.rank = 4}
  have hT : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} =
      ∑ R : {R : Face X // R.rank = 4}, if (V ((R : Face X) : Set E)).ncard = 4 then 1 else 0 := by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun G : Face X ↦ G.rank = 4) (fun G ↦ (V (G : Set E)).ncard = 4)),
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hZ : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} =
      ∑ R : {R : Face X // R.rank = 4}, if (V ((R : Face X) : Set E)).ncard = 5 ∧
          Nat.card {K : Face ((R : Face X) : Set E) // K.rank = 2} = 9 then 1 else 0 := by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun G : Face X ↦ G.rank = 4) (fun G ↦ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9)),
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [hT, hZ, finsum_eq_sum_of_fintype]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun R _ ↦ (weight_eq hX hcap R.property).symm

/-- For a four-polytope all of whose facets have at most five
vertices, `#T + 2 #Z = 5 + 4 u - 5 v - 3 g` in `ℤ`, with `u = charge X`, `v = vertexSurplus X`,
`g = toricG2 X`. Summing the weights `1 - 3 a_R + 2 b_R` over the `e + 5` facets uses the ridge
moments `finsum_ncard_extremePoints_ridges` and `finsum_natCard_rank_three_ridges`, and
`toricG2_eq_of_finrank_eq_four`. -/
theorem natCard_tetrahedra_add_two_mul_bipyramids :
    ((Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} : ℤ) +
        2 * Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9}) =
      5 + 4 * charge X - 5 * vertexSurplus X - 3 * toricG2 X := by
  have := hX.finite_face
  rw [natCard_tetrahedra_add_two_mul_eq_finsum hX hcap]
  have hA := finsum_ncard_extremePoints_ridges hX h4
  have hB := finsum_natCard_rank_three_ridges hX h4
  have hg := toricG2_eq_of_finrank_eq_four hX h4
  have := Fintype.ofFinite {R : Face X // R.rank = 4}
  rw [finsum_eq_sum_of_fintype] at hA hB ⊢
  have hcard : ((Fintype.card {R : Face X // R.rank = 4} : ℕ) : ℤ) = facetSurplus X + 5 := by
    rw [facetSurplus, ← Nat.card_eq_fintype_card]
    ring
  have hsum : ∀ (f g : {R : Face X // R.rank = 4} → ℤ),
      ∑ R, ((1 : ℤ) - 3 * f R + 2 * g R) =
        Fintype.card {R : Face X // R.rank = 4} - 3 * ∑ R, f R + 2 * ∑ R, g R := fun f g ↦ by
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum, hcard, hA, hB, hg]
  ring

/-! ### Part (b): `u ≥ v + 1` with seven to nine vertices -/

/-- For a four-polytope all of whose facets have at most five
vertices and with `7 ≤ f₀ ≤ 9`, `v + 1 ≤ u`, that is `f₁ ≥ 3 f₀ - 4`. By (a), `g ≥ 0`
(`toricG2_nonneg`) and `4 g ≤ 2 u + v² - 3 v` (`four_mul_toricG2_le_of_finrank_eq_four`), `u ≤ v`
would force `1 ≤ #T + 2 #Z ≤ 3`; then `#T = 3`, `#Z = 0` and `f₀ = 7` with `f₁ ≥ 19`
(`natCard_tetrahedra_eq_three_of_le_three`, `nineteen_le_natCard_edges_of_le_three`), against
`f₁ = u + 14 ≤ 16`. -/
theorem vertexSurplus_add_one_le_charge_of_le_nine (h7 : 7 ≤ (V X).ncard)
    (h9 : (V X).ncard ≤ 9) : vertexSurplus X + 1 ≤ charge X := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have ha := natCard_tetrahedra_add_two_mul_bipyramids hX h4 hcap
  have hg0 := toricG2_nonneg hX (by omega : 3 ≤ finrank ℝ (vectorSpan ℝ X))
  have hb := four_mul_toricG2_le_of_finrank_eq_four hX h4
  have hv : vertexSurplus X = ((V X).ncard : ℤ) - 5 := rfl
  have hch : charge X = (Nat.card {K : Face X // K.rank = 2} : ℤ) - 2 * (V X).ncard := rfl
  have h13 : 1 ≤ Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} +
        2 * Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} ∧
      Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} +
        2 * Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} ≤ 3 := by
    rcases (by omega : (V X).ncard = 7 ∨ (V X).ncard = 8 ∨ (V X).ncard = 9) with hn | hn | hn <;>
      · rw [hv, hn] at hb hlt
        rw [hv, hn] at ha
        norm_num at hb hlt ha
        omega
  obtain ⟨hT, hZ⟩ := natCard_tetrahedra_eq_three_of_le_three hX h4 hcap h13
  rw [hT, hZ] at ha
  have hn7 : (V X).ncard = 7 := by
    rcases (by omega : (V X).ncard = 7 ∨ (V X).ncard = 8 ∨ (V X).ncard = 9) with hn | hn | hn
    · exact hn
    all_goals
      · rw [hv, hn] at hb hlt ha
        norm_num at hb hlt ha
        omega
  have h19 := nineteen_le_natCard_edges_of_le_three hX h4 hcap h13 hn7
  rw [hv, hn7] at hlt
  rw [hch, hn7] at hlt
  omega

/-! ### Part (d): seven vertices and no pyramid -/

end PolytopeSet

namespace PolytopeSet

variable {X : Set E} (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (h7 : (V X).ncard = 7) (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a)

include hX h4 h7 hnp

/-- **First clause**: a seven-vertex four-polytope that is not a
pyramid has facets with at most five vertices. A facet `G` is a proper face, so `V(G) ⊊ V(X)`
(`Face.extremePoints_ssubset_of_lt`) and `f₀(G) ≤ 6`; and `f₀(G) = 6` makes `X` a pyramid by
`exists_isPyramid_of_ncard_add_one`. -/
theorem ncard_extremePoints_facet_le_five_of_seven {G : Face X} (hG : G.rank = 4) :
    (V (G : Set E)).ncard ≤ 5 := by
  by_contra hgt
  replace hgt := not_le.1 hgt
  have hne : X.Nonempty := Set.nonempty_of_ncard_ne_zero (s := V X) (by omega) |>.mono
    extremePoints_subset
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hle : G ≤ top := G.isFaceOf.isExtreme.subset
  have hlt : G < top := by
    refine hle.lt_of_ne fun h ↦ ?_
    have h1 : top.rank = finrank ℝ (vectorSpan ℝ X) + 1 :=
      Face.rank_eq_finrank_vectorSpan_add_one top hne
    rw [← h] at h1
    omega
  have hss := Face.extremePoints_ssubset_of_lt hX hlt
  have hcard : (V (G : Set E)).ncard < (V X).ncard :=
    Set.ncard_lt_ncard hss hX.extremePoints_finite
  obtain ⟨a, -, -, R, hR⟩ := hX.exists_isPyramid_of_ncard_add_one (G := G) (by omega) (by omega)
  exact hnp R a hR

/-- **Second clause**: a seven-vertex four-polytope that is not a
pyramid has `u ≥ 3`: its facets have at most five vertices, and (b) gives `u ≥ v + 1 = 3`. -/
theorem three_le_charge_of_seven : 3 ≤ charge X := by
  have hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5 := fun G hG ↦
    hX.ncard_extremePoints_facet_le_five_of_seven h4 h7 hnp hG
  have := hX.vertexSurplus_add_one_le_charge_of_le_nine h4 hcap h7.ge (by omega)
  have hv : vertexSurplus X = 2 := by simp [vertexSurplus, h7]
  omega

end PolytopeSet

end KalaiD5

/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorCounts
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# A simplicial facet with two exterior vertices

Let `X` be a polytope of dimension `4`, `R` a simplicial facet of `X` (every face of rank `3` of
the three-polytope `R` has three extreme points) with `r = f_0(R)` vertices, and `x ≠ y` the only
vertices of `X` outside `R`. With `u` the charge, `g` the toric `g₂`:
* (a) `ncard_extremePoints_le_five_of_simplicial_two_exterior`: every facet `G ≠ R` has at most
  five vertices (`G ∩ R` is a proper face of `R`, so a triangle or smaller);
* (b) `two_mul_sub_three_le_natCard_facets_of_simplicial`: `f_3(X) ≥ 2 r - 3`, from
  `natCard_facets_two_exterior` and `f_2(R) = 2 r - 4`;
* (c) `four_mul_sub_fifteen_add_toricG2_le_two_mul_charge`: `4 r - 15 + g ≤ 2 u`, from the
  difference moment `finsum_natCard_rank_three_sub_ncard_ridges`, whose summand is `r - 4` at `R`
  and nonnegative at every other facet by (a);
* (d) `five_le_charge_of_simplicial_six`: if `r = 6` then `u ≥ 5`, from (c) and `toricG2_nonneg`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- A face of rank `4` has a vector span of dimension `3`. -/
private theorem finrank_vectorSpan_of_rank_eq_four (F : Face X) (hF : F.rank = 4) :
    finrank ℝ (vectorSpan ℝ (F : Set E)) = 3 := by
  have hne : (F : Set E).Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by simp [(Face.rank_eq_zero_iff F).2 h0] at hF
  have := Face.rank_eq_finrank_vectorSpan_add_one F hne
  omega

/-- The vertices of a face `G` of `X` are the vertices of `X` in `G`. -/
private theorem extremePoints_face_eq (G : Face X) :
    extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
  G.isFaceOf.extremePoints_eq

/-- Step 0: `f_0(X) = f_0(R) + 2`, as `V(X) = V(R) ⊔ {x, y}`. -/
private theorem ncard_extremePoints_eq_of_two_exterior (hX : PolytopeSet X) {R : Face X}
    {x y : E} (hxy : x ≠ y) (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    (extremePoints ℝ X).ncard = (extremePoints ℝ (R : Set E)).ncard + 2 := by
  have hVR : extremePoints ℝ X ∩ R = extremePoints ℝ (R : Set E) := by
    rw [extremePoints_face_eq R, inter_comm]
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ X) (R : Set E)
    hX.extremePoints_finite
  rw [hext, ncard_pair hxy, hVR] at h
  omega

/-- If a facet `R` of a four-polytope `X` is simplicial and
only `x ≠ y` lie outside it, every facet `G ≠ R` of `X` has at most five vertices. -/
theorem ncard_extremePoints_le_five_of_simplicial_two_exterior (hX : PolytopeSet X)
    (_h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4)
    (hsimp : ∀ C : Face (R : Set E), C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3)
    {x y : E} (_hxy : x ≠ y) (hext : extremePoints ℝ X \ (R : Set E) = {x, y})
    (G : Face X) (hG : G.rank = 4) (hGR : G ≠ R) :
    (extremePoints ℝ (G : Set E)).ncard ≤ 5 := by
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hR3 := finrank_vectorSpan_of_rank_eq_four R hR
  have hGR' : ¬ (R : Set E) ⊆ G := by
    intro hsub
    exact (Face.rank_strictMono hX (lt_of_le_of_ne hsub (Ne.symm hGR))).ne (hR.trans hG.symm)
  have hGRface : IsFaceOf ((G : Set E) ∩ R) (R : Set E) :=
    (G.isFaceOf.inter R.isFaceOf).of_subset R.isFaceOf inter_subset_right
  let K : Face (R : Set E) := ⟨(G : Set E) ∩ R, hGRface⟩
  have hK : (extremePoints ℝ (K : Set E)).ncard ≤ 3 := by
    by_cases hK3 : K.rank = 3
    · exact (hsimp K hK3).le
    · have hKle : K.rank ≤ 3 := by
        have := Face.rank_le hRpoly K
        have hne : K.rank ≠ 4 := by
          intro h4K
          have hRne : (R : Set E).Nonempty := by
            refine ne_empty_iff_nonempty.1 fun h0 ↦ ?_
            simp [(Face.rank_eq_zero_iff R).2 h0] at hR
          exact hGR' ((Face.coe_eq_iff_rank_eq hRpoly hRne K).2 (by omega) ▸ inter_subset_left)
        omega
      have := Face.ncard_extremePoints_le_two hRpoly K (by omega)
      omega
  have hsub : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ (K : Set E) ∪ {x, y} := by
    intro w hw
    have hwX : w ∈ extremePoints ℝ X := by
      rw [extremePoints_face_eq G] at hw
      exact hw.2
    by_cases hwR : w ∈ (R : Set E)
    · refine Or.inl ?_
      change w ∈ extremePoints ℝ ((G : Set E) ∩ R)
      have hwR' : w ∈ extremePoints ℝ (R : Set E) := by
        rw [extremePoints_face_eq R]
        exact ⟨hwR, hwX⟩
      exact (G.isFaceOf.extremePoints_inter R.isFaceOf).ge ⟨hw, hwR'⟩
    · exact Or.inr (hext ▸ ⟨hwX, hwR⟩)
  have hfin : (extremePoints ℝ (K : Set E) ∪ {x, y}).Finite :=
    ((K.isFaceOf.polytopeSet hRpoly).extremePoints_finite.union (Set.toFinite _))
  calc (extremePoints ℝ (G : Set E)).ncard
      ≤ (extremePoints ℝ (K : Set E) ∪ {x, y}).ncard := ncard_le_ncard hsub hfin
    _ ≤ (extremePoints ℝ (K : Set E)).ncard + ({x, y} : Set E).ncard := ncard_union_le _ _
    _ ≤ 3 + 2 := add_le_add hK ((ncard_insert_le _ _).trans (by rw [ncard_singleton]))
    _ = 5 := rfl

/-- A simplicial facet `R` with two exterior vertices gives
`f_3(X) ≥ 2 r - 3`, where `r = f_0(R)`. By `natCard_facets_two_exterior`,
`f_3(X) = f_2(R) + t + 1` with `t ≥ 0`, and `f_2(R) = 2 r - 4` as `R` is simplicial. -/
theorem two_mul_sub_three_le_natCard_facets_of_simplicial (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4)
    (hsimp : ∀ C : Face (R : Set E), C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3)
    {x y : E} (hxy : x ≠ y) (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    2 * ((extremePoints ℝ (R : Set E)).ncard : ℤ) - 3 ≤ Nat.card {K : Face X // K.rank = 4} := by
  have h : Nat.card {K : Face X // K.rank = 4} =
      Nat.card {K : Face (R : Set E) // K.rank = 3} + Nat.card {G : Face X //
        G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} + 1 :=
    hX.natCard_facets_two_exterior h4 hR hxy hext
  have h2 : (Nat.card {C : Face (R : Set E) // C.rank = 3} : ℤ) =
      2 * ((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4 :=
    (R.isFaceOf.polytopeSet hX).natCard_rank_three_eq_of_simplicial
      (finrank_vectorSpan_of_rank_eq_four R hR) hsimp
  omega

/-- With `r = f_0(R)`, `g` the toric `g₂` and `u` the charge,
`4 r - 15 + g ≤ 2 u`. The difference moment is `∑_S θ(S) = 2 u - v - e - g` with
`θ(S) = f[S, 3] - f_0(S)`; `θ(R) = r - 4`, `θ(S) ≥ 0` for `S ≠ R` by (a) and
`ncard_le_natCard_rank_three_of_ncard_le_five`, `v = r - 3` (Step 0) and `e ≥ 2 r - 8` by (b). -/
theorem four_mul_sub_fifteen_add_toricG2_le_two_mul_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4)
    (hsimp : ∀ C : Face (R : Set E), C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3)
    {x y : E} (hxy : x ≠ y) (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    4 * ((extremePoints ℝ (R : Set E)).ncard : ℤ) - 15 + toricG2 X ≤ 2 * charge X := by
  classical
  have hfin := hX.finite_face
  have := Fintype.ofFinite {S : Face X // S.rank = 4}
  have hmom := hX.finsum_natCard_rank_three_sub_ncard_ridges h4
  have hb := hX.two_mul_sub_three_le_natCard_facets_of_simplicial h4 hR hsimp hxy hext
  have hv := hX.ncard_extremePoints_eq_of_two_exterior hxy hext
  have h2 : (Nat.card {C : Face (R : Set E) // C.rank = 3} : ℤ) =
      2 * ((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4 :=
    (R.isFaceOf.polytopeSet hX).natCard_rank_three_eq_of_simplicial
      (finrank_vectorSpan_of_rank_eq_four R hR) hsimp
  let R0 : {S : Face X // S.rank = 4} := ⟨R, hR⟩
  have hnn : ∀ S ∈ Finset.univ.erase R0,
      0 ≤ (Nat.card {K : Face (S.val : Set E) // K.rank = 3} : ℤ) -
        (extremePoints ℝ (S.val : Set E)).ncard := by
    intro S hS
    have hSR : S.val ≠ R := fun h ↦ (Finset.mem_erase.1 hS).1 (Subtype.ext h)
    have h5 := hX.ncard_extremePoints_le_five_of_simplicial_two_exterior h4 hR hsimp hxy hext
      S.val S.property hSR
    have : (extremePoints ℝ (S.val : Set E)).ncard ≤
        Nat.card {K : Face (S.val : Set E) // K.rank = 3} :=
      (S.val.isFaceOf.polytopeSet hX).ncard_le_natCard_rank_three_of_ncard_le_five
        (finrank_vectorSpan_of_rank_eq_four S.val S.property) h5
    omega
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ R0)] at hmom
  have hsum := Finset.sum_nonneg hnn
  simp only [vertexSurplus, facetSurplus] at hmom
  have hR0 : (Nat.card {K : Face (R0.val : Set E) // K.rank = 3} : ℤ) -
      (extremePoints ℝ (R0.val : Set E)).ncard = (extremePoints ℝ (R : Set E)).ncard - 4 := by
    change (Nat.card {K : Face (R : Set E) // K.rank = 3} : ℤ) -
      ((extremePoints ℝ (R : Set E)).ncard : ℤ) = _
    omega
  omega

/-- If the simplicial facet `R` has `r = 6` vertices, then
the charge is at least `5`: (c) gives `2 u ≥ 9 + g` and `g ≥ 0` (`toricG2_nonneg`). -/
theorem five_le_charge_of_simplicial_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4)
    (hsimp : ∀ C : Face (R : Set E), C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3)
    {x y : E} (hxy : x ≠ y) (hext : extremePoints ℝ X \ (R : Set E) = {x, y})
    (h6 : (extremePoints ℝ (R : Set E)).ncard = 6) : 5 ≤ charge X := by
  have h := hX.four_mul_sub_fifteen_add_toricG2_le_two_mul_charge h4 hR hsimp hxy hext
  have hg := toricG2_nonneg hX (by omega)
  rw [h6] at h
  omega

end PolytopeSet

end KalaiD5

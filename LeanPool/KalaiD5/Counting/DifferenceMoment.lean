/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.RidgeMoments

/-!
# The difference moment of a four-polytope

* `PolytopeSet.finsum_natCard_rank_three_sub_ncard_ridges`: for a four-polytope `X`, summing over
  the facets `S` (faces of rank `4`), `∑_S (f[S, 3] - f_0(S)) = 2 u - v - e - g`, that is
  `∑_S θ(S)` with `θ(S) = b_S - a_S`. It is `finsum_natCard_rank_three_ridges` minus
  `finsum_ncard_extremePoints_ridges` (Part 2 (5) and (4)), with the toric
  `g₂` of `toricG2_eq_of_finrank_eq_four`.
* `PolytopeSet.natCard_rank_three_eq_of_simplicial`: a simplicial three-polytope with `n` vertices
  has `2 n - 4` faces of rank `3`, since `Δ₂ = 0` and `twoFaceExcess_eq_of_finrank_eq_three`.
* `PolytopeSet.ncard_le_natCard_rank_three_of_ncard_le_five`: a three-polytope with at most five
  vertices has at least as many facets as vertices, from `ridgeMoment_nonneg_of_finrank_eq_three`
  (`θ ≥ 0` after integer rounding).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **The difference moment**: for a four-polytope `X`, summing
over the facets `S`, `∑_S (f[S, 3] - f_0(S)) = 2 u - v - e - g` in `ℤ`, with `u` the charge, `v`
the vertex surplus, `e` the facet surplus and `g` the toric `g₂`. -/
theorem finsum_natCard_rank_three_sub_ncard_ridges (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ S : {S : Face X // S.rank = 4},
        ((Nat.card {K : Face (S : Set E) // K.rank = 3} : ℤ) -
          (extremePoints ℝ (S : Set E)).ncard) =
      2 * charge X - vertexSurplus X - facetSurplus X - toricG2 X := by
  have := hX.finite_face
  have h5 := hX.finsum_natCard_rank_three_ridges h4
  have h4' := hX.finsum_ncard_extremePoints_ridges h4
  have hg := hX.toricG2_eq_of_finrank_eq_four h4
  have hsub : ∑ᶠ S : {S : Face X // S.rank = 4},
        ((Nat.card {K : Face (S : Set E) // K.rank = 3} : ℤ) -
          (extremePoints ℝ (S : Set E)).ncard) =
      ∑ᶠ S : {S : Face X // S.rank = 4},
        ((Nat.card {K : Face (S : Set E) // K.rank = 3} : ℤ) - 4) -
      ∑ᶠ S : {S : Face X // S.rank = 4}, (((extremePoints ℝ (S : Set E)).ncard : ℤ) - 4) := by
    rw [← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
    exact finsum_congr fun S ↦ by ring
  rw [hsub, h5, h4', hg]
  ring

/-- A simplicial three-polytope `Y` with `n` vertices has `2 n - 4` faces of rank `3`: `Δ₂(Y) = 0`,
and `Δ₂(Y) = 2 (n - 4) - (f_2 - 4)`. -/
theorem natCard_rank_three_eq_of_simplicial {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3)
    (htri : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3) :
    (Nat.card {C : Face Y // C.rank = 3} : ℤ) = 2 * (extremePoints ℝ Y).ncard - 4 := by
  have h := hY.twoFaceExcess_eq_of_finrank_eq_three h3
  have h0 : twoFaceExcess Y = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun C ↦ ?_
    rw [htri C.val C.property]
    norm_num
  linarith

/-- A three-polytope `Y` with at most five vertices has at least as many faces of rank `3` as
vertices: `0 ≤ 2 (f_2 - 4) - (n - 4)` gives `2 f_2 ≥ n + 4`, and
`n ≤ 5` gives `n ≤ f_2` since `f_2` is an integer. -/
theorem ncard_le_natCard_rank_three_of_ncard_le_five {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h5 : (extremePoints ℝ Y).ncard ≤ 5) :
    (extremePoints ℝ Y).ncard ≤ Nat.card {C : Face Y // C.rank = 3} := by
  have h := hY.ridgeMoment_nonneg_of_finrank_eq_three h3
  omega

end PolytopeSet

end KalaiD5

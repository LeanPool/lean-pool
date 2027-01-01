/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SimplicialFacetPrice
public import LeanPool.KalaiD5.LocalGeometry.SmallFacetEdges
public import LeanPool.KalaiD5.LocalGeometry.SparseFacets
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder

/-!
# The charge-four cap

Hypotheses (C4): `X` is a polytope of dimension `4` with vertex surplus `v = 3` (so eight vertices),
charge `u = 4`, no pyramid structure and square remainder `ρ = 0`.
* `ncard_extremePoints_facet_le_five_of_squareRemainder_eq_zero`: every facet has at most five
  vertices. A facet has fewer than eight vertices; seven would make `X` a pyramid
  (`exists_isPyramid_of_ncard_add_one`); six, with `ρ = 0`, makes the facet simplicial (a square in
  it would be QQ, so the facet would have five vertices), and then
  `five_le_charge_of_simplicial_six` contradicts `u = 4`.
* `toricG2_eq_zero_of_squareRemainder_eq_zero`: `g = 0`, by `signature_of_sparse` with
  `f₀ = 8`, `f₁ = 20` and the cap above.

All comparisons are in `ℤ` or are on natural numbers without subtraction.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {X : Set E}

/-- A facet of a polytope of dimension `4` has fewer vertices than the polytope. -/
private theorem ncard_extremePoints_facet_lt (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {G : Face X} (hG : G.rank = 4) :
    (extremePoints ℝ (G : Set E)).ncard < (extremePoints ℝ X).ncard := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hlt : G < top := by
    refine (show G ≤ top from G.isFaceOf.isExtreme.subset).lt_of_ne fun h ↦ ?_
    have h5 : top.rank = 5 := by
      rcases X.eq_empty_or_nonempty with rfl | hne
      · rw [vectorSpan_empty, finrank_bot] at h4
        omega
      · rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
        exact congrArg (· + 1) h4
    have : G.rank = 5 := by rw [h]; exact h5
    omega
  exact Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hlt) hX.extremePoints_finite

/-- With `ρ = 0`, a six-vertex facet `G` of a four-polytope is simplicial: a square `2`-face of `G`
is a QQ square of `X`, whose facet clause at `G` gives `f₀(G) = 5`. -/
private theorem ncard_extremePoints_twoFace_eq_three_of_six (hX : PolytopeSet X)
    (hρ : squareRemainder X = 0) {G : Face X} (hG : G.rank = 4)
    (h6 : (extremePoints ℝ (G : Set E)).ncard = 6) (C : Face (G : Set E)) (hC : C.rank = 3) :
    (extremePoints ℝ (C : Set E)).ncard = 3 := by
  obtain ⟨hle, hqq⟩ := (squareRemainder_eq_zero_iff hX).1 hρ
  have hCX : (G.ofFace C).rank = 3 := by rw [Face.rank_ofFace, hC]
  have h3 := hX.three_le_ncard_extremePoints_twoFace (G.ofFace C) hCX
  have h4 := hle (G.ofFace C) hCX
  rw [Face.coe_ofFace] at h3 h4
  by_contra hne
  have h := hqq (G.ofFace C) hCX (by rw [Face.coe_ofFace]; omega)
  have hGle : G.ofFace C ≤ G := fun x hx ↦ C.isFaceOf.isExtreme.subset hx
  have := (h.2.2 G hG hGle).1
  omega

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hv : vertexSurplus X = 3) (hu : charge X = 4)
  (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) (hρ : squareRemainder X = 0)

include hX h4 hv hu hnp hρ

/-- **Part (b), the charge-four cap**: if `v = 3`, `u = 4`, `ρ = 0` and `X` is not
a pyramid, every facet of the four-polytope `X` has at most five vertices. -/
theorem ncard_extremePoints_facet_le_five_of_squareRemainder_eq_zero
    (G : Face X) (hG : G.rank = 4) : (extremePoints ℝ (G : Set E)).ncard ≤ 5 := by
  have hn8 : (extremePoints ℝ X).ncard = 8 := by
    simp only [vertexSurplus] at hv
    omega
  have hlt := ncard_extremePoints_facet_lt hX h4 hG
  by_contra h5
  have hne7 : (extremePoints ℝ (G : Set E)).ncard ≠ 7 := fun h7 ↦ by
    obtain ⟨a, -, -, R, hR⟩ :=
      hX.exists_isPyramid_of_ncard_add_one (G := G) (by omega) (by omega)
    exact hnp R a hR
  have h6 : (extremePoints ℝ (G : Set E)).ncard = 6 := by omega
  have hsimp := ncard_extremePoints_twoFace_eq_three_of_six hX hρ hG h6
  have hV : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  have hsub : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X := hV ▸ inter_subset_right
  have hcard : (extremePoints ℝ X \ (G : Set E)).ncard = 2 := by
    have hd : extremePoints ℝ X \ (G : Set E) = extremePoints ℝ X \ extremePoints ℝ (G : Set E)
      := by
      ext x
      simp only [mem_sdiff]
      refine and_congr_right fun hx ↦ ?_
      rw [hV]
      simp [hx]
    rw [hd, Set.ncard_sdiff hsub (hX.extremePoints_finite.subset hsub)]
    omega
  obtain ⟨x, y, hxy, hext⟩ := Set.ncard_eq_two.1 hcard
  have := hX.five_le_charge_of_simplicial_six h4 hG hsimp hxy hext h6
  omega

/-- **Part (b), `g = 0`**: under (C4), the toric `g₂` vanishes, by
`signature_of_sparse` with `f₀ = 8`, `f₁ = 20` and the charge-four cap. -/
theorem toricG2_eq_zero_of_squareRemainder_eq_zero : toricG2 X = 0 := by
  have hn8 : (extremePoints ℝ X).ncard = 8 := by
    simp only [vertexSurplus] at hv
    omega
  have h20 : Nat.card {K : Face X // K.rank = 2} ≤ 20 := by
    have : charge X = (Nat.card {K : Face X // K.rank = 2} : ℤ) - 2 * ((extremePoints ℝ
      X).ncard : ℤ) :=
      rfl
    omega
  exact (signature_of_sparse hX h4 hn8 h20
    (ncard_extremePoints_facet_le_five_of_squareRemainder_eq_zero hX h4 hv hu hnp hρ)).2.2.1

end PolytopeSet

end KalaiD5

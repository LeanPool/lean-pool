/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.LocalGeometry.PolygonPyramidFaces
public import LeanPool.KalaiD5.LocalGeometry.RidgeSquareBound
public import LeanPool.KalaiD5.LocalGeometry.SquareIncidence

/-!
# The equality cases of the local bound at a full node

Let `Y` be a four-polytope with eight vertices (`v = 3`), not a pyramid, with `u ≥ 3` and square
cost
`κ > 0`. If no facet is a triangular bipyramid (`η = 0`) and `κ = e - 1 + g`, then
`ridge_square_eq_cases` gives one of the cases (e3), (e4p), (e4J), (e5) (stated as a disjunction):
* `u = 3`: `g = 0` and `e = 4`;
* `u = 4`, `(λ, t) = (2, 0)`: `g = 0`, `e = 5`, and some facet with six vertices has a pentagonal
  `2`-face (`toricG2_eq_zero_of_polygon_pyramids` at `k = 5`);
* `u = 4`, `(λ, t) = (0, 1)`: `e + g = 4` and some facet `J` has six vertices and eleven edges
  (the equality case of the square-incidence lemma (c), `finsum_eq_natCard_bipyramids_add_one_iff`);
* `u = 5`: `e + g = 7` and `e ≥ 5`, by `4g ≤ 2u + v² - 3v = 10`.

The integer bookkeeping is that of the ridge square local lemma (d) (`RidgeSquareBound.lean`):
`κ = 3 + 6u - 9v + 2λ + 3t` and the two cases of the square-incidence lemma (d) with `Δ = 2u - v -
e - g`. All quantities are integers; the counts are of geometric faces.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

-- `η[Y]`: the triangular-bipyramid facets of `Y` (five vertices, six `2`-faces), as in
-- `SquareIncidence.lean`; `Δ[Y]`: the moment `∑_K (f₂(K) - f₀(K))` over them.
local notation "η[" Y "]" => (Nat.card {K : Face Y // Face.rank K = 4 ∧
  Set.ncard (extremePoints ℝ (SetLike.coe K)) = 5 ∧
    Nat.card {C : Face (SetLike.coe K) // Face.rank C = 3} = 6} : ℤ)
local notation "Δ[" Y "]" => ∑ᶠ K : {K : Face Y // Face.rank K = 4},
  ((Nat.card {C : Face (SetLike.coe (Subtype.val K)) // Face.rank C = 3} : ℤ) -
    Set.ncard (extremePoints ℝ (SetLike.coe (Subtype.val K))))

namespace PolytopeSet

variable {Y : Set E}

/-! ### Shared steps (as in `RidgeSquareBound.lean`) -/

/-- The unfolded form of `κ = 3 + 6u - 9v + ρ` with `ρ = 2λ + 3t`. -/
private theorem squareCost_eq_unfold (hY : PolytopeSet Y) (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) :
    squareCost Y = 3 + 6 * charge Y - 9 * vertexSurplus Y + 2 * polygonExcess Y +
      3 * (squareCount Y - qqSquareCount Y) := by
  rw [hY.squareCost_eq_of_finrank_eq_four h4, squareRemainder]
  ring

/-- The nonnegativity of the parts of `ρ`: `t = s - b_QQ ≥ 0` and `λ = 0 ∨ λ ≥ 2`. -/
private theorem remainder_parts (hY : PolytopeSet Y) :
    0 ≤ squareCount Y - qqSquareCount Y ∧ (polygonExcess Y = 0 ∨ 2 ≤ polygonExcess Y) :=
  ⟨sub_nonneg.2 hY.qqSquareCount_le_squareCount, hY.polygonExcess_eq_zero_or_two_le⟩

/-- The two cases of the square-incidence lemma (d) with `Δ` replaced by `2u - v - e - g`: if all
facets have at most six vertices, then `η ≤ Δ` when `t = 0` and `η + 2 - t ≤ Δ` when `t > 0`. -/
private theorem natCard_bipyramids_le_of_le_six (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4)
    (h6 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6) :
    (squareCount Y - qqSquareCount Y = 0 →
      η[Y] ≤ 2 * charge Y - vertexSurplus Y - facetSurplus Y - toricG2 Y) ∧
    (0 < squareCount Y - qqSquareCount Y →
      η[Y] + 2 - (squareCount Y - qqSquareCount Y) ≤
        2 * charge Y - vertexSurplus Y - facetSurplus Y - toricG2 Y) := by
  rw [← hY.finsum_natCard_rank_three_sub_ncard_ridges h4]
  refine ⟨fun h ↦ hY.natCard_bipyramids_le_finsum_of_squareCount_eq h4 h6 (by omega),
    fun h ↦ hY.natCard_bipyramids_add_two_sub_le_finsum_of_qqSquareCount_lt h4 h6 (by omega)⟩

/-- The `u = 3` facts at eight vertices (not a pyramid): `λ = 0`, `b_QQ = 0` and `s = g + 6 - u`
(`squareWeight_eq_of_eight`, `qqSquareCount_eq_zero_of_eight`), given `f₁ ≤ 19`. -/
private theorem eight_vertex_counts (hY : PolytopeSet Y) (h4 : finrank ℝ (vectorSpan ℝ Y) = 4)
    (hn8 : (extremePoints ℝ Y).ncard = 8) (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid Y R a)
    (h19 : charge Y ≤ 3) :
    polygonExcess Y = 0 ∧ qqSquareCount Y = 0 ∧ squareCount Y = toricG2 Y + 6 - charge Y := by
  have hc : charge Y = (Nat.card {K : Face Y // K.rank = 2} : ℤ) - 2 * 8 := by
    have : charge Y = (Nat.card {K : Face Y // K.rank = 2} : ℤ) -
      2 * ((extremePoints ℝ Y).ncard : ℤ) := rfl
    rw [this, hn8]; norm_num
  obtain ⟨-, h1, h2, h3, h4'⟩ := hY.squareWeight_eq_of_eight h4 hn8 (by omega) hnp
  have h0 := hY.qqSquareCount_eq_zero_of_eight h4 hn8 (by omega)
  exact ⟨h1, h0, by omega⟩

/-! ### The pentagon case `(λ, t) = (2, 0)` -/

/-- One `2`-face `C` with at least five vertices contributes `f₀(C) - 3` to `λ`. -/
private theorem ncard_sub_three_le_polygonExcess (hY : PolytopeSet Y) {C : Face Y}
    (hC : C.rank = 3) (h5 : 5 ≤ (extremePoints ℝ (C : Set E)).ncard) :
    ((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3 ≤ polygonExcess Y := by
  have := hY.finite_face
  have := Fintype.ofFinite
    {C : Face Y // C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard}
  rw [polygonExcess, finsum_eq_sum_of_fintype]
  refine le_trans ?_ (Finset.single_le_sum (fun D _ ↦ ?_) (Finset.mem_univ ⟨C, hC, h5⟩))
  · exact le_rfl
  · have := D.property.2; omega

/-- At `λ = 2`, some `2`-face is a pentagon: a `2`-face with at least five vertices exists since
`λ ≠ 0`, and it contributes `f₀ - 3 ≤ λ = 2`. -/
private theorem exists_pentagon_of_polygonExcess_eq_two (hY : PolytopeSet Y)
    (hlam : polygonExcess Y = 2) :
    ∃ B : Face Y, B.rank = 3 ∧ (extremePoints ℝ (B : Set E)).ncard = 5 := by
  by_contra hno
  have h0 : polygonExcess Y ≠ 0 := by omega
  refine h0 (polygonExcess_eq_zero fun C hC ↦ ?_)
  by_contra h5
  have := hY.ncard_sub_three_le_polygonExcess hC (by omega)
  exact hno ⟨C, hC, by omega⟩

/-- A face `B ≤ G` of `Y`, viewed as a face of `G`; it has the same underlying set and rank. -/
private def faceOfLE {G B : Face Y} (h : B ≤ G) : Face (G : Set E) :=
  ⟨B, B.isFaceOf.of_subset G.isFaceOf h⟩

/-- **(e4p)**: at eight vertices, not a pyramid, `u = 4` and `λ = 2`, the polytope has `g = 0` and
a facet `G` with six vertices containing a pentagonal `2`-face. The pentagon `B` lies in exactly
two facets `G₁ ≠ G₂` (`Face.ncard_covers_eq_two_of_rank_add_two`), each with more than five
vertices (`Face.extremePoints_ssubset_of_lt`) and at most six (`ncard_extremePoints_facet_le_six`);
then `toricG2_eq_zero_of_polygon_pyramids` applies with `k = 5`, `f₀ = 8`, `f₁ = 20`. -/
private theorem toricG2_eq_zero_of_pentagon (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hn8 : (extremePoints ℝ Y).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid Y R a) (hu : charge Y = 4)
    (hlam : polygonExcess Y = 2) :
    toricG2 Y = 0 ∧ ∃ G : Face Y, G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 6 ∧
      ∃ B : Face (G : Set E), B.rank = 3 ∧ (extremePoints ℝ (B : Set E)).ncard = 5 := by
  obtain ⟨B, hB, hB5⟩ := hY.exists_pentagon_of_polygonExcess_eq_two hlam
  have hYne : Y.Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (s := extremePoints ℝ Y) (by omega)
    exact ⟨x, extremePoints_subset hx⟩
  have htop : (⟨Y, IsFaceOf.self hY.convex⟩ : Face Y).rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ hYne]
    exact congrArg (· + 1) h4
  have h2 := Face.ncard_covers_eq_two_of_rank_add_two hY B (by rw [hB, htop])
  obtain ⟨G₁, G₂, hne, hG⟩ := ncard_eq_two.1 h2
  have hG₁ : B < G₁ ∧ G₁.rank = B.rank + 1 := by
    have : G₁ ∈ ({G₁, G₂} : Set (Face Y)) := mem_insert _ _
    rw [← hG] at this; exact this
  have hG₂ : B < G₂ ∧ G₂.rank = B.rank + 1 := by
    have : G₂ ∈ ({G₁, G₂} : Set (Face Y)) := mem_insert_of_mem _ rfl
    rw [← hG] at this; exact this
  rw [hB] at hG₁ hG₂
  have hsix : ∀ G : Face Y, B < G → G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 6 := by
    intro G hBG hG4
    have hlt := ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hY hBG)
      (G.isFaceOf.polytopeSet hY).extremePoints_finite
    have := ncard_extremePoints_facet_le_six hY h4 hn8 hnp hG4
    omega
  have hf1 : Nat.card {K : Face Y // K.rank = 2} ≤ 3 * 5 + 5 := by
    have : charge Y = (Nat.card {K : Face Y // K.rank = 2} : ℤ) -
      2 * ((extremePoints ℝ Y).ncard : ℤ) := rfl
    rw [hn8, hu] at this
    omega
  have hg := (hY.toricG2_eq_zero_of_polygon_pyramids h4 (k := 5) le_rfl hn8 hf1 hG₁.2 hG₂.2 hne
    (hsix G₁ hG₁.1 hG₁.2) (hsix G₂ hG₂.1 hG₂.2) hB hB hB5 hB5 hG₁.1.le hG₂.1.le).2
  exact ⟨hg, G₁, hG₁.2, hsix G₁ hG₁.1 hG₁.2, faceOfLE hG₁.1.le, hB, hB5⟩

/-! ### Part (e) -/

/-- **Part (e)**: let `Y` be a four-polytope with eight vertices (`v = 3`), not
a pyramid, with `u ≥ 3` and square cost `κ > 0`. If no facet is a triangular bipyramid (`η = 0`)
and equality `κ = e - 1 + g` holds in (d), then one of the following holds:
* (e3) `u = 3`, `g = 0`, `e = 4`;
* (e4p) `u = 4`, `g = 0`, `e = 5`, and some facet `G` with six vertices has a pentagonal `2`-face;
* (e4J) `u = 4`, `e + g = 4`, and some facet `J` has six vertices and eleven edges;
* (e5) `u = 5`, `e + g = 7` and `e ≥ 5`.

With `κ = 6u - 24 + 2λ + 3t`, the bounds of (d) give `4u + 2λ ≤ 20` (`t = 0`) or
`4u + 2λ + 2t ≤ 18` (`t > 0`). At `u = 3`, `λ = 0` and `t = g + 3`, so `g = 0` and `κ = 3`. At
`u = 4`, `κ = ρ > 0` leaves `(λ, t) = (2, 0)` (see `toricG2_eq_zero_of_pentagon`) or `(0, 1)`,
where `ρ = 3` caps every `2`-face at four vertices (`squareRemainder_eq_three_iff`) and
`Δ = 1 = η + 1` is the equality case of the square-incidence lemma (c). At `u = 5`, `λ = t = 0`, `κ
= 6`, and `4g ≤ 10` (`four_mul_toricG2_le_of_finrank_eq_four`). `u ≥ 6` is impossible. -/
theorem ridge_square_eq_cases (hY : PolytopeSet Y) (h4 : finrank ℝ (vectorSpan ℝ Y) = 4)
    (hv : vertexSurplus Y = 3) (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid Y R a)
    (hu : 3 ≤ charge Y) (hκ : 0 < squareCost Y) (hη : η[Y] = 0)
    (heq : squareCost Y = facetSurplus Y - 1 + toricG2 Y) :
    (charge Y = 3 ∧ toricG2 Y = 0 ∧ facetSurplus Y = 4) ∨
      (charge Y = 4 ∧ toricG2 Y = 0 ∧ facetSurplus Y = 5 ∧
        ∃ G : Face Y, G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 6 ∧
          ∃ B : Face (G : Set E), B.rank = 3 ∧ (extremePoints ℝ (B : Set E)).ncard = 5) ∨
      (charge Y = 4 ∧ facetSurplus Y + toricG2 Y = 4 ∧
        ∃ J : Face Y, J.rank = 4 ∧ (extremePoints ℝ (J : Set E)).ncard = 6 ∧
          Nat.card {C : Face (J : Set E) // C.rank = 2} = 11) ∨
      (charge Y = 5 ∧ facetSurplus Y + toricG2 Y = 7 ∧ 5 ≤ facetSurplus Y) := by
  have hn8 : (extremePoints ℝ Y).ncard = 8 := by
    have : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
    omega
  have h6 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6 :=
    fun K hK ↦ ncard_extremePoints_facet_le_six hY h4 hn8 hnp hK
  obtain ⟨hq1, hq2⟩ := hY.natCard_bipyramids_le_of_le_six h4 h6
  have h2 := hY.squareCost_eq_unfold h4
  obtain ⟨ht, hl⟩ := hY.remainder_parts
  have hg : 0 ≤ toricG2 Y := hY.toricG2_nonneg (by rw [h4]; norm_num)
  -- `u ≤ 5`, and the `u = 3` case
  have hu5 : charge Y ≤ 5 := by omega
  rcases (by omega : charge Y = 3 ∨ charge Y = 4 ∨ charge Y = 5) with hu3 | hu4 | hu5'
  · obtain ⟨h0, hq0, hs⟩ := hY.eight_vertex_counts h4 hn8 hnp hu3.le
    left
    omega
  · -- `u = 4`: `(λ, t) = (2, 0)` or `(0, 1)`
    right
    rcases (by omega : (polygonExcess Y = 2 ∧ squareCount Y - qqSquareCount Y = 0) ∨
        (polygonExcess Y = 0 ∧ squareCount Y - qqSquareCount Y = 1)) with ⟨hlam, ht0⟩ | ⟨hlam, ht1⟩
    · obtain ⟨hg0, hG⟩ := hY.toricG2_eq_zero_of_pentagon h4 hn8 hnp hu4 hlam
      exact Or.inl ⟨hu4, hg0, by omega, hG⟩
    · right; left
      have hρ : squareRemainder Y = 3 := by rw [squareRemainder]; omega
      have hcap := ((hY.squareRemainder_eq_three_iff).1 hρ).1
      have hΔ : Δ[Y] = η[Y] + 1 := by
        rw [hY.finsum_natCard_rank_three_sub_ncard_ridges h4]
        omega
      obtain ⟨J, hJ, hJ6, hJ11, -⟩ :=
        (hY.finsum_eq_natCard_bipyramids_add_one_iff h4 hcap ht1).1 hΔ
      exact ⟨hu4, by omega, J, hJ, hJ6, hJ11⟩
  · -- `u = 5`: `λ = t = 0`, `κ = 6`, `e + g = 7`, `g ≤ 2`
    right; right; right
    have hg4 := hY.four_mul_toricG2_le_of_finrank_eq_four h4
    rw [hv, hu5'] at hg4
    omega

end PolytopeSet

end KalaiD5

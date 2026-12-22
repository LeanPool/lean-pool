/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.LocalGeometry.RidgeSquareSmall
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.LocalGeometry.SquareCostNonneg
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# The local bound at a high node

For a four-polytope `Y` with signature `(v, u, z, e, g)` and square cost `κ`, each statement says
`e - 1 + g + η ≤ κ`, where `η[Y]` is the number of triangular-bipyramid facets of `Y` (five
vertices, six `2`-faces). Throughout `κ = 3 + 6u - 9v + ρ` (`squareCost_eq_of_finrank_eq_four`) and
`ρ = 2λ + 3t ≥ 0`.
* (a) `ridge_square_local_of_vertexSurplus_eq_one`: six vertices, all facets have at most five, so
  `η = Δ = 2u - v - e - g` (`finsum_eq_natCard_bipyramids_of_le_five`).
* (b), (c) `ridge_square_local_of_vertexSurplus_eq_two`: seven vertices. If `Y` is not a pyramid
then
  `u ≥ 3` and every facet has at most five vertices, as in (a); if `Y` is a pyramid then
  `η = 0`, `e = u`, `g = 0` and `κ = 4u - 7 + s`, with strict inequality at `u ≥ 3`.
* (d) `ridge_square_local_of_vertexSurplus_eq_three`: eight vertices and no pyramid, so every facet
  has at most six vertices; the two cases of the square-incidence lemma (d) bound `η` by `Δ` (`t =
  0`) or by `Δ - 2 + t` (`t > 0`), and `u = 3`, `u = 4`, `u ≥ 5` are separated.
* (f) `ridge_square_local_of_charge_eq_two`: `u = 2`, `g ≥ 1` force `g = 1`, `e = 2`, `κ = 3`,
  `b_QQ = 0`, `s = 5`, and then `η ≤ 1`.

All quantities are integers; the counts are of geometric faces.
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

/-! ### Shared steps -/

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

/-- The moment identity `Δ = 2u - v - e - g`, with `Δ` named as a variable. -/
private theorem finsum_eq_two_mul_charge_sub (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) :
    Δ[Y] = 2 * charge Y - vertexSurplus Y - facetSurplus Y - toricG2 Y :=
  hY.finsum_natCard_rank_three_sub_ncard_ridges h4

/-- If all facets have at most five vertices, `η = 2u - v - e - g`. -/
private theorem natCard_bipyramids_eq_of_le_five (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4)
    (h5 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 5) :
    η[Y] = 2 * charge Y - vertexSurplus Y - facetSurplus Y - toricG2 Y := by
  rw [← hY.finsum_eq_two_mul_charge_sub h4, hY.finsum_eq_natCard_bipyramids_of_le_five h5]

/-- The shared step of (a) and (b): if all facets have at most five vertices and `2v ≤ u + 1`, then
`e - 1 + g + η = 2u - v - 1 ≤ 3 + 6u - 9v ≤ κ`. -/
private theorem ridge_square_local_of_le_five (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4)
    (h5 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 5)
    (hvu : 2 * vertexSurplus Y ≤ charge Y + 1) :
    facetSurplus Y - 1 + toricG2 Y + η[Y] ≤ squareCost Y := by
  have h1 := hY.natCard_bipyramids_eq_of_le_five h4 h5
  have h2 := hY.squareCost_eq_unfold h4
  have h3 := hY.remainder_parts
  have h6 : 2 * polygonExcess Y + 3 * (squareCount Y - qqSquareCount Y) ≥ 0 := by omega
  omega

/-! ### Part (a) -/

/-- **Part (a)**: at `v = 1`, `u ≥ 1`, the pointwise bound
`e - 1 + g + η ≤ κ` holds. The vertex count is `f₀ = 6`, so every facet is a proper face and has at
most five vertices; then `η = 2u - 1 - e - g`, and `κ = 6u - 6 + ρ`. -/
theorem ridge_square_local_of_vertexSurplus_eq_one (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hv : vertexSurplus Y = 1) (hu : 1 ≤ charge Y) :
    facetSurplus Y - 1 + toricG2 Y + η[Y] ≤ squareCost Y := by
  have hn : (extremePoints ℝ Y).ncard = 6 := by
    have : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
    omega
  refine hY.ridge_square_local_of_le_five h4 (fun K hK ↦ ?_) (by omega)
  have := ncard_extremePoints_facet_lt hY h4 hK
  omega

/-! ### Part (b), (c) -/

/-- **Part (c)**, the pyramid case: with seven vertices, `η = 0`, `e = u`,
`g = 0`, and `κ = 4u - 7 + s ≥ 4u - 7`, so `e - 1 + g + η = u - 1 ≤ κ`, strictly if `u ≥ 3`. -/
private theorem ridge_square_local_of_pyramid_seven {R : Set E} {a : E} (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hv : vertexSurplus Y = 2) (hu : 2 ≤ charge Y) :
    facetSurplus Y - 1 + toricG2 Y + η[Y] ≤ squareCost Y ∧
      (3 ≤ charge Y → facetSurplus Y - 1 + toricG2 Y + η[Y] < squareCost Y) := by
  have h7 : (extremePoints ℝ Y).ncard = 7 := by
    have : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
    omega
  have h1 := h.natCard_bipyramids_eq_zero_of_seven h4 h7
  obtain ⟨-, h2⟩ := h.squareCost_eq_of_seven h4 h7
  have h3 := h.charge_eq_facetSurplus h4
  have h5 := h.toricG2_eq_zero h4
  have h6 : (0 : ℤ) ≤ squareCount Y := Int.natCast_nonneg _
  constructor <;> [skip; intro hu3] <;> omega

/-- **Part (b), (c)**: at `v = 2`, `u ≥ 2`, the pointwise bound
`e - 1 + g + η ≤ κ` holds, and is strict for a pyramid with `u ≥ 3`. If `Y` is not a pyramid then
`u ≥ 3` (`three_le_charge_of_seven`) and all facets have at most five vertices, so
`η = 2u - 2 - e - g` and `κ = 6u - 15 + ρ`; if it is a pyramid, see
`ridge_square_local_of_pyramid_seven`. -/
theorem ridge_square_local_of_vertexSurplus_eq_two (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hv : vertexSurplus Y = 2) (hu : 2 ≤ charge Y) :
    facetSurplus Y - 1 + toricG2 Y + η[Y] ≤ squareCost Y ∧
      ((∃ (R : Set E) (a : E), IsPyramid Y R a) → 3 ≤ charge Y →
        facetSurplus Y - 1 + toricG2 Y + η[Y] < squareCost Y) := by
  have h7 : (extremePoints ℝ Y).ncard = 7 := by
    have : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
    omega
  refine ⟨?_, ?_⟩
  · by_cases hp : ∃ (R : Set E) (a : E), IsPyramid Y R a
    · obtain ⟨R, a, hpyr⟩ := hp
      exact (ridge_square_local_of_pyramid_seven hpyr h4 hv hu).1
    · push Not at hp
      have h3 := hY.three_le_charge_of_seven h4 h7 hp
      exact hY.ridge_square_local_of_le_five h4
        (fun K hK ↦ hY.ncard_extremePoints_facet_le_five_of_seven h4 h7 hp hK) (by omega)
  · rintro ⟨R, a, hpyr⟩
    exact (ridge_square_local_of_pyramid_seven hpyr h4 hv hu).2

/-! ### The eight-vertex case -/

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
  rw [← hY.finsum_eq_two_mul_charge_sub h4]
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

/-- **Part (d)**: at `v = 3`, `u ≥ 3`, `κ > 0`, not a pyramid, the pointwise bound
`e - 1 + g + η ≤ κ` holds. Every facet has at most six vertices
(`ncard_extremePoints_facet_le_six`),
`κ = 6u - 24 + 2λ + 3t`, and `η ≤ 2u - 3 - e - g` if `t = 0`, `η ≤ 2u - 5 - e - g + t` if `t > 0`.
This gives `D ≥ 4u - 20 + 2λ` (`t = 0`) and `D ≥ 4u - 18 + 2λ + 2t` (`t > 0`); `u ≥ 5` is
immediate, at `u = 3` one has `λ = 0` and `t = g + 3`, and at `u = 4` the gap `λ ∈ {0} ∪ [2, ∞)`
with `κ = ρ > 0` suffices. -/
theorem ridge_square_local_of_vertexSurplus_eq_three (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hv : vertexSurplus Y = 3)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid Y R a) (hu : 3 ≤ charge Y)
    (hκ : 0 < squareCost Y) :
    facetSurplus Y - 1 + toricG2 Y + η[Y] ≤ squareCost Y := by
  have hn8 : (extremePoints ℝ Y).ncard = 8 := by
    have : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
    omega
  have h6 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6 :=
    fun K hK ↦ ncard_extremePoints_facet_le_six hY h4 hn8 hnp hK
  obtain ⟨hq1, hq2⟩ := hY.natCard_bipyramids_le_of_le_six h4 h6
  have h2 := hY.squareCost_eq_unfold h4
  obtain ⟨ht, hl⟩ := hY.remainder_parts
  have hg : 0 ≤ toricG2 Y := hY.toricG2_nonneg (by rw [h4]; norm_num)
  have h3 : charge Y = 3 → polygonExcess Y = 0 ∧ qqSquareCount Y = 0 ∧
      squareCount Y = toricG2 Y + 6 - charge Y := fun h ↦
    hY.eight_vertex_counts h4 hn8 hnp h.le
  omega

/-! ### Part (f) -/

/-- **Part (f)**: at `v = 3`, `u = 2`, `g ≥ 1`, not a pyramid, the bound
`e - 1 + g + η ≤ κ` holds, strictly if `η = 0`. Here `f₀ = 8` and `f₁ = 18`. By
`four_mul_toricG2_le_of_finrank_eq_four`, `g = 1`; by the local identities `z = 3e - 4 ≥ 0`, and
`flagDefect_le_three_or_of_charge_eq_two` rules out `z = 6`, so `e = 2`. Then `κ = 3`
(`squareCost_eq_of_vertexSurplus_eq_three`), `b_QQ = 0`, `s = 5`, `t = 5`, and
`-2 = Δ ≥ η + 2 - t` gives `η ≤ 1`. -/
theorem ridge_square_local_of_charge_eq_two (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hv : vertexSurplus Y = 3)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid Y R a) (hu : charge Y = 2) (hg : 1 ≤ toricG2 Y) :
    facetSurplus Y - 1 + toricG2 Y + η[Y] ≤ squareCost Y ∧
      (η[Y] = 0 → facetSurplus Y - 1 + toricG2 Y + η[Y] < squareCost Y) := by
  have hn8 : (extremePoints ℝ Y).ncard = 8 := by
    have : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
    omega
  have h6 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6 :=
    fun K hK ↦ ncard_extremePoints_facet_le_six hY h4 hn8 hnp hK
  obtain ⟨-, hq2⟩ := hY.natCard_bipyramids_le_of_le_six h4 h6
  have hg4 := hY.four_mul_toricG2_le_of_finrank_eq_four h4
  rw [hv, hu] at hg4
  have hid := hY.toricG2_eq_of_finrank_eq_four h4
  have hz0 := hY.flagDefect_nonneg h4
  have hcost := hY.squareCost_eq_of_vertexSurplus_eq_three h4 hv (by omega) (by omega) hnp
  obtain ⟨-, hq0, hs⟩ := hY.eight_vertex_counts h4 hn8 hnp (by omega)
  have hgap := hY.flagDefect_le_three_or_of_charge_eq_two h4 hu
  have hge : toricG2 Y = 1 := by omega
  have he : facetSurplus Y = 2 := by
    rcases hgap with h | ⟨h, -⟩ <;> omega
  have hq : 0 < squareCount Y - qqSquareCount Y := by omega
  have hη := hq2 hq
  constructor <;> [skip; intro h0] <;> omega

end PolytopeSet

end KalaiD5

/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SmallFullWeight

/-!
# The square cost of a high piece is nonnegative

`X` is a polytope of dimension `4` (`hX : PolytopeSet X`, `h4 : finrank ℝ (vectorSpan ℝ X) = 4`),
with `v = vertexSurplus X`, `u = charge X`, `g = toricG2 X`, `s = squareCount X`,
`b_QQ = qqSquareCount X` and `κ = squareCost X`, all in `ℤ`.

* `PolytopeSet.le_squareCost` (a): `κ ≥ 3 + 6u - 9v`, from `κ = 3 + 6u - 9v + ρ` and `ρ ≥ 0`.
* `PolytopeSet.one_le_vertexSurplus_of_two_le_charge` (b): `u ≥ 2` gives `v ≥ 1`; `v = 0` forces
  `u = 0` (`squareCost_eq_three_of_vertexSurplus_eq_zero`).
* `PolytopeSet.squareCost_eq_of_vertexSurplus_eq_two` (c): `v = u = 2` gives `g = 0`,
  `b_QQ = 0` and `κ = 1 + s`.
* `PolytopeSet.squareCost_eq_of_vertexSurplus_eq_three` (d): `v = 3`, `2 ≤ u ≤ 3` and `X` not a
  pyramid give `κ = 3 (u + g - 2)`.
* `PolytopeSet.three_sub_vertexSurplus_le_squareCost` (e) and
  `PolytopeSet.squareCost_nonneg_of_two_le_charge`: `κ ≥ 3 - v ≥ 0` for `v ≤ 3` and `u ≥ 2`, with
  nonpyramidality assumed only at `v = 3`, as in C.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **(a)**: `κ ≥ 3 + 6u - 9v`, from `κ = 3 + 6u - 9v + ρ` and `ρ ≥ 0`
(`squareCost_eq_of_finrank_eq_four`, `squareRemainder_nonneg`). -/
theorem le_squareCost (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    3 + 6 * charge X - 9 * vertexSurplus X ≤ squareCost X := by
  have h := hX.squareCost_eq_of_finrank_eq_four h4
  have := hX.squareRemainder_nonneg
  omega

/-- **(b)**: if `u ≥ 2`, then `v ≥ 1`. For `v = 0` gives `u = 0`, and `v ≥ 0`. -/
theorem one_le_vertexSurplus_of_two_le_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : 2 ≤ charge X) : 1 ≤ vertexSurplus X := by
  have hv := hX.vertexSurplus_nonneg h4
  by_contra h
  have := (hX.squareCost_eq_three_of_vertexSurplus_eq_zero h4 (by omega)).1
  omega

/-- **(c)**: if `v = 2` and `u = 2`, then `g = 0`, `b_QQ = 0` and
`κ = 1 + s`. By the local bound, `4g ≤ 2u + v² - 3v = 2`, and `g ≥ 0`; as `f₀ = 7` and
`u ≤ 2`, the small full weight bound gives `b_QQ = 0`. -/
theorem squareCost_eq_of_vertexSurplus_eq_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 2) (hu : charge X = 2) :
    toricG2 X = 0 ∧ qqSquareCount X = 0 ∧ squareCost X = 1 + squareCount X := by
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hg := hX.toricG2_nonneg (by omega)
  rw [hv, hu] at hb
  have hg0 : toricG2 X = 0 := by omega
  have hn7 : (extremePoints ℝ X).ncard = 7 := by
    simp only [vertexSurplus] at hv
    omega
  obtain ⟨hqq, hw, -⟩ := hX.qqSquareCount_eq_zero_of_seven h4 hn7 hu.le
  refine ⟨hg0, hqq, ?_⟩
  rw [squareCost, hw, hv, hu, hg0]
  ring

/-- **(d)**: if `v = 3`, `2 ≤ u ≤ 3` and `X` is not a pyramid, then
`κ = 3 (u + g - 2)`. Here `f₀ = 8` and `f₁ = u + 16 ≤ 19`, so the small full weight bound gives
`ω = g + 6 - u`. -/
theorem squareCost_eq_of_vertexSurplus_eq_three (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 3) (hu2 : 2 ≤ charge X)
    (hu3 : charge X ≤ 3) (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    squareCost X = 3 * (charge X + toricG2 X - 2) := by
  have hn8 : (extremePoints ℝ X).ncard = 8 := by
    simp only [vertexSurplus] at hv
    omega
  have hch : charge X = (Nat.card {K : Face X // K.rank = 2} : ℤ) - 2 * 8 := by
    rw [charge, hn8]
    rfl
  have h19 : Nat.card {K : Face X // K.rank = 2} ≤ 19 := by omega
  obtain ⟨-, -, hw, hs, hΔ⟩ := hX.squareWeight_eq_of_eight h4 hn8 h19 hnp
  rw [squareCost, hw, hv]
  omega

/-- **(e)**: if `v ≤ 3`, `u ≥ 2`, and `X` is not a pyramid when `v = 3`,
then `κ ≥ 3 - v`. By (b), `v ∈ {1, 2, 3}`; the cases are (a) at `v = 1`, (c) at `v = u = 2`,
(a) at `v = 2`, `u ≥ 3`, (d) at `v = 3`, `u ≤ 3`, and (a) at `v = 3`, `u ≥ 4`. The hypothesis
`hnp` is C's premise and is used only at `v = 3`. -/
theorem three_sub_vertexSurplus_le_squareCost (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 3) (hu : 2 ≤ charge X)
    (hnp : vertexSurplus X = 3 → ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    3 - vertexSurplus X ≤ squareCost X := by
  have h1 := hX.one_le_vertexSurplus_of_two_le_charge h4 hu
  have ha := hX.le_squareCost h4
  have hg := hX.toricG2_nonneg (by omega)
  by_cases hv2 : vertexSurplus X = 2 ∧ charge X = 2
  · have hs := hX.squareCost_eq_of_vertexSurplus_eq_two h4 hv2.1 hv2.2
    have : 0 ≤ squareCount X := Int.natCast_nonneg _
    omega
  by_cases hv3 : vertexSurplus X = 3 ∧ charge X ≤ 3
  · have hs := hX.squareCost_eq_of_vertexSurplus_eq_three h4 hv3.1 hu hv3.2 (hnp hv3.1)
    omega
  omega

/-- under the hypotheses of `three_sub_vertexSurplus_le_squareCost`,
`κ ≥ 0`, since `3 - v ≥ 0`. -/
theorem squareCost_nonneg_of_two_le_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 3) (hu : 2 ≤ charge X)
    (hnp : vertexSurplus X = 3 → ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    0 ≤ squareCost X := by
  have := hX.three_sub_vertexSurplus_le_squareCost h4 hv hu hnp
  omega

end PolytopeSet

end KalaiD5

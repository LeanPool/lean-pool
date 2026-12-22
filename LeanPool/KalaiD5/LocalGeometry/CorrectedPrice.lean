/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ChargeFourCap
public import LeanPool.KalaiD5.LocalGeometry.SquareCostNonneg
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.LocalGeometry.ChargeFourGap

/-!
# Local square prices and the zero-cost clause

`X` is a polytope of dimension `4` with `v = vertexSurplus X ≤ 3`, `u = charge X ≥ 2`, and, if
`v = 3`, not a pyramid (the hypotheses of `three_sub_vertexSurplus_le_squareCost`). All
comparisons are in `ℤ`.
* `PolytopeSet.three_mul_toricG2_le_squareCost` (a): `κ ≥ 3g`. Together with
  `three_sub_vertexSurplus_le_squareCost` this is `κ ≥ max {3g, 3 - v}`.
* `PolytopeSet.signature_of_squareCost_eq_zero` (c): `κ = 0` forces `v = 3`, `g = 0`, and either
  `u = 2` with `z = 1`, `e = 2` (the signature `P₀ = (3, 2, 1, 2, 0)`), or `u = 4`, `ρ = 0` and
  every facet has at most five vertices (the charge-four cap).

The proof is a case split on `v ∈ {1, 2, 3}` and on `u`, closed by `omega` from
`κ = 3 + 6u - 9v + ρ`, `ρ ≥ 0`, `ρ ∉ {1, 2}`, `4g ≤ 2u + v² - 3v`, `g ≥ 0`, and at `v = 3` the
exact cost for `u ≤ 3` and the cap for `(u, ρ) = (4, 0)`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {X : Set E}

/-- **Part (a)**: for a polytope of dimension `4` with `v ≤ 3` and `u ≥ 2`, not a
pyramid if `v = 3`, the square cost satisfies `κ ≥ 3g`, with `g = toricG2 X`. -/
theorem three_mul_toricG2_le_squareCost (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 3) (hu : 2 ≤ charge X)
    (hnp : vertexSurplus X = 3 → ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    3 * toricG2 X ≤ squareCost X := by
  have h1 := hX.one_le_vertexSurplus_of_two_le_charge h4 hu
  have hκ := hX.squareCost_eq_of_finrank_eq_four h4
  have hρ0 := hX.squareRemainder_nonneg
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hg := hX.toricG2_nonneg (by omega)
  have hvc : vertexSurplus X = 1 ∨ vertexSurplus X = 2 ∨ vertexSurplus X = 3 := by omega
  rcases hvc with hv1 | hv2 | hv3
  · rw [hv1] at hb hκ
    omega
  · by_cases hu2 : charge X = 2
    · have := (hX.squareCost_eq_of_vertexSurplus_eq_two h4 hv2 hu2).1
      have hs : 0 ≤ squareCount X := Int.natCast_nonneg _
      have := (hX.squareCost_eq_of_vertexSurplus_eq_two h4 hv2 hu2).2.2
      omega
    · rw [hv2] at hb hκ
      omega
  · by_cases hu3 : charge X ≤ 3
    · have := hX.squareCost_eq_of_vertexSurplus_eq_three h4 hv3 hu hu3 (hnp hv3)
      omega
    · by_cases hu4 : charge X = 4
      · have h8 : (extremePoints ℝ X).ncard ≤ 8 := by
          simp only [vertexSurplus] at hv3
          omega
        have hg1 := hX.toricG2_le_one_of_charge_eq_four h4 h8 hu4
        have hne := hX.squareRemainder_ne
        rw [hv3, hu4] at hκ
        by_cases hρ : squareRemainder X = 0
        · have := hX.toricG2_eq_zero_of_squareRemainder_eq_zero h4 hv3 hu4 (hnp hv3) hρ
          omega
        · omega
      · rw [hv3] at hb hκ
        omega

/-- **Part (c), zero cost**: under the hypotheses of (a), if `κ = 0` then `v = 3`,
`g = 0`, and either `u = 2` with flag defect `z = 1` and facet surplus `e = 2` (the signature
`P₀ = (3, 2, 1, 2, 0)`), or `u = 4`, `ρ = 0` and every facet has at most five vertices. -/
theorem signature_of_squareCost_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 3) (hu : 2 ≤ charge X)
    (hnp : vertexSurplus X = 3 → ∀ (R : Set E) (a : E), ¬ IsPyramid X R a)
    (h0 : squareCost X = 0) :
    vertexSurplus X = 3 ∧ toricG2 X = 0 ∧
      ((charge X = 2 ∧ flagDefect X = 1 ∧ facetSurplus X = 2) ∨
        (charge X = 4 ∧ squareRemainder X = 0 ∧
          ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5)) := by
  have h1 := hX.one_le_vertexSurplus_of_two_le_charge h4 hu
  have hκ := hX.squareCost_eq_of_finrank_eq_four h4
  have hρ0 := hX.squareRemainder_nonneg
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hg := hX.toricG2_nonneg (by omega)
  have hvc : vertexSurplus X = 1 ∨ vertexSurplus X = 2 ∨ vertexSurplus X = 3 := by omega
  rcases hvc with hv1 | hv2 | hv3
  · rw [hv1] at hκ
    omega
  · exfalso
    by_cases hu2 : charge X = 2
    · have := (hX.squareCost_eq_of_vertexSurplus_eq_two h4 hv2 hu2).2.2
      have hs : 0 ≤ squareCount X := Int.natCast_nonneg _
      omega
    · rw [hv2] at hκ
      omega
  · have hnp3 := hnp hv3
    by_cases hu3 : charge X ≤ 3
    · have hc := hX.squareCost_eq_of_vertexSurplus_eq_three h4 hv3 hu hu3 hnp3
      have hu2 : charge X = 2 := by omega
      have hg0 : toricG2 X = 0 := by omega
      refine ⟨hv3, hg0, Or.inl ⟨hu2, ?_⟩⟩
      have hid := hX.toricG2_eq_of_finrank_eq_four h4
      have hz := hX.flagDefect_nonneg h4
      have hz3 := hX.flagDefect_le_three_or_of_charge_eq_two h4 hu2
      rw [hv3, hg0, hu2] at hid
      omega
    · by_cases hu4 : charge X = 4
      · have hne := hX.squareRemainder_ne
        rw [hv3, hu4] at hκ
        have hρ : squareRemainder X = 0 := by omega
        exact ⟨hv3, hX.toricG2_eq_zero_of_squareRemainder_eq_zero h4 hv3 hu4 hnp3 hρ,
          Or.inr ⟨hu4, hρ, hX.ncard_extremePoints_facet_le_five_of_squareRemainder_eq_zero
            h4 hv3 hu4 hnp3 hρ⟩⟩
      · exfalso
        rw [hv3] at hb hκ
        omega

end PolytopeSet

end KalaiD5

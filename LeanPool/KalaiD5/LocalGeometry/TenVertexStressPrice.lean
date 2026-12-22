/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.StressPrices
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress

/-!
# The ten-vertex stress price

Write `v = vertexSurplus X`, `e = facetSurplus X`, `u = charge X`, `z = flagDefect X`,
`g = toricG2 X`; `X` is a polytope of dimension `4` with at most ten vertices (`v ≤ 5`).
* `PolytopeSet.four_mul_toricG2_le_of_ten` (a): `4 g ≤ 3 u + v`.
* `PolytopeSet.toricG2_le_charge_of_ten` (b): if `u > 0` then `g ≤ u`.

Proof: for `v ≤ 4` the nine-vertex stress price (`four_mul_toricG2_le_of_nine`) and the diagonal
bound `4 g ≤ 2 u + v² - 3 v` give the claim; at `v = 5`, `u ≤ 2` is
`toricG2_le_one_of_charge_le_two`,
`u = 0` is excluded by `signature_of_charge_eq_zero`, and the diagonal bound settles `u ≥ 4`
and `u = 3`, `g ≤ 3`. The remaining case `(v, u, g) = (5, 3, 4)` is excluded by the private
lemma `not_ten_five_three_four` from `g = v - 3 e + z + u`, `0 ≤ z ≤ 3 u` and the defect form of
packing `2 (u + 2 z + v) ≤ e (e + 7)`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- Step 3: `(v, u, g) = (5, 3, 4)` does not occur for a
four-polytope. -/
private theorem not_ten_five_three_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ¬ (vertexSurplus X = 5 ∧ charge X = 3 ∧ toricG2 X = 4) := by
  rintro ⟨hv, hu, hg⟩
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hz3 := hX.flagDefect_le_three_mul_charge h4
  have hP := hX.charge_add_two_mul_le_packing h4
  have hz0 := hX.flagDefect_nonneg h4
  rw [hv, hu] at hP hid
  rw [hu] at hz3
  rw [hg] at hid
  have he4 : facetSurplus X ≤ 4 := by omega
  have he2 : 2 ≤ facetSurplus X := by omega
  nlinarith

/-- **(b)**: a four-polytope with at most ten vertices (`v ≤ 5`)
and positive charge has `g ≤ u`. -/
theorem toricG2_le_charge_of_ten (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h10 : vertexSurplus X ≤ 5) (hu : 0 < charge X) : toricG2 X ≤ charge X := by
  have hB := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hv0 := hX.vertexSurplus_nonneg h4
  have hN := hX.not_ten_five_three_four h4
  rcases le_or_gt (charge X) 2 with hu2 | hu2
  · have := hX.toricG2_le_one_of_charge_le_two h4 h10 hu2
    omega
  · have hv : vertexSurplus X = 0 ∨ vertexSurplus X = 1 ∨ vertexSurplus X = 2 ∨
        vertexSurplus X = 3 ∨ vertexSurplus X = 4 ∨ vertexSurplus X = 5 := by omega
    rcases hv with hv | hv | hv | hv | hv | hv <;> rw [hv] at hB <;> norm_num at hB <;> omega

/-- **(a)**: a four-polytope with at most ten vertices (`v ≤ 5`)
has `4 g ≤ 3 u + v`. -/
theorem four_mul_toricG2_le_of_ten (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h10 : vertexSurplus X ≤ 5) : 4 * toricG2 X ≤ 3 * charge X + vertexSurplus X := by
  have hu0 := hX.charge_nonneg_of_finrank_eq_four h4
  have hv0 := hX.vertexSurplus_nonneg h4
  rcases hu0.eq_or_lt with hu | hu
  · obtain ⟨-, h | h | h⟩ := hX.signature_of_charge_eq_zero h4 hu.symm h10 <;> omega
  · have := hX.toricG2_le_charge_of_ten h4 h10 hu
    rcases le_or_gt (vertexSurplus X) 4 with hv | hv
    · have := hX.four_mul_toricG2_le_of_nine h4 hv
      split_ifs at this <;> omega
    · have hB := hX.four_mul_toricG2_le_of_finrank_eq_four h4
      have hv5 : vertexSurplus X = 5 := by omega
      rw [hv5] at hB ⊢
      norm_num at hB
      omega

end PolytopeSet

end KalaiD5

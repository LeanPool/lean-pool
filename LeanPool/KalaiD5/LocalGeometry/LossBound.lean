/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress

/-!
# The facet loss and the loss bound at the ten-vertex cap

For a four-polytope `X` write `v, u, z, e, g` for `vertexSurplus`, `charge`, `flagDefect`,
`facetSurplus`, `toricG2`, all in `ℤ`. The *loss* is `λ = 4 e - v` (`facetLoss`).
* `facetLoss_neg`: `λ(-X) = λ(X)`, so `pairLift facetLoss facetLoss_neg` is defined.
* `facetLoss_eq` (a): `λ = e + u + z - g`, from `g = v - 3 e + z + u`.
* `facetLoss_nonneg` (a): `λ ≥ 0` at the cap `v ≤ 5`, from `2 (2 u + z + v) ≤ e (e + 7)`.
* `three_mul_charge_add_le_two_mul_facetLoss` (b): `2 λ ≥ 3 u + 2 z` for `u ≤ 2`.
* `two_mul_charge_add_le_facetLoss` (c): `λ ≥ 2 u + z` for `u ≤ 1`.
* `fifteen_le_facetLoss` (d): `λ ≥ 15` if `u + 2 z ≥ 21`, from `2 (u + 2 z + v) ≤ e (e + 7)`.

Clauses (b) and (c) split on `u ∈ {0, 1, 2}`: at `u = 0` the list `signature_of_charge_eq_zero`,
at `u ∈ {1, 2}` the bound `g ≤ 1` of `toricG2_le_one_of_charge_le_two`, the exceptional signature
`signature_of_charge_eq_one_of_toricG2_pos`, and packing for a lower bound on `e`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The loss** `λ(X) = 4 e(X) - v(X)` of a four-polytope `X`, in `ℤ`, with
`e = facetSurplus X` and `v = vertexSurplus X`. -/
noncomputable def facetLoss (X : Set E) : ℤ :=
  4 * facetSurplus X - vertexSurplus X

/-- Negation preserves the loss, so `pairLift facetLoss facetLoss_neg` is defined. -/
theorem facetLoss_neg (X : Set E) : facetLoss (-X) = facetLoss X := by
  rw [facetLoss, facetLoss, facetSurplus_neg, vertexSurplus_neg]

noncomputable example (P : Set E) (k : ℕ) : AntipodalPairs P k → ℤ := pairLift facetLoss
    facetLoss_neg

namespace PolytopeSet

/-- **Loss bound (a)**, the identity: `λ = e + u + z - g` for a four-polytope. -/
theorem facetLoss_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    facetLoss X = facetSurplus X + charge X + flagDefect X - toricG2 X := by
  rw [facetLoss, hX.toricG2_eq_of_finrank_eq_four h4]
  ring

/-- **Loss bound (a)**: a four-polytope with at most ten vertices (`v ≤ 5`) has `λ ≥ 0`, that
is `v ≤ 4 e`. -/
theorem facetLoss_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h10 : vertexSurplus X ≤ 5) : 0 ≤ facetLoss X := by
  have hp := hX.two_mul_charge_add_le_packing h4
  have hu := hX.charge_nonneg_of_finrank_eq_four h4
  have hz := hX.flagDefect_nonneg h4
  have hv := hX.vertexSurplus_nonneg h4
  have he := hX.facetSurplus_nonneg h4
  rw [facetLoss]
  rcases (show facetSurplus X = 0 ∨ facetSurplus X = 1 ∨ 2 ≤ facetSurplus X by omega)
    with h | h | h
  · rw [h] at hp ⊢
    omega
  · rw [h] at hp ⊢
    omega
  · omega

/-- **Loss bound (b)**: at the cap `v ≤ 5` and charge `u ≤ 2`, `2 λ ≥ 3 u + 2 z`; equivalently
`2 g + u ≤ 2 e`. -/
theorem three_mul_charge_add_le_two_mul_facetLoss (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h10 : vertexSurplus X ≤ 5) (hu : charge X ≤ 2) :
    3 * charge X + 2 * flagDefect X ≤ 2 * facetLoss X := by
  rw [hX.facetLoss_eq h4]
  have hp := hX.two_mul_charge_add_le_packing h4
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hu0 := hX.charge_nonneg_of_finrank_eq_four h4
  have hz := hX.flagDefect_nonneg h4
  have hv := hX.vertexSurplus_nonneg h4
  have he := hX.facetSurplus_nonneg h4
  rcases (show charge X = 0 ∨ 1 ≤ charge X by omega) with h | h
  · obtain ⟨-, h' | h' | h'⟩ := hX.signature_of_charge_eq_zero h4 h h10 <;> omega
  · have hg := hX.toricG2_le_one_of_charge_le_two h4 h10 hu
    rcases (show facetSurplus X = 0 ∨ facetSurplus X = 1 ∨ 2 ≤ facetSurplus X by omega)
      with he' | he' | he'
    · rw [he'] at hp
      omega
    · rw [he'] at hp hid
      rcases (show toricG2 X ≤ 0 ∨ toricG2 X = 1 by omega) with hg' | hg'
      · omega
      · obtain ⟨-, -, he2, -⟩ :=
          hX.signature_of_charge_eq_one_of_toricG2_pos h4 h10 (by omega) (by omega)
        omega
    · omega

/-- **Loss bound (c)**: at the cap `v ≤ 5` and charge `u ≤ 1`, `λ ≥ 2 u + z`; at `u = 1` this
is the unit bound `λ ≥ 2 + z`. -/
theorem two_mul_charge_add_le_facetLoss (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h10 : vertexSurplus X ≤ 5) (hu : charge X ≤ 1) :
    2 * charge X + flagDefect X ≤ facetLoss X := by
  rw [hX.facetLoss_eq h4]
  have hp := hX.two_mul_charge_add_le_packing h4
  have hu0 := hX.charge_nonneg_of_finrank_eq_four h4
  have hz := hX.flagDefect_nonneg h4
  have hv := hX.vertexSurplus_nonneg h4
  have he := hX.facetSurplus_nonneg h4
  rcases (show charge X = 0 ∨ charge X = 1 by omega) with h | h
  · obtain ⟨-, h' | h' | h'⟩ := hX.signature_of_charge_eq_zero h4 h h10 <;> omega
  · have hg := hX.toricG2_le_one_of_charge_le_two h4 h10 (by omega)
    rcases (show toricG2 X ≤ 0 ∨ toricG2 X = 1 by omega) with hg' | hg'
    · rcases (show facetSurplus X = 0 ∨ 1 ≤ facetSurplus X by omega) with he' | he'
      · rw [he'] at hp
        omega
      · omega
    · obtain ⟨-, -, he2, -⟩ :=
        hX.signature_of_charge_eq_one_of_toricG2_pos h4 h10 h (by omega)
      omega

/-- **Loss bound (d)**: at the cap `v ≤ 5`, if `u + 2 z ≥ 21` then `λ ≥ 15` (and `e ≥ 4`); in
particular this holds if `u = 3` and `z = 9`. -/
theorem fifteen_le_facetLoss (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h10 : vertexSurplus X ≤ 5) (h21 : 21 ≤ charge X + 2 * flagDefect X) :
    15 ≤ facetLoss X := by
  have hp := hX.charge_add_two_mul_le_packing h4
  have hv := hX.vertexSurplus_nonneg h4
  have he := hX.facetSurplus_nonneg h4
  rw [facetLoss]
  rcases (show facetSurplus X ≤ 3 ∨ facetSurplus X = 4 ∨ 5 ≤ facetSurplus X by omega)
    with he' | he' | he'
  · nlinarith
  · rw [he'] at hp ⊢
    omega
  · omega

end PolytopeSet

end KalaiD5

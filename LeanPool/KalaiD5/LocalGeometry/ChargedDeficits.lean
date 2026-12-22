/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Counting.LocalPolar
public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.LocalGeometry.ReducedPalette
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.LocalGeometry.StressPrices
public import LeanPool.KalaiD5.LocalGeometry.UpgradePrice
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# Charged-deficit equalities for four-polytopes with at most nine vertices

Let `X` be a polytope of dimension `4` with `v = vertexSurplus X ≤ 4`, `u = charge X`,
`e = facetSurplus X`, `g = toricG2 X`.

* `PolytopeSet.signature_of_saturated`: the face vector `(8, 19, 20, 9)` forces
  `(v, u, z, e, g) = (3, 3, 6, 4, 0)`.
* `PolytopeSet.charged_deficit_of_vertexSurplus_eq_charge_add_one` (a): at `v = u + 1` and `u > 0`,
  `e = u`, `g ≤ 1`, `g ≤ u - 1`, and `u - 1 - g = 0` iff `(u, g) ∈ {(1, 0), (2, 1)}`.
* `PolytopeSet.charged_deficit_of_vertexSurplus_eq_charge` (b): at `v = u`, `e ≤ u + 1`, and
  `e = u + 1` forces `(u, g) = (3, 0)` or `u = 4`.
* `PolytopeSet.two_le_charge_sub_one_sub_toricG2_of_upgrade`: if moreover `e = u + 1` and `g ≤ 1`,
  then `2 ≤ u - 1 - g`.

The reduced excess price `3 e + v ≤ 5 u` (Step 1, private) comes from
`reduced_palette_of_charge_eq_one`
at `u = 1` and from `upgrade_price_cases` otherwise. All quantities are natural numbers; the
subtractions `u - 1 - g` are truncated, which is harmless here because `g ≤ u - 1`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- (b) The signature clause of the saturated prism lemma (a): face vector `(8, 19, 20, 9)` forces
`C₈ = (3, 3, 6, 4, 0)`. -/
theorem signature_of_saturated (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h8 : (extremePoints ℝ X).ncard = 8) (h19 : Nat.card {K : Face X // K.rank = 2} = 19)
    (h9 : Nat.card {K : Face X // K.rank = 4} = 9) :
    vertexSurplus X = 3 ∧ charge X = 3 ∧ flagDefect X = 6 ∧ facetSurplus X = 4 ∧
      toricG2 X = 0 := by
  have hv : vertexSurplus X = 3 := by simp only [vertexSurplus]; omega
  have hu : charge X = 3 := by simp only [charge]; omega
  have he : facetSurplus X = 4 := by simp only [facetSurplus]; omega
  obtain ⟨Y, hY, hY4, -, -, -, huY, hzY, hgY⟩ := hX.exists_polar_signature h4
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hg0 := hX.toricG2_nonneg (by omega)
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  rw [hv, hu] at hb
  have huY2 : charge Y = 2 := by omega
  rcases hY.flagDefect_le_three_or_of_charge_eq_two hY4 huY2 with h | ⟨h, -⟩ <;>
    refine ⟨hv, hu, ?_, he, ?_⟩ <;> nlinarith

/-- Step 1: the reduced excess price `3 e + v ≤ 5 u` at `v ∈ {u, u + 1}`. -/
private theorem excess_price_of_vertexSurplus_le (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : vertexSurplus X ≤ 4) (hu : 0 < charge X)
    (hv : vertexSurplus X ≤ charge X + 1) (hv' : charge X ≤ vertexSurplus X) :
    3 * facetSurplus X + vertexSurplus X ≤ 5 * charge X := by
  by_cases hu1 : charge X = 1
  · have h9' : (extremePoints ℝ X).ncard ≤ 9 := by simp only [vertexSurplus] at h9; omega
    rcases hX.reduced_palette_of_charge_eq_one h4 h9' (fun h ↦ by omega) hu1 with
      ⟨-, hv1, -, he1, -⟩ | ⟨-, hv1, -, he1, -⟩ <;> omega
  · rcases hX.upgrade_price_cases h4 h9 (by omega) with h | h | h <;> omega

/-- (a) `v = u + 1`. -/
theorem charged_deficit_of_vertexSurplus_eq_charge_add_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : vertexSurplus X ≤ 4) (hu : 0 < charge X)
    (hv : vertexSurplus X = charge X + 1) :
    facetSurplus X = charge X ∧ toricG2 X ≤ 1 ∧ toricG2 X ≤ charge X - 1 ∧
      (charge X - 1 - toricG2 X = 0 ↔
        (charge X = 1 ∧ toricG2 X = 0) ∨ (charge X = 2 ∧ toricG2 X = 1)) := by
  have hup := excess_price_of_vertexSurplus_le hX h4 h9 hu (by omega) (by omega)
  have hg := hX.toricG2_le_charge_sub_one_of_nine h4 h9 hu
  have hgu := hX.charge_stress_price_of_nine h4 h9
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hz := hX.flagDefect_nonneg h4
  have hg0 := hX.toricG2_nonneg (by omega)
  have hpack := hX.disjointFacetPairs_add_le_charge h4
  have hd : (0 : ℤ) ≤ (disjointFacetPairs X : ℤ) := by positivity
  have he0 := hX.facetSurplus_nonneg h4
  have hg1 : toricG2 X ≤ 1 := by split_ifs at hgu <;> omega
  refine ⟨?_, hg1, hg, by omega⟩
  rcases (by omega : facetSurplus X ≤ 2 ∨ 3 ≤ facetSurplus X) with he2 | he3
  · have : facetSurplus X = 0 ∨ facetSurplus X = 1 ∨ facetSurplus X = 2 := by omega
    rcases this with h | h | h <;> rw [h] at hpack <;> omega
  · omega

/-- (b) `v = u`. -/
theorem charged_deficit_of_vertexSurplus_eq_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : vertexSurplus X ≤ 4) (hu : 0 < charge X)
    (hv : vertexSurplus X = charge X) :
    facetSurplus X ≤ charge X + 1 ∧
      (facetSurplus X = charge X + 1 → (charge X = 3 ∧ toricG2 X = 0) ∨ charge X = 4) := by
  have hup := excess_price_of_vertexSurplus_le hX h4 h9 hu (by omega) (by omega)
  refine ⟨by omega, fun he ↦ ?_⟩
  rcases (by omega : charge X = 3 ∨ charge X = 4) with h3 | h4'
  · refine Or.inl ⟨h3, (hX.signature_of_saturated h4 ?_ ?_ ?_).2.2.2.2⟩
    · simp only [vertexSurplus] at hv; omega
    · simp only [vertexSurplus, charge] at hv h3; omega
    · simp only [facetSurplus, charge] at he h3; omega
  · exact Or.inr h4'

/-- (b) An upgrade with `g ≤ 1` has `ℓ = u - 1 - g ≥ 2`. -/
theorem two_le_charge_sub_one_sub_toricG2_of_upgrade (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : vertexSurplus X ≤ 4) (hu : 0 < charge X)
    (hv : vertexSurplus X = charge X) (he : facetSurplus X = charge X + 1)
    (hg : toricG2 X ≤ 1) : 2 ≤ charge X - 1 - toricG2 X := by
  rcases (hX.charged_deficit_of_vertexSurplus_eq_charge h4 h9 hu hv).2 he with
    ⟨h3, h0⟩ | h4' <;> omega

end PolytopeSet

end KalaiD5

/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.EightFacetPackingGap
public import LeanPool.KalaiD5.LocalGeometry.ForbiddenNine
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.LocalGeometry.SimpleTetrahedron
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures

/-!
# Local stress prices

Let `X` be a polytope of dimension `4` with at most nine vertices (`v = vertexSurplus X ≤ 4`), and
write `u` for `charge X`, `g` for `toricG2 X` and `δ` for the product correction
`if v = 4 ∧ u = 0 then 1 else 0`. Then `u ≥ 2 g - 2 · 1_{g ≥ 3} - 2 δ` and `4 g ≤ 3 u + 4 δ`, and if
`u > 0` then `g ≤ u - 1`. Moreover `v = 4 ∧ u = 0` holds exactly for type `D = Δ₂ × Δ₂`, with no
bound on the vertex number.

* `PolytopeSet.charge_stress_price_of_nine`, `PolytopeSet.four_mul_toricG2_le_of_nine`,
  `PolytopeSet.toricG2_le_charge_sub_one_of_nine`: Steps 1-5 of the proof. The core is
  `PolytopeSet.stress_core` (`u ≥ 1`): `u ≤ 2` or `g ≤ 1` gives the price directly (Step 2, with
  `signature_of_charge_eq_one`, `signature_of_charge_eq_one_of_nine`,
  `toricG2_le_one_of_charge_le_two`); at `g = 2`, `u = 3` the bounds `4 g ≤ 2 u + v² - 3 v`,
  `3 e + g ≤ v + 4 u`, packing `D + 2 g + 2 u ≤ e (e + 1)` and the identity `g = v - 3 e + z + u`
  leave `(v, u, z, e, g) = (4, 3, 4, 3, 2)` or `(4, 3, 7, 4, 2)`, excluded by
  `not_signature_four_three_four_three_two` and `not_signature_four_three_four` (Step 3); for
  `g ≥ 3` the bound `4 g ≤ 2 u + v² - 3 v ≤ 2 u + 4` suffices (Step 4).
* `PolytopeSet.vertexSurplus_eq_four_and_charge_eq_zero_iff`: Step 1, by
  `signature_of_charge_eq_zero`, `combEquiv_typeD_of_toricG2_pos` and `CombEquiv.signature_typeD`.

The only hypotheses are `PolytopeSet X`, the dimension `4` and, where stated, `v ≤ 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- Step 3 (`g = 2`, `u = 3`): a four-polytope with `v ≤ 4`, charge `3` and stress `2` does not
exist. -/
private theorem false_of_charge_three_toricG2_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : vertexSurplus X ≤ 4) (hu : charge X = 3)
    (hg : toricG2 X = 2) : False := by
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hc := hX.toricG2_le_of_finrank_eq_four h4
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hpack := hX.disjointFacetPairs_add_le_charge h4
  have hD : (0 : ℤ) ≤ disjointFacetPairs X := Int.natCast_nonneg _
  have hz := hX.flagDefect_nonneg h4
  have hv0 := hX.vertexSurplus_nonneg h4
  have hc' : 3 * facetSurplus X + toricG2 X ≤ vertexSurplus X + 4 * charge X := by
    simp only [charge, vertexSurplus, facetSurplus] at hc ⊢
    omega
  have h1 := hX.not_signature_four_three_four_three_two h4
  have h2 := hX.not_signature_four_three_four h4
  rw [hu, hg] at hid hc' hb hpack
  generalize vertexSurplus X = v at *
  generalize facetSurplus X = e at *
  generalize flagDefect X = z at *
  generalize charge X = u at *
  generalize toricG2 X = g at *
  have hv : v = 4 := by interval_cases v <;> omega
  have he3 : 3 ≤ e := by nlinarith
  have he4 : e ≤ 4 := by omega
  subst hv hu hg
  interval_cases e <;> omega

/-- Steps 2-4 for a charged facet: if `v ≤ 4` and `u ≥ 1`, then `u ≥ 2 g - 2 · 1_{g ≥ 3}` and
`4 g ≤ 3 u`. -/
private theorem stress_core (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h9 : vertexSurplus X ≤ 4) (hu : 0 < charge X) :
    2 * toricG2 X - 2 * (if 3 ≤ toricG2 X then (1 : ℤ) else 0) ≤ charge X ∧
      4 * toricG2 X ≤ 3 * charge X := by
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hv0 := hX.vertexSurplus_nonneg h4
  have hq : vertexSurplus X ^ 2 - 3 * vertexSurplus X ≤ 4 := by nlinarith
  have hg0 := hX.toricG2_nonneg (by omega)
  have hle1 : charge X ≤ 2 → toricG2 X ≤ 1 := fun h ↦
    hX.toricG2_le_one_of_charge_le_two h4 (by omega) h
  have hu1 : charge X = 1 → toricG2 X = 0 := fun h ↦ by
    by_cases hv : vertexSurplus X ≤ 3
    · exact (hX.signature_of_charge_eq_one h4 h hv).2.1
    · exact (hX.signature_of_charge_eq_one_of_nine h4 h (by omega)).2.2
  have h33 : charge X = 3 → toricG2 X ≠ 2 := fun h hg ↦
    hX.false_of_charge_three_toricG2_two h4 h9 h hg
  split_ifs with hg3
  · omega
  · omega

/-- **Charge price**: a four-polytope with at most nine vertices has
`u ≥ 2 g - 2 · 1_{g ≥ 3} - 2 δ`, where `δ = 1` if `v = 4` and `u = 0`, and `δ = 0` otherwise. -/
theorem charge_stress_price_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h9 : vertexSurplus X ≤ 4) :
    2 * toricG2 X - 2 * (if 3 ≤ toricG2 X then (1 : ℤ) else 0) -
        2 * (if vertexSurplus X = 4 ∧ charge X = 0 then (1 : ℤ) else 0) ≤ charge X := by
  have hu0 := hX.charge_nonneg_of_finrank_eq_four h4
  rcases hu0.eq_or_lt with hu | hu
  · obtain ⟨-, h | h | h⟩ := hX.signature_of_charge_eq_zero h4 hu.symm (by omega) <;>
      split_ifs <;> omega
  · have := (hX.stress_core h4 h9 hu).1
    split_ifs at this ⊢ <;> omega

/-- **Stress bound**: a four-polytope with at most nine vertices has
`4 g ≤ 3 u + 4 δ`, with `δ` as in `charge_stress_price_of_nine`. -/
theorem four_mul_toricG2_le_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h9 : vertexSurplus X ≤ 4) :
    4 * toricG2 X ≤
      3 * charge X + 4 * (if vertexSurplus X = 4 ∧ charge X = 0 then (1 : ℤ) else 0) := by
  have hu0 := hX.charge_nonneg_of_finrank_eq_four h4
  rcases hu0.eq_or_lt with hu | hu
  · obtain ⟨-, h | h | h⟩ := hX.signature_of_charge_eq_zero h4 hu.symm (by omega) <;>
      split_ifs <;> omega
  · have := (hX.stress_core h4 h9 hu).2
    split_ifs <;> omega

/-- **Charged facets**: a four-polytope with at most nine vertices and
positive charge has `g ≤ u - 1`. -/
theorem toricG2_le_charge_sub_one_of_nine (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : vertexSurplus X ≤ 4) (hu : 0 < charge X) :
    toricG2 X ≤ charge X - 1 := by
  have := (hX.stress_core h4 h9 hu).2
  omega

/-- **Product correction**: `v = 4` and `u = 0` hold exactly for polytopes
of type `D = Δ₂ × Δ₂` (no bound on the vertex number is needed). -/
theorem vertexSurplus_eq_four_and_charge_eq_zero_iff (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    vertexSurplus X = 4 ∧ charge X = 0 ↔ CombEquiv X (simplexModel 2 ×ˢ simplexModel 2) := by
  refine ⟨fun ⟨hv, hu⟩ ↦ ?_, fun hD ↦ ?_⟩
  · obtain ⟨-, h | h | h⟩ := hX.signature_of_charge_eq_zero h4 hu (by omega)
    · omega
    · omega
    · refine (hX.combEquiv_typeD_of_toricG2_pos h4 hu ?_ (by omega)).1
      simp only [vertexSurplus] at hv
      omega
  · obtain ⟨-, hv, hu, -⟩ := CombEquiv.signature_typeD hX h4 hD
    exact ⟨hv, hu⟩

end PolytopeSet

end KalaiD5

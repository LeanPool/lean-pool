/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ForbiddenNine
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.SimpleTetrahedron
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress

/-!
# The excess price at the nine-vertex cap

For a polytope `X` of dimension `4` write `v = vertexSurplus X`, `u = charge X`, `z = flagDefect X`,
`e = facetSurplus X` and `g = toricG2 X`. Under `v ≤ 4` and `u ≥ 2`:
* `upgrade_price_cases`: `3 e + v ≤ 5 u`, or the signature `(v, u, z, e, g) = (4, 2, 6, 4, 0)`
  (`H₆`), or `(4, 2, 3, 3, 0)` (the prism core);
* `upgrade_price`: `3 e + v ≤ 5 u + 6 h + 3 η`, with `h` and `η` the indicators of the two
  exceptional signatures.

The exceptions are conclusions, not hypotheses. The proof passes to the intrinsic polar `Y` of
`exists_polar_signature`, with `u* = u + v - e`, `z* = z + 3 (v - e)` and `g(Y) = g`, and applies
the small-charge rules to `Y` for `u* ≤ 3`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **case form** a four-polytope with `v ≤ 4` and `u ≥ 2` has
`3 e + v ≤ 5 u`, unless its signature `(v, u, z, e, g)` is `(4, 2, 6, 4, 0)` (`H₆`) or
`(4, 2, 3, 3, 0)` (the prism core). -/
theorem upgrade_price_cases (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h9 : vertexSurplus X ≤ 4) (hu : 2 ≤ charge X) :
    3 * facetSurplus X + vertexSurplus X ≤ 5 * charge X ∨
      (vertexSurplus X = 4 ∧ charge X = 2 ∧ flagDefect X = 6 ∧ facetSurplus X = 4 ∧
        toricG2 X = 0) ∨
      (vertexSurplus X = 4 ∧ charge X = 2 ∧ flagDefect X = 3 ∧ facetSurplus X = 3 ∧
        toricG2 X = 0) := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨hlt, hH, hP⟩ := hcon
  obtain ⟨Y, hY, hY4, hcard, hvY, heY, huY, hzY, hgY⟩ := hX.exists_polar_signature h4
  have hid := toricG2_eq_of_finrank_eq_four hX h4
  have hg0 : 0 ≤ toricG2 X := toricG2_nonneg hX (by omega)
  have hv0 := vertexSurplus_nonneg hX h4
  have he0 := facetSurplus_nonneg hX h4
  have hu0 := hY.charge_nonneg_of_finrank_eq_four hY4
  have hz0 := flagDefect_nonneg hX h4
  have hbound := four_mul_toricG2_le_of_finrank_eq_four hX h4
  have hus : charge Y ≤ 3 := by omega
  have hcY : charge Y = 0 ∨ charge Y = 1 ∨ charge Y = 2 ∨ charge Y = 3 := by omega
  rcases hcY with h0 | h1 | h2 | h3
  · have := flagDefect_eq_zero_of_charge_eq_zero hY hY4 h0
    omega
  · have := flagDefect_le_one_of_charge_eq_one hY hY4 h1
    omega
  · rcases flagDefect_le_three_or_of_charge_eq_two hY hY4 h2 with h | ⟨h6, -⟩
    · omega
    · have hcard' : (extremePoints ℝ Y).ncard ≤ 12 := by
        have : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
        omega
      have hg := toricG2_eq_zero_of_flagDefect_eq_six hY hY4 h2 h6 hcard'
      omega
  · by_cases hs : vertexSurplus X = 4 ∧ charge X = 3 ∧ facetSurplus X = 4
    · exact not_signature_four_three_four hX h4 hs
    · have hv4 : vertexSurplus X = 4 := by omega
      have hu2 : charge X = 2 := by omega
      rw [hv4] at hbound
      norm_num at hbound
      rcases flagDefect_le_three_or_of_charge_eq_two hX h4 hu2 with h | ⟨h6, -⟩
      · omega
      · omega

/-- a four-polytope with `v ≤ 4` and `u ≥ 2` has
`3 e + v ≤ 5 u + 6 h + 3 η`, where `h = 1` exactly at the signature `(v, u, z, e, g) =
(4, 2, 6, 4, 0)` (`H₆`) and `η = 1` exactly at `(4, 2, 3, 3, 0)` (the prism core). -/
theorem upgrade_price (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h9 : vertexSurplus X ≤ 4) (hu : 2 ≤ charge X) :
    3 * facetSurplus X + vertexSurplus X ≤ 5 * charge X +
      6 * (if vertexSurplus X = 4 ∧ charge X = 2 ∧ flagDefect X = 6 ∧ facetSurplus X = 4 ∧
        toricG2 X = 0 then (1 : ℤ) else 0) +
      3 * (if vertexSurplus X = 4 ∧ charge X = 2 ∧ flagDefect X = 3 ∧ facetSurplus X = 3 ∧
        toricG2 X = 0 then (1 : ℤ) else 0) := by
  rcases hX.upgrade_price_cases h4 h9 hu with h | h | h <;> split_ifs <;> omega

end PolytopeSet

end KalaiD5

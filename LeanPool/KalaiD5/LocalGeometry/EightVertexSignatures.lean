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
public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# Signatures of four-polytopes with eight vertices

Write `v = vertexSurplus X`, `u = charge X`, `e = facetSurplus X`, `z = flagDefect X` and
`g = toricG2 X` for a four-polytope `X`, so `v = 3` means `f₀ = 8`.
* `PolytopeSet.signature_of_charge_eq_two_of_eight`: `v = 3`, `u = 2` give `e = 2`, `z = g + 1` and
  `g ∈ {0, 1}` (the signatures `P₀`, `P₁`). From `g = v - 3e + z + u`, `4g ≤ 2u + v² - 3v`,
  `0 ≤ z`, `0 ≤ g` and `z ≤ 3` or `z = g + 1`.
* `PolytopeSet.signature_of_three_le_charge_of_facetSurplus_le_two`: `v = 3`, `u ≥ 3`, `e ≤ 2` give
  `u = 3`, `z = 0`, `e = 2`, `g = 0` (the signature `H₀`), by the packing inequality `D + e ≤ u`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The full facet prices corollary, Step 2: `v = 3`, `u = 2` give `P₀` or `P₁`. -/
theorem PolytopeSet.signature_of_charge_eq_two_of_eight {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 3) (hu : charge X = 2) :
    facetSurplus X = 2 ∧ flagDefect X = toricG2 X + 1 ∧ (toricG2 X = 0 ∨ toricG2 X = 1) := by
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hg0 := hX.toricG2_nonneg (by omega)
  have hz0 := hX.flagDefect_nonneg h4
  have hdiag : 4 * toricG2 X ≤ 4 := by
    have := hX.four_mul_toricG2_le_of_finrank_eq_four h4
    rw [hv, hu] at this
    norm_num at this
    linarith
  rcases hX.flagDefect_le_three_or_of_charge_eq_two h4 hu with h | ⟨h, -⟩ <;> omega

/-- The full facet prices corollary, Step 3: `v = 3`, `u ≥ 3`, `e ≤ 2` give `H₀`. -/
theorem PolytopeSet.signature_of_three_le_charge_of_facetSurplus_le_two {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 3)
    (hu : 3 ≤ charge X) (he : facetSurplus X ≤ 2) :
    charge X = 3 ∧ flagDefect X = 0 ∧ facetSurplus X = 2 ∧ toricG2 X = 0 := by
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hg0 := hX.toricG2_nonneg (by omega)
  have he0 := hX.facetSurplus_nonneg h4
  have hpack := hX.disjointFacetPairs_add_le_charge h4
  have hD : (0 : ℤ) ≤ disjointFacetPairs X := Int.natCast_nonneg _
  rcases (by omega : facetSurplus X = 0 ∨ facetSurplus X = 1 ∨ facetSurplus X = 2) with
    h | h | h <;> rw [h] at hpack <;> omega

end KalaiD5

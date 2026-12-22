/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.UpgradePrice

/-!
# Nine-vertex signatures of charge two

For a polytope `X` of dimension `4` with `v = vertexSurplus X = 4` (nine vertices) and charge
`u = charge X = 2`, exactly one of the following holds:
* `(v, u, z, e, g) = (4, 2, g, 2, g)` with `g ∈ {0, 1}`;
* the signature `H₆`, `(4, 2, 6, 4, 0)`;
* the prism core, `(4, 2, 3, 3, 0)`.

`PolytopeSet.signature_of_charge_eq_two_of_nine` is the case form. The last two signatures are
conclusions, written as in `IsReducedShore`; no value or bound of `e`, `z`, `g` is a hypothesis.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The nine charge two signatures corollary.** A four-polytope with nine vertices (`v = 4`) and
charge
two has the signature `(4, 2, g, 2, g)` with `g ∈ {0, 1}`, or the signature `H₆`
`(4, 2, 6, 4, 0)`, or the prism core `(4, 2, 3, 3, 0)`. -/
theorem PolytopeSet.signature_of_charge_eq_two_of_nine (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : vertexSurplus X = 4) (hu : charge X = 2) :
    (facetSurplus X = 2 ∧ flagDefect X = toricG2 X ∧ (toricG2 X = 0 ∨ toricG2 X = 1)) ∨
      (vertexSurplus X = 4 ∧ charge X = 2 ∧ flagDefect X = 6 ∧ facetSurplus X = 4 ∧
        toricG2 X = 0) ∨
      (vertexSurplus X = 4 ∧ charge X = 2 ∧ flagDefect X = 3 ∧ facetSurplus X = 3 ∧
        toricG2 X = 0) := by
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hg0 := hX.toricG2_nonneg (by omega)
  have hg1 := hX.toricG2_le_one_of_charge_le_two h4 (by omega) (by omega)
  have hz := hX.flagDefect_nonneg h4
  rcases hX.upgrade_price_cases h4 (by omega) (by omega) with h | h | h
  · left; omega
  · right; left; exact h
  · right; right; exact h

end KalaiD5

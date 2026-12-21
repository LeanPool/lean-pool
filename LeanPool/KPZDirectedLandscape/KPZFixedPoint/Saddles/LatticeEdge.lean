/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.RationalWeight
import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Support
import Mathlib.Tactic.Ring

/-! The free support cutoff and the exact integer shifts in the contour powers. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem scaledDiscreteAiry_free_eq_zero (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    (h : p - y + (n.val : ℤ) < 0) :
    scaledDiscreteAiry false ε r n y p = 0 := by
  have hedge : p + (n.val : ℤ) < y := by omega
  simp only [scaledDiscreteAiry, Bool.false_eq_true, ↓reduceIte,
    TASEP.discreteS_eq_zero_of_lt _ n y p hedge, mul_zero]

/-- A signed start shift and an output cell shift preserve the free plus exponent. -/
theorem saddles_deformWeight_free_shift (ε r : TASEP.Positive) (n : ℕ+) (y p k j : ℤ)
    {z : ℂ} (hm : 1 - z ≠ 0) :
    deformWeight false ε r n (y - k) (p - j) z =
      deformWeight false ε r n y p z * (1 - z) ^ (j - k) := by
  simp only [deformWeight, airyPlusExponent, airyMinusExponent, Bool.false_eq_true, ↓reduceIte]
  rw [show -((n.val : ℤ) + 1 + (p - j) - (y - k)) =
    -((n.val : ℤ) + 1 + p - y) + (j - k) by ring, zpow_add₀ hm]
  ac_rfl

/-- Elapsed label steps contribute one factor of the quadratic for each step. -/
theorem saddles_deformWeight_bar_shift (ε r : TASEP.Positive) (n n' : ℕ+) (d : ℕ)
    (hn : n'.val + d = n.val) (y p k j : ℤ) {z : ℂ} (hp : 1 + z ≠ 0)
    (hm : 1 - z ≠ 0) :
    deformWeight true ε r n' (y - k - 2 * (d : ℤ)) (p - j) z =
      deformWeight true ε r n y p z * ((1 + z) ^ (k - j) * (1 - z ^ 2) ^ d) := by
  have hnz : (n'.val : ℤ) + (d : ℤ) = (n.val : ℤ) := by exact_mod_cast hn
  have hplus : (n'.val : ℤ) + (p - j) - (y - k - 2 * (d : ℤ)) - 1 =
      ((n.val : ℤ) + p - y - 1) + (k - j) + (d : ℤ) := by omega
  have hminus : -(n'.val : ℤ) = -(n.val : ℤ) + (d : ℤ) := by omega
  simp only [deformWeight, airyPlusExponent, airyMinusExponent, ↓reduceIte]
  rw [hplus, hminus, zpow_add₀ hp, zpow_add₀ hp, zpow_add₀ hm, zpow_natCast,
    zpow_natCast, show 1 - z ^ 2 = (1 + z) * (1 - z) by ring, mul_pow]
  ac_rfl

end KPZDirectedLandscape.KPZFixedPoint

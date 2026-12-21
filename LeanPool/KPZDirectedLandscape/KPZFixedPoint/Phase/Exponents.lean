/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Phase.ScaledVariables
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The signed powers in MQR (2.28) and (2.29) after the change
`w = (1 - √ε ζ) / 2`. Each original integrand equals twice its scaled
weight. With `dw = -√ε dζ / 2`, the normalized contour thus carries one
common minus sign. The image of the original counterclockwise circle
remains counterclockwise, so its left branch runs downward.
-/

@[expose] public section

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Integer power at the image of the pole location `w = 1`. -/
def airyPlusExponent (bar : Bool) (n : ℕ+) (y p : ℤ) : ℤ :=
  if bar then (n.val : ℤ) + p - y - 1 else (n.val : ℤ)

/-- Signed integer power at the image of the pole location `w = 0`. -/
def airyMinusExponent (bar : Bool) (n : ℕ+) (y p : ℤ) : ℤ :=
  if bar then -(n.val : ℤ) else -((n.val : ℤ) + 1 + p - y)

/-- The scaled contour weight, retaining the original integer powers. -/
noncomputable def discreteAiryWeight (bar : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) (ζ : ℂ) : ℂ :=
  Complex.exp (-(r.val / ε.val : ℝ) * ζ) *
    (1 + (Real.sqrt ε.val : ℂ) * ζ) ^ airyPlusExponent bar n y p *
    (1 - (Real.sqrt ε.val : ℂ) * ζ) ^ airyMinusExponent bar n y p

theorem airy_exponents_sub (bar : Bool) (n : ℕ+) (y p : ℤ) :
    airyPlusExponent bar n y p - airyMinusExponent bar n y p =
      2 * (n.val : ℤ) + (p - y) + (if bar then -1 else 1) := by
  cases bar <;> simp only [airyPlusExponent, airyMinusExponent, Bool.false_eq_true,
    ↓reduceIte] <;> ring

theorem airy_exponents_add (bar : Bool) (n : ℕ+) (y p : ℤ) :
    airyPlusExponent bar n y p + airyMinusExponent bar n y p =
      -(if bar then -1 else 1) * (p - y) - 1 := by
  cases bar <;> simp only [airyPlusExponent, airyMinusExponent, Bool.false_eq_true,
    ↓reduceIte] <;> ring

private theorem airy_normalize_half_powers (u v e : ℂ) (a b k : ℤ)
    (h : -k - (a + b) = 1) :
    (u / 2) ^ a * e / ((2 : ℂ) ^ k * (v / 2) ^ (-b)) =
      2 * (e * u ^ a * v ^ b) := by
  calc
    _ = (2 : ℂ) ^ (-k - (a + b)) * (e * u ^ a * v ^ b) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
      simp only [div_eq_mul_inv, mul_zpow, inv_zpow, zpow_neg, mul_inv, inv_inv]
      ring
    _ = _ := by rw [h, zpow_one]

/-- Pointwise version of the contour substitution in MQR (2.28) and (2.29).
The factor two is paired with the half in the contour differential. -/
theorem discreteAiryWeight_eq_contour_integrands (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) (ζ : ℂ) :
    let w : ℂ := (1 - (Real.sqrt ε.val : ℂ) * ζ) / 2
    let t : ℝ := 2 * r.val / (ε.val * Real.sqrt ε.val)
    (1 - w) ^ n.val * Complex.exp (t * (w - 1 / 2)) /
        ((2 : ℂ) ^ (p - y) * w ^ ((n.val : ℤ) + 1 + p - y)) =
          2 * discreteAiryWeight false ε r n y p ζ ∧
    (1 - w) ^ (p - y + n.val - 1) * Complex.exp (t * (w - 1 / 2)) /
        ((2 : ℂ) ^ (y - p) * w ^ n.val) =
          2 * discreteAiryWeight true ε r n y p ζ := by
  dsimp only
  set z : ℂ := (Real.sqrt ε.val : ℂ) * ζ with hz
  have hw : 1 - (1 - z) / 2 = (1 + z) / 2 := by ring
  have ht : (↑(2 * r.val / (ε.val * Real.sqrt ε.val)) : ℂ) *
      ((1 - z) / 2 - 1 / 2) = -(r.val / ε.val : ℝ) * ζ := by
    have hε : (ε.val : ℂ) ≠ 0 := by exact_mod_cast ε.property.ne'
    have hδ : (Real.sqrt ε.val : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos_of_pos ε.property).ne'
    rw [hz]
    push_cast
    field_simp
    ring
  rw [hw, ht]
  simp only [discreteAiryWeight, airyPlusExponent, airyMinusExponent, Bool.false_eq_true,
    ↓reduceIte, ← zpow_natCast]
  constructor
  · simpa only [neg_neg] using
      airy_normalize_half_powers (1 + z) (1 - z) (Complex.exp (-(r.val / ε.val : ℝ) * ζ))
        (n.val : ℤ) (-((n.val : ℤ) + 1 + p - y)) (p - y) (by ring)
  · rw [show p - y + (n.val : ℤ) - 1 = (n.val : ℤ) + p - y - 1 by ring]
    simpa only [neg_neg] using
      airy_normalize_half_powers (1 + z) (1 - z) (Complex.exp (-(r.val / ε.val : ℝ) * ζ))
        ((n.val : ℤ) + p - y - 1) (-(n.val : ℤ)) (y - p) (by ring)

end KPZDirectedLandscape.KPZFixedPoint

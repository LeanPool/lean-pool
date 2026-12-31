/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Phase.Exponents
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The integer contour weight has an exact logarithmic phase on the unit disk. -/

@[expose] public section

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Logarithmic phase for the scaled contour weight near the saddle. -/
noncomputable def discreteAiryPhase (bar : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) (ζ : ℂ) : ℂ :=
  -(r.val / ε.val : ℝ) * ζ +
    (airyPlusExponent bar n y p : ℂ) * Complex.log (1 + (Real.sqrt ε.val : ℂ) * ζ) +
    (airyMinusExponent bar n y p : ℂ) * Complex.log (1 - (Real.sqrt ε.val : ℂ) * ζ)

theorem exp_discreteAiryPhase (bar : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) (ζ : ℂ) (hζ : ‖(Real.sqrt ε.val : ℂ) * ζ‖ < 1) :
    Complex.exp (discreteAiryPhase bar ε r n y p ζ) =
      discreteAiryWeight bar ε r n y p ζ := by
  set z : ℂ := (Real.sqrt ε.val : ℂ) * ζ
  have hp : 1 + z ≠ 0 := by
    intro h
    have hz : z = -1 := eq_neg_of_add_eq_zero_right h
    simp only [hz, norm_neg, norm_one, lt_self_iff_false] at hζ
  have hm : 1 - z ≠ 0 := by
    intro h
    have hz : z = 1 := (sub_eq_zero.mp h).symm
    simp only [hz, norm_one, lt_self_iff_false] at hζ
  rw [discreteAiryPhase, discreteAiryWeight, Complex.exp_add, Complex.exp_add,
    Complex.exp_intCast_mul, Complex.exp_intCast_mul, Complex.exp_log hp, Complex.exp_log hm]

end KPZDirectedLandscape.KPZFixedPoint

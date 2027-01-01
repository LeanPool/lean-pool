/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! # Phase Sector -/

@[expose] public section
namespace C182FiniteTag

/-- Every unit phase is the negative cube of a unit phase in the closed
sixty-degree sector around the positive real axis. -/
theorem unitPhase_cubic_sector (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ (1 / 2 : ℝ) ≤ q.re ∧ z = -(q ^ 3) := by
  let θ := Complex.arg (-z) / 3
  refine ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_, ?_⟩
  · rw [Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    dsimp [θ]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi (-z)) (by norm_num)
  · have exp_arg : Complex.exp ((Complex.arg (-z) : ℂ) * Complex.I) = -z := by
      simpa [norm_neg, hz] using Complex.norm_mul_exp_arg_mul_I (-z)
    have triple : (3 : ℂ) * (θ : ℂ) = (Complex.arg (-z) : ℂ) := by
      exact_mod_cast (show (3 : ℝ) * θ = Complex.arg (-z) by
        dsimp [θ]
        ring)
    have cube : Complex.exp ((θ : ℂ) * Complex.I) ^ 3 = -z := by
      rw [← Complex.exp_natCast_mul]
      simpa only [Nat.cast_ofNat, ← mul_assoc, triple] using exp_arg
    rw [cube, neg_neg]

end C182FiniteTag

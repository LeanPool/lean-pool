/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Clifford+T phase and its eighth-root identities

Lean Pool extracted the phase definitions and eighth-root identities from
`SolovayKitaevLean/QuantumInfo/Magic.lean` in Zayn Blore’s standalone release
at commit `4579418f`. The standalone module narrows the imports and uses Mathlib’s
complex-exponential identity for the two explicit phase evaluations.
-/

@[expose] public section

open Complex

namespace SolovayKitaev

/-- The T phase `e^{iπ/4}`. -/
noncomputable def tPhase : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

/-- The inverse T phase `e^{−iπ/4}`. -/
noncomputable def tPhaseInv : ℂ := Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)

lemma tPhase_mul_inv : tPhase * tPhaseInv = 1 := by
  rw [tPhase, tPhaseInv, ← Complex.exp_add,
    show ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I = 0
      from by push_cast; ring, Complex.exp_zero]

lemma tPhaseInv_mul : tPhaseInv * tPhase = 1 := by
  rw [mul_comm]
  exact tPhase_mul_inv

/-- `T² = S` at the phase level: `(e^{iπ/4})² = i`. -/
lemma tPhase_sq : tPhase * tPhase = Complex.I := by
  rw [tPhase, ← Complex.exp_add,
    show ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I
        = (Real.pi : ℂ) / 2 * Complex.I from by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

theorem tPhase_pow_eight : tPhase ^ 8 = 1 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, pow_two, tPhase_sq, show (4 : ℕ) = 2 * 2 from rfl,
    pow_mul, Complex.I_sq]
  norm_num

lemma tPhase_ne_zero : tPhase ≠ 0 := Complex.exp_ne_zero _

/-- `√2/2 = (√2)⁻¹`. -/
lemma sqrt_two_div_two : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  field_simp
  linarith [h22]

/-- The explicit value `e^{iπ/4} = (1 + i)/√2`. -/
lemma tPhase_eq : tPhase = (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) := by
  rw [tPhase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two]
  push_cast
  ring

/-- The explicit value `e^{−iπ/4} = (1 − i)/√2`. -/
lemma tPhaseInv_eq : tPhaseInv = (Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I) := by
  rw [tPhaseInv, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two]
  push_cast
  ring

end SolovayKitaev

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow

public import LeanPool.TwoHarmonicPrice.AtomicCellFunctions
public import LeanPool.TwoHarmonicPrice.C201.TiltedCellPulseLimit

/-!
# The literal twisted atomic-cell response
+
+The momenta below are defined from the actual interpolant derivatives.
+The atom value is then determined by the derivative jump; it is not a supplied response oracle.
+The atomic model is a limit calculation and is not asserted to be an admissible smooth model.
+-/

@[expose] public section

noncomputable section

open Set

namespace C201.AppendixB.Cell

/-- The source drift b=2m'u/ell. -/
def drift (m ell u : ℝ) : ℝ :=
  2 * m * u / ell

/-- Gives the exponential amplitude matching the right twisted boundary value. -/
def rightAmplitude (n : ℕ) (ell u : ℝ) (z : ℂ) : ℂ :=
  (phase n ell - 1) * z / (1 - (Real.exp (-2 * u) : ℂ))

/-- Gives the exponential amplitude matching the left twisted boundary value. -/
def leftAmplitude (n : ℕ) (ell u : ℝ) (z : ℂ) : ℂ :=
  (1 - (phase n ell)⁻¹) * z / ((Real.exp (2 * u) : ℂ) - 1)

/-- The free solution on [0,ell], including the zero-drift branch. -/
def rightProfile (n : ℕ) (ell u : ℝ) (z : ℂ) : ℝ → ℂ :=
  if u = 0 then linearInterpolant ((phase n ell - 1) * z / (ell : ℂ)) z
  else expInterpolant (2 * u / ell) (rightAmplitude n ell u z) z

/-- The free solution on [-ell,0], including the zero-drift branch. -/
def leftProfile (n : ℕ) (ell u : ℝ) (z : ℂ) : ℝ → ℂ :=
  if u = 0 then linearInterpolant ((1 - (phase n ell)⁻¹) * z / (ell : ℂ)) z
  else expInterpolant (2 * u / ell) (leftAmplitude n ell u z) z

/-- Gives the right profile derivative, including its constant branch at zero drift. -/
def rightDerivative (n : ℕ) (ell u : ℝ) (z : ℂ) : ℝ → ℂ :=
  if u = 0 then fun _ => (phase n ell - 1) * z / (ell : ℂ)
  else expInterpolantSlope (2 * u / ell) (rightAmplitude n ell u z)

/-- Gives the left profile derivative, including its constant branch at zero drift. -/
def leftDerivative (n : ℕ) (ell u : ℝ) (z : ℂ) : ℝ → ℂ :=
  if u = 0 then fun _ => (1 - (phase n ell)⁻¹) * z / (ell : ℂ)
  else expInterpolantSlope (2 * u / ell) (leftAmplitude n ell u z)

theorem rightProfile_hasDerivAt (n : ℕ) (ell u : ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (rightProfile n ell u z) (rightDerivative n ell u z y) y := by
  by_cases hu : u = 0
  · simpa only [rightProfile, rightDerivative, ite_eq_left hu] using
      linearInterpolant_hasDerivAt ((phase n ell - 1) * z / (ell : ℂ)) z y
  · simpa only [rightProfile, rightDerivative, ite_eq_right hu] using
      expInterpolant_hasDerivAt (2 * u / ell) (rightAmplitude n ell u z) z y

theorem leftProfile_hasDerivAt (n : ℕ) (ell u : ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (leftProfile n ell u z) (leftDerivative n ell u z y) y := by
  by_cases hu : u = 0
  · simpa only [leftProfile, leftDerivative, ite_eq_left hu] using
      linearInterpolant_hasDerivAt ((1 - (phase n ell)⁻¹) * z / (ell : ℂ)) z y
  · simpa only [leftProfile, leftDerivative, ite_eq_right hu] using
      expInterpolant_hasDerivAt (2 * u / ell) (leftAmplitude n ell u z) z y

/-- The literal outgoing and incoming momenta, not separately assigned slopes. -/
def rightMomentum (n : ℕ) (m ell u : ℝ) (z : ℂ) : ℂ :=
  (m : ℂ) * rightDerivative n ell u z 0

/-- Gives the incoming momentum as the mobility times the left derivative at zero. -/
def leftMomentum (n : ℕ) (m ell u : ℝ) (z : ℂ) : ℂ :=
  (m : ℂ) * leftDerivative n ell u z 0

@[simp]
theorem rightProfile_zero (n : ℕ) (ell u : ℝ) (z : ℂ) : rightProfile n ell u z 0 = z := by
  by_cases hu : u = 0 <;> simp [rightProfile, hu, linearInterpolant, expInterpolant]

@[simp]
theorem leftProfile_zero (n : ℕ) (ell u : ℝ) (z : ℂ) : leftProfile n ell u z 0 = z := by
  by_cases hu : u = 0 <;> simp [leftProfile, hu, linearInterpolant, expInterpolant]

/-- Both interpolants have the actual second derivatives solving m'f''+bf'=0. -/
theorem rightProfile_freeODE (n : ℕ) (m ell u : ℝ) (z : ℂ) (y : ℝ) :
    ∃ f₂ : ℂ,
      HasDerivAt (rightDerivative n ell u z) f₂ y ∧
        (m : ℂ) * f₂ + (drift m ell u : ℂ) * rightDerivative n ell u z y = 0 := by
  by_cases hu : u = 0
  · subst u
    refine ⟨0, ?_, ?_⟩
    · simpa [rightDerivative] using hasDerivAt_const y ((phase n ell - 1) * z / (ell : ℂ))
    · simp [drift]
  · refine ⟨-((2 * u / ell : ℝ) : ℂ) * rightDerivative n ell u z y, ?_, ?_⟩
    · simpa only [rightDerivative, ite_eq_right hu] using
        expInterpolantSlope_hasDerivAt (2 * u / ell) (rightAmplitude n ell u z) y
    · dsimp [drift]
      push_cast
      ring

theorem leftProfile_freeODE (n : ℕ) (m ell u : ℝ) (z : ℂ) (y : ℝ) :
    ∃ f₂ : ℂ,
      HasDerivAt (leftDerivative n ell u z) f₂ y ∧
        (m : ℂ) * f₂ + (drift m ell u : ℂ) * leftDerivative n ell u z y = 0 := by
  by_cases hu : u = 0
  · subst u
    refine ⟨0, ?_, ?_⟩
    · simpa [leftDerivative] using hasDerivAt_const y ((1 - (phase n ell)⁻¹) * z / (ell : ℂ))
    · simp [drift]
  · refine ⟨-((2 * u / ell : ℝ) : ℂ) * leftDerivative n ell u z y, ?_, ?_⟩
    · simpa only [leftDerivative, ite_eq_right hu] using
        expInterpolantSlope_hasDerivAt (2 * u / ell) (leftAmplitude n ell u z) y
    · dsimp [drift]
      push_cast
      ring

/-- The zero-drift outgoing slope, valid at every resonance. -/
theorem rightMomentum_zero (n : ℕ) (m ell : ℝ) (z : ℂ) :
    rightMomentum n m ell 0 z = ((m / ell : ℝ) : ℂ) * (phase n ell - 1) * z := by
  simp [rightMomentum, rightDerivative, div_eq_mul_inv]
  ring

theorem leftMomentum_zero (n : ℕ) (m ell : ℝ) (z : ℂ) :
    leftMomentum n m ell 0 z = ((m / ell : ℝ) : ℂ) * (1 - (phase n ell)⁻¹) * z := by
  simp [leftMomentum, leftDerivative, div_eq_mul_inv]
  ring

/-- The positive-drift outgoing momentum from the actual exponential interpolant. -/
theorem rightMomentum_pos (n : ℕ) (m ell : ℝ) {u : ℝ} (hu : 0 < u) (z : ℂ) :
    rightMomentum n m ell u z =
      (drift m ell u : ℂ) * (phase n ell - 1) / (1 - (Real.exp (-2 * u) : ℂ)) * z := by
  simp [rightMomentum, rightDerivative, hu.ne', expInterpolantSlope, rightAmplitude, drift,
    div_eq_mul_inv]
  ring

theorem leftMomentum_pos (n : ℕ) (m ell : ℝ) {u : ℝ} (hu : 0 < u) (z : ℂ) :
    leftMomentum n m ell u z =
      (drift m ell u : ℂ) * (1 - (phase n ell)⁻¹) / ((Real.exp (2 * u) : ℂ) - 1) * z := by
  simp [leftMomentum, leftDerivative, hu.ne', expInterpolantSlope, leftAmplitude, drift,
    div_eq_mul_inv]
  ring

/-- Exact endpoints of the free twisted solutions, with u=0 handled without dividing by b. -/
theorem profiles_twisted_endpoints (n : ℕ) {ell u : ℝ} (hell : 0 < ell) (hu : 0 ≤ u) (z : ℂ) :
    rightProfile n ell u z ell = phase n ell * z ∧
      leftProfile n ell u z (-ell) = (phase n ell)⁻¹ * z := by
  have hellC : (ell : ℂ) ≠ 0 := by exact_mod_cast hell.ne'
  by_cases hu0 : u = 0
  · subst u
    constructor
    · simp [rightProfile, linearInterpolant]
      field_simp [hellC]
      ring
    · simp [leftProfile, linearInterpolant]
      field_simp [hellC]
      ring
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hp : Real.exp (2 * u) - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
    have hn : 1 - Real.exp (-2 * u) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hpC : (Real.exp (2 * u) : ℂ) - 1 ≠ 0 := by exact_mod_cast hp
    have hnC : 1 - (Real.exp (-2 * u) : ℂ) ≠ 0 := by exact_mod_cast hn
    have hr : -(2 * u / ell) * ell = -2 * u := by field_simp
    have hl : -(2 * u / ell) * (-ell) = 2 * u := by field_simp
    constructor
    · simp only [rightProfile, ite_eq_right hu0, expInterpolant, hr, ← Complex.ofReal_exp,
        rightAmplitude]
      rw [div_mul_cancel₀ _ hnC]
      ring
    · simp only [leftProfile, ite_eq_right hu0, expInterpolant, hl, ← Complex.ofReal_exp,
        leftAmplitude]
      rw [show 1 - (Real.exp (2 * u) : ℂ) = -((Real.exp (2 * u) : ℂ) - 1) by ring, mul_neg,
        div_mul_cancel₀ _ hpC]
      ring

/-- The imaginary coefficient in the exact response; it retains the source's sign. -/
def imaginaryRate (n : ℕ) (ell u : ℝ) : ℝ :=
  2 * u / ell ^ 2 * Real.sin ((n : ℝ) * ell)

/-- A convenient form of the exact source denominator, using the existing native A_n. -/
def responseDenominator (n : ℕ) (m ell u : ℝ) : ℂ :=
  ((1 + m * frontierMoment n ell u : ℝ) : ℂ) -
    Complex.I * ((m * imaginaryRate n ell u : ℝ) : ℂ)

/-- Its inverse is only named after the free intervals and jump have been specified. -/
def atomicResponse (n : ℕ) (m ell u : ℝ) : ℂ :=
  (responseDenominator n m ell u)⁻¹

theorem responseDenominator_source (n : ℕ) (m ell u : ℝ) :
    responseDenominator n m ell u =
      1 + ((2 * m / ell ^ 2 * frontierTilt u * (1 - Real.cos ((n : ℝ) * ell)) : ℝ) : ℂ) -
        Complex.I * ((2 * m * u / ell ^ 2 * Real.sin ((n : ℝ) * ell) : ℝ) : ℂ) := by
  dsimp [responseDenominator, frontierMoment, imaginaryRate]
  push_cast
  ring

theorem responseDenominator_re (n : ℕ) (m ell u : ℝ) :
    (responseDenominator n m ell u).re = 1 + m * frontierMoment n ell u := by
  simp [responseDenominator]

theorem responseDenominator_re_ge_one (n : ℕ) {m ell u : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) :
    1 ≤ (responseDenominator n m ell u).re := by
  rw [responseDenominator_re]
  exact le_add_of_nonneg_right (mul_nonneg hm (frontierMoment_nonneg n ell hu))

theorem responseDenominator_ne_zero (n : ℕ) {m ell u : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) :
    responseDenominator n m ell u ≠ 0 := by
  intro h
  have hh := responseDenominator_re_ge_one n (ell := ell) hm hu
  rw [h] at hh
  norm_num at hh

/-- Rational algebra of the two literal exponential slopes. -/
theorem twoSlopeAlgebra (Q C S B z : ℂ) (hQ : Q ≠ 0) (hQ1 : Q - 1 ≠ 0) :
    B * (C + S * Complex.I - 1) / (1 - Q⁻¹) * z -
        B * (1 - (C - S * Complex.I)) / (Q - 1) * z =
      B * ((C - 1) * (Q + 1) / (Q - 1) + Complex.I * S) * z := by
  field_simp [hQ, hQ1]
  ring

/-- The exact positive-drift coth slope jump, derived from both actual slopes. -/
theorem momentum_jump_pos (n : ℕ) (m ell : ℝ) {u : ℝ} (hu : 0 < u) (z : ℂ) :
    rightMomentum n m ell u z - leftMomentum n m ell u z =
      (drift m ell u : ℂ) *
          ((((Real.cos ((n : ℝ) * ell) - 1) / Real.tanh u : ℝ) : ℂ) +
            Complex.I * (Real.sin ((n : ℝ) * ell) : ℂ)) *
        z := by
  have he : Real.exp (2 * u) ≠ 0 := Real.exp_ne_zero _
  have he1 : Real.exp (2 * u) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  have heC : (Real.exp (2 * u) : ℂ) ≠ 0 := by exact_mod_cast he
  have he1C : (Real.exp (2 * u) : ℂ) - 1 ≠ 0 := by exact_mod_cast he1
  have ht : (Real.tanh u)⁻¹ = (Real.exp (2 * u) + 1) / (Real.exp (2 * u) - 1) := by
    apply (mul_left_cancel₀ hu.ne')
    simpa only [frontierTilt, ite_eq_right hu.ne', div_eq_mul_inv, mul_assoc] using
      frontierTilt_exp hu
  have htC :
    (Real.tanh u : ℂ)⁻¹ = ((Real.exp (2 * u) : ℂ) + 1) / ((Real.exp (2 * u) : ℂ) - 1) := by
    exact_mod_cast ht
  have hnC : (Real.exp (-2 * u) : ℂ) = (Real.exp (2 * u) : ℂ)⁻¹ := by
    rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, Complex.ofReal_inv]
  have hRC :
    (((Real.cos ((n : ℝ) * ell) - 1) / Real.tanh u : ℝ) : ℂ) =
      ((Real.cos ((n : ℝ) * ell) : ℂ) - 1) * ((Real.exp (2 * u) : ℂ) + 1) /
        ((Real.exp (2 * u) : ℂ) - 1) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, div_eq_mul_inv, htC]
    ring
  rw [rightMomentum_pos n m ell hu z, leftMomentum_pos n m ell hu z, phase_inv_readback,
    phase_readback, hnC, hRC]
  exact twoSlopeAlgebra _ _ _ _ _ heC he1C

/-- The full slope-jump coefficient, with its regular u=0 branch included. -/
theorem momentum_jump_denominator (n : ℕ) {m ell u : ℝ} (hell : 0 < ell) (hu : 0 ≤ u)
    (z : ℂ) :
    rightMomentum n m ell u z - leftMomentum n m ell u z =
      (ell : ℂ) * (1 - responseDenominator n m ell u) * z := by
  have hellC : (ell : ℂ) ≠ 0 := by exact_mod_cast hell.ne'
  by_cases hu0 : u = 0
  · subst u
    rw [rightMomentum_zero, leftMomentum_zero, phase_inv_readback, phase_readback]
    simp only [responseDenominator, frontierMoment, frontierTilt, imaginaryRate, mul_zero,
      zero_div, zero_mul, Complex.ofReal_zero]
    push_cast
    field_simp
    ring
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have htanC : (Real.tanh u : ℂ) ≠ 0 := by exact_mod_cast (tanh_pos_of_pos hup).ne'
    rw [momentum_jump_pos n m ell hup z]
    simp only [responseDenominator, frontierMoment, frontierTilt, ite_eq_right hu0,
      imaginaryRate, drift]
    push_cast
    field_simp [hellC, htanC]
    ring

/-- The actual atom jump is exactly the invertible response equation. -/
theorem atomic_jump_iff_denominator (n : ℕ) {m ell u : ℝ} (hell : 0 < ell) (hu : 0 ≤ u)
    (z : ℂ) :
    (-(rightMomentum n m ell u z - leftMomentum n m ell u z) + (ell : ℂ) * z = ell) ↔
      responseDenominator n m ell u * z = 1 := by
  have hellC : (ell : ℂ) ≠ 0 := by exact_mod_cast hell.ne'
  rw [momentum_jump_denominator n hell hu z]
  constructor
  · intro h
    apply mul_left_cancel₀ hellC
    linear_combination h
  · intro h
    linear_combination (ell : ℂ) * h

/-- Unique atom value of the literal twisted free intervals and derivative jump. -/
theorem atomic_jump_iff_response (n : ℕ) {m ell u : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hu : 0 ≤ u) (z : ℂ) :
    (-(rightMomentum n m ell u z - leftMomentum n m ell u z) + (ell : ℂ) * z = ell) ↔
      z = atomicResponse n m ell u := by
  rw [atomic_jump_iff_denominator n hell hu z]
  have hD := responseDenominator_ne_zero n (ell := ell) hm.le hu
  constructor
  · intro h
    apply mul_left_cancel₀ hD
    simpa only [atomicResponse, mul_inv_cancel₀ hD] using h
  · rintro rfl
    exact mul_inv_cancel₀ hD

/-- Existence and uniqueness here concern the atomic limit, not smooth physical attainability.
-/
theorem existsUnique_atomic_jump (n : ℕ) {m ell u : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hu : 0 ≤ u) :
    ∃! z : ℂ, -(rightMomentum n m ell u z - leftMomentum n m ell u z) + (ell : ℂ) * z = ell := by
  refine ⟨atomicResponse n m ell u, ?_, ?_⟩
  · exact (atomic_jump_iff_response n hm hell hu _).mpr rfl
  · intro z hz
    exact (atomic_jump_iff_response n hm hell hu z).mp hz

/-- The same literal jump as the previously verified nilpotent pulse operator. -/
theorem atomic_jump_iff_spike_shear (ell : ℝ) (z pLeft pRight : ℂ) :
    (-(pRight - pLeft) + (ell : ℂ) * z = ell) ↔
      (z, pRight, (1 : ℂ)) =
        C201.SpikeTransfer.shear C201.TiltedCell.cellJ ell (z, pLeft, (1 : ℂ)) := by
  rw [C201.TiltedCell.cellShear_readback]
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨trivial, ?_, trivial⟩
    linear_combination -h
  · rintro ⟨_, hp, _⟩
    linear_combination -hp

end C201.AppendixB.Cell

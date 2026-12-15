/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.VacuumQuadratic
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Centered evolution from a scalar quadratic mode action -/

@[expose] public section

namespace LeanLorentz
noncomputable section

/-- Two adjacent quadratic modal energies with the common volume and
time factors removed. Stationarity is unchanged by those factors. -/
def modeTwoStepAction (dt frequencySq : ℝ) (p q r : ℂ) : ℝ :=
  (Complex.normSq (q - p) + Complex.normSq (r - q)) / (2 * dt ^ 2) -
    frequencySq * (Complex.normSq p + Complex.normSq q) / 2

/-- The centered recurrence residual from variation of the middle amplitude. -/
def modeResidual (dt frequencySq : ℝ) (p q r : ℂ) : ℂ :=
  2 * q - p - r - (dt ^ 2 * frequencySq : ℝ) * q

theorem mode_directional_derivative (dt frequencySq : ℝ) (hdt : dt ≠ 0) (p q r e : ℂ) :
    HasDerivAt (fun t : ℝ => modeTwoStepAction dt frequencySq p (q + (t : ℂ) * e) r)
      ((modeResidual dt frequencySq p q r * star e).re / dt ^ 2) 0 := by
  let a := (modeResidual dt frequencySq p q r * star e).re / dt ^ 2
  let b := Complex.normSq e / dt ^ 2 - frequencySq * Complex.normSq e / 2
  have heq :
      (fun t : ℝ => modeTwoStepAction dt frequencySq p (q + (t : ℂ) * e) r) =
      (fun t : ℝ => modeTwoStepAction dt frequencySq p q r + a * t + b * t ^ 2) := by
    funext t
    simp [a, b, modeTwoStepAction, modeResidual, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]
    field_simp
    ring
  rw [heq]
  have hl := (hasDerivAt_id (0 : ℝ)).const_mul a
  have hq := (hasDerivAt_pow 2 (0 : ℝ)).const_mul b
  convert ((hasDerivAt_const 0 (modeTwoStepAction dt frequencySq p q r)).fun_add hl).fun_add hq
    using 1 <;>
    norm_num [a, id]

/-- The centered recurrence is equivalent to stationarity against every
complex direction. Testing against the residual makes the converse unique. -/
theorem mode_stationary_iff (dt frequencySq : ℝ) (hdt : dt ≠ 0) (p q r : ℂ) :
    (∀ e : ℂ, HasDerivAt
      (fun t : ℝ => modeTwoStepAction dt frequencySq p (q + (t : ℂ) * e) r) 0 0) ↔
      r = 2 * q - p - (dt ^ 2 * frequencySq : ℝ) * q := by
  constructor
  · intro h
    let R := modeResidual dt frequencySq p q r
    have hzero := (mode_directional_derivative dt frequencySq hdt p q r R).unique (h R)
    change (R * star R).re / dt ^ 2 = 0 at hzero
    have hnorm : R * star R = (Complex.normSq R : ℂ) := Complex.mul_conj R
    rw [hnorm, Complex.ofReal_re] at hzero
    have hR : R = 0 := Complex.normSq_eq_zero.mp
      ((div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hdt))
    dsimp [R, modeResidual] at hR
    linear_combination - hR
  · intro h e
    have hR : modeResidual dt frequencySq p q r = 0 := by
      rw [modeResidual, h]
      ring
    simpa [hR] using mode_directional_derivative dt frequencySq hdt p q r e

/-- The unit complex factor for a real phase angle in radians. -/
def wavePhase (phase : ℝ) : ℂ := Complex.exp (Complex.I * (phase : ℂ))

/-- The scalar recurrence's phase factor. -/
abbrev phaseMultiplier := wavePhase

theorem wave_phase_eq_cos_add_sin_mul_I (a : ℝ) :
    wavePhase a = (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I := by
  unfold wavePhase
  rw [mul_comm, Complex.exp_ofReal_mul_I]

/-- The phase of a nonzero mode solves the native recurrence exactly when
its cosine satisfies the centered time dispersion. -/
theorem centered_phase_iff (dt frequencySq θ : ℝ) (q : ℂ) (hq : q ≠ 0) :
    wavePhase θ * q =
      2 * q - wavePhase (-θ) * q - (dt ^ 2 * frequencySq : ℝ) * q ↔
    2 * (1 - Real.cos θ) = dt ^ 2 * frequencySq := by
  have hsum : wavePhase θ + wavePhase (-θ) =
      (2 * Real.cos θ : ℝ) := by
    simp [wave_phase_eq_cos_add_sin_mul_I, Real.cos_neg, Real.sin_neg]
    ring
  have heq :
      wavePhase θ * q -
        (2 * q - wavePhase (-θ) * q - (dt ^ 2 * frequencySq : ℝ) * q) =
      ((2 * Real.cos θ - 2 + dt ^ 2 * frequencySq : ℝ) : ℂ) * q := by
    calc
      _ = (wavePhase θ + wavePhase (-θ) - 2 + (dt ^ 2 * frequencySq : ℝ)) * q := by ring
      _ = _ := by rw [hsum]; push_cast; ring
  rw [← sub_eq_zero, heq, mul_eq_zero, or_iff_left hq, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- The closed spectral CFL range is exactly the range with a real time
phase. The strict interior is the oscillatory part of this range. -/
theorem real_phase_exists_iff (dt frequencySq : ℝ) :
    (∃ θ : ℝ, 2 * (1 - Real.cos θ) = dt ^ 2 * frequencySq) ↔
      0 ≤ dt ^ 2 * frequencySq ∧ dt ^ 2 * frequencySq ≤ 4 := by
  constructor
  · rintro ⟨θ, h⟩
    constructor <;> linarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]
  · rintro ⟨hl, hh⟩
    refine ⟨Real.arccos (1 - dt ^ 2 * frequencySq / 2), ?_⟩
    rw [Real.cos_arccos (by linarith : -1 ≤ 1 - dt ^ 2 * frequencySq / 2)
      (by linarith : 1 - dt ^ 2 * frequencySq / 2 ≤ 1)]
    ring

/-- The conserved one-mode energy, with `μ = dt² * frequencySq`. -/
def centeredModeEnergy (μ : ℝ) (p q : ℂ) : ℝ :=
  Complex.normSq (q - p) + μ * (q * star p).re

theorem centered_energy_conserved (μ : ℝ) (p q r : ℂ)
    (h : r = ((2 - μ : ℝ) : ℂ) * q - p) :
    centeredModeEnergy μ q r = centeredModeEnergy μ p q := by
  rw [h]
  simp [centeredModeEnergy, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Under strict CFL both terms control data on the two centered layers.
The lower bound deliberately degenerates at the two repeated-root endpoints. -/
theorem centered_energy_controls (μ : ℝ) (p q : ℂ) :
    2 * min (1 - μ / 4) (μ / 4) * (Complex.normSq p + Complex.normSq q) ≤
      centeredModeEnergy μ p q := by
  have henergy : centeredModeEnergy μ p q =
      (1 - μ / 4) * Complex.normSq (q - p) + (μ / 4) * Complex.normSq (q + p) := by
    simp [centeredModeEnergy, Complex.normSq_apply, Complex.mul_re]
    ring
  have hpair :
      Complex.normSq (q - p) + Complex.normSq (q + p) =
        2 * (Complex.normSq p + Complex.normSq q) := by
    simp [Complex.normSq_apply]
    ring
  calc
    _ = min (1 - μ / 4) (μ / 4) *
        (Complex.normSq (q - p) + Complex.normSq (q + p)) := by rw [hpair]; ring
    _ ≤ centeredModeEnergy μ p q := by
      rw [henergy, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (Complex.normSq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Complex.normSq_nonneg _))

end
end LeanLorentz

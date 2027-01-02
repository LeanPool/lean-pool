/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Exponentials
public import LeanPool.SignalProcessingLib.Signals.Energy

/-!
# Exponential envelopes, sinusoidal components and power

The discrete exponential is parametrized by a complex exponent, giving a nonzero
geometric ratio on the whole integer axis.
-/

@[expose] public section

namespace SignalProcessingLib

noncomputable section

/-- Exponential with initial value `A` and complex rate `s`. -/
def ctExponential (A s : ℂ) : CTSignal ℂ := fun t => A * Complex.exp (s * t)

/-- Bilateral exponential sequence with ratio `exp s`. -/
def dtExponential (A s : ℂ) : DTSignal ℂ := fun n => A * Complex.exp s ^ n

theorem ctExponential_norm (A s : ℂ) (t : ℝ) :
    ‖ctExponential A s t‖ = ‖A‖ * Real.exp (s.re * t) := by
  simp [ctExponential, Complex.norm_exp]

theorem ctExponential_re (s : ℂ) (t : ℝ) :
    (ctExponential 1 s t).re = Real.exp (s.re * t) * Real.cos (s.im * t) := by
  simp [ctExponential, Complex.exp_re]

theorem ctExponential_im (s : ℂ) (t : ℝ) :
    (ctExponential 1 s t).im = Real.exp (s.re * t) * Real.sin (s.im * t) := by
  simp [ctExponential, Complex.exp_im]

theorem dtExponential_succ (A s : ℂ) (n : ℤ) :
    dtExponential A s (n + 1) = dtExponential A s n * Complex.exp s := by
  rw [dtExponential, dtExponential, zpow_add_one₀ (Complex.exp_ne_zero _), mul_assoc]

/-- Every nonzero complex geometric ratio is covered by this parametrization. -/
theorem dtExponential_log (A : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    dtExponential A (Complex.log z) n = A * z ^ n := by
  rw [dtExponential, Complex.exp_log hz]

theorem sample_ctExponential (A s : ℂ) (τ : ℝ) :
    sample τ (ctExponential A s) = dtExponential A (s * τ) := by
  funext n
  simp only [sample, ctExponential, dtExponential, ← Complex.exp_intCast_mul, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_left_comm s]

theorem ctExponential_tone (ω : ℝ) : ctExponential 1 (ω * Complex.I) = ctTone ω := by
  funext t
  simp only [ctExponential, one_mul, ctTone, Complex.ofReal_mul, mul_right_comm]

theorem cosine_even (ω : ℝ) : Function.Even (fun t => Real.cos (ω * t)) := by
  intro t
  simp

theorem sine_odd (ω : ℝ) : Function.Odd (fun t => Real.sin (ω * t)) := by
  intro t
  simp

theorem cosine_periodic {ω T : ℝ} (hp : Function.Periodic (ctTone ω) T) :
    Function.Periodic (fun t => Real.cos (ω * t)) T := by
  intro t
  simpa only [ctTone_re] using congrArg Complex.re (hp t)

theorem sine_periodic {ω T : ℝ} (hp : Function.Periodic (ctTone ω) T) :
    Function.Periodic (fun t => Real.sin (ω * t)) T := by
  intro t
  simpa only [ctTone_im] using congrArg Complex.im (hp t)

theorem ctTone_power (ω : ℝ) : HasCTPower (ctTone ω) 1 := by
  simpa using ctPower_of_constant_norm (x := ctTone ω) (ctTone_norm ω)

theorem dtTone_power (Ω : ℝ) : HasDTPower (dtTone Ω) 1 := by
  simpa using dtPower_of_constant_norm (u := dtTone Ω) (dtTone_norm Ω)

theorem ctTone_not_finite_energy (ω : ℝ) : ¬ ∃ E, HasCTEnergy (ctTone ω) E :=
  (ctTone_power ω).not_finite_energy one_ne_zero

theorem dtTone_not_finite_energy (Ω : ℝ) : ¬ ∃ E, HasDTEnergy (dtTone Ω) E :=
  (dtTone_power Ω).not_finite_energy one_ne_zero

end

end SignalProcessingLib

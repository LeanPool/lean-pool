/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Ehrenfest.Readouts
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Velocity from the derivative of the exact centered characteristic root -/

@[expose] public section

namespace Ehrenfest

noncomputable section

open LeanEinstein.V37Substrate UnitAddTorus
open scoped ComplexConjugate

/-- Temporal rate denominator selected by the actual centered recurrence. -/
def rate (dt : ℝ) (x : Torus) : ℝ :=
  Real.sqrt (Stage1Native.V2.centeredPhaseRateSq dt (energySq x))

theorem rate_sq_positive (dt : ℝ) (hs : StableStep dt) (x : Torus) :
    0 < Stage1Native.V2.centeredPhaseRateSq dt (energySq x) := by
  unfold Stage1Native.V2.centeredPhaseRateSq
  exact mul_pos (energySq_pos x) (by linarith [hs.2 x])

theorem rate_positive (dt : ℝ) (hs : StableStep dt) (x : Torus) :
    0 < rate dt x := Real.sqrt_pos.2 (rate_sq_positive dt hs x)

/-- The exact group velocity in native coordinate time and distance. -/
def velocity (dt : ℝ) (a : Fin 3) (x : Torus) : ℝ := 12 * momentumSymbol a x / rate dt x

theorem continuous_rate (dt : ℝ) : Continuous (rate dt) := by
  unfold rate Stage1Native.V2.centeredPhaseRateSq
  exact (continuous_energySq.mul (continuous_const.sub
    ((continuous_const.mul continuous_energySq).div_const 4))).sqrt

theorem continuous_velocity (dt : ℝ) (hs : StableStep dt) (a : Fin 3) :
    Continuous (velocity dt a) :=
  (continuous_const.mul (continuous_momentumSymbol a)).div (continuous_rate dt)
    (fun x => (rate_positive dt hs x).ne')

private theorem bond_derivative (d : C19Neighbor) (a : Fin 3) (x : Torus) (t : ℝ) :
    HasDerivAt (fun u => (bond d (axisShift a u x)).re)
      (-(2 * Real.pi * (c19Coord a d : ℝ)) * (bond d (axisShift a t x)).im) t := by
  set c : ℝ := 2 * Real.pi * (c19Coord a d : ℝ)
  have he (u : ℝ) : bond d (axisShift a u x) =
      bond d x * Complex.exp (Complex.I * ((c * u : ℝ) : ℂ)) := by
    change mFourier (offset d) (axisShift a u x) =
      mFourier (offset d) x * Complex.exp (Complex.I * ((c * u : ℝ) : ℂ))
    have ha : 2 * Real.pi * u * ((offset d) a : ℝ) = c * u := by
      change 2 * Real.pi * u * (c19Coord a d : ℝ) =
        2 * Real.pi * (c19Coord a d : ℝ) * u
      ring
    rw [monomial_axisShift, ha]
  have h := (((hasDerivAt_id t).const_mul c).cos.const_mul (bond d x).re).fun_sub
    (((hasDerivAt_id t).const_mul c).sin.const_mul (bond d x).im)
  have hir (u : ℝ) : (bond d (axisShift a u x)).re =
      (bond d x).re * Real.cos (c * u) - (bond d x).im * Real.sin (c * u) := by
    rw [he, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add, zero_sub, neg_zero]
  have hii (u : ℝ) : (bond d (axisShift a u x)).im =
      (bond d x).re * Real.sin (c * u) + (bond d x).im * Real.cos (c * u) := by
    rw [he, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add, sub_zero]
  simp only [hir, hii]
  convert h using 1
  · rfl
  · change -c * ((bond d x).re * Real.sin (c * t) + (bond d x).im * Real.cos (c * t)) =
      (bond d x).re * (-Real.sin (c * t) * (c * 1)) -
        (bond d x).im * (Real.cos (c * t) * (c * 1))
    ring

theorem energySq_derivative (a : Fin 3) (x : Torus) (t : ℝ) :
    HasDerivAt (fun u => energySq (axisShift a u x))
      (2 * Real.pi * 24 * momentumSymbol a (axisShift a t x)) t := by
  have hb (d : C19Neighbor) :=
    (((bond_derivative d a x t).const_sub (1 : ℝ)).const_mul 2).const_mul (c19Weight d)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun d _ => hb d).const_add (chi0 ^ 2)
  convert h using 1
  · rfl
  · unfold momentumSymbol
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    ring

private theorem root_parts (dt k : ℝ) :
    timeRoot dt k = ((1 - dt ^ 2 * k / 2 : ℝ) : ℂ) -
      Complex.I * ((dt * Real.sqrt (Stage1Native.V2.centeredPhaseRateSq dt k) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [timeRoot, Stage1Native.V2.harmonicPhaseStep, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub,
      zero_add]

private theorem root_scalar_derivative (dt k : ℝ)
    (h : 0 < Stage1Native.V2.centeredPhaseRateSq dt k) :
    HasDerivAt (fun y : ℝ => timeRoot dt y)
      (-(Complex.I * ((dt / (2 * Real.sqrt
        (Stage1Native.V2.centeredPhaseRateSq dt k)) : ℝ) : ℂ)) * timeRoot dt k) k := by
  have hy := hasDerivAt_id k
  have hc := ((hy.const_mul (dt ^ 2)).div_const 2).const_sub 1
  have hf := ((hy.const_mul (dt ^ 2)).div_const 4).const_sub 1
  have hg := hy.fun_mul hf
  have hq := hg.sqrt h.ne'
  have hi := hq.const_mul dt
  have hr := (Complex.ofRealCLM.hasDerivAt (x := (1 - dt ^ 2 * k / 2))).scomp_of_eq k hc
    (by rfl)
  have hj := (Complex.ofRealCLM.hasDerivAt (x := (dt *
    Real.sqrt (k * (1 - dt ^ 2 * k / 4))))).scomp_of_eq k hi (by rfl)
  simp_rw [root_parts]
  unfold Stage1Native.V2.centeredPhaseRateSq
  convert hr.fun_sub (hj.const_mul Complex.I) using 1
  all_goals try rfl
  have hp := (Real.sqrt_pos.2 h).ne'
  have hp' : Real.sqrt (k * (1 - dt ^ 2 * k / 4)) ≠ 0 := hp
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.ofRealCLM_apply, Complex.real_smul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, id_eq,
      Complex.ofReal_one, zero_mul, mul_zero, one_mul, mul_one, sub_zero, zero_sub,
      zero_add, neg_zero] <;>
    generalize hrate : Real.sqrt (k * (1 - dt ^ 2 * k / 4)) = R at hp' ⊢
  all_goals
    first
    | field_simp; done
    | field_simp; ring

theorem timeRoot_axis_derivative (dt : ℝ) (hs : StableStep dt)
    (a : Fin 3) (x : Torus) (t : ℝ) :
    HasDerivAt (fun u => timeRoot dt (energySq (axisShift a u x)))
      (-(Complex.I * ((2 * Real.pi * dt * velocity dt a (axisShift a t x) : ℝ) : ℂ)) *
        timeRoot dt (energySq (axisShift a t x))) t := by
  let y := axisShift a t x
  have h := (root_scalar_derivative dt (energySq y) (rate_sq_positive dt hs y)).scomp_of_eq t
    (energySq_derivative a x t) (by rfl)
  convert h using 1
  all_goals try rfl
  change -(Complex.I * ((2 * Real.pi * dt * velocity dt a y : ℝ) : ℂ)) *
      timeRoot dt (energySq y) =
      (2 * Real.pi * 24 * momentumSymbol a y : ℝ) • _
  rw [Complex.real_smul]
  unfold velocity rate
  push_cast
  ring

/-- The transported derivative is the initial slope plus the native phase
gradient times the number of elapsed steps. -/
def propagatedSlope (dt : ℝ) {a : Fin 3} {F : Spectrum} (hs : StableStep dt)
    (S : AxisSmooth a F) (n : ℕ) : Spectrum :=
  ⟨fun x => timeRoot dt (energySq x) ^ n *
    (S.slope x - Complex.I * ((2 * Real.pi * dt * n * velocity dt a x : ℝ) : ℂ) * F x),
    ((timeRoot_continuous dt).pow n).mul (S.slope.continuous.sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_velocity dt hs a)))).mul F.continuous))⟩

theorem derivative_power_phase {f : ℝ → ℂ} {b : ℂ} {t : ℝ}
    (h : HasDerivAt f (b * f t) t) (n : ℕ) :
    HasDerivAt (fun y => f y ^ n) ((n : ℂ) * b * f t ^ n) t := by
  cases n with
  | zero => simpa using hasDerivAt_const t (1 : ℂ)
  | succ n =>
    convert h.pow (n + 1) using 1
    simp [pow_succ]
    ring

/-- Positive-frequency evolution preserves the domain of the position
observable for this differentiable spectrum class. -/
def spectrumAtSmooth (dt : ℝ) (hs : StableStep dt) {a : Fin 3}
    {F : Spectrum} (S : AxisSmooth a F) (n : ℕ) : AxisSmooth a (spectrumAt dt F n) where
  slope := propagatedSlope dt hs S n
  along x t := by
    have h := (derivative_power_phase
      (timeRoot_axis_derivative dt hs a x t) n).fun_mul (S.along x t)
    convert h using 1
    · rfl
    · simp only [propagatedSlope, ContinuousMap.coe_mk]
      push_cast
      ring

end

end Ehrenfest

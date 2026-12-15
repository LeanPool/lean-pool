/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteOscillator
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The scalar Hermite eigenform identity against compactly supported smooth tests. -/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ContDiff

namespace C187.PassB

theorem hermiteOrbital_contDiff (frequency : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (hermiteOrbital frequency n) := by
  change ContDiff ℝ ∞ (fun x : ℝ =>
    aeval (Real.sqrt (2 * frequency) * x) (hermite n) * Real.exp ((-frequency / 2) * x ^ 2))
  exact (((hermite n).contDiff_aeval ∞).comp (contDiff_const.mul contDiff_id)).mul
    ((contDiff_const.mul (contDiff_id.pow 2)).exp)

theorem hermiteOrbital_weak_oscillator (frequency : ℝ) (hfrequency : 0 < frequency) (n : ℕ)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    (1 / 2 : ℝ) * (∫ x, deriv (hermiteOrbital frequency n) x * deriv q x) +
        (∫ x, frequency ^ 2 * x ^ 2 / 2 * hermiteOrbital frequency n x * q x) =
      ((n : ℝ) + 1 / 2) * frequency * (∫ x, hermiteOrbital frequency n x * q x) := by
  let f := hermiteOrbital frequency n
  let energy := ((n : ℝ) + 1 / 2) * frequency
  let potential := fun x : ℝ => frequency ^ 2 * x ^ 2 / 2
  change (1 / 2 : ℝ) * (∫ x, deriv f x * deriv q x) + (∫ x, potential x * f x * q x) =
    energy * (∫ x, f x * q x)
  have hf : ContDiff ℝ ∞ f := hermiteOrbital_contDiff frequency n
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hddf := (contDiff_infty_iff_deriv.mp hdf).2
  have hdq := (contDiff_infty_iff_deriv.mp hq).2
  have hkin : Integrable (fun x => deriv f x * deriv q x) :=
    (hdf.continuous.mul hdq.continuous).integrable_of_hasCompactSupport hqc.deriv.mul_left
  have hdd : Integrable (fun x => deriv (deriv f) x * q x) :=
    (hddf.continuous.mul hq.continuous).integrable_of_hasCompactSupport hqc.mul_left
  have hlow : Integrable (fun x => deriv f x * q x) :=
    (hdf.continuous.mul hq.continuous).integrable_of_hasCompactSupport hqc.mul_left
  have hpotC : Continuous potential := (continuous_const.mul (continuous_id.pow 2)).div_const 2
  have hpot : Integrable (fun x => potential x * f x * q x) :=
    ((hpotC.mul hf.continuous).mul hq.continuous).integrable_of_hasCompactSupport hqc.mul_left
  have hparts : (∫ x, deriv f x * deriv q x) = -(∫ x, deriv (deriv f) x * q x) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hdf.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hq.differentiable (by simp) x).hasDerivAt) hkin hdd hlow
  have hODE (x : ℝ) :
      -(1 / 2 : ℝ) * deriv (deriv f) x + potential x * f x = energy * f x :=
    hermiteOrbital_oscillator frequency hfrequency n x
  have hsplit : (fun x => (-(1 / 2 : ℝ) * deriv (deriv f) x + potential x * f x) * q x) =
      fun x => -(1 / 2 : ℝ) * (deriv (deriv f) x * q x) + potential x * f x * q x := by
    funext x
    ring
  calc
    _ = ∫ x, (-(1 / 2 : ℝ) * deriv (deriv f) x + potential x * f x) * q x := by
      rw [hsplit, integral_add (hdd.const_mul _) hpot, integral_const_mul, hparts]
      ring
    _ = ∫ x, energy * (f x * q x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hODE, mul_assoc]
    _ = _ := integral_const_mul _ _


end C187.PassB

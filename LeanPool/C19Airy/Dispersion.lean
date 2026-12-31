/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Preparation

/-! # Native phase substitution -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest MeasureTheory Stage1Native.SharedAction UnitAddTorus
open scoped Ehrenfest

/-- The coefficient error from replacing each native unit root by a comparison
phase accumulates at most linearly in the number of ticks. -/
theorem phase_power_error {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ n * ‖u - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show u ^ n * u - v ^ n * v = u ^ n * (u - v) + (u ^ n - v ^ n)
        * v by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hu, hv, one_pow, one_mul, mul_one, Nat.cast_succ]
    linarith

private theorem native_unit_root (dt : ℝ) (hs : StableStep dt) (x : Torus) :
    ‖timeRoot dt (energySq x)‖ = 1 := by
  have h := (timeRoot_laws dt (energySq x) (rate_nonneg dt hs x)).1
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (timeRoot dt (energySq x))]

/-- Direct error for literal native Fourier-amplitude measurements at any
integer tick and any lattice site. The hypothesis is a one-tick root error
on the occupied spectrum, before any detector quantity is calculated. -/
theorem packet_phase_substitution
    (dt : ℝ) (hs : StableStep dt) (F : Spectrum) (φ : Torus → ℝ)
    (hφ : Continuous φ) (δ : ℝ)
    (rootError : ∀ x : Torus, F x ≠ 0 → ‖timeRoot dt (energySq x) - phase (φ x)‖ ≤ δ)
    (n : ℕ) (site : CubicSite) :
    ‖packetAt dt F n site -
      ∫ x : Torus, mFourier site x * (phase (φ x) ^ n * F x)‖ ≤
      ((n : ℝ) * δ) * (∫ x : Torus, ‖F x‖) := by
  let g : Torus → ℂ := fun x => mFourier site x * spectrumAt dt F n x
  let k : Torus → ℂ := fun x => mFourier site x * (phase (φ x) ^ n * F x)
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hg : Continuous g := (mFourier site).continuous.mul (spectrumAt dt F n).continuous
  have hk : Continuous k :=
    (mFourier site).continuous.mul (((hphase.comp hφ).pow n).mul F.continuous)
  rw [packetAt, synthesis_integral]
  change ‖(∫ x, g x) - ∫ x, k x‖ ≤ _
  rw [← MeasureTheory.integral_sub (continuous_integrable hg) (continuous_integrable hk),
    ← MeasureTheory.integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (continuous_integrable ((hg.sub hk).norm))
    (continuous_integrable (continuous_const.mul F.continuous.norm))
  intro x
  change ‖mFourier site x * (timeRoot dt (energySq x) ^ n * F x) -
    mFourier site x * (phase (φ x) ^ n * F x)‖ ≤ _
  rw [← mul_sub, ← sub_mul, norm_mul, monomial_norm, one_mul, norm_mul]
  by_cases hF : F x = 0
  · simp [hF]
  · change _ ≤ ((n : ℝ) * δ) * ‖F x‖
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (phase_power_error (native_unit_root dt hs x) (norm_phase _) n).trans
      (mul_le_mul_of_nonneg_left (rootError x hF) (Nat.cast_nonneg n))

end
end C19Airy

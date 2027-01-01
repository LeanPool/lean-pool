/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.RootApprox
public import Mathlib.Analysis.Normed.Group.AddCircle

/-! # A Gaussian preparation for the action-derived centered update -/

@[expose] public section

namespace Gouy

open C19Airy Ehrenfest MeasureTheory Stage1Native.SharedAction
open scoped Ehrenfest

noncomputable section

/-- Angular distance to zero on the momentum circle. Its square agrees
with ordinary squared angular momentum on the principal chart. -/
def angularDistance (k : UnitAddCircle) : ℝ := 2 * Real.pi * ‖k‖

/-- Positive Gaussian spectral weight with independently chosen inverse widths. -/
def gaussianWeight (width : Fin 3 → ℝ) (k : Torus) : ℝ :=
  Real.exp (-∑ i, (width i * angularDistance (k i)) ^ 2)

theorem continuous_gaussianWeight (width : Fin 3 → ℝ) :
    Continuous (gaussianWeight width) := by
  unfold gaussianWeight angularDistance
  fun_prop

/-- A normalizable free packet, allowing one axis to diffract more strongly. -/
def gaussianSpectrum (width : Fin 3 → ℝ) : Spectrum :=
  ⟨fun k => (gaussianWeight width k : ℂ),
    Complex.continuous_ofReal.comp (continuous_gaussianWeight width)⟩

theorem gaussianWeight_on_chart (width u : Fin 3 → ℝ)
    (hu : ∀ i, |u i| ≤ 1 / 2) :
    gaussianWeight width (toTorus u) = Real.exp (-∑ i, (width i * radians u i) ^ 2) := by
  unfold gaussianWeight angularDistance
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hh : ‖(u i : UnitAddCircle)‖ = |u i| := by
    apply (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)).2
    simpa using hu i
  rw [show (toTorus u i) = (u i : UnitAddCircle) by rfl, hh]
  simp [radians, mul_pow, sq_abs, mul_assoc]

/-- The Gaussian uses the native scalar step on every layer and site. -/
theorem gaussian_native_step (dt : ℝ) (width : Fin 3 → ℝ) (hs : StableStep dt)
    (n : ℕ) (x : CubicSite) :
    packetAt dt (gaussianSpectrum width) (n + 2) x =
      transverseStep dt (packetAt dt (gaussianSpectrum width) n)
        (packetAt dt (gaussianSpectrum width) (n + 1)) x :=
  packet_recurrence dt (gaussianSpectrum width) hs n x

/-- One native tick of the zero-momentum phase reference. -/
def carrierRoot (dt : ℝ) : ℂ := timeRoot dt (energySq (toTorus 0))

/-- A single native eigenphase relative to the carrier. -/
def relativeRoot (dt : ℝ) (u : Fin 3 → ℝ) : ℂ :=
  timeRoot dt (energySq (toTorus u)) / carrierRoot dt

private theorem native_root_norm (dt : ℝ) (hs : StableStep dt) (k : Torus) :
    ‖timeRoot dt (energySq k)‖ = 1 := by
  have h := (timeRoot_laws dt (energySq k) (rate_nonneg dt hs k)).1
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (timeRoot dt (energySq k))]

theorem carrier_norm (dt : ℝ) (hs : StableStep dt) : ‖carrierRoot dt‖ = 1 :=
  native_root_norm dt hs (toTorus 0)

theorem carrier_ne_zero (dt : ℝ) (hs : StableStep dt) : carrierRoot dt ≠ 0 := by
  intro h
  simpa [h] using carrier_norm dt hs

theorem relative_norm (dt : ℝ) (hs : StableStep dt) (u : Fin 3 → ℝ) :
    ‖relativeRoot dt u‖ = 1 := by
  rw [relativeRoot, norm_div, native_root_norm dt hs, carrier_norm dt hs, div_one]

private theorem unit_powers_error {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : z ^ (n + 1) - w ^ (n + 1) =
        (z ^ n - w ^ n) * z + w ^ n * (z - w) := by simp only [pow_succ]; ring
    rw [he, Nat.cast_succ, add_mul, one_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hz, mul_one, norm_mul, norm_pow, hw, one_pow, one_mul]
    exact add_le_add_left ih _

/-- Explicit accumulated native dispersion error in the carrier-referenced eigenphase. -/
theorem native_tick_error (dt r : ℝ) (ht : 0 < dt) (hd : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (u : Fin 3 → ℝ) (hu : ∀ i, |radians u i| ≤ r) (n : ℕ) :
    ‖relativeRoot dt u ^ n - phase (-parabolicAngle dt u) ^ n‖ ≤
      (n : ℝ) * (3 * dt * r * velocityBudget dt r) := by
  have hs : StableStep dt := step_stable_small dt ht hd
  have he : ‖relativeRoot dt u - phase (-parabolicAngle dt u)‖ =
      ‖timeRoot dt (energySq (toTorus u)) - carrierRoot dt * phase (-parabolicAngle dt u)‖ := by
    unfold relativeRoot
    have hdif : timeRoot dt (energySq (toTorus u)) / carrierRoot dt -
        phase (-parabolicAngle dt u) =
        (timeRoot dt (energySq (toTorus u)) - carrierRoot dt *
          phase (-parabolicAngle dt u)) / carrierRoot dt := by
      field_simp [carrier_ne_zero dt hs]
    rw [hdif, norm_div, carrier_norm dt hs, div_one]
  apply (unit_powers_error (relative_norm dt hs u) (norm_phase _) n).trans
  rw [he]
  exact mul_le_mul_of_nonneg_left (native_parabolic_root dt r ht hd hr u hu) (by positivity)

private theorem phase_power (angle : ℝ) (n : ℕ) :
    phase angle ^ n = phase ((n : ℝ) * angle) := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [pow_succ, ih, ← phase_add, Nat.cast_succ, add_mul, one_mul]

theorem native_tick_angle_error (dt r : ℝ) (ht : 0 < dt) (hd : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (u : Fin 3 → ℝ) (hu : ∀ i, |radians u i| ≤ r) (n : ℕ) :
    ‖relativeRoot dt u ^ n - phase (-((n : ℝ) * parabolicAngle dt u))‖ ≤
      (n : ℝ) * (3 * dt * r * velocityBudget dt r) := by
  simpa only [phase_power, mul_neg] using native_tick_error dt r ht hd hr u hu n

end

end Gouy

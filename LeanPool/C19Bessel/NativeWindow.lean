/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.Annulus

/-! # NativeWindow for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest MeasureTheory Stage1Native.SharedAction UnitAddTorus

/-- Native temporal phase of an axial shell mode. -/
noncomputable def shellCarrier (dt q : ℝ) : ℂ :=
  Ehrenfest.timeRoot dt (Ehrenfest.energySq (Ehrenfest.toTorus 0)) *
    C19Airy.phase (-(dt * (6 / 19 : ℝ) * q))

/-- Integrated squared spectral amplitude of a beam. -/
noncomputable def spectralMass (F : Ehrenfest.Spectrum) : ℝ :=
  ∫ x : Ehrenfest.Torus, ‖F x‖

theorem spectral_mass_nonnegative (F : Ehrenfest.Spectrum) :
    0 ≤ spectralMass F := by
  unfold spectralMass
  exact integral_nonneg fun _ => norm_nonneg _

/-- Reference beam with one axial carrier phase. -/
noncomputable def referenceBeam (dt q : ℝ) (F : Ehrenfest.Spectrum)
    (n : ℕ) (s : CubicSite) : ℂ :=
  shellCarrier dt q ^ n * Ehrenfest.synthesis F s

/-- Each shell packet is one exact native free-transverse history. -/
theorem exact_native_shell_history (dt : ℝ) (F : Ehrenfest.Spectrum)
    (hs : Ehrenfest.StableStep dt) (n : ℕ) (s : CubicSite) :
    Ehrenfest.packetAt dt F (n + 2) s =
      Ehrenfest.transverseStep dt (Ehrenfest.packetAt dt F n)
        (Ehrenfest.packetAt dt F (n + 1)) s :=
  Ehrenfest.packet_recurrence dt F hs n s

private theorem native_root_unit (dt : ℝ) (hs : Ehrenfest.StableStep dt)
    (x : Ehrenfest.Torus) :
    ‖Ehrenfest.timeRoot dt (Ehrenfest.energySq x)‖ = 1 := by
  have hn := (Ehrenfest.timeRoot_laws dt (Ehrenfest.energySq x)
    (Ehrenfest.rate_nonneg dt hs x)).1
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (Ehrenfest.timeRoot dt (Ehrenfest.energySq x))]

private theorem shell_carrier_unit (dt q : ℝ) (hs : Ehrenfest.StableStep dt) :
    ‖shellCarrier dt q‖ = 1 := by
  unfold shellCarrier
  rw [norm_mul, native_root_unit dt hs, C19Airy.norm_phase, one_mul]

theorem reference_beam_fixed_shape (dt q : ℝ) (F : Ehrenfest.Spectrum)
    (hs : Ehrenfest.StableStep dt) (n : ℕ) (s : CubicSite) :
    ‖referenceBeam dt q F n s‖ = ‖Ehrenfest.synthesis F s‖ := by
  unfold referenceBeam
  rw [norm_mul, norm_pow, shell_carrier_unit dt q hs]
  simp

/-- If every occupied spectral point has a small one-tick phase mismatch,
the same exact native packet retains its full transverse profile over n ticks. -/
theorem native_profile_window (dt q error : ℝ)
    (F : Ehrenfest.Spectrum) (hs : Ehrenfest.StableStep dt)
    (hroot : ∀ x, F x ≠ 0 →
      ‖Ehrenfest.timeRoot dt (Ehrenfest.energySq x) - shellCarrier dt q‖ ≤ error)
    (n : ℕ) (s : CubicSite) :
    ‖Ehrenfest.packetAt dt F n s - referenceBeam dt q F n s‖ ≤
      (n : ℝ) * error * spectralMass F := by
  let f : Ehrenfest.Torus → ℂ := fun x =>
    mFourier s x *
      (Ehrenfest.timeRoot dt (Ehrenfest.energySq x) ^ n * F x)
  let g : Ehrenfest.Torus → ℂ := fun x =>
    shellCarrier dt q ^ n * (mFourier s x * F x)
  let H : Ehrenfest.Torus → ℝ := fun x => (n : ℝ) * error * ‖F x‖
  have hf : Integrable f := Ehrenfest.continuous_integrable (by
    unfold f
    exact (mFourier s).continuous.mul
      (((Ehrenfest.timeRoot_continuous dt).pow n).mul F.continuous))
  have hg : Integrable g := Ehrenfest.continuous_integrable (by
    unfold g
    exact continuous_const.mul ((mFourier s).continuous.mul F.continuous))
  have hH : Integrable H := (Ehrenfest.continuous_integrable F.continuous.norm).const_mul _
  have hleft : Ehrenfest.packetAt dt F n s = ∫ x, f x := by
    simp only [Ehrenfest.packetAt, Ehrenfest.synthesis_integral,
      Ehrenfest.spectrumAt, ContinuousMap.coe_mk, f]
  have hright : referenceBeam dt q F n s = ∫ x, g x := by
    unfold referenceBeam Ehrenfest.synthesis
    rw [integral_const_mul]
  rw [hleft, hright, ← integral_sub hf hg]
  apply (norm_integral_le_of_norm_le hH ?_).trans
  · change (∫ x, H x) ≤ _
    unfold H spectralMass
    rw [integral_const_mul]
  · filter_upwards with x
    by_cases hx : F x = 0
    · simp [f, g, H, hx]
    · have hpow := unit_root_power_error
        (Ehrenfest.timeRoot dt (Ehrenfest.energySq x))
        (shellCarrier dt q) (native_root_unit dt hs x)
        (shell_carrier_unit dt q hs) n
      have hphase : ‖Ehrenfest.timeRoot dt (Ehrenfest.energySq x) ^ n -
          shellCarrier dt q ^ n‖ ≤ (n : ℝ) * error :=
        hpow.trans (mul_le_mul_of_nonneg_left (hroot x hx) (Nat.cast_nonneg _))
      have heq : f x - g x = mFourier s x *
          ((Ehrenfest.timeRoot dt (Ehrenfest.energySq x) ^ n -
            shellCarrier dt q ^ n) * F x) := by
        unfold f g
        ring
      rw [heq, norm_mul, Ehrenfest.monomial_norm, one_mul, norm_mul]
      unfold H
      exact mul_le_mul_of_nonneg_right hphase (norm_nonneg _)

/-- A compact Fourier-chart annulus supporting the prepared spectrum.
The witness lift is part of the support condition; unrestricted torus lifts
would make a low-momentum condition impossible because they differ by integers. -/
def HasAnnularSupport (F : Ehrenfest.Spectrum) (r q width : ℝ) : Prop :=
  ∀ x : Ehrenfest.Torus, F x ≠ 0 → ∃ u : Fin 3 → ℝ,
    Ehrenfest.toTorus u = x ∧
    (∀ a, |Ehrenfest.radians u a| ≤ r) ∧
    |shellRadiusSq u - q| ≤ width

/-- Finite-window preservation for a prepared, genuinely native annular packet.
The error separates C19 dispersion anisotropy and annulus width. -/
theorem native_annular_profile_window
    {dt r q width : ℝ} (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (hw : 0 ≤ width)
    (F : Ehrenfest.Spectrum) (hsupport : HasAnnularSupport F r q width)
    (n : ℕ) (s : CubicSite) :
    ‖Ehrenfest.packetAt dt F n s - referenceBeam dt q F n s‖ ≤
      (n : ℝ) *
        (3 * dt * r * C19Airy.velocityBudget dt r +
          dt * (6 / 19 : ℝ) * width) * spectralMass F := by
  have hs := Ehrenfest.step_stable_small dt hdt hsmall
  apply native_profile_window dt q _ F hs ?_ n s
  intro x hx
  obtain ⟨u, hux, hband, hshell⟩ := hsupport x hx
  subst x
  simpa only [shellCarrier] using
    native_shell_root_error hdt hsmall hr hw u hband hshell

theorem native_annular_profile_window_until
    {dt r q width : ℝ} (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (hw : 0 ≤ width)
    (F : Ehrenfest.Spectrum) (hsupport : HasAnnularSupport F r q width)
    (N n : ℕ) (hn : n ≤ N) (s : CubicSite) :
    ‖Ehrenfest.packetAt dt F n s - referenceBeam dt q F n s‖ ≤
      (N : ℝ) *
        (3 * dt * r * C19Airy.velocityBudget dt r +
          dt * (6 / 19 : ℝ) * width) * spectralMass F := by
  have hbase := native_annular_profile_window hdt hsmall hr hw F hsupport n s
  have hbudget : 0 ≤ 3 * dt * r * C19Airy.velocityBudget dt r +
      dt * (6 / 19 : ℝ) * width := by
    unfold C19Airy.velocityBudget
    positivity
  have hm := spectral_mass_nonnegative F
  have hfactor : 0 ≤
      (3 * dt * r * C19Airy.velocityBudget dt r +
        dt * (6 / 19 : ℝ) * width) * spectralMass F :=
    mul_nonneg hbudget hm
  calc
    _ ≤ (n : ℝ) *
        (3 * dt * r * C19Airy.velocityBudget dt r +
          dt * (6 / 19 : ℝ) * width) * spectralMass F := hbase
    _ ≤ (N : ℝ) *
        (3 * dt * r * C19Airy.velocityBudget dt r +
          dt * (6 / 19 : ℝ) * width) * spectralMass F := by
      have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_right hcast hfactor]

theorem native_annular_packet_runs_freely
    {dt r q width : ℝ} (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (F : Ehrenfest.Spectrum) (_hsupport : HasAnnularSupport F r q width)
    (n : ℕ) (s : CubicSite) :
    Ehrenfest.packetAt dt F (n + 2) s =
      Ehrenfest.transverseStep dt (Ehrenfest.packetAt dt F n)
        (Ehrenfest.packetAt dt F (n + 1)) s := by
  exact exact_native_shell_history dt F
    (Ehrenfest.step_stable_small dt hdt hsmall) n s

/-- The transverse two-dimensional momentum ring and axial band are separate.
This is the geometry relevant to a Bessel-like beam along coordinate two. -/
def HasTransverseRingSupport (F : Ehrenfest.Spectrum)
    (r q radialWidth axialWidth : ℝ) : Prop :=
  ∀ x : Ehrenfest.Torus, F x ≠ 0 → ∃ u : Fin 3 → ℝ,
    Ehrenfest.toTorus u = x ∧
    (∀ a, |Ehrenfest.radians u a| ≤ r) ∧
    |transverseRadiusSq u - q| ≤ radialWidth ∧
    |Ehrenfest.radians u 2| ≤ axialWidth

theorem transverse_ring_implies_shell
    {r q radialWidth axialWidth : ℝ}
    (F : Ehrenfest.Spectrum)
    (h : HasTransverseRingSupport F r q radialWidth axialWidth) :
    HasAnnularSupport F r q (radialWidth + axialWidth ^ 2) := by
  intro x hx
  obtain ⟨u, hu, hband, hring, haxis⟩ := h x hx
  exact ⟨u, hu, hband, transverse_ring_shell_error u hring haxis⟩

/-- Quantitative finite-tick central-profile bound for a transverse ring.
This remains conditional on a prepared, nonzero spectrum; it does not identify
the initial angular average with the standard Bessel J0 function. -/
theorem native_transverse_ring_window
    {dt r q radialWidth axialWidth : ℝ}
    (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (hradial : 0 ≤ radialWidth) (_haxial : 0 ≤ axialWidth)
    (F : Ehrenfest.Spectrum)
    (hsupport : HasTransverseRingSupport F r q radialWidth axialWidth)
    (N n : ℕ) (hn : n ≤ N) (s : CubicSite) :
    ‖Ehrenfest.packetAt dt F n s - referenceBeam dt q F n s‖ ≤
      (N : ℝ) *
        (3 * dt * r * C19Airy.velocityBudget dt r +
          dt * (6 / 19 : ℝ) * (radialWidth + axialWidth ^ 2)) *
        spectralMass F := by
  exact native_annular_profile_window_until hdt hsmall hr
    (by positivity) F (transverse_ring_implies_shell F hsupport) N n hn s

end C19Bessel

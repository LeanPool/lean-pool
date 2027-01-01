/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.IdealSinePolar
public import LeanPool.C19Bessel.J0Angular
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # AngularDirection for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory

/-- A transverse direction is a phase-shifted cosine with amplitude equal
to its Euclidean norm. -/
theorem transverse_direction_phase (m n θ : ℝ) :
    m * Real.cos θ + n * Real.sin θ =
      ‖(⟨m,n⟩ : ℂ)‖ * Real.cos (θ - Complex.arg (⟨m,n⟩ : ℂ)) := by
  let z : ℂ := ⟨m,n⟩
  by_cases hz : z = 0
  · have hm : m = 0 := by simpa [z] using congrArg Complex.re hz
    have hn : n = 0 := by simpa [z] using congrArg Complex.im hz
    simp only [hm, hn, zero_mul, zero_add]
    have h0 : (⟨(0 : ℝ),0⟩ : ℂ) = 0 := rfl
    rw [h0]
    simp only [norm_zero, zero_mul]
  · have hR : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hc : ‖z‖ * Real.cos (Complex.arg z) = m := by
      rw [Complex.cos_arg hz]
      change ‖z‖ * (m / ‖z‖) = m
      field_simp
    have hs : ‖z‖ * Real.sin (Complex.arg z) = n := by
      rw [Complex.sin_arg]
      change ‖z‖ * (n / ‖z‖) = n
      field_simp
    change m * Real.cos θ + n * Real.sin θ =
      ‖z‖*Real.cos (θ - Complex.arg z)
    rw [Real.cos_sub]
    rw [← hc, ← hs]
    ring

private theorem phase_cos_periodic (z : ℝ) :
    Function.Periodic (fun θ : ℝ =>
      C19Airy.phase (z * Real.cos θ)) (2 * Real.pi) := by
  intro θ
  simp [C19Airy.phase, Real.cos_add]

/-- Rotate the full angular integral without changing its normalization. -/
theorem full_angle_direction_eq_cosine (r m n : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      C19Airy.phase (r * (m * Real.cos θ + n * Real.sin θ))) =
    fullAngleCosineExponentialKernel (r*‖(⟨m,n⟩ : ℂ)‖) := by
  let z : ℂ := ⟨m,n⟩
  let f : ℝ → ℂ := fun θ =>
    C19Airy.phase ((r*‖z‖) * Real.cos θ)
  have hphase (θ : ℝ) :
      C19Airy.phase (r * (m * Real.cos θ + n * Real.sin θ)) =
        f (θ - Complex.arg z) := by
    rw [transverse_direction_phase m n θ]
    simp only [f, z]
    congr 1
    ring
  simp_rw [hphase]
  have hperiod : Function.Periodic f (2 * Real.pi) :=
    phase_cos_periodic (r*‖z‖)
  calc
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ - Complex.arg z)) =
        ∫ θ in -Complex.arg z..(2 * Real.pi - Complex.arg z), f θ := by
      simpa only [sub_eq_add_neg, zero_add] using
        (intervalIntegral.integral_comp_add_right
          (a := (0 : ℝ)) (b := 2 * Real.pi) f (-Complex.arg z))
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
      convert hperiod.intervalIntegral_add_eq (-Complex.arg z) 0 using 1 <;>
        ring_nf
    _ = fullAngleCosineExponentialKernel (r*‖z‖) := by
      unfold fullAngleCosineExponentialKernel f C19Airy.phase
      rfl

/-- The all-direction angular rule for the same `J₀` proved in this repo. -/
theorem full_angle_direction_eq_besselJZero (r m n : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      C19Airy.phase (r * (m * Real.cos θ + n * Real.sin θ))) =
      ((2 * Real.pi : ℝ) : ℂ) *
        Complex.besselJ 0 ((r*‖(⟨m,n⟩ : ℂ)‖ : ℝ) : ℂ) := by
  rw [full_angle_direction_eq_cosine]
  exact fullAngleCosineExponentialKernel_eq_besselJZero _

/-- The interval used by the native polar chart has the same full-angle
value as the zero-based interval. -/
theorem polar_angle_direction_eq_besselJZero (r m n : ℝ) :
    (∫ θ in -Real.pi..Real.pi,
      C19Airy.phase (r * (m * Real.cos θ + n * Real.sin θ))) =
      ((2 * Real.pi : ℝ) : ℂ) *
        Complex.besselJ 0 ((r*‖(⟨m,n⟩ : ℂ)‖ : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun θ =>
    C19Airy.phase (r * (m * Real.cos θ + n * Real.sin θ))
  have hper : Function.Periodic f (2 * Real.pi) := by
    intro θ
    change C19Airy.phase (r * (m * Real.cos (θ + 2 * Real.pi)+
      n * Real.sin (θ + 2 * Real.pi))) =
      C19Airy.phase (r * (m * Real.cos θ + n * Real.sin θ))
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  calc
    (∫ θ in -Real.pi..Real.pi, f θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, f θ := by
      convert hper.intervalIntegral_add_eq (-Real.pi) 0 using 1 <;>
        ring_nf
    _ = _ := full_angle_direction_eq_besselJZero r m n

end C19Bessel

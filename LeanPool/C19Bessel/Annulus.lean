/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.PhaseBound

/-! # Annulus for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest

/-- Squared radial momentum of a Fourier-chart point. -/
noncomputable def shellRadiusSq (u : Fin 3 → ℝ) : ℝ := ∑ a, (radians u a) ^ 2

/-- Squared radius in the two coordinates transverse to the beam axis. -/
noncomputable def transverseRadiusSq (u : Fin 3 → ℝ) : ℝ :=
  (radians u 0) ^ 2 + (radians u 1) ^ 2

theorem shell_radius_split (u : Fin 3 → ℝ) :
    shellRadiusSq u = transverseRadiusSq u + (radians u 2) ^ 2 := by
  simp only [shellRadiusSq, transverseRadiusSq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rw [show ((Fin.succ 0).succ : Fin 3) = 2 by decide,
    show (Fin.succ 0 : Fin 3) = 1 by decide]
  ring

/-- A transverse ring plus a finite axial band controls the full shell.
The axial width enters quadratically, as required by the radial dispersion. -/
theorem transverse_ring_shell_error {q width axial : ℝ}
    (u : Fin 3 → ℝ)
    (hring : |transverseRadiusSq u - q| ≤ width)
    (haxis : |radians u 2| ≤ axial) :
    |shellRadiusSq u - q| ≤ width + axial ^ 2 := by
  rw [shell_radius_split]
  have hsq : (radians u 2) ^ 2 ≤ axial ^ 2 := by
    have hbounds := abs_le.mp haxis
    have hmul : 0 ≤ (axial - radians u 2) * (axial + radians u 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h1 := (abs_le.mp hring).1
  have h2 := (abs_le.mp hring).2
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (radians u 2)]

theorem parabolic_angle_shell (dt : ℝ) (u : Fin 3 → ℝ) :
    C19Airy.parabolicAngle dt u = dt * (6 / 19 : ℝ) * shellRadiusSq u := by
  unfold C19Airy.parabolicAngle shellRadiusSq
  rw [Finset.mul_sum]

/-- A finite-width spectral annulus gives a controlled common quadratic phase. -/
theorem shell_angle_error {dt q width : ℝ} (hdt : 0 ≤ dt)
    (_hw : 0 ≤ width) (u : Fin 3 → ℝ)
    (hshell : |shellRadiusSq u - q| ≤ width) :
    |C19Airy.parabolicAngle dt u - dt * (6 / 19 : ℝ) * q| ≤
      dt * (6 / 19 : ℝ) * width := by
  rw [parabolic_angle_shell]
  rw [show dt * (6 / 19 : ℝ) * shellRadiusSq u - dt * (6 / 19 : ℝ) * q =
      (dt * (6 / 19 : ℝ)) * (shellRadiusSq u - q) by ring]
  rw [abs_mul, abs_of_nonneg (mul_nonneg hdt (by norm_num : (0 : ℝ) ≤ 6 / 19))]
  exact mul_le_mul_of_nonneg_left hshell (mul_nonneg hdt (by norm_num))

/-- The native root is uniformly close to one carrier on a narrow annulus. -/
theorem native_shell_root_error {dt r q width : ℝ}
    (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25) (hr : 0 ≤ r)
    (hw : 0 ≤ width) (u : Fin 3 → ℝ)
    (hband : ∀ a, |radians u a| ≤ r)
    (hshell : |shellRadiusSq u - q| ≤ width) :
    ‖timeRoot dt (energySq (toTorus u)) -
      timeRoot dt (energySq (toTorus 0)) *
        C19Airy.phase (-(dt * (6 / 19 : ℝ) * q))‖ ≤
      3 * dt * r * C19Airy.velocityBudget dt r +
        dt * (6 / 19 : ℝ) * width := by
  let z := timeRoot dt (energySq (toTorus 0))
  let angle := C19Airy.parabolicAngle dt u
  let target := dt * (6 / 19 : ℝ) * q
  have hroot := root_budget_from_c19 dt r hdt hsmall hr u hband
  have hphase : ‖C19Airy.phase (-angle) - C19Airy.phase (-target)‖ ≤
      dt * (6 / 19 : ℝ) * width := by
    apply (phase_chord_le _ _).trans
    have he : -angle - -target = -(angle - target) := by ring
    rw [he, abs_neg]
    exact shell_angle_error hdt.le hw u hshell
  have hz : ‖z‖ = 1 := by
    have hs := Ehrenfest.step_stable_small dt hdt hsmall
    have hn := (timeRoot_laws dt (energySq (toTorus 0))
      (rate_nonneg dt hs (toTorus 0))).1
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg z]
  calc
    _ ≤ ‖timeRoot dt (energySq (toTorus u)) - z * C19Airy.phase (-angle)‖ +
        ‖z * C19Airy.phase (-angle) - z * C19Airy.phase (-target)‖ :=
      by
        have he : timeRoot dt (energySq (toTorus u)) -
            z * C19Airy.phase (-target) =
            (timeRoot dt (energySq (toTorus u)) - z * C19Airy.phase (-angle)) +
              (z * C19Airy.phase (-angle) - z * C19Airy.phase (-target)) := by ring
        rw [he]
        exact norm_add_le _ _
    _ ≤ 3 * dt * r * C19Airy.velocityBudget dt r +
        dt * (6 / 19 : ℝ) * width := by
      have hsecond : ‖z * C19Airy.phase (-angle) - z * C19Airy.phase (-target)‖ ≤
          dt * (6 / 19 : ℝ) * width := by
        rw [← mul_sub, norm_mul, hz, one_mul]
        exact hphase
      exact add_le_add hroot hsecond

end C19Bessel

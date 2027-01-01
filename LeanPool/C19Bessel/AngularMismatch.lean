/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.NarrowRing

/-! # AngularMismatch for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest C19Airy

/-- Squared sine and squared angle differ only at fourth order near the origin. -/
theorem sine_sq_fourth_order (t : ℝ) :
    |(Real.sin t) ^ 2 - t ^ 2| ≤ |t|^4 / 3 := by
  have hs : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have he := C19Airy.sin_phase_error t
  have hsum : |Real.sin t + t| ≤ 2 * |t| := by
    calc
      _ ≤ |Real.sin t| + |t| := abs_add_le _ _
      _ ≤ 2 * |t| := by linarith
  have ht : 0 ≤ |t| := abs_nonneg t
  have hd : 0 ≤ |Real.sin t - t| := abs_nonneg _
  calc
    |(Real.sin t) ^ 2 - t ^ 2| = |Real.sin t - t| * |Real.sin t + t| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ (|t|^3 / 6) * (2 * |t|) :=
      mul_le_mul he hsum (abs_nonneg _) (by positivity)
    _ = |t|^4 / 3 := by ring

/-- The actually occupied narrow spectrum has a controlled fourth-order
radial-coordinate discrepancy. This is a pointwise geometric bound, not yet
a comparison of the two integration measures. -/
theorem narrowForwardRing_radial_sine_error {x : Torus}
    (hx : narrowForwardRing (9 / 256) x ≠ 0) :
    ∃ u : Fin 3 → ℝ, toTorus u = x ∧
      |transverseRadiusSq u - radialSinSq x| ≤
        (2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 4 := by
  obtain ⟨u, hu, hband, _, _⟩ := narrowForwardRing_ring_support x hx
  have hshell := narrowForwardRing_sine_shell
    (by norm_num : (0 : ℝ) < 9 / 256) hx
  have hsin (a : Fin 3) :
      (axisCharacter a x).im = Real.sin (radians u a) := by
    rw [← hu, axisCharacter_on_lift]
    change (phase (radians u a)).im = Real.sin (radians u a)
    simp [phase, mul_comm Complex.I]
  have hpart (a : Fin 3) (ha : a = 0 ∨ a = 1) :
      (Real.sin (radians u a)) ^ 2 ≤ radialSinSq x := by
    rcases ha with rfl | rfl
    · simp only [radialSinSq, hsin 0, hsin 1]
      nlinarith [sq_nonneg (Real.sin (radians u 1))]
    · simp only [radialSinSq, hsin 0, hsin 1]
      nlinarith [sq_nonneg (Real.sin (radians u 0))]
  have hsmall (a : Fin 3) (ha : a = 0 ∨ a = 1) :
      |radians u a| ≤ (1 / 25 : ℝ) := by
    have hangle := angle_sq_le_sine_sq (hband a)
    have hp := hpart a ha
    have hsq : (radians u a) ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
      nlinarith [hshell.2]
    simpa using (sq_le_sq.mp hsq)
  have h0 := sine_sq_fourth_order (radians u 0)
  have h1 := sine_sq_fourth_order (radians u 1)
  have hpow0 : |radians u 0|^4 ≤ (1 / 25 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) (hsmall 0 (Or.inl rfl)) 4
  have hpow1 : |radians u 1|^4 ≤ (1 / 25 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) (hsmall 1 (Or.inr rfl)) 4
  refine ⟨u, hu, ?_⟩
  simp only [transverseRadiusSq, radialSinSq, hsin 0, hsin 1]
  have htri := abs_add_le
    ((radians u 0) ^ 2 - (Real.sin (radians u 0)) ^ 2)
    ((radians u 1) ^ 2 - (Real.sin (radians u 1)) ^ 2)
  have hneg0 : |(radians u 0) ^ 2 - (Real.sin (radians u 0)) ^ 2| ≤
      (1 / 25 : ℝ) ^ 4 / 3 := by
    rw [abs_sub_comm]
    exact h0.trans (div_le_div_of_nonneg_right hpow0 (by norm_num))
  have hneg1 : |(radians u 1) ^ 2 - (Real.sin (radians u 1)) ^ 2| ≤
      (1 / 25 : ℝ) ^ 4 / 3 := by
    rw [abs_sub_comm]
    exact h1.trans (div_le_div_of_nonneg_right hpow1 (by norm_num))
  have hident : (radians u 0) ^ 2 + (radians u 1) ^ 2 -
      ((Real.sin (radians u 0)) ^ 2 + (Real.sin (radians u 1)) ^ 2) =
      ((radians u 0) ^ 2 - (Real.sin (radians u 0)) ^ 2) +
      ((radians u 1) ^ 2 - (Real.sin (radians u 1)) ^ 2) := by ring
  rw [hident]
  linarith

end C19Bessel

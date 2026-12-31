/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.J0Local

/-! # NarrowRing for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest C19Airy MeasureTheory

theorem radialSinSq_continuous' : Continuous radialSinSq :=
  ((Complex.continuous_im.comp (axisCharacter 0).continuous).pow 2).add
    ((Complex.continuous_im.comp (axisCharacter 1).continuous).pow 2)

/-- A second radial taper on the prepared spectrum. It changes no native law. -/
noncomputable def radialOuterGate (upper : ℝ) (x : Torus) : ℝ :=
  Real.smoothTransition ((upper ^ 2 - radialSinSq x) / upper ^ 2)

/-- Smooth spectral gate selecting the outer radial edge. -/
noncomputable def radialOuterSpectrum (upper : ℝ) : Spectrum :=
  ⟨fun x => (radialOuterGate upper x : ℂ),
    Complex.continuous_ofReal.comp
      (Real.smoothTransition.continuous.comp
        ((continuous_const.sub radialSinSq_continuous').div_const _))⟩

/-- Narrow forward annular spectrum used for the prepared profile. -/
noncomputable def narrowForwardRing (upper : ℝ) : Spectrum :=
  forwardRing (1 / 10) * radialOuterSpectrum upper

theorem narrowForwardRing_sine_shell {upper : ℝ} (hu : 0 < upper)
    {x : Torus} (hx : narrowForwardRing upper x ≠ 0) :
    (1 / 32 : ℝ) ^ 2 < radialSinSq x ∧ radialSinSq x < upper ^ 2 := by
  have hbase : forwardRing (1 / 10) x ≠ 0 := by
    intro h
    apply hx
    change forwardRing (1 / 10) x * radialOuterSpectrum upper x = 0
    rw [h, zero_mul]
  have houter : radialOuterGate upper x ≠ 0 := by
    intro h
    apply hx
    simp [narrowForwardRing, radialOuterSpectrum, h]
  have hlow : (1 / 32 : ℝ) ^ 2 < radialSinSq x := by
    have hring : smoothRing (1 / 32) (1 / 8) (1 / 4) x ≠ 0 := by
      intro h
      apply hbase
      change smoothRing (1 / 32) (1 / 8) (1 / 4) x *
        axialGateSpectrum (1 / 10) x = 0
      rw [h, zero_mul]
    exact smoothRing_inner_support (by norm_num) hring
  have hdiv : 0 < (upper ^ 2 - radialSinSq x) / upper ^ 2 := by
    by_contra hn
    exact houter (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hn))
  have hsq : 0 < upper ^ 2 := sq_pos_of_pos hu
  exact ⟨hlow, sub_pos.mp ((div_pos_iff_of_pos_right hsq).mp hdiv)⟩

/-- Explicit spectral point in the narrow ring support. -/
noncomputable def narrowPoint : Torus :=
  toTorus ![1 / (60 * Real.pi), 0, 1 / (16 * Real.pi)]

private theorem narrowPoint_phase (a : Fin 3) :
    axisCharacter a narrowPoint =
      phase (if a = 0 then (1 / 30 : ℝ) else if a = 2 then 1 / 8 else 0) := by
  unfold narrowPoint
  rw [axisCharacter_on_lift]
  fin_cases a <;>
    simp [Real.pi_ne_zero, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] <;> norm_num

private theorem narrowPoint_chart :
    chartAperture (fun _ : Fin 3 => (1 / 8 : ℝ))
      (fun _ => (1 / 4 : ℝ)) narrowPoint = 1 := by
  change (∏ a : Fin 3,
    (chartGate (1 / 8) (1 / 4) (axisCharacter a narrowPoint) : ℂ)) = 1
  apply Finset.prod_eq_one
  intro a _
  rw [narrowPoint_phase]
  have ha : |if a = 0 then (1 / 30 : ℝ) else if a = 2 then 1 / 8 else 0| ≤ 1 / 8 := by
    split_ifs <;> norm_num
  rw [chartGate_angle_plateau (1 / 8) (1 / 4)
    (if a = 0 then (1 / 30 : ℝ) else if a = 2 then 1 / 8 else 0)
    (by norm_num) (by norm_num) ha]
  norm_num

private theorem narrowPoint_radial :
    (1 / 32 : ℝ) ^ 2 < radialSinSq narrowPoint ∧
      radialSinSq narrowPoint < (9 / 256 : ℝ) ^ 2 := by
  have hs := Real.sin_ge_sub_cube (show 0 ≤ (1 / 30 : ℝ) by norm_num)
  have hu := Real.sin_le (show 0 ≤ (1 / 30 : ℝ) by norm_num)
  have hsin : (1 / 32 : ℝ) < Real.sin (1 / 30) ∧
      Real.sin (1 / 30) < 9 / 256 := by
    norm_num at hs hu ⊢
    constructor <;> linarith
  have h0 : (axisCharacter 0 narrowPoint).im = Real.sin (1 / 30) := by
    rw [narrowPoint_phase]
    simpa [phase, mul_comm Complex.I] using
      (Complex.exp_ofReal_mul_I_im (x := (1 / 30 : ℝ)))
  have h1 : (axisCharacter 1 narrowPoint).im = 0 := by
    rw [narrowPoint_phase]
    simp [phase]
  simp only [radialSinSq, h0, h1]
  constructor <;> nlinarith [hsin.1, hsin.2]

theorem narrowForwardRing_nonzero :
    narrowForwardRing (9 / 256) narrowPoint ≠ 0 := by
  have hrad := narrowPoint_radial
  have hinner : radialInnerGate (1 / 32) (1 / 8) narrowPoint ≠ 0 := by
    apply ne_of_gt
    apply Real.smoothTransition.pos_of_pos
    exact div_pos (sub_pos.mpr hrad.1) (by norm_num)
  have houter : radialOuterGate (9 / 256) narrowPoint ≠ 0 := by
    apply ne_of_gt
    apply Real.smoothTransition.pos_of_pos
    exact div_pos (sub_pos.mpr hrad.2) (by norm_num)
  have hax : axialGate (1 / 10) narrowPoint ≠ 0 := by
    have hsin := Real.sin_ge_sub_cube (show 0 ≤ (1 / 8 : ℝ) by norm_num)
    have hp : (1 / 10 : ℝ) < Real.sin (1 / 8) := by
      norm_num at hsin ⊢
      linarith
    have hi : (axisCharacter 2 narrowPoint).im = Real.sin (1 / 8) := by
      rw [narrowPoint_phase]
      simpa [phase, mul_comm Complex.I] using
        (Complex.exp_ofReal_mul_I_im (x := (1 / 8 : ℝ)))
    unfold axialGate
    rw [hi]
    exact ne_of_gt (Real.smoothTransition.pos_of_pos
      (div_pos (sub_pos.mpr hp) (by norm_num)))
  change (chartAperture (fun _ : Fin 3 => (1 / 8 : ℝ))
      (fun _ => (1 / 4 : ℝ)) narrowPoint *
      (radialInnerGate (1 / 32) (1 / 8) narrowPoint : ℂ) *
      (axialGate (1 / 10) narrowPoint : ℂ)) *
      (radialOuterGate (9 / 256) narrowPoint : ℂ) ≠ 0
  rw [narrowPoint_chart, one_mul]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hinner)
    (by exact_mod_cast hax)) (by exact_mod_cast houter)

theorem angle_sq_le_sine_sq {t : ℝ} (ht : |t| ≤ 9 / 32) :
    t ^ 2 ≤ (21 / 20 : ℝ) * (Real.sin t) ^ 2 := by
  have herr := sin_phase_error t
  have habs : 0 ≤ |t| := abs_nonneg _
  have hsq : |t| ^ 2 ≤ (9 / 32 : ℝ) ^ 2 := by
    have hfac := mul_nonneg (sub_nonneg.mpr ht)
      (add_nonneg habs (by norm_num : (0 : ℝ) ≤ 9 / 32))
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq habs
  have hsmall : |Real.sin t - t| ≤ |t| / 64 := by
    nlinarith [herr, hmul]
  have htri : |t| ≤ |Real.sin t| + |Real.sin t - t| := by
    have h := abs_add_le (Real.sin t) (t - Real.sin t)
    simpa [abs_sub_comm, add_comm, add_left_comm, add_assoc] using h
  have hlow : (63 / 64 : ℝ) * |t| ≤ |Real.sin t| := by
    linarith
  have hpow : ((63 / 64 : ℝ) * |t|) ^ 2 ≤ |Real.sin t|^2 := by
    have hfac : 0 ≤
        (|Real.sin t| - (63 / 64 : ℝ) * |t|) *
          (|Real.sin t| + (63 / 64 : ℝ) * |t|) :=
      mul_nonneg (sub_nonneg.mpr hlow)
        (add_nonneg (abs_nonneg _)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 63 / 64) habs))
    nlinarith
  rw [sq_abs] at hpow
  rw [mul_pow, sq_abs] at hpow
  nlinarith [hpow, sq_nonneg t]

private theorem sine_sq_le_angle_sq (t : ℝ) :
    (Real.sin t) ^ 2 ≤ t ^ 2 :=
  sq_le_sq.mpr Real.abs_sin_le_abs

/-- The same prepared field has a genuinely narrower physical momentum band. -/
theorem narrowForwardRing_ring_support :
    HasTransverseRingSupport (narrowForwardRing (9 / 256))
      (9 / 32) (2981 / 2621440) (421 / 2621440) (9 / 32) := by
  intro x hx
  have hbase : forwardRing (1 / 10) x ≠ 0 := by
    intro h
    apply hx
    change forwardRing (1 / 10) x * radialOuterSpectrum (9 / 256) x = 0
    rw [h, zero_mul]
  obtain ⟨u, hu, ha, _, haxis⟩ :=
    forwardRing_ring_support (1 / 10) x hbase
  have hshell := narrowForwardRing_sine_shell (by norm_num : (0 : ℝ) < 9 / 256) hx
  have hsin (a : Fin 3) :
      (axisCharacter a x).im = Real.sin (radians u a) := by
    rw [← hu, axisCharacter_on_lift]
    change (phase (radians u a)).im = Real.sin (radians u a)
    simp [phase, mul_comm Complex.I]
  have h0 := angle_sq_le_sine_sq (ha 0)
  have h1 := angle_sq_le_sine_sq (ha 1)
  have hl0 := sine_sq_le_angle_sq (radians u 0)
  have hl1 := sine_sq_le_angle_sq (radians u 1)
  refine ⟨u, hu, ha, ?_, haxis⟩
  unfold transverseRadiusSq
  rw [abs_le]
  simp only [radialSinSq, hsin 0, hsin 1] at hshell
  constructor <;> nlinarith [h0, h1, hl0, hl1, hshell.1, hshell.2]

/-- On the occupied narrow band, both transverse chart gates are identically
one. Thus their square cutoff does not deform the prepared transverse ring. -/
theorem narrowForwardRing_transverse_chart_plateau {x : Torus}
    (hx : narrowForwardRing (9 / 256) x ≠ 0)
    (a : Fin 3) (ha : a = 0 ∨ a = 1) :
    chartGate (1 / 8) (1 / 4) (axisCharacter a x) = 1 := by
  obtain ⟨u, hu, hband, _, _⟩ := narrowForwardRing_ring_support x hx
  have hshell := narrowForwardRing_sine_shell
    (by norm_num : (0 : ℝ) < 9 / 256) hx
  have hsin (b : Fin 3) :
      (axisCharacter b x).im = Real.sin (radians u b) := by
    rw [← hu, axisCharacter_on_lift]
    change (phase (radians u b)).im = Real.sin (radians u b)
    simp [phase, mul_comm Complex.I]
  have hpart : (Real.sin (radians u a)) ^ 2 ≤ radialSinSq x := by
    rcases ha with rfl | rfl
    · simp only [radialSinSq, hsin 0, hsin 1]
      nlinarith [sq_nonneg (Real.sin (radians u 1))]
    · simp only [radialSinSq, hsin 0, hsin 1]
      nlinarith [sq_nonneg (Real.sin (radians u 0))]
  have hangle := angle_sq_le_sine_sq (hband a)
  have hsmall : |radians u a| ≤ (1 / 8 : ℝ) := by
    have hsq : (radians u a) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      nlinarith [hshell.2, hpart, hangle]
    exact (sq_le_sq.mp hsq).trans_eq (by norm_num)
  rw [← hu, axisCharacter_on_lift]
  exact chartGate_angle_plateau (1 / 8) (1 / 4) (radians u a)
    (by norm_num) (by norm_num) hsmall

/-- Axial regularity certificate for the outer radial gate. -/
noncomputable def radialOuterAxisSmooth (upper : ℝ) :
    AxisSmooth 2 (radialOuterSpectrum upper) := by
  refine ⟨0, ?_⟩
  intro x t
  have h : ∀ u : ℝ, radialOuterSpectrum upper (axisShift 2 u x) =
      radialOuterSpectrum upper x := by
    intro u
    simp [radialOuterSpectrum, radialOuterGate,
      radialSinSq_axis_invariant x u]
  simpa only [h, zero_apply] using
    (hasDerivAt_const t (radialOuterSpectrum upper x))

/-- Axial regularity certificate for the narrow forward ring. -/
noncomputable def narrowForwardRingAxisSmooth (upper : ℝ) :
    AxisSmooth 2 (narrowForwardRing upper) :=
  ⟨(forwardRingAxisSmooth (1 / 10)).slope * radialOuterSpectrum upper +
      forwardRing (1 / 10) * (radialOuterAxisSmooth upper).slope,
    fun x t => ((forwardRingAxisSmooth (1 / 10)).along x t).mul
      ((radialOuterAxisSmooth upper).along x t)⟩

private theorem narrow_base_nonzero {upper : ℝ} {x : Torus}
    (hx : narrowForwardRing upper x ≠ 0) : forwardRing (1 / 10) x ≠ 0 := by
  intro h
  apply hx
  change forwardRing (1 / 10) x * radialOuterSpectrum upper x = 0
  rw [h, zero_mul]

theorem narrowForwardRing_center_distance (dt : ℝ) (hs : StableStep dt)
    (n : ℕ) :
    (n : ℝ) * dt * (1 / 100 : ℝ) ≤
      center 2 (packetAt dt (narrowForwardRing (9 / 256)) n) -
        center 2 (packetAt dt (narrowForwardRing (9 / 256)) 0) := by
  apply forward_band_center_distance hs (narrowForwardRingAxisSmooth (9 / 256))
    (fun x hx => forwardRing_velocity_lower dt hs (narrow_base_nonzero hx))
    narrowPoint narrowForwardRing_nonzero n

theorem narrowForwardRing_strict_travel (dt : ℝ) (hs : StableStep dt)
    (n : ℕ) (hn : 0 < n) :
    center 2 (packetAt dt (narrowForwardRing (9 / 256)) 0) <
      center 2 (packetAt dt (narrowForwardRing (9 / 256)) n) := by
  apply forward_band_strict_travel hs (by norm_num)
    (narrowForwardRingAxisSmooth (9 / 256))
    (fun x hx => forwardRing_velocity_lower dt hs (narrow_base_nonzero hx))
    narrowPoint narrowForwardRing_nonzero n hn

theorem narrowForwardRing_central_aperture_window
    {dt : ℝ} (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (R : ℤ) (N n : ℕ) (hn : n ≤ N) (hR : (N : ℤ) ≤ R) :
    ‖aperturePacketAt dt (narrowForwardRing (9 / 256)) R n 0 -
      referenceBeam dt (2981 / 2621440) (narrowForwardRing (9 / 256)) n 0‖ ≤
      (N : ℝ) *
        (3 * dt * (9 / 32) * velocityBudget dt (9 / 32) +
          dt * (6 / 19 : ℝ) * ((421 / 2621440) + (9 / 32) ^ 2)) *
        spectralMass (narrowForwardRing (9 / 256)) :=
  central_aperture_transverse_ring_window hdt hsmall (by norm_num)
    (by norm_num) (by norm_num) _ narrowForwardRing_ring_support R N n hn hR

end C19Bessel

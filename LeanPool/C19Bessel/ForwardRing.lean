/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.Longitudinal

/-! # ForwardRing for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest C19Airy UnitAddTorus

noncomputable section

theorem transverse_character_axis_invariant (a : Fin 3) (ha : a ≠ 2)
    (x : Torus) (t : ℝ) :
    axisCharacter a (axisShift 2 t x) = axisCharacter a x := by
  unfold axisCharacter
  rw [monomial_axisShift]
  fin_cases a <;> simp_all

theorem radialSinSq_axis_invariant (x : Torus) (t : ℝ) :
    radialSinSq (axisShift 2 t x) = radialSinSq x := by
  simp [radialSinSq, transverse_character_axis_invariant 0 (by decide) x t,
    transverse_character_axis_invariant 1 (by decide) x t]

/-- Smooth spectral gate selecting the radial annulus. -/
def radialGateSpectrum (lower inner : ℝ) : Spectrum :=
  ⟨fun x => (radialInnerGate lower inner x : ℂ),
    Complex.continuous_ofReal.comp (radialInnerGate_continuous lower inner)⟩

/-- Axial regularity certificate for the radial gate. -/
def radialGateAxisSmooth (lower inner : ℝ) :
    AxisSmooth 2 (radialGateSpectrum lower inner) := by
  refine ⟨0, ?_⟩
  intro x t
  have h : ∀ u : ℝ, radialGateSpectrum lower inner (axisShift 2 u x) =
      radialGateSpectrum lower inner x := by
    intro u
    simp [radialGateSpectrum, radialInnerGate,
      radialSinSq_axis_invariant x u]
  simpa only [h, zero_apply] using
    (hasDerivAt_const t (radialGateSpectrum lower inner x))

/-- Product regularity certificate for two smooth spectra. -/
def spectrumMulAxisSmooth {F G : Spectrum}
    (hF : AxisSmooth 2 F) (hG : AxisSmooth 2 G) :
    AxisSmooth 2 (F * G) :=
  ⟨hF.slope * G + F * hG.slope,
    fun x t => (hF.along x t).mul (hG.along x t)⟩

/-- Axial regularity certificate for the smooth ring. -/
def smoothRingAxisSmooth (lower inner outer : ℝ) :
    AxisSmooth 2 (smoothRing lower inner outer) := by
  change AxisSmooth 2 (chartAperture (fun _ => inner) (fun _ => outer) *
    radialGateSpectrum lower inner)
  exact spectrumMulAxisSmooth
    (chartAperture_smooth (fun _ => inner) (fun _ => outer) 2)
    (radialGateAxisSmooth lower inner)

/-- A smooth positive-axial-momentum selector. It is only part of the
initial spectrum; the native time update remains untouched. -/
def axialGate (cut : ℝ) (x : Torus) : ℝ :=
  Real.smoothTransition (((axisCharacter 2 x).im - cut) / cut)

/-- Smooth spectral gate restricting forward axial modes. -/
def axialGateSpectrum (cut : ℝ) : Spectrum :=
  ⟨fun x => (axialGate cut x : ℂ),
    Complex.continuous_ofReal.comp
      (Real.smoothTransition.continuous.comp
        (((Complex.continuous_im.comp (axisCharacter 2).continuous).sub
          continuous_const).div_const cut))⟩

theorem axialGate_positive_support {cut : ℝ} (hcut : 0 < cut)
    {x : Torus} (hx : axialGate cut x ≠ 0) :
    cut < (axisCharacter 2 x).im := by
  have hd : 0 < ((axisCharacter 2 x).im - cut) / cut := by
    by_contra hn
    have hz := Real.smoothTransition.zero_of_nonpos (le_of_not_gt hn)
    exact hx hz
  exact sub_pos.mp ((div_pos_iff_of_pos_right hcut).mp hd)

/-- Slope bound for the axial support gate. -/
def axialGateSlope (cut : ℝ) (x : Torus) : ℝ :=
  deriv Real.smoothTransition (((axisCharacter 2 x).im - cut) / cut) *
    ((axisCharacter 2 x * (Complex.I * (2 * Real.pi : ℂ))).im / cut)

theorem axialGateSlope_continuous (cut : ℝ) :
    Continuous (axialGateSlope cut) := by
  have hdc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  have hzc := (axisCharacter 2).continuous
  have hi := Complex.continuous_im.comp hzc
  have hdz : Continuous (fun x : Torus =>
      (axisCharacter 2 x * (Complex.I * (2 * Real.pi : ℂ))).im) :=
    Complex.continuous_im.comp (hzc.mul continuous_const)
  exact (hdc.comp ((hi.sub continuous_const).div_const cut)).mul
    (hdz.div_const cut)

set_option maxHeartbeats 1000000 in
-- The nested derivative and complex phase normalization need this local budget.
theorem axialGate_real_along (cut : ℝ) (x : Torus) (t : ℝ) :
    HasDerivAt (fun u => axialGate cut (axisShift 2 u x))
      (axialGateSlope cut (axisShift 2 t x)) t := by
  have hz : HasDerivAt (fun u => axisCharacter 2 (axisShift 2 u x))
      (axisCharacter 2 (axisShift 2 t x) *
        (Complex.I * (2 * Real.pi : ℂ))) t := by
    simpa [Pi.single_apply, mul_assoc] using character_along 2 2 t x
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  have hg : HasDerivAt
      (fun u => ((axisCharacter 2 (axisShift 2 u x)).im - cut) / cut)
      ((axisCharacter 2 (axisShift 2 t x) *
        (Complex.I * (2 * Real.pi : ℂ))).im / cut) t := by
    simpa using (hi.sub_const cut).div_const cut
  have ht : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition
        (((axisCharacter 2 (axisShift 2 t x)).im - cut) / cut))
      (((axisCharacter 2 (axisShift 2 t x)).im - cut) / cut) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by norm_num) _).hasDerivAt
  dsimp only [axialGate, axialGateSlope]
  exact ht.comp t hg

theorem axialGate_along (cut : ℝ) (x : Torus) (t : ℝ) :
    HasDerivAt (fun u => (axialGate cut (axisShift 2 u x) : ℂ))
      (axialGateSlope cut (axisShift 2 t x) : ℂ) t :=
  (axialGate_real_along cut x t).ofReal_comp

/-- Axial regularity certificate for the forward gate. -/
def axialGateAxisSmooth (cut : ℝ) :
    AxisSmooth 2 (axialGateSpectrum cut) :=
  ⟨⟨fun x => (axialGateSlope cut x : ℂ),
    Complex.continuous_ofReal.comp (axialGateSlope_continuous cut)⟩,
    fun x t => axialGate_along cut x t⟩

/-- Smooth nonzero forward annular spectrum. -/
def forwardRing (cut : ℝ) : Spectrum :=
  smoothRing (1 / 32) (1 / 8) (1 / 4) * axialGateSpectrum cut

/-- Axial regularity certificate for the forward ring. -/
def forwardRingAxisSmooth (cut : ℝ) : AxisSmooth 2 (forwardRing cut) :=
  spectrumMulAxisSmooth (smoothRingAxisSmooth _ _ _)
    (axialGateAxisSmooth cut)

theorem forwardRing_ring_support (cut : ℝ) :
    HasTransverseRingSupport (forwardRing cut) (9 / 32) (325 / 4096)
      (323 / 4096) (9 / 32) := by
  intro x hx
  have hr : ringWitness x ≠ 0 := by
    intro hz
    apply hx
    change smoothRing (1 / 32) (1 / 8) (1 / 4) x = 0 at hz
    change smoothRing (1 / 32) (1 / 8) (1 / 4) x *
      axialGateSpectrum cut x = 0
    rw [hz, zero_mul]
  exact ringWitness_support x hr

theorem forwardRing_axial_support {cut : ℝ} (hcut : 0 < cut)
    {x : Torus} (hx : forwardRing cut x ≠ 0) :
    cut < (axisCharacter 2 x).im := by
  have hg : axialGate cut x ≠ 0 := by
    intro hz
    apply hx
    simp [forwardRing, axialGateSpectrum, hz]
  exact axialGate_positive_support hcut hg

/-- Explicit spectral point in the forward ring support. -/
def forwardPoint : Torus :=
  toTorus ![1 / (32 * Real.pi), 0, 1 / (16 * Real.pi)]

theorem forwardPoint_phase (a : Fin 3) :
    axisCharacter a forwardPoint =
      phase (if a = 0 then (1 / 16 : ℝ) else if a = 2 then 1 / 8 else 0) := by
  unfold forwardPoint
  rw [axisCharacter_on_lift]
  fin_cases a <;>
    simp [Real.pi_ne_zero, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] <;> norm_num

theorem forwardPoint_chart :
    chartAperture (fun _ : Fin 3 => (1 / 8 : ℝ))
      (fun _ => (1 / 4 : ℝ)) forwardPoint = 1 := by
  change (∏ a : Fin 3,
    (chartGate (1 / 8) (1 / 4) (axisCharacter a forwardPoint) : ℂ)) = 1
  apply Finset.prod_eq_one
  intro a _
  rw [forwardPoint_phase]
  have ha : |if a = 0 then (1 / 16 : ℝ) else if a = 2 then 1 / 8 else 0| ≤ 1 / 8 := by
    split_ifs <;> norm_num
  rw [chartGate_angle_plateau (1 / 8) (1 / 4)
    (if a = 0 then (1 / 16 : ℝ) else if a = 2 then 1 / 8 else 0)
    (by norm_num) (by norm_num) ha]
  norm_num

theorem forwardPoint_radial_gt :
    (1 / 32 : ℝ) ^ 2 < radialSinSq forwardPoint := by
  have h0 : axisCharacter 0 forwardPoint = axisCharacter 0 ringPoint := by
    rw [forwardPoint_phase, ringPoint_phase]
    simp
  have h1 : axisCharacter 1 forwardPoint = axisCharacter 1 ringPoint := by
    rw [forwardPoint_phase, ringPoint_phase]
    simp
  simpa [radialSinSq, h0, h1] using ringPoint_radial_gt

theorem forwardRing_nonzero : forwardRing (1 / 10) forwardPoint ≠ 0 := by
  have hgate : axialGate (1 / 10) forwardPoint ≠ 0 := by
    have hsin := Real.sin_ge_sub_cube (show 0 ≤ (1 / 8 : ℝ) by norm_num)
    have hp : (1 / 10 : ℝ) < Real.sin (1 / 8) := by
      norm_num at hsin ⊢
      linarith
    have hi : (axisCharacter 2 forwardPoint).im = Real.sin (1 / 8) := by
      rw [forwardPoint_phase]
      change (phase (1 / 8 : ℝ)).im = Real.sin (1 / 8)
      simpa [phase, mul_comm Complex.I] using
        (Complex.exp_ofReal_mul_I_im (x := (1 / 8 : ℝ)))
    unfold axialGate
    rw [hi]
    exact ne_of_gt (Real.smoothTransition.pos_of_pos
      (div_pos (sub_pos.mpr hp) (by norm_num)))
  have hrad : radialInnerGate (1 / 32) (1 / 8) forwardPoint ≠ 0 := by
    apply ne_of_gt
    apply Real.smoothTransition.pos_of_pos
    exact div_pos (sub_pos.mpr forwardPoint_radial_gt) (by norm_num)
  change chartAperture (fun _ : Fin 3 => (1 / 8 : ℝ))
      (fun _ => (1 / 4 : ℝ)) forwardPoint *
      (radialInnerGate (1 / 32) (1 / 8) forwardPoint : ℂ) *
      (axialGate (1 / 10) forwardPoint : ℂ) ≠ 0
  rw [forwardPoint_chart, one_mul]
  exact mul_ne_zero (by exact_mod_cast hrad) (by exact_mod_cast hgate)

theorem forwardRing_weight_positive : 0 < weight (forwardRing (1 / 10)) :=
  positive_weight_of_nonzero _ forwardPoint forwardRing_nonzero

theorem native_rate_le_22 (dt : ℝ) (hs : StableStep dt)
    (x : Torus) : rate dt x ≤ 22 := by
  have hsq : (rate dt x) ^ 2 =
      Stage1Native.V2.centeredPhaseRateSq dt (energySq x) := by
    exact Real.sq_sqrt (rate_nonneg dt hs x)
  have hK := energySq_le x
  have hKpos := (energySq_pos x).le
  have hdtK : 0 ≤ dt ^ 2 * energySq x :=
    mul_nonneg (sq_nonneg dt) hKpos
  have hrem : 0 ≤ energySq x * (dt ^ 2 * energySq x / 4) :=
    mul_nonneg hKpos (div_nonneg hdtK (by norm_num))
  have hr : 0 ≤ rate dt x := (rate_positive dt hs x).le
  unfold Stage1Native.V2.centeredPhaseRateSq at hsq
  nlinarith [hrem]

theorem forwardRing_velocity_lower (dt : ℝ) (hs : StableStep dt)
    {x : Torus} (hx : forwardRing (1 / 10) x ≠ 0) :
    1 / 100 ≤ velocity dt 2 x := by
  obtain ⟨u, hu, ha, _, _⟩ := forwardRing_ring_support (1 / 10) x hx
  have hax : (1 / 10 : ℝ) < (axisCharacter 2 x).im :=
    forwardRing_axial_support (by norm_num) hx
  have hsin : (1 / 10 : ℝ) < Real.sin (radians u 2) := by
    rw [← hu, axisCharacter_on_lift] at hax
    change (1 / 10 : ℝ) < (phase (radians u 2)).im at hax
    have hi : (phase (radians u 2)).im = Real.sin (radians u 2) := by
      simp [phase, mul_comm Complex.I]
    simpa only [hi] using hax
  have hsinerr := sin_phase_error (radians u 2)
  have hpow : |radians u 2|^3 ≤ (9 / 32 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (ha 2) 3
  have hmom := momentum_calibration u 2 (9 / 32 : ℝ)
    (by norm_num) ha
  rw [hu] at hmom
  have hm : (1 / 40 : ℝ) < momentumSymbol 2 x := by
    have he := (abs_le.mp hsinerr).2
    have hp := (abs_le.mp hmom).1
    norm_num at hpow
    linarith
  have hr := native_rate_le_22 dt hs x
  have hrpos := rate_positive dt hs x
  unfold velocity
  apply (le_div_iff₀ hrpos).2
  nlinarith

/-- The nonzero forward annular packet has an exact positive intensity-center
displacement under the native free C19 tangent recurrence. -/
theorem forwardRing_center_distance (dt : ℝ) (hs : StableStep dt)
    (n : ℕ) :
    (n : ℝ) * dt * (1 / 100 : ℝ) ≤
      center 2 (packetAt dt (forwardRing (1 / 10)) n) -
        center 2 (packetAt dt (forwardRing (1 / 10)) 0) := by
  apply forward_band_center_distance hs (forwardRingAxisSmooth (1 / 10))
    (fun x hx => forwardRing_velocity_lower dt hs hx)
    forwardPoint forwardRing_nonzero n

theorem forwardRing_strict_travel (dt : ℝ) (hs : StableStep dt)
    (n : ℕ) (hn : 0 < n) :
    center 2 (packetAt dt (forwardRing (1 / 10)) 0) <
      center 2 (packetAt dt (forwardRing (1 / 10)) n) := by
  apply forward_band_strict_travel hs (by norm_num)
    (forwardRingAxisSmooth (1 / 10))
    (fun x hx => forwardRing_velocity_lower dt hs hx)
    forwardPoint forwardRing_nonzero n hn

theorem forwardRing_native_window
    {dt : ℝ} (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (N n : ℕ) (hn : n ≤ N) (s : Stage1Native.SharedAction.CubicSite) :
    ‖packetAt dt (forwardRing (1 / 10)) n s -
      referenceBeam dt (325 / 4096) (forwardRing (1 / 10)) n s‖ ≤
      (N : ℝ) *
        (3 * dt * (9 / 32) * velocityBudget dt (9 / 32) +
          dt * (6 / 19 : ℝ) * ((323 / 4096) + (9 / 32) ^ 2)) *
        spectralMass (forwardRing (1 / 10)) :=
  native_transverse_ring_window hdt hsmall (by norm_num)
    (by norm_num) (by norm_num) _ (forwardRing_ring_support _) N n hn s

theorem forwardRing_central_aperture_window
    {dt : ℝ} (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (R : ℤ) (N n : ℕ) (hn : n ≤ N) (hR : (N : ℤ) ≤ R) :
    ‖aperturePacketAt dt (forwardRing (1 / 10)) R n 0 -
      referenceBeam dt (325 / 4096) (forwardRing (1 / 10)) n 0‖ ≤
      (N : ℝ) *
        (3 * dt * (9 / 32) * velocityBudget dt (9 / 32) +
          dt * (6 / 19 : ℝ) * ((323 / 4096) + (9 / 32) ^ 2)) *
        spectralMass (forwardRing (1 / 10)) :=
  central_aperture_transverse_ring_window hdt hsmall (by norm_num)
    (by norm_num) (by norm_num) _ (forwardRing_ring_support _) R N n hn hR

end
end C19Bessel

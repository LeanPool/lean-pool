/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.SampledModes
public import LeanPool.C19Airy.ApertureChart

/-! # SmoothRing for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest C19Airy UnitAddTorus MeasureTheory


/-- Select the canonical representative of each torus point in the centered
Brillouin chart. This is a readout, not a new lattice state. -/
noncomputable def centeredLift (x : Torus) : Fin 3 → ℝ :=
  ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => -(1 / 2 : ℝ))) x).val

theorem centeredLift_represents (x : Torus) :
    toTorus (centeredLift x) = x := by
  have h := (UnitAddTorus.measurableEquivPiIoc
    (fun _ : Fin 3 => -(1 / 2 : ℝ))).symm_apply_apply x
  funext a
  have ha := congrFun h a
  simp [centeredLift, toTorus]

theorem centeredLift_bound (x : Torus) (a : Fin 3) :
    |radians (centeredLift x) a| ≤ Real.pi := by
  have h := ((UnitAddTorus.measurableEquivPiIoc
    (fun _ : Fin 3 => -(1 / 2 : ℝ))) x).property a
  change centeredLift x a ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) at h
  have hp := Real.pi_pos
  unfold radians
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

/-- A continuous radial coordinate on the full torus, used only to build a
smooth annular preparation. The chart gates exclude its remote aliases. -/
noncomputable def radialSinSq (x : Torus) : ℝ :=
  (axisCharacter 0 x).im ^ 2 + (axisCharacter 1 x).im ^ 2

private theorem radialSinSq_continuous : Continuous radialSinSq :=
  ((Complex.continuous_im.comp (axisCharacter 0).continuous).pow 2).add
    ((Complex.continuous_im.comp (axisCharacter 1).continuous).pow 2)

/-- Smooth inner radial cutoff for the annular spectrum. -/
noncomputable def radialInnerGate (lower inner : ℝ) (x : Torus) : ℝ :=
  Real.smoothTransition ((radialSinSq x - lower ^ 2) /
    (inner ^ 2 - lower ^ 2))

theorem radialInnerGate_continuous (lower inner : ℝ) :
    Continuous (radialInnerGate lower inner) :=
  Real.smoothTransition.continuous.comp
    ((radialSinSq_continuous.sub continuous_const).div_const _)

/-- Product of the existing smooth chart aperture and a positive-inner-radius
gate. Both factors are torus functions, so no delta distribution is used. -/
noncomputable def smoothRing (lower inner outer : ℝ) : Spectrum :=
  ⟨fun x => chartAperture (fun _ => inner) (fun _ => outer) x *
    (radialInnerGate lower inner x : ℂ),
    (chartAperture (fun _ => inner) (fun _ => outer)).continuous.mul
      (Complex.continuous_ofReal.comp
        (radialInnerGate_continuous lower inner))⟩

theorem smoothRing_inner_support {lower inner outer : ℝ}
    (hgap : lower ^ 2 < inner ^ 2) {x : Torus}
    (hx : smoothRing lower inner outer x ≠ 0) :
    lower ^ 2 < radialSinSq x := by
  have hg : radialInnerGate lower inner x ≠ 0 := by
    intro h
    apply hx
    simp [smoothRing, h]
  have hpos : 0 < (radialSinSq x - lower ^ 2) /
      (inner ^ 2 - lower ^ 2) := by
    by_contra hn
    have hz := Real.smoothTransition.zero_of_nonpos (le_of_not_gt hn)
    exact hg hz
  have hd : 0 < inner ^ 2 - lower ^ 2 := sub_pos.mpr hgap
  have := (div_pos_iff_of_pos_right hd).mp hpos
  linarith

theorem smoothRing_chart_support {lower inner outer : ℝ}
    (hgap : inner ^ 2 < outer ^ 2) (he : 0 ≤ outer)
    {x : Torus} (hx : smoothRing lower inner outer x ≠ 0) :
    ∀ a : Fin 3,
      |radians (centeredLift x) a| < outer + 2 * outer ^ 3 := by
  have hc : chartAperture (fun _ => inner) (fun _ => outer) x ≠ 0 := by
    intro h
    apply hx
    simp [smoothRing, h]
  intro a
  have hg : chartGate inner outer (axisCharacter a x) ≠ 0 := by
    change (∏ b : Fin 3,
      (chartGate inner outer (axisCharacter b x) : ℂ)) ≠ 0 at hc
    have hp := (Finset.prod_ne_zero_iff.mp hc) a (Finset.mem_univ a)
    exact_mod_cast hp
  rw [← centeredLift_represents x, axisCharacter_on_lift] at hg
  exact chartGate_angle_support inner outer _ hgap he
    (centeredLift_bound x a) hg

private theorem sin_sq_le_angle_sq (u : Fin 3 → ℝ) (a : Fin 3) :
    (axisCharacter a (toTorus u)).im ^ 2 ≤ (radians u a) ^ 2 := by
  rw [axisCharacter_on_lift]
  have h := Real.abs_sin_le_abs (x := radians u a)
  have hi : (phase (radians u a)).im = Real.sin (radians u a) := by
    simp [phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  change (phase (radians u a)).im ^ 2 ≤ (radians u a) ^ 2
  rw [hi]
  exact sq_le_sq.mpr h

/-- This is a genuinely continuous torus spectrum with a positive inner
radius. The axial width is kept explicit as the same chart envelope. -/
theorem smoothRing_transverse_support
    {lower inner outer q width : ℝ}
    (hgap : inner ^ 2 < outer ^ 2)
    (hlow : lower ^ 2 < inner ^ 2) (he : 0 ≤ outer)
    (hr : 0 ≤ outer + 2 * outer ^ 3)
    (hleft : q - width ≤ lower ^ 2)
    (hright : 2 * (outer + 2 * outer ^ 3) ^ 2 ≤ q + width) :
    HasTransverseRingSupport (smoothRing lower inner outer)
      (outer + 2 * outer ^ 3) q width (outer + 2 * outer ^ 3) := by
  intro x hx
  let u := centeredLift x
  have hu : toTorus u = x := centeredLift_represents x
  have hc := smoothRing_chart_support hgap he hx
  have hl := smoothRing_inner_support hlow hx
  have ha (a : Fin 3) : |radians u a| ≤ outer + 2 * outer ^ 3 :=
    (hc a).le
  have h0 : (radians u 0) ^ 2 ≤ (outer + 2 * outer ^ 3) ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using ha 0)
  have h1 : (radians u 1) ^ 2 ≤ (outer + 2 * outer ^ 3) ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using ha 1)
  have hs0 := sin_sq_le_angle_sq u 0
  have hs1 := sin_sq_le_angle_sq u 1
  have hs : radialSinSq x ≤ transverseRadiusSq u := by
    rw [← hu]
    unfold radialSinSq transverseRadiusSq
    linarith
  have hupper : transverseRadiusSq u ≤
      2 * (outer + 2 * outer ^ 3) ^ 2 := by
    unfold transverseRadiusSq
    linarith
  refine ⟨u, hu, ha, ?_, ha 2⟩
  rw [abs_le]
  constructor <;> linarith

/-- Concrete smooth annular spectrum with nonzero mass. -/
noncomputable def ringWitness : Spectrum := smoothRing (1 / 32) (1 / 8) (1 / 4)

/-- Explicit spectral point in the broad ring support. -/
noncomputable def ringPoint : Torus :=
  toTorus ![1 / (32 * Real.pi), 0, 0]

theorem ringWitness_support :
    HasTransverseRingSupport ringWitness (9 / 32) (325 / 4096)
      (323 / 4096) (9 / 32) := by
  have h := smoothRing_transverse_support
    (lower := (1 / 32 : ℝ)) (inner := (1 / 8 : ℝ))
    (outer := (1 / 4 : ℝ)) (q := (325 / 4096 : ℝ))
    (width := (323 / 4096 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num [ringWitness]

theorem ringPoint_phase (a : Fin 3) :
    axisCharacter a ringPoint =
      phase (if a = 0 then (1 / 16 : ℝ) else 0) := by
  unfold ringPoint
  rw [axisCharacter_on_lift]
  fin_cases a <;>
    simp [Real.pi_ne_zero, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] ; norm_num

private theorem ringPoint_chart :
    chartAperture (fun _ : Fin 3 => (1 / 8 : ℝ))
      (fun _ => (1 / 4 : ℝ)) ringPoint = 1 := by
  change (∏ a : Fin 3,
    (chartGate (1 / 8) (1 / 4) (axisCharacter a ringPoint) : ℂ)) = 1
  apply Finset.prod_eq_one
  intro a _
  rw [ringPoint_phase]
  have ha : |if a = 0 then (1 / 16 : ℝ) else 0| ≤ 1 / 8 := by
    split_ifs <;> norm_num
  rw [chartGate_angle_plateau (1 / 8) (1 / 4)
    (if a = 0 then (1 / 16 : ℝ) else 0)
    (by norm_num) (by norm_num) ha]
  norm_num

theorem ringPoint_radial_gt :
    (1 / 32 : ℝ) ^ 2 < radialSinSq ringPoint := by
  have hsin := Real.sin_ge_sub_cube (show 0 ≤ (1 / 16 : ℝ) by norm_num)
  have hp : (1 / 32 : ℝ) < Real.sin (1 / 16) := by
    norm_num at hsin ⊢
    linarith
  have hsq : (1 / 32 : ℝ) ^ 2 < (Real.sin (1 / 16)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin (1 / 16) - 1 / 32)]
  have h0 : (axisCharacter 0 ringPoint).im = Real.sin (1 / 16) := by
    rw [ringPoint_phase]
    change (phase (1 / 16 : ℝ)).im = Real.sin (1 / 16)
    simpa [phase, mul_comm Complex.I] using
      (Complex.exp_ofReal_mul_I_im (x := (1 / 16 : ℝ)))
  have h1 : (axisCharacter 1 ringPoint).im = 0 := by
    rw [ringPoint_phase]
    simp [phase]
  simpa [radialSinSq, h0, h1] using hsq

theorem ringWitness_nonzero : ringWitness ringPoint ≠ 0 := by
  have hd : 0 < (1 / 8 : ℝ) ^ 2 - (1 / 32) ^ 2 := by norm_num
  have hn : 0 < (radialSinSq ringPoint - (1 / 32 : ℝ) ^ 2) /
      ((1 / 8 : ℝ) ^ 2 - (1 / 32) ^ 2) :=
    div_pos (sub_pos.mpr ringPoint_radial_gt) hd
  have hg : 0 < radialInnerGate (1 / 32) (1 / 8) ringPoint := by
    exact Real.smoothTransition.pos_of_pos hn
  change chartAperture (fun _ : Fin 3 => (1 / 8 : ℝ))
      (fun _ => (1 / 4 : ℝ)) ringPoint *
      (radialInnerGate (1 / 32) (1 / 8) ringPoint : ℂ) ≠ 0
  rw [ringPoint_chart, one_mul]
  exact_mod_cast (ne_of_gt hg)

theorem ringWitness_spectral_mass_positive : 0 < spectralMass ringWitness := by
  unfold spectralMass
  exact integral_pos_of_integrable_nonneg_ne_zero
    ringWitness.continuous.norm
    (Ehrenfest.continuous_integrable ringWitness.continuous.norm)
    (fun _ => norm_nonneg _)
    (by simpa using ringWitness_nonzero)

theorem ringWitness_native_window
    {dt : ℝ} (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (N n : ℕ) (hn : n ≤ N) (s : Stage1Native.SharedAction.CubicSite) :
    ‖Ehrenfest.packetAt dt ringWitness n s -
      referenceBeam dt (325 / 4096) ringWitness n s‖ ≤
      (N : ℝ) *
        (3 * dt * (9 / 32) * C19Airy.velocityBudget dt (9 / 32) +
          dt * (6 / 19 : ℝ) * ((323 / 4096) + (9 / 32) ^ 2)) *
        spectralMass ringWitness :=
  native_transverse_ring_window hdt hsmall (by norm_num)
    (by norm_num) (by norm_num) ringWitness ringWitness_support N n hn s

theorem ringWitness_central_aperture_window
    {dt : ℝ} (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (R : ℤ) (N n : ℕ) (hn : n ≤ N) (hR : (N : ℤ) ≤ R) :
    ‖aperturePacketAt dt ringWitness R n 0 -
      referenceBeam dt (325 / 4096) ringWitness n 0‖ ≤
      (N : ℝ) *
        (3 * dt * (9 / 32) * C19Airy.velocityBudget dt (9 / 32) +
          dt * (6 / 19 : ℝ) * ((323 / 4096) + (9 / 32) ^ 2)) *
        spectralMass ringWitness :=
  central_aperture_transverse_ring_window hdt hsmall (by norm_num)
    (by norm_num) (by norm_num) ringWitness ringWitness_support R N n hn hR

end C19Bessel

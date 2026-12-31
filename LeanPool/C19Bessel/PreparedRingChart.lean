/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.BesselRadialBound

/-! # PreparedRingChart for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest C19Airy MeasureTheory Stage1Native.SharedAction


/-- The actual prepared narrow ring, rather than a generic annulus, is
represented by the provider's normalized three-coordinate chart integral.
This is the starting equality for the transverse radial reduction. -/
theorem narrow_ring_initial_chart (dt : ℝ)
    (site : Stage1Native.SharedAction.CubicSite) :
    packetAt dt (narrowForwardRing (9 / 256)) 0 site =
      ∫ u, C19Airy.phase (LeanDirac.latticePhase (radians u) site) *
        narrowForwardRing (9 / 256) (toTorus u) ∂C19Airy.chartMeasure := by
  simpa only [pow_zero, one_mul] using
    (C19Airy.chart_packet dt (narrowForwardRing (9 / 256)) 0 site)

/-- The radial variable of this exact prepared torus spectrum becomes a
squared sine radius in the real Brillouin chart. -/
theorem radialSinSq_on_lift (u : Fin 3 → ℝ) :
    radialSinSq (toTorus u) =
      Real.sin (radians u 0) ^ 2 + Real.sin (radians u 1) ^ 2 := by
  rw [radialSinSq, C19Airy.axisCharacter_on_lift,
    C19Airy.axisCharacter_on_lift]
  simp only [C19Airy.phase, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_im]
  rfl

theorem axisCharacter_im_on_lift (a : Fin 3) (u : Fin 3 → ℝ) :
    (C19Airy.axisCharacter a (toTorus u)).im =
      Real.sin (radians u a) := by
  rw [C19Airy.axisCharacter_on_lift]
  simp only [C19Airy.phase, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_im]
  rfl

/-- All three prepared factors are exposed on the same Fourier chart: a
central chart aperture, a radial sine-coordinate taper, and an axial gate.
No factor is dropped or replaced by a uniform-angle ansatz. -/
theorem narrow_ring_exact_chart_factors (u : Fin 3 → ℝ) :
    narrowForwardRing (9 / 256) (toTorus u) =
      C19Airy.chartAperture (fun _ => 1 / 8) (fun _ => 1 / 4) (toTorus u) *
      ((Real.smoothTransition
        ((Real.sin (radians u 0) ^ 2 + Real.sin (radians u 1) ^ 2 - (1 / 32 : ℝ) ^ 2) /
          ((1 / 8 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)) : ℝ) : ℂ) *
      ((Real.smoothTransition
        ((Real.sin (radians u 2) - (1 / 10 : ℝ))/(1 / 10 : ℝ))) : ℂ) *
      ((Real.smoothTransition
        (((9 / 256 : ℝ) ^ 2 -
          (Real.sin (radians u 0) ^ 2 + Real.sin (radians u 1) ^ 2)) /
          (9 / 256 : ℝ) ^ 2)) : ℂ) := by
  have h0 := radialSinSq_on_lift u
  have h2 := axisCharacter_im_on_lift 2 u
  change C19Airy.chartAperture (fun _ => 1 / 8) (fun _ => 1 / 4) (toTorus u) *
      (radialInnerGate (1 / 32) (1 / 8) (toTorus u) : ℂ) *
      (axialGate (1 / 10) (toTorus u) : ℂ) *
      (radialOuterGate (9 / 256) (toTorus u) : ℂ) = _
  rw [radialInnerGate, axialGate, radialOuterGate, h0, h2]

/-- The centered chart lift returns the chosen representative on its own
Brillouin cell. This lets support theorems about torus points constrain the
literal variables integrated by `chartMeasure`. -/
theorem centeredLift_toTorus_cell (u : Fin 3 → ℝ)
    (hu : ∀ a, u a ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    centeredLift (toTorus u) = u := by
  let y : {v : Fin 3 → ℝ // ∀ a, v a ∈
      Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} :=
    ⟨u, by simpa only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hu⟩
  have hy : (UnitAddTorus.measurableEquivPiIoc
      (fun _ : Fin 3 => -(1 / 2 : ℝ))).symm y = toTorus u := rfl
  rw [← hy]
  exact congrArg Subtype.val
    ((UnitAddTorus.measurableEquivPiIoc
      (fun _ : Fin 3 => -(1 / 2 : ℝ))).apply_symm_apply y)

/-- Every nonzero chart value of the actual narrow ring is in the proved
finite Fourier box. This is a support fact, not an integral approximation. -/
theorem narrow_ring_chart_box_support (u : Fin 3 → ℝ)
    (hu : ∀ a, u a ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (hn : narrowForwardRing (9 / 256) (toTorus u) ≠ 0) :
    ∀ a : Fin 3, |radians u a| < (9 / 32 : ℝ) := by
  have hs : smoothRing (1 / 32) (1 / 8) (1 / 4) (toTorus u) ≠ 0 := by
    intro hz
    apply hn
    change smoothRing (1 / 32) (1 / 8) (1 / 4) (toTorus u) *
      axialGateSpectrum (1 / 10) (toTorus u) *
      radialOuterSpectrum (9 / 256) (toTorus u) = 0
    rw [hz, zero_mul, zero_mul]
  have hb := smoothRing_chart_support (lower := (1 / 32 : ℝ))
    (inner := (1 / 8 : ℝ)) (outer := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) hs
  rw [centeredLift_toTorus_cell u hu] at hb
  simpa only [show (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 3 = 9 / 32 by norm_num]
    using hb

/-- On every occupied chart point, the two transverse aperture factors are
exactly one. The axial aperture remains, so its spectral weight is retained
in the later three-to-two-dimensional integral factorization. -/
theorem narrow_ring_transverse_aperture_on_support (u : Fin 3 → ℝ)
    (hn : narrowForwardRing (9 / 256) (toTorus u) ≠ 0) :
    C19Airy.chartAperture (fun _ => 1 / 8) (fun _ => 1 / 4) (toTorus u) =
      (C19Airy.chartGate (1 / 8) (1 / 4)
        (C19Airy.axisCharacter 2 (toTorus u)) : ℂ) := by
  have h0 := narrowForwardRing_transverse_chart_plateau hn 0 (Or.inl rfl)
  have h1 := narrowForwardRing_transverse_chart_plateau hn 1 (Or.inr rfl)
  have h0c : (C19Airy.chartGate (1 / 8) (1 / 4)
      (C19Airy.axisCharacter 0 (toTorus u)) : ℂ) = 1 := by
    exact_mod_cast h0
  have h1c : (C19Airy.chartGate (1 / 8) (1 / 4)
      (C19Airy.axisCharacter 1 (toTorus u)) : ℂ) = 1 := by
    exact_mod_cast h1
  change (∏ a : Fin 3, (C19Airy.chartGate (1 / 8) (1 / 4)
    (C19Airy.axisCharacter a (toTorus u)) : ℂ)) = _
  simp only [one_div] at h0c h1c
  simp [Fin.prod_univ_succ, one_div, h0c, h1c]

end C19Bessel

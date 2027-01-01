/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.TauCetiBridge
meta import LeanPoolLinters.Challenge

/-! # Diffraction in time from a cubic lattice -/

challenge_pair

open Moshinsky C19SpeedLimit C19Wigner C19Talbot Complex Filter Set
open scoped Topology Interval

/-- The finite shutter field is the chirp integral between its two Fresnel endpoints. -/
public theorem problem_apertureProfile_eq_fresnelArc :
    ∀ {t : ℝ} (_ : 0 < t) (width x : ℝ),
    apertureProfile t width x =
      gaussianScale (imaginaryParameter t) * (Real.sqrt (4 * t) : ℂ) *
        fresnelArc (x / Real.sqrt (4 * t)) ((x+width) / Real.sqrt (4 * t)) :=
  Moshinsky.apertureProfile_eq_fresnelArc

/-- Removing positive spectral damping recovers the finite Fresnel profile. -/
public theorem problem_dampedAperture_tendsto_profile :
    ∀ {t width : ℝ} (_ : 0 < t) (_ : 0 ≤ width) (x : ℝ),
    Tendsto (fun d => dampedAperture d t width x) (𝓝[>] (0 : ℝ))
      (𝓝 (apertureProfile t width x)) :=
  Moshinsky.dampedAperture_tendsto_profile

/-- The edge intensity tends to one quarter as the rear edge recedes. -/
public theorem problem_aperture_intensity_tendsto_quarter :
    ∀ {t : ℝ} (_ : 0 < t),
    Tendsto (fun width => intensity (apertureProfile t width 0)) atTop (𝓝 (1 / 4)) :=
  Moshinsky.aperture_intensity_tendsto_quarter

/-- Actual centered lattice ticks approximate the finite Fresnel profile. -/
public theorem problem_native_finite_shutter_fresnel :
    ∀ {h t width : ℝ} (_ : StableBand h) (_ : 0 < t)
    (_ : 0 ≤ width) (x : ℝ) {η : ℝ} (_ : 0 < η),
    ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ j : Fin 2,
        let step := R / M
        ‖nativeEnvelope L h (fun i : Fin (2 * M) => -(M : ℤ) + i.val)
          (cellWeight (spectralDensity d width) step (-(M : ℤ)))
          (atTick h (gridSpacing L) (observedSlowTime h step t)) j (detectorSite L step x) -
          apertureProfile t width x‖ < η :=
  Moshinsky.native_finite_shutter_fresnel

/-- The native edge intensity approaches the quarter-intensity benchmark. -/
public theorem problem_native_shutter_quarter_intensity :
    ∀ {h t : ℝ} (_ : StableBand h) (_ : 0 < t)
    {η : ℝ} (_ : 0 < η),
    ∃ W : ℝ, ∀ width ≥ W, ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ j : Fin 2,
        |intensity (shutterReadout L h d width R M t 0 j) - 1 / 4| < η :=
  Moshinsky.native_shutter_quarter_intensity

/-- The moving Fresnel profile is the shifted stationary field times a unit phase. -/
public theorem problem_movingAperture_translation :
    ∀ {t : ℝ} (_ : 0 < t) (p width x : ℝ),
    movingAperture p t width x =
      incidentPhase p t x * apertureProfile t width (frontCoordinate p t x) :=
  Moshinsky.movingAperture_translation

/-- One fixed preparation recovers the moving profile uniformly over bounded detector locations
and positive times. -/
public theorem problem_native_moving_shutter_uniform :
    ∀ {h p width t₀ T X : ℝ} (_ : StableBand h)
    (_ : 0 < t₀) (_ : t₀ ≤ T) (_ : 0 ≤ X) (_ : 0 ≤ width) {ε : ℝ} (_ : 0 < ε),
    ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L →
        ∀ t ∈ Icc t₀ T, ∀ x : ℝ, |x| ≤ X → ∀ j : Fin 2,
          ‖packetObservation L h (movingDensity d width p) (R / M) (-(M : ℤ)) (2 * M) t x j -
            movingAperture p t width x‖ < ε :=
  Moshinsky.native_moving_shutter_uniform

/-- One fixed preparation approximates quarter intensity along the moving front throughout the
time interval. -/
public theorem problem_native_moving_front_quarter_uniform :
    ∀ {h p t₀ T : ℝ} (_ : StableBand h)
    (_ : 0 < t₀) (_ : t₀ ≤ T) {ε : ℝ} (_ : 0 < ε),
    ∃ W > 0, ∀ width ≥ W, ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ t ∈ Icc t₀ T, ∀ j : Fin 2,
        |intensity (packetObservation L h (movingDensity d width p)
          (R / M) (-(M : ℤ)) (2 * M) t (2 * t * p) j) - 1 / 4| < ε :=
  Moshinsky.native_moving_front_quarter_uniform

/-- The native chirp integral is the exact oriented difference of independent Fresnel C/S
values. -/
public theorem problem_fresnelArc_eq_tauCeti :
    ∀ (a b : ℝ),
    fresnelArc a b =
      (fresnelAmplitudeScale : ℂ) *
        ((TauCeti.fresnelC ((fresnelArgumentScale * b : ℝ) : ℂ) -
          TauCeti.fresnelC ((fresnelArgumentScale * a : ℝ) : ℂ)) -
          I * (TauCeti.fresnelS ((fresnelArgumentScale * b : ℝ) : ℂ) -
            TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ))) :=
  Moshinsky.fresnelArc_eq_tauCeti

/-- The finite aperture is the standard Fresnel expression with its native Gaussian prefactor. -/
public theorem problem_apertureProfile_eq_tauCeti :
    ∀ {t : ℝ} (_ : 0 < t) (width x : ℝ),
    let a := x / Real.sqrt (4 * t)
    let b := (x + width) / Real.sqrt (4 * t)
    apertureProfile t width x =
      gaussianScale (imaginaryParameter t) * (Real.sqrt (4 * t) : ℂ) *
        ((fresnelAmplitudeScale : ℂ) *
          ((TauCeti.fresnelC ((fresnelArgumentScale * b : ℝ) : ℂ) -
            TauCeti.fresnelC ((fresnelArgumentScale * a : ℝ) : ℂ)) -
            I * (TauCeti.fresnelS ((fresnelArgumentScale * b : ℝ) : ℂ) -
              TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ)))) :=
  Moshinsky.apertureProfile_eq_tauCeti

/-- Actual centered native readouts approach the independent Fresnel expression at committed
ticks. -/
public theorem problem_native_finite_shutter_tauCeti :
    ∀ {h t width : ℝ} (_ : StableBand h) (_ : 0 < t)
    (_ : 0 ≤ width) (x : ℝ) {η : ℝ} (_ : 0 < η),
    ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ j : Fin 2,
        let a := x / Real.sqrt (4 * t)
        let b := (x + width) / Real.sqrt (4 * t)
        ‖shutterReadout L h d width R M t x j -
          gaussianScale (imaginaryParameter t) * (Real.sqrt (4 * t) : ℂ) *
            ((fresnelAmplitudeScale : ℂ) *
              ((TauCeti.fresnelC ((fresnelArgumentScale * b : ℝ) : ℂ) -
                TauCeti.fresnelC ((fresnelArgumentScale * a : ℝ) : ℂ)) -
                I * (TauCeti.fresnelS ((fresnelArgumentScale * b : ℝ) : ℂ) -
                  TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ))))‖ < η :=
  Moshinsky.native_finite_shutter_tauCeti

/-- One fixed prepared native packet approaches the independent moving Fresnel expression
uniformly. -/
public theorem problem_native_moving_shutter_tauCeti :
    ∀ {h p width t₀ T X : ℝ} (_ : StableBand h)
    (_ : 0 < t₀) (_ : t₀ ≤ T) (_ : 0 ≤ X) (_ : 0 ≤ width) {ε : ℝ} (_ : 0 < ε),
    ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L →
        ∀ t ∈ Icc t₀ T, ∀ x : ℝ, |x| ≤ X → ∀ j : Fin 2,
          let z := frontCoordinate p t x
          let a := z / Real.sqrt (4 * t)
          let b := (z + width) / Real.sqrt (4 * t)
          ‖packetObservation L h (movingDensity d width p) (R / M) (-(M : ℤ))
            (2 * M) t x j - incidentPhase p t x *
              (gaussianScale (imaginaryParameter t) * (Real.sqrt (4 * t) : ℂ) *
                ((fresnelAmplitudeScale : ℂ) *
                  ((TauCeti.fresnelC ((fresnelArgumentScale * b : ℝ) : ℂ) -
                    TauCeti.fresnelC ((fresnelArgumentScale * a : ℝ) : ℂ)) -
                    I * (TauCeti.fresnelS ((fresnelArgumentScale * b : ℝ) : ℂ) -
                      TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ)))))‖ < ε :=
  Moshinsky.native_moving_shutter_tauCeti

/-- For positive time, some strictly positive aperture has a nonzero independently
identified target. -/
public theorem problem_aperture_tauCeti_exists_positive_ne_zero :
    ∀ {t : ℝ} (_ : 0 < t),
    ∃ width : ℝ, 0 < width ∧ apertureProfile t width 0 ≠ 0 :=
  Moshinsky.aperture_tauCeti_exists_positive_ne_zero

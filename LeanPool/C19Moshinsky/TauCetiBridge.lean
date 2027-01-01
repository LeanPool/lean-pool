/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMoshinskyDerivation at signed source checkpoint
aee197ad3d3644daf1c0f07f2a841be6f7a9319f.
Exact public source and MIT notice are on the project entry.
The independent Tau Ceti Fresnel functions are imported from the existing library.
-/

module

public import LeanPool.C19Moshinsky.FrontWindow
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic

/-! # Independent standard Fresnel functions as the native shutter endpoint -/

@[expose] public section

open Complex MeasureTheory Filter Set C19SpeedLimit
open scoped Topology Interval
namespace Moshinsky
noncomputable section
/-- Rescale the dimensionless native phase to the standard Fresnel convention. -/
def fresnelArgumentScale : ℝ := Real.sqrt (2 / Real.pi)
/-- Compensate for the change of variables to standard Fresnel argument. -/
def fresnelAmplitudeScale : ℝ := Real.sqrt (Real.pi / 2)
/-- Primitive for the native negative-chirp kernel in independent library functions. -/
def standardFresnelPrimitive (x : ℝ) : ℂ :=
  (fresnelAmplitudeScale : ℂ) *
    (TauCeti.fresnelC ((fresnelArgumentScale * x : ℝ) : ℂ) -
      I * TauCeti.fresnelS ((fresnelArgumentScale * x : ℝ) : ℂ))
lemma fresnelArgumentScale_sq : fresnelArgumentScale ^ 2 = 2 / Real.pi :=
  Real.sq_sqrt (by positivity)
lemma fresnelAmplitudeScale_sq : fresnelAmplitudeScale ^ 2 = Real.pi / 2 :=
  Real.sq_sqrt (by positivity)
lemma fresnelScale_product : fresnelAmplitudeScale * fresnelArgumentScale = 1 := by
  apply (pow_left_inj₀ (by unfold fresnelAmplitudeScale fresnelArgumentScale; positivity)
    (by norm_num : (0 : ℝ) ≤ 1) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, fresnelAmplitudeScale_sq, fresnelArgumentScale_sq]
  field_simp [Real.pi_ne_zero]
lemma standardFresnelPhase (x : ℝ) :
    (Real.pi : ℂ) * ((fresnelArgumentScale * x : ℝ) : ℂ)^2 / 2 = (x : ℂ)^2 := by
  have hq : (fresnelArgumentScale : ℂ)^2 = 2 / (Real.pi : ℂ) := by
    exact_mod_cast fresnelArgumentScale_sq
  rw [Complex.ofReal_mul, mul_pow, hq]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
/-- The imported Fresnel derivative theorems give the original kernel, with no
fitted factors and the negative sign fixed by the native evolution convention. -/
theorem standardFresnelPrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt standardFresnelPrimitive (Complex.exp (-I * (x : ℂ)^2)) x := by
  have hlin : HasDerivAt (fun y : ℝ => fresnelArgumentScale * y)
      fresnelArgumentScale x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul fresnelArgumentScale
  have hc := ((TauCeti.hasDerivAt_fresnelC
    ((fresnelArgumentScale * x : ℝ) : ℂ)).comp_ofReal).scomp x hlin
  have hs := ((TauCeti.hasDerivAt_fresnelS
    ((fresnelArgumentScale * x : ℝ) : ℂ)).comp_ofReal).scomp x hlin
  rw [standardFresnelPhase, Complex.real_smul] at hc hs
  have h := (hc.sub (hs.const_mul I)).const_mul (fresnelAmplitudeScale : ℂ)
  have hscale : (fresnelAmplitudeScale : ℂ) * (fresnelArgumentScale : ℂ) = 1 := by
    exact_mod_cast fresnelScale_product
  convert h using 1
  · rfl
  · rw [show -I * (x : ℂ)^2 = (-(x : ℂ)^2) * I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    calc
      _ = Complex.cos ((x : ℂ)^2) - I * Complex.sin ((x : ℂ)^2) := by ring
      _ = (fresnelAmplitudeScale : ℂ) * (fresnelArgumentScale : ℂ) *
          (Complex.cos ((x : ℂ)^2) - I * Complex.sin ((x : ℂ)^2)) := by rw [hscale, one_mul]
      _ = _ := by ring
/-- Exact oriented interval identity, valid also for negative or reversed endpoints. -/
theorem integral_eq_standardFresnel (a b : ℝ) :
    (∫ u in a..b, Complex.exp (-I * (u : ℂ)^2)) =
      (fresnelAmplitudeScale : ℂ) *
        ((TauCeti.fresnelC ((fresnelArgumentScale * b : ℝ) : ℂ) -
          TauCeti.fresnelC ((fresnelArgumentScale * a : ℝ) : ℂ)) -
          I * (TauCeti.fresnelS ((fresnelArgumentScale * b : ℝ) : ℂ) -
            TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ))) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => standardFresnelPrimitive_hasDerivAt x)
    ((show Continuous (fun u : ℝ => Complex.exp (-I * (u : ℂ)^2)) by
      fun_prop).intervalIntegrable a b)]
  unfold standardFresnelPrimitive
  ring
lemma standardFresnelPrimitive_zero : standardFresnelPrimitive 0 = 0 := by
  simp [standardFresnelPrimitive]
lemma standardFresnelPrimitive_neg (x : ℝ) :
    standardFresnelPrimitive (-x) = -standardFresnelPrimitive x := by
  simp only [standardFresnelPrimitive, mul_neg, Complex.ofReal_neg,
    TauCeti.fresnelC_neg, TauCeti.fresnelS_neg]
  ring
/-- The standard imported target cannot vanish at every positive endpoint. -/
theorem standardFresnelPrimitive_exists_positive_ne_zero :
    ∃ b : ℝ, 0 < b ∧ standardFresnelPrimitive b ≠ 0 := by
  by_contra! hn
  have hzero (x : ℝ) : standardFresnelPrimitive x = 0 := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hb := hn (-x) (by linarith)
      rwa [standardFresnelPrimitive_neg, neg_eq_zero] at hb
    · rw [hx, standardFresnelPrimitive_zero]
    · exact hn x hx
  have hd := (standardFresnelPrimitive_hasDerivAt 0).deriv
  rw [show standardFresnelPrimitive = fun _ => (0 : ℂ) by funext x; exact hzero x] at hd
  simp at hd

/-- Identification of the previously derived native dimensionless Fresnel arc with the
independently defined standard Fresnel integrals in Tau Ceti. The identity is oriented. -/
theorem fresnelArc_eq_tauCeti (a b : ℝ) :
    fresnelArc a b =
      (fresnelAmplitudeScale : ℂ) *
        ((TauCeti.fresnelC ((fresnelArgumentScale * b : ℝ) : ℂ) -
          TauCeti.fresnelC ((fresnelArgumentScale * a : ℝ) : ℂ)) -
          I * (TauCeti.fresnelS ((fresnelArgumentScale * b : ℝ) : ℂ) -
            TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ))) :=
  integral_eq_standardFresnel a b

/-- The previously derived finite aperture has an exact Tau Ceti Fresnel endpoint,
including the native Gaussian prefactor and diffraction length. -/
theorem apertureProfile_eq_tauCeti {t : ℝ} (ht : 0 < t) (width x : ℝ) :
    let a := x / Real.sqrt (4 * t)
    let b := (x + width) / Real.sqrt (4 * t)
    apertureProfile t width x =
      gaussianScale (imaginaryParameter t) * (Real.sqrt (4 * t) : ℂ) *
        ((fresnelAmplitudeScale : ℂ) *
          ((TauCeti.fresnelC ((fresnelArgumentScale * b : ℝ) : ℂ) -
            TauCeti.fresnelC ((fresnelArgumentScale * a : ℝ) : ℂ)) -
            I * (TauCeti.fresnelS ((fresnelArgumentScale * b : ℝ) : ℂ) -
              TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ)))) := by
  dsimp only
  rw [apertureProfile_eq_fresnelArc ht, fresnelArc_eq_tauCeti]

/-- The actual centered-update, carrier-removed shutter envelope approaches the
independently implemented C/S expression on all sufficiently fine grids at committed
native ticks. The aperture, detector position and tolerance are fixed before preparing
the packet. -/
theorem native_finite_shutter_tauCeti {h t width : ℝ} (hs : StableBand h) (ht : 0 < t)
    (hw : 0 ≤ width) (x : ℝ) {η : ℝ} (hη : 0 < η) :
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
                  TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ))))‖ < η := by
  obtain ⟨d, R, M, N, hd, hR, hM, hN⟩ := native_finite_shutter_fresnel hs ht hw x hη
  refine ⟨d, R, M, N, hd, hR, hM, fun L _ hL j => ?_⟩
  dsimp only
  rw [← apertureProfile_eq_tauCeti ht width x]
  exact hN L hL j

/-- The moving-window theorem also ends directly in the independent Fresnel integrals.
The native readout is the common-zero-mode-carrier-removed envelope, while
`incidentPhase` restores the moving carrier in the target. The front coordinate is
fixed by the native dispersion relation. -/
theorem native_moving_shutter_tauCeti {h p width t₀ T X : ℝ} (hs : StableBand h)
    (ht₀ : 0 < t₀) (htT : t₀ ≤ T) (hX : 0 ≤ X) (hw : 0 ≤ width) {ε : ℝ} (hε : 0 < ε) :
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
                      TauCeti.fresnelS ((fresnelArgumentScale * a : ℝ) : ℂ)))))‖ < ε := by
  obtain ⟨d, R, M, N, hd, hR, hM, hN⟩ :=
    native_moving_shutter_uniform hs ht₀ htT hX hw hε
  refine ⟨d, R, M, N, hd, hR, hM, fun L _ hL t ht x hx j => ?_⟩
  have htpos := ht₀.trans_le ht.1
  dsimp only
  rw [← apertureProfile_eq_tauCeti htpos width (frontCoordinate p t x),
    ← movingAperture_translation htpos p width x]
  exact hN L hL t ht x hx j

/-- The native Gaussian prefactor never vanishes at positive time. -/
lemma native_gaussianScale_ne_zero {t : ℝ} (ht : 0 < t) :
    gaussianScale (imaginaryParameter t) ≠ 0 := by
  unfold gaussianScale angularNormalization
  apply mul_ne_zero
  · exact inv_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl
      (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (imaginaryParameter_ne_zero ht)))

/-- For every positive time the external-function target is nonzero for some strictly
positive width at the edge. Together with native_finite_shutter_tauCeti this excludes
an identification valid only for an empty aperture. -/
theorem aperture_tauCeti_exists_positive_ne_zero {t : ℝ} (ht : 0 < t) :
    ∃ width : ℝ, 0 < width ∧ apertureProfile t width 0 ≠ 0 := by
  obtain ⟨b, hb, hbne⟩ := standardFresnelPrimitive_exists_positive_ne_zero
  let ell := Real.sqrt (4 * t)
  have he : 0 < ell := Real.sqrt_pos.2 (by positivity)
  refine ⟨b * ell, mul_pos hb he, ?_⟩
  have hend : (0 + b * ell) / Real.sqrt (4 * t) = b := by
    change (0 + b * ell) / ell = b
    rw [zero_add, mul_div_cancel_right₀ _ he.ne']
  rw [apertureProfile_eq_tauCeti ht, zero_div, hend]
  simp only [mul_zero, Complex.ofReal_zero, TauCeti.fresnelC_zero, TauCeti.fresnelS_zero,
    sub_zero]
  exact mul_ne_zero (mul_ne_zero (native_gaussianScale_ne_zero ht)
    (Complex.ofReal_ne_zero.mpr he.ne')) hbne

end
end Moshinsky

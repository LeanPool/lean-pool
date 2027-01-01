/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19YoungInterference.OutgoingScreen
public import LeanPool.C19YoungInterference.ScreenWitness
public import LeanPool.C19YoungInterference.HelmholtzComparison
meta import LeanPoolLinters.Challenge

/-! # Young interference on the C19 lattice -/

challenge_pair

open YoungInterference YoungInterference.Native YoungInterference.Amplitude
open YoungInterference.ScreenWitness YoungInterference.ScreenPulse
open YoungInterference.Screen YoungInterference.PulseReference Filter
open YoungInterference.Refinement YoungInterference.LocalScreen YoungInterference.PeriodicSampling
open YoungInterference.OutgoingScreen hiding shot
open scoped Topology

public theorem problem_local_controls :
    ∀ (h a : ℝ) (_hh : h ≠ 0) (_ha : a ≠ 0),
      launched h (transverse 0) (transverse (shot 1)) a 2 sensor 1 =
        2 * launched h (transverse 0) (transverse (shot 0)) a 2 sensor 1 ∧
      launched h (transverse 0) (transverse (shot (-1))) a 2 sensor 1 = 0 ∧
      launched h (transverse 0) (transverse (shot 0)) a 2 sensor 1 ≠ 0 :=
  YoungInterference.ScreenWitness.live_controls

public theorem problem_screen_family :
    ∀ (R d s sign : ℝ) (_hR : |d| / 2 + 16 ≤ R) (_hs : |s| ≤ 1),
      let h := clockRatio
      let L := extent R d
      let omega : ℝ := 1 / 10
      let f := fun m => sample (N := meshSize m) h L (OutgoingScreen.shot L R d s sign (origin R d))
      (∀ m, Tendsto (fun a => observedPower (screenDetector h L omega m (detectorSite m)) h a R⁻¹
        (f m 0) (f m 1)) (𝓝[≠] 0)
        (𝓝 (Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
          (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))))) ∧
      Tendsto (fun m => Complex.normSq ((screenDetector h L omega m
        (detectorSite m)).tangentRecord h
        (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))) atTop
        (𝓝 (Complex.normSq (tone omega signal) * Screen.intensity d s (omega / speed) R⁻¹ sign)) :=
  YoungInterference.OutgoingScreen.screen_family

public theorem problem_far_family :
    ∀ (d s : ℝ),
      Tendsto (fun R : ℝ => Complex.normSq (tone (1 / 10) signal) *
          Screen.intensity d s ((1 / 10) / speed) R⁻¹ 1) atTop
        (𝓝 (Complex.normSq (tone (1 / 10) signal) *
          (4 * Real.cos (((1 / 10) / speed) * (d * s) / 2) ^ 2))) ∧
      Tendsto (fun R : ℝ => Complex.normSq (tone (1 / 10) signal) *
          Screen.intensity d s ((1 / 10) / speed) R⁻¹ (-1)) atTop
        (𝓝 (Complex.normSq (tone (1 / 10) signal) *
          (4 * Real.sin (((1 / 10) / speed) * (d * s) / 2) ^ 2))) :=
  YoungInterference.OutgoingScreen.far_family

open YoungInterference.HelmholtzComparison YoungInterference.ScreenPlacement MeasureTheory

public theorem problem_outgoing_tone_eq_helmholtz :
    ∀ (omega c : ℝ) (_ : 0 < omega) (_ : 0 < c)
    (x y : Point) (_ : 0 < separation x y) (g : ℝ → ℂ),
    tone omega (outgoingTrace c (separation x y) g) =
      (4 * (Real.pi : ℂ)) *
        TauCeti.helmholtzKernel (EuclideanSpace ℝ (Fin 3))
          (omega/c) (displacement x y) * tone omega g :=
  _root_.YoungInterference.HelmholtzComparison.outgoing_tone_eq_helmholtz

public theorem problem_pair_tone_eq_helmholtz :
    ∀ (omega c : ℝ) (_ : 0 < omega) (_ : 0 < c)
    (x y0 y1 : Point) (_ : 0 < separation x y0) (_ : 0 < separation x y1)
    (sign : ℝ) (g : ℝ → ℂ) (_ : Integrable (toneIntegrand omega g)),
    tone omega (pairTrace c (separation x y0) (separation x y1) sign g) =
      kernelPairTone omega c x y0 y1 sign g :=
  _root_.YoungInterference.HelmholtzComparison.pair_tone_eq_helmholtz

public theorem problem_kernel_screen_power_eq_native :
    ∀ (omega c R d s sign : ℝ)
    (_ : 0 < omega) (_ : 0 < c) (_ : 0 < R) (_ : |s| ≤ 1)
    (_ : |d*R⁻¹/2| < 1) (g : ℝ → ℂ) (_ : Integrable (toneIntegrand omega g)),
    kernelScreenPower omega c R d s sign g =
      Complex.normSq (tone omega g) * Screen.intensity d s (omega/c) R⁻¹ sign :=
  _root_.YoungInterference.HelmholtzComparison.kernel_screen_power_eq_native

public theorem problem_native_screen_family_helmholtz :
    ∀ (R d s sign : ℝ)
    (_ : |d|/2+16 ≤ R) (_ : |s| ≤ 1),
    let h := clockRatio
    let L := extent R d
    let omega : ℝ := 1/10
    let f := fun m => sample (N := meshSize m) h L (OutgoingScreen.shot L R d s sign (origin R d))
    (∀ m, Tendsto (fun a => observedPower (screenDetector h L omega m (detectorSite m)) h a R⁻¹
      (f m 0) (f m 1)) (𝓝[≠] 0)
      (𝓝 (Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
        (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))))) ∧
    Tendsto (fun m => Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
      (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))) atTop
      (𝓝 (kernelScreenPower omega speed R d s sign signal)) :=
  _root_.YoungInterference.HelmholtzComparison.native_screen_family_helmholtz

public theorem problem_kernel_screen_midline_controls :
    0 < kernelScreenPower (1/10) speed 17 2 0 1 signal ∧
      kernelScreenPower (1/10) speed 17 2 0 (-1) signal = 0 :=
  _root_.YoungInterference.HelmholtzComparison.kernel_screen_midline_controls

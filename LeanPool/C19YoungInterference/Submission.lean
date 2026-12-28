/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19YoungInterference.OutgoingScreen
public import LeanPool.C19YoungInterference.ScreenWitness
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

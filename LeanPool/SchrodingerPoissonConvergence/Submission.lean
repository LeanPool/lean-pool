/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardLiveConvergence
public import LeanPool.SchrodingerPoissonConvergence.StandingPhaseReadoutLimit
public import LeanPool.SchrodingerPoissonConvergence.TauCetiRadialPotential
meta import LeanPoolLinters.Challenge

/-! # Standing lattice convergence and the continuum phase limit -/

challenge_pair

open Complex Filter C19Core.CoarseGraining C19SchrodingerPoisson Stage1Native.SharedAction
open scoped Topology

public theorem problem_choquard_live_slow_time_convergence :
    ∃ a > 0, ∃ t₀ : ℝ, ∃ L > 1, ∃ profileBound ≥ 0,
      StandingWeightedProfile (choquardMatterProfile a t₀) (choquardRegulatorProfile a t₀ L)
        (choquardFrequency L) profileBound ∧
      ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ T : ℝ, 0 ≤ T →
        ∃ C > 0, ∃ eta > 0,
          ∀ t h : ℝ, 0 < t → t ≤ eta → 0 < h → h ≤ 1 / 32 → h ≤ t ^ 2 →
          let m := b * t
          let freq := choquardFrequency L
          let p := matter (m ^ 4) (realSample (m ^ 2) (choquardMatterProfile a t₀))
          let c := regulator (m ^ 4) (fun i => choquardRegulatorProfile a t₀ L (samplePoint (m ^
            2) i))
          let w := standingRoot h (361 + 38 * m ^ 4 * freq)
          let live := standingLive h w p c
          let ref := standingReference w p c
          let phaseFreq := b ^ 4 * freq
          let phaseDefect := T * (‖standingPhaseSlope phaseFreq (h,
            t ^ 4) - (-I * (phaseFreq : ℂ))‖ +
            h * t ^ 4 * phaseFreq ^ 2)
          ‖p 0‖ / t ^ 4 = (6 * Real.sqrt 2 / 19) * b ^ 4 * a ∧
          ∀ n : ℕ, (n : ℝ) * (h * t ^ 4) ≤ T → ∀ i,
            ‖((live n).1 i - (ref n).1 i) / (t : ℂ) ^ 4‖ ≤ C * t ∧
            ‖((live n).2 i - (ref n).2 i) / (t : ℂ) ^ 4‖ ≤ C * t ∧
            ‖((star (carrierStep h)) ^ n * (live n).1 i -
              Complex.exp (-I * (↑(phaseFreq * ((n : ℝ) * (h * t ^ 4))) : ℂ)) * p i) / (t : ℂ) ^
                4‖ ≤
                C * t + phaseDefect :=
  C19SchrodingerPoisson.choquard_live_slow_time_convergence

public theorem problem_standing_uniform_error_tends_to_zero :
    ∀ (C T freq : ℝ),
    Tendsto (fun x : ℝ × ℝ => C * x.2 +
      T * (‖standingPhaseSlope freq (x.1, x.2 ^ 4) - (-I * (freq : ℂ))‖ + x.1 * x.2 ^ 4 * freq ^ 2))
      (𝓝 (0, 0)) (𝓝 0) :=
  C19SchrodingerPoisson.standing_uniform_error_tends_to_zero

open MeasureTheory

public theorem problem_standing_radial_newtonian_kernel :
    ∀ (f g : ℝ → ℝ) (freq C : ℝ) (_ : 0 ≤ C)
    (_ : StandingWeightedProfile (radialCartesian f) (radialCartesian g) freq C)
    (x : EuclideanSpace ℝ (Fin 3)),
      radialCartesian g (fun i => x i) =
      -(19 / 12 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3),
        TauCeti.newtonianKernel 3 (x - y) * (radialCartesian f (fun i => y i)) ^ 2 :=
  C19SchrodingerPoisson.standing_radial_newtonian_kernel

public theorem problem_choquard_native_newtonian_kernel :
    ∃ a > 0, ∃ t₀ L : ℝ, 1 < L ∧
      ∃ C ≥ 0,
      StandingWeightedProfile (choquardMatterProfile a t₀) (choquardRegulatorProfile a t₀ L)
        (choquardFrequency L) C ∧
      choquardMatterProfile a t₀ 0 ≠ 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        choquardRegulatorProfile a t₀ L (fun i => x i) =
          -(19 / 12 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3),
            TauCeti.newtonianKernel 3 (x - y) * (choquardMatterProfile a t₀ (fun i => y i)) ^ 2 :=
  C19SchrodingerPoisson.choquard_native_newtonian_kernel

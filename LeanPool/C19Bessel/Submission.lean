/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the upstream LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.PreparedJ0Profile
meta import LeanPoolLinters.Challenge

/-! # Submission for the finite-width cubic Bessel profile -/

challenge_pair

open C19Bessel MeasureTheory Ehrenfest

noncomputable section

public theorem problem_prepared_native_ring_J0_profile (dt : ℝ)
    (site : Stage1Native.SharedAction.CubicSite) :
    let R : ℝ := ‖(⟨(site 0 : ℝ),(site 1 : ℝ)⟩ : ℂ)‖
    let A : ℂ := ∫ z : ℝ, preparedAxialFactor site z
      ∂(volume.restrict (Set.Ioc (-(1/2 : ℝ)) (1/2)))
    let Mchart : ℝ := ∫ p in sineChartSquare,
      preparedSinePlaneWeight p ∂(volume.prod volume)
    let Echart : ℝ :=
      ((625/624 : ℝ)^2 *
        (|(site 0 : ℝ)|+|(site 1 : ℝ)|) * ((2/25 : ℝ)^3 / 6) +
        ((625/624 : ℝ)^2 - 1))
    let Ewidth : ℝ := (2*Real.pi)*R*(1/512 : ℝ)
    ‖(2*Real.pi : ℝ) • ((2*Real.pi : ℝ) •
        packetAt dt (narrowForwardRing (9/256)) 0 site) -
      A * (preparedRadialMass •
        (((2*Real.pi : ℝ) : ℂ) *
          Complex.besselJ 0 (((17/512 : ℝ)*R : ℝ) : ℂ)))‖ ≤
      ‖A‖ * (Echart*Mchart + Ewidth*preparedRadialMass) :=
  C19Bessel.prepared_native_ring_J0_profile

public theorem problem_prepared_radial_mass_pos : 0 < preparedRadialMass :=
  C19Bessel.prepared_radial_mass_pos

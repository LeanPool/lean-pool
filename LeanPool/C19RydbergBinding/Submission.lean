/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialLivePreparation
public import LeanPool.C19RydbergBinding.TauCetiCoulomb
meta import LeanPoolLinters.Challenge

/-! # Main theorem statement -/

challenge_pair

open Filter Rydberg Rydberg.Quiet
open scoped Topology

/-- A common native point source supports two converging live binding readouts. -/
public theorem problem_quiet_point_source_live_binding :
    ∀ (T : ℝ), 0 < T →
      ∃ (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n)) (N : ℕ → ℕ) (k₀ k₁ b : ℝ)
        (m₀ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₀ 0)
        (m₁ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₁ b)
        (fine₀ : ∀ n, k₀ * s n ≤ 1 / 2) (fine₁ : ∀ n, k₁ * s n ≤ 1 / 2),
        let f₀ := fun n => fullRadialLiveFrequency (bg n) k₀ 0 m₀.1 (fine₀ n) (N n)
        let f₁ := fun n => fullRadialLiveFrequency (bg n) k₁ b m₁.1 (fine₁ n) (N n)
        Tendsto s atTop (𝓝 0) ∧ Tendsto (fun n => (N n : ℝ) * (s n) ^ 2) atTop (𝓝 T) ∧ k₁ < k₀ ∧
        Tendsto f₀ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₀ ^ 2))) ∧
        Tendsto f₁ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₁ ^ 2))) ∧
        Tendsto (fun n => f₁ n / f₀ n) atTop (𝓝 (1 / 4)) :=
  Rydberg.Quiet.quiet_point_source_live_binding

/-- The two actual native reference profiles and live frequency limits agree with
independent scaled Coulomb states on one common history. -/
public theorem problem_quiet_point_source_coulomb_profiles :
    ∀ (T : ℝ), 0 < T →
      ∃ (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n)) (N : ℕ → ℕ) (k₀ k₁ b : ℝ)
        (m₀ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₀ 0)
        (m₁ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₁ b)
        (fine₀ : ∀ n, k₀ * s n ≤ 1 / 2) (fine₁ : ∀ n, k₁ * s n ≤ 1 / 2),
        let f₀ := fun n => fullRadialLiveFrequency (bg n) k₀ 0 m₀.1 (fine₀ n) (N n)
        let f₁ := fun n => fullRadialLiveFrequency (bg n) k₁ b m₁.1 (fine₁ n) (N n)
        Tendsto s atTop (𝓝 0) ∧ Tendsto (fun n => (N n : ℝ) * (s n) ^ 2) atTop (𝓝 T) ∧ k₁ < k₀ ∧
        Tendsto f₀ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₀ ^ 2))) ∧
        Tendsto f₁ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₁ ^ 2))) ∧
        Tendsto (fun n => f₁ n / f₀ n) atTop (𝓝 (1 / 4)) ∧
        k₀ = (38 / (4 * Real.pi)) / (2 * 12) ∧
        k₀ = 2 * k₁ ∧ b = -k₁ ∧
        (∀ r, 2 * k₀ * Radial.mode k₀ 0 r = TauCeti.hydrogenRadial 1 0 (k₀ * r)) ∧
        (∀ r, -k₀ * Radial.mode k₁ b r =
          Real.sqrt 2 * TauCeti.hydrogenRadial 2 0 (k₀ * r)) ∧
        Tendsto f₀ atTop (𝓝 (-(-1 : ℝ) * (12 * k₀ ^ 2 / (361 * Real.sqrt 3)))) ∧
        Tendsto f₁ atTop (𝓝 (-(-1 / 4 : ℝ) * (12 * k₀ ^ 2 / (361 * Real.sqrt 3)))) :=
  _root_.Rydberg.Quiet.quiet_point_source_coulomb_profiles

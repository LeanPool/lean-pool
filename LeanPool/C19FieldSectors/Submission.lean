/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19FieldSectors.Stage2.CorkscrewMaxwell
public import LeanPool.C19FieldSectors.Stage2.SourceAudit
public import LeanPool.C19FieldSectors.Stage2.MeasuredBalance
public import LeanPool.C19FieldSectors.Stage2.ThreeSectors
public import LeanPool.C19FieldSectors.LegacyStatements
public import LeanPool.C19FieldSectors.NewtonShell.Theorem
public import LeanPool.C19FieldSectors.NewtonShell.TauCetiPotential
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_clock_from_measured_energy :
    ∀ (u : LeanEinstein.Stage2.Site → ℝ),
      LeanEinstein.Stage2.BoundedProfile u →
        Filter.Tendsto u Filter.cofinite (nhds 0) →
          ∀ (n : ℕ) (cut : Finset LeanEinstein.Stage2.Site),
            (∀ i ∉ cut,
                deriv
                    (fun (s : ℝ) ↦
                      LeanEinstein.Stage2.nativeEnergy
                        (LeanEinstein.Stage2.bodyHistory u s n)
                        (LeanEinstein.Stage2.bodyHistory u s (n + 1)) i)
                    0 =
                  0) →
              ∀ (i : LeanEinstein.Stage2.Site),
                deriv (fun (s : ℝ) ↦ LeanEinstein.Stage2.bodyDent u s n i) 0 =
                  (∑ j ∈ cut,
                      LeanEinstein.c19SliceKernel (i - j) *
                        deriv
                          (fun (s : ℝ) ↦
                            LeanEinstein.Stage2.nativeEnergy
                              (LeanEinstein.Stage2.bodyHistory u s n)
                              (LeanEinstein.Stage2.bodyHistory u s (n + 1)) j)
                          0) /
                    (12 * LeanEinstein.Stage2.D) :=
  _root_.LeanEinstein.Stage2.clock_from_measured_energy

public theorem problem_massive_ball_clock :
    ∀ (R : ℝ),
      0 < R →
        ∀ (a : ℕ → ℝ),
          (∀ (n : ℕ), 0 < a n) →
            Filter.Tendsto a Filter.atTop (nhds 0) →
              ∀ (t : ℕ), LeanEinstein.Stage2.SolidBallClock R a t :=
  _root_.LeanEinstein.Stage2.massive_ball_clock

public theorem problem_measuredWeakSourceResponse :
    ∀ (n : ℕ), LeanEinstein.Stage2.MeasuredWeakSourceResponse n :=
  _root_.LeanEinstein.Stage2.measuredWeakSourceResponse

public theorem problem_newton_shell :
    ∀ (a : ℕ → ℝ),
      (∀ n, 0 < a n) →
      Filter.Tendsto a Filter.atTop (nhds 0) →
      ∀ (t : ℕ) (R : ℝ), 0 < R →
        (∀ x y : LeanEinstein.Stage2.PhysicalSpace, ‖x‖ < R → ‖y‖ < R →
          Filter.Tendsto (fun n =>
            LeanEinstein.Stage2.NewtonShell.readShell R a t n x -
              LeanEinstein.Stage2.NewtonShell.readShell R a t n y) Filter.atTop (nhds 0)) ∧
        (∀ y : LeanEinstein.Stage2.PhysicalSpace, R < ‖y‖ →
          Filter.Tendsto (fun n =>
            LeanEinstein.Stage2.NewtonShell.readShell R a t n y -
              LeanEinstein.Stage2.NewtonShell.readPoint a t n y) Filter.atTop (nhds 0)) :=
  _root_.LeanEinstein.Stage2.NewtonShell.newton_shell

open LeanEinstein LeanEinstein.Stage2 LeanEinstein.Stage2.NewtonShell Filter Topology Set
open MeasureTheory BigOperators
open scoped Stage2 ENNReal

public theorem problem_native_shell_to_tau_integral :
    ∀ {R : ℝ} (_ : 0 < R) (a : ℕ → ℝ)
    (_ : ∀ n, 0 < a n) (_ : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y : PhysicalSpace) (_ : ‖y‖ ≠ R),
      0 < shellMass ∧ (∀ n,
      (∑ i ∈ cover R (a n), cellEnergy (shellProfile R (a n)) (a n) t i) = shellMass) ∧
    Tendsto (fun n => readShell R a t n y) atTop
      (𝓝 (χref⁻¹ * ∫ x : UnitSphere,
        TauCeti.newtonianKernel 3 (y - R • (x : Space)) ∂surface)) :=
  _root_.LeanEinstein.Stage2.NewtonShell.native_shell_to_tau_integral

public theorem problem_native_tau_shell_regimes :
    ∀ {R : ℝ} (_ : 0 < R) (a : ℕ → ℝ)
    (_ : ∀ n, 0 < a n) (_ : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y z : PhysicalSpace) (_ : ‖y‖ < R) (_ : R < ‖z‖),
      Tendsto (fun n => readShell R a t n y) atTop (𝓝 (χref⁻¹ * R⁻¹)) ∧
    Tendsto (fun n => readShell R a t n z) atTop (𝓝 (χref⁻¹ * ‖z‖⁻¹)) :=
  _root_.LeanEinstein.Stage2.NewtonShell.native_tau_shell_regimes

public theorem problem_native_ball_to_tau_integral :
    ∀ {R : ℝ} (_ : 0 < R) (a : ℕ → ℝ)
    (_ : ∀ n, 0 < a n) (_ : Tendsto a atTop (𝓝 0)) (t : ℕ),
      0 < measuredMass ((ballSource R).real univ) ∧
    Tendsto (fun n => ∑ i ∈ cover R (a n),
      cellEnergy (bodyProfile (ballSource R) (ballPosition R) R (a n)) (a n) t i)
      atTop (𝓝 (measuredMass ((ballSource R).real univ))) ∧
    ∀ y : PhysicalSpace, Tendsto (fun n => cellDent
      (bodyProfile (ballSource R) (ballPosition R) R (a n))
      (a n) t (cellOf (a n) y)) atTop
      (𝓝 (χref⁻¹ * ∫ x in Metric.ball (0 : PhysicalSpace) R,
        TauCeti.newtonianKernel 3 (y - x))) :=
  _root_.LeanEinstein.Stage2.NewtonShell.native_ball_to_tau_integral

public theorem problem_native_tau_ball_interior :
    ∀ {R : ℝ} (_ : 0 < R) (a : ℕ → ℝ)
    (_ : ∀ n, 0 < a n) (_ : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y : PhysicalSpace) (_ : ‖y‖ ≤ R),
      Tendsto (fun n => cellDent (bodyProfile (ballSource R) (ballPosition R) R (a n))
      (a n) t (cellOf (a n) y)) atTop
      (𝓝 (χref⁻¹ * (R ^ 2 / 3 + (R ^ 2 - ‖y‖ ^ 2) / 6))) :=
  _root_.LeanEinstein.Stage2.NewtonShell.native_tau_ball_interior

public theorem problem_native_tau_ball_center_positive :
    ∀ {R : ℝ} (_ : 0 < R) (a : ℕ → ℝ)
    (_ : ∀ n, 0 < a n) (_ : Tendsto a atTop (𝓝 0)) (t : ℕ),
      0 < χref⁻¹ * (R ^ 2 / 2) ∧
    Tendsto (fun n => cellDent (bodyProfile (ballSource R) (ballPosition R) R (a n))
      (a n) t (cellOf (a n) 0)) atTop (𝓝 (χref⁻¹ * (R ^ 2 / 2))) :=
  _root_.LeanEinstein.Stage2.NewtonShell.native_tau_ball_center_positive

public theorem problem_native_tau_ball_exterior :
    ∀ {R : ℝ} (_ : 0 < R) (a : ℕ → ℝ)
    (_ : ∀ n, 0 < a n) (_ : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y : PhysicalSpace) (_ : R ≤ ‖y‖),
      Tendsto (fun n => cellDent (bodyProfile (ballSource R) (ballPosition R) R (a n))
      (a n) t (cellOf (a n) y)) atTop
      (𝓝 (clockCoefficient (measuredMass ((ballSource R).real univ)) * ‖y‖⁻¹)) :=
  _root_.LeanEinstein.Stage2.NewtonShell.native_tau_ball_exterior

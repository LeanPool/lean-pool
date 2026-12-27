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

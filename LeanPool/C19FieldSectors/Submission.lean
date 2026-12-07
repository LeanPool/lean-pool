/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19FieldSectors.Stage2.CorkscrewMaxwell
public import LeanPool.C19FieldSectors.Stage2.SourceAudit
public import LeanPool.C19FieldSectors.Stage2.ThreeSectors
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

public theorem problem_vacuum_maxwell :
    ∀ (p : LeanEinstein.ApprovedLight.Probe),
      LeanEinstein.Stage2.CorkscrewMaxwell.LatticeMaxwell p :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.vacuum_maxwell

public theorem problem_measured_fields :
    ∀ (p : LeanEinstein.ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3),
      LeanEinstein.Stage2.CorkscrewMaxwell.MeasuredFields p k t z j :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.measured_fields

public theorem problem_three_sectors :
    ∀ (R : ℝ),
      0 < R →
        ∀ (a : ℕ → ℝ),
          (∀ (n : ℕ), 0 < a n) →
            Filter.Tendsto a Filter.atTop (nhds 0) →
              ∀ (t : ℕ),
                LeanEinstein.Stage2.SolidBallClock R a t ∧
                  (∀ (p : LeanEinstein.ApprovedLight.Probe),
                      LeanEinstein.Stage2.CorkscrewMaxwell.LatticeMaxwell p) ∧
                    (∀ (k : ℝ) (p : LeanEinstein.ApprovedLight.Probe),
                        LeanEinstein.Stage1.FreelyEvolves LeanEinstein.ApprovedLight.step
                          (LeanEinstein.Corkscrew.history 1 p.hand (√360) k
                            (LeanEinstein.Stage2.CorkscrewMaxwell.phaseAdvance k))) ∧
                      (∀ (p : LeanEinstein.ApprovedLight.Probe) (k t z : ℝ),
                          LeanEinstein.Stage2.CorkscrewMaxwell.ContinuumMaxwell p k t z) ∧
                        (∀ (p : LeanEinstein.ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3),
                            LeanEinstein.Stage2.CorkscrewMaxwell.MeasuredFields p k t z j) ∧
                          LeanEinstein.Stage2.CorkscrewMaxwell.phaseAdvance
                                LeanEinstein.ApprovedLight.pitch₀ =
                              LeanEinstein.ApprovedLight.angle₀ ∧
                            HasDerivAt
                                (fun (k : ℝ) ↦
                                  LeanEinstein.Stage2.CorkscrewMaxwell.phaseAdvance k /
                                    LeanEinstein.ApprovedLight.step)
                                LeanDirac.c19ContinuumSpeed 0 ∧
                              (∀ {S : Type} [_inst : Fintype S] (q : LeanDirac.State S)
                                  (v : LeanDirac.Velocity S) (g : LeanDirac.C19Lattice S),
                                  LeanEinstein.V37Substrate.action
                                      (LeanEinstein.Stage2.FreeDiracSector.lattice g)
                                      (LeanEinstein.Stage2.FreeDiracSector.state q)
                                      (LeanEinstein.Stage2.FreeDiracSector.velocity v) =
                                    LeanDirac.normalizedSubstrateC19Lagrangian q v g) ∧
                                (∀ {L : ℕ} [_inst : NeZero L] (k : LeanDirac.LatticeMomentum)
                                    (m : LeanDirac.PeriodicC19FourierMode L k)
                                    (s : LeanDirac.UniformTwoChannelPhase) (r : ℝ),
                                    0 ≤ r →
                                      (∀ (j : Fin 3), |k j| ≤ r) →
                                        2 * r ≤ 1 →
                                          LeanEinstein.Stage2.FreeDiracSector.ModeCertificate
                                            k m s r) ∧
                                  LeanDirac.uniformPhaseSpaceDensity LeanDirac.chi0
                                        (fun (_x : Fin 3) ↦ 0)
                                        LeanEinstein.Stage2.FreeDiracSector.rest =
                                      4 ∧
                                    ∀ (j : Fin 3),
                                      LeanDirac.uniformPhaseSpaceCurrent j LeanDirac.chi0
                                          (fun (_x : Fin 3) ↦ 0)
                                          LeanEinstein.Stage2.FreeDiracSector.rest =
                                        0 :=
  _root_.LeanEinstein.Stage2.three_sectors

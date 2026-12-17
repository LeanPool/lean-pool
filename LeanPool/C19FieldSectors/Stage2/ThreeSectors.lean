/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.SolidBallClock
public import LeanPool.C19FieldSectors.Stage2.CorkscrewMaxwell
public import LeanPool.C19FieldSectors.Stage2.FreeDiracSector

/-! # Three Sectors -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Stage2

/-- The three sectors have different explicitly named initial states. The
speed comparison uses one set of lattice units for light and matter. -/
theorem three_sectors (R : ℝ) (hR : 0 < R) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    SolidBallClock R a t ∧
    (∀ p,CorkscrewMaxwell.LatticeMaxwell p) ∧
    (∀ k (p : ApprovedLight.Probe),Stage1.FreelyEvolves ApprovedLight.step
      (Corkscrew.history 1 p.hand (Real.sqrt 360) k (CorkscrewMaxwell.phaseAdvance k))) ∧
    (∀ p k t z,CorkscrewMaxwell.ContinuumMaxwell p k t z) ∧
    (∀ p k t z j,CorkscrewMaxwell.MeasuredFields p k t z j) ∧
    CorkscrewMaxwell.phaseAdvance ApprovedLight.pitch₀=ApprovedLight.angle₀ ∧
    HasDerivAt (fun k => CorkscrewMaxwell.phaseAdvance k/ApprovedLight.step)
      LeanDirac.c19ContinuumSpeed 0 ∧
    (∀ {S : Type} [Fintype S] (q : LeanDirac.State S) (v : LeanDirac.Velocity S)
      (g : LeanDirac.C19Lattice S), V37Substrate.action (FreeDiracSector.lattice g)
      (FreeDiracSector.state q) (FreeDiracSector.velocity
        v)=LeanDirac.normalizedSubstrateC19Lagrangian q v g) ∧
    (∀ {L : ℕ} [NeZero L] (k : LeanDirac.LatticeMomentum)
      (m : LeanDirac.PeriodicC19FourierMode L k) (s : LeanDirac.UniformTwoChannelPhase) (r : ℝ),
      0≤r → (∀ j, |k j|≤r) → 2*r≤1 → FreeDiracSector.ModeCertificate k m s r) ∧
    LeanDirac.uniformPhaseSpaceDensity LeanDirac.chi0 (fun _ => 0) FreeDiracSector.rest=4 ∧
    ∀ j,LeanDirac.uniformPhaseSpaceCurrent j LeanDirac.chi0 (fun _ => 0) FreeDiracSector.rest=0 :=
  ⟨massive_ball_clock R hR a ha mesh t,CorkscrewMaxwell.vacuum_maxwell,
    CorkscrewMaxwell.propagating_family,CorkscrewMaxwell.continuum_maxwell,
    CorkscrewMaxwell.measured_fields,CorkscrewMaxwell.approved_pitch,
      CorkscrewMaxwell.continuum_speed,
    fun {_} _ => FreeDiracSector.action_agrees,fun {_} _ => FreeDiracSector.action_to_dirac,
    FreeDiracSector.rest_mode.1,FreeDiracSector.rest_mode.2.1⟩

/-- A direct substitution of the vacuum launch for the populated body history
is impossible. This does not rule out a wave perturbation of the body. -/
theorem ball_distinct_from_vacuum_launch (R : ℝ) (hR : 0 < R) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (n : ℕ) :
    let u := bodyProfile (ballSource R) (ballPosition R) R (a n)
    ∀ᶠ s : ℝ in 𝓝 0, ∀ m p,bodyHistory u (s/a n) m≠ApprovedLight.launch p m := by
  filter_upwards [(solid_ball R hR a ha mesh 0).1 n] with s hs
  intro m p eqn
  have pos := ((hs.2 m).1 (fun _ => 0))
  rw [eqn] at pos
  simp [ApprovedLight.launch,Corkscrew.history,V37Substrate.density,Stage1Native.c3Zero] at pos

end
end LeanEinstein.Stage2

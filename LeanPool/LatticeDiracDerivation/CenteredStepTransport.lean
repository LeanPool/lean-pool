/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.TransportObservables
public import LeanPool.LatticeDiracDerivation.UniformVacuumVerletDispersion
public import LeanPool.LatticeDiracDerivation.UniformVacuumVerletStability

/-! # exact centered-step spectrum -/

@[expose] public section


namespace LeanDirac

noncomputable section
open Filter Topology

/-- Certificate collecting the centered-step branch transport and group-velocity identities. -/
structure CenteredStepTransportCertificate : Prop where
  exactDispersion : ∀ r dt momentum,
    uniformVerletStable r dt momentum →
      Real.cos (dt * uniformVerletAngularFrequency r dt momentum) =
        1 - uniformVerletStabilityParameter r dt momentum / 2
  rootHasUnitNorm : ∀ r dt momentum,
    ‖uniformVerletCharacteristicRoot r dt momentum‖ = 1
  rootSolvesRecurrence : ∀ r dt momentum,
    uniformVerletStable r dt momentum →
      uniformVerletCharacteristicRoot r dt momentum ^ 2 -
        ((2 - uniformVerletStabilityParameter r dt momentum : ℝ) : ℂ) *
          uniformVerletCharacteristicRoot r dt momentum + 1 = 0
  modifiedEnergyInvariant : ∀ r dt momentum phase,
    uniformVerletModifiedEnergy r dt momentum
        (uniformVerletPhaseStep r dt momentum phase) =
      uniformVerletModifiedEnergy r dt momentum phase
  numericalFrequencyConverges : ∀ r momentum,
    Tendsto (fun dt : ℝ => uniformVerletAngularFrequency r dt momentum)
      (nhds 0) (nhds (uniformVacuumModalFrequency r momentum))
  exactStepAngle : ∀ r dt momentum,
    dt * uniformVerletAngularFrequency r dt momentum =
      2 * Real.arcsin
        (dt * uniformVacuumModalFrequency r momentum / 2)

theorem free_fermion_centered_step_transport : CenteredStepTransportCertificate where
  exactDispersion := uniform_verlet_exact_dispersion
  rootHasUnitNorm := uniform_verlet_characteristic_root_norm
  rootSolvesRecurrence := uniform_verlet_characteristic_root_equation
  modifiedEnergyInvariant := uniform_verlet_modified_energy_invariant
  numericalFrequencyConverges :=
    uniform_verlet_angular_frequency_tends_to_native
  exactStepAngle := uniform_verlet_step_angle

end
end LeanDirac

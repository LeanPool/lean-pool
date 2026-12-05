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

public import LeanPool.LatticeDiracDerivation.SpinorBasis

/-!
# on-shell projected spinors

The states are obtained by applying the free-fermion spectral projectors to the
derived four-component basis.  They are not independently postulated.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/--
Positive-energy spinor obtained by applying the positive spectral projector to a
rest-spin seed.
-/
def freeSpinorPositiveSpinor
    (mass px py pz energy : ℝ) (seed : Fin 4) : CubicalCell4 :=
  freeFermionPositiveProjector mass px py pz energy (standardCell4Basis seed)

/-- A negative-energy spinor obtained by applying the spectral projector to a basis seed. -/
def freeSpinorNegativeSpinor
    (mass px py pz energy : ℝ) (seed : Fin 4) : CubicalCell4 :=
  freeFermionNegativeProjector mass px py pz energy (standardCell4Basis seed)

theorem free_spinor_positive_spinor_is_eigenstate
    (mass px py pz energy : ℝ)
    (hshell : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (seed : Fin 4) :
    freeFermionContinuumHamiltonian mass px py pz
        (freeSpinorPositiveSpinor mass px py pz energy seed) =
      fun component => (energy : ℂ) *
        freeSpinorPositiveSpinor mass px py pz energy seed component := by
  exact free_fermion_positive_projector_is_positive_branch
    mass px py pz energy hshell hne (standardCell4Basis seed)

theorem free_spinor_negative_spinor_is_eigenstate
    (mass px py pz energy : ℝ)
    (hshell : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (seed : Fin 4) :
    freeFermionContinuumHamiltonian mass px py pz
        (freeSpinorNegativeSpinor mass px py pz energy seed) =
      fun component => (-energy : ℂ) *
        freeSpinorNegativeSpinor mass px py pz energy seed component := by
  exact free_fermion_negative_projector_is_negative_branch
    mass px py pz energy hshell hne (standardCell4Basis seed)

theorem free_spinor_seed_splits_into_energy_branches
    (mass px py pz energy : ℝ) (seed : Fin 4) :
    (fun component =>
      freeSpinorPositiveSpinor mass px py pz energy seed component +
        freeSpinorNegativeSpinor mass px py pz energy seed component) =
      standardCell4Basis seed := by
  exact free_fermion_projectors_complete mass px py pz energy
    (standardCell4Basis seed)

/-- Certificate for the projected free-spinor energy eigenstates. -/
structure FreeSpinorProjectedSpinorCertificate : Prop where
  positiveEigenstate : ∀ mass px py pz energy,
    energy ^ 2 = freeFermionContinuumEnergySq mass px py pz → energy ≠ 0 → ∀ seed,
      freeFermionContinuumHamiltonian mass px py pz
          (freeSpinorPositiveSpinor mass px py pz energy seed) =
        fun component => (energy : ℂ) *
          freeSpinorPositiveSpinor mass px py pz energy seed component
  negativeEigenstate : ∀ mass px py pz energy,
    energy ^ 2 = freeFermionContinuumEnergySq mass px py pz → energy ≠ 0 → ∀ seed,
      freeFermionContinuumHamiltonian mass px py pz
          (freeSpinorNegativeSpinor mass px py pz energy seed) =
        fun component => (-energy : ℂ) *
          freeSpinorNegativeSpinor mass px py pz energy seed component
  seedCompleteness : ∀ mass px py pz energy seed,
    (fun component =>
      freeSpinorPositiveSpinor mass px py pz energy seed component +
        freeSpinorNegativeSpinor mass px py pz energy seed component) =
      standardCell4Basis seed

theorem free_spinor_projected_spinors : FreeSpinorProjectedSpinorCertificate where
  positiveEigenstate := free_spinor_positive_spinor_is_eigenstate
  negativeEigenstate := free_spinor_negative_spinor_is_eigenstate
  seedCompleteness := free_spinor_seed_splits_into_energy_branches

end
end LeanDirac

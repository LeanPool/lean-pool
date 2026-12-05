/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.ProjectedSpinors

/-!
# exact energy-branch spectral sum

This is projector completeness.  It is deliberately not advertised as the
covariant QFT outer-product spin sum, which would require additional
normalization and adjoint conventions.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

def freeSpinorBasisOuterSum (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    ∑ seed : Fin 4,
      standardCell4Basis seed component *
        cubicalCell4Inner (standardCell4Basis seed) z

theorem free_spinor_basis_outer_sum_is_identity (z : CubicalCell4) :
    freeSpinorBasisOuterSum z = z := by
  funext component
  fin_cases component <;>
    simp [freeSpinorBasisOuterSum, cubicalCell4Inner, standardCell4Basis]

def freeSpinorFreeSpectralSum
    (mass px py pz energy : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    freeFermionPositiveProjector mass px py pz energy z component +
      freeFermionNegativeProjector mass px py pz energy z component

theorem free_spinor_free_spectral_sum_is_identity
    (mass px py pz energy : ℝ) (z : CubicalCell4) :
    freeSpinorFreeSpectralSum mass px py pz energy z = z := by
  exact free_fermion_projectors_complete mass px py pz energy z

theorem free_spinor_opposite_energy_branches_are_disjoint
    (mass px py pz energy : ℝ)
    (hshell : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (z : CubicalCell4) :
    freeFermionPositiveProjector mass px py pz energy
        (freeFermionNegativeProjector mass px py pz energy z) = 0 := by
  exact free_fermion_projectors_orthogonal mass px py pz energy hshell hne z

structure FreeSpinorSpinSumCertificate : Prop where
  basisOuterResolution : ∀ z, freeSpinorBasisOuterSum z = z
  resolution : ∀ mass px py pz energy z,
    freeSpinorFreeSpectralSum mass px py pz energy z = z
  branchDisjointness : ∀ mass px py pz energy,
    energy ^ 2 = freeFermionContinuumEnergySq mass px py pz → energy ≠ 0 → ∀ z,
      freeFermionPositiveProjector mass px py pz energy
          (freeFermionNegativeProjector mass px py pz energy z) = 0

theorem free_spinor_spin_sums : FreeSpinorSpinSumCertificate where
  basisOuterResolution := free_spinor_basis_outer_sum_is_identity
  resolution := free_spinor_free_spectral_sum_is_identity
  branchDisjointness := free_spinor_opposite_energy_branches_are_disjoint

end
end LeanDirac

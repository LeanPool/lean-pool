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

public import LeanPool.LatticeDiracDerivation.ScaleIdentifiability
public import LeanPool.LatticeDiracDerivation.LatticeArtifacts
public import LeanPool.LatticeDiracDerivation.CopyClassification
public import LeanPool.LatticeDiracDerivation.ReadoutCharacterization

/-! # declared robustness and uniqueness scope -/

@[expose] public section


namespace LeanDirac

variable {Mode : Type}

noncomputable section
open Filter Topology

/-- The finite-periodic transverse tangent theorem is valid for an arbitrary
substrate kinetic normalization `B`.  The conclusion contains no selected
numerical value of `B`. -/
theorem free_fermion_free_transverse_tangent_uniform_in_B
    {L : ℕ} [NeZero L] {momentum : LatticeMomentum}
    (r B : ℝ) (hr : r ≠ 0)
    (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2) :
    Tendsto
      (fun eps : ℝ =>
        periodicC19LagrangianTangentQuotient
          r B eps mode position velocity)
      (nhds 0)
      (nhds (2 * periodicSiteCount L *
        uniformVacuumModalLagrangian r momentum position velocity)) :=
  periodic_c19_lagrangian_tangent_tends_to_modal
    r B hr mode position velocity

/-- Certificate that both internal cubical copies carry the same rest-sector free dynamics. -/
structure FreeFermionTwoCopyRestSectorCertificate : Prop where
  spinUpPairMass :
    freeFermionCopyPairHamiltonian (chi0 : ℂ) 0 0 0
        (freeFermionRestSpinUp, freeFermionRestSpinUp) =
      (fun component => (chi0 : ℂ) * freeFermionRestSpinUp component,
        fun component => (chi0 : ℂ) * freeFermionRestSpinUp component)
  spinDownPairMass :
    freeFermionCopyPairHamiltonian (chi0 : ℂ) 0 0 0
        (freeFermionRestSpinDown, freeFermionRestSpinDown) =
      (fun component => (chi0 : ℂ) * freeFermionRestSpinDown component,
        fun component => (chi0 : ℂ) * freeFermionRestSpinDown component)
  unitDensity :
    cubicalCell4Density freeFermionRestSpinUp = 1 ∧
      cubicalCell4Density freeFermionRestSpinDown = 1
  zeroRestCurrent : ∀ axis,
    cubicalDiracCurrent axis freeFermionRestSpinUp = 0 ∧
      cubicalDiracCurrent axis freeFermionRestSpinDown = 0
  nativeMass : chi0 = 19
  branchGap : 2 * chi0 = 38

theorem free_fermion_two_copy_rest_sector : FreeFermionTwoCopyRestSectorCertificate where
  spinUpPairMass := by
    apply Prod.ext <;> funext component
    · exact congrFun free_fermion_rest_spinors_are_positive_energy.1 component
    · exact congrFun free_fermion_rest_spinors_are_positive_energy.1 component
  spinDownPairMass := by
    apply Prod.ext <;> funext component
    · exact congrFun free_fermion_rest_spinors_are_positive_energy.2 component
    · exact congrFun free_fermion_rest_spinors_are_positive_energy.2 component
  unitDensity := free_fermion_rest_spinor_densities_are_one
  zeroRestCurrent := by
    intro axis
    fin_cases axis <;>
      constructor <;>
      norm_num [cubicalDiracCurrent, cubicalVelocityOperator,
        cubicalCell4RealPair, cubicalStandardAlphaX,
        cubicalStandardAlphaY, cubicalStandardAlphaZ,
        freeFermionRestSpinUp, freeFermionRestSpinDown, Fin.sum_univ_four,
        Complex.normSq, Complex.mul_re, Complex.mul_im]
  nativeMass := free_fermion_native_rest_mass_is_nineteen
  branchGap := free_fermion_rest_gap_is_thirty_eight

/-- Certificate collecting copy, basis, and perturbative robustness checks for the free sector. -/
structure RobustnessCertificate : Prop where
  fullFreeChain : CompleteFreeDiracCertificate
  readoutScope : CubicalReadoutCharacterizationCertificate
  flavorScope : CubicalFlavorClassificationCertificate
  nativeMass : NativeRestMassCertificate
  artifacts : FreeFermionLatticeArtifactCertificate
  twoCopyRestSector : FreeFermionTwoCopyRestSectorCertificate
  arbitraryB : ∀ {L : ℕ} [NeZero L] {momentum : LatticeMomentum}
    (r B : ℝ), r ≠ 0 →
    ∀ (mode : PeriodicC19FourierMode L momentum)
      (position velocity : UniformCell2),
      Tendsto
        (fun eps : ℝ =>
          periodicC19LagrangianTangentQuotient
            r B eps mode position velocity)
        (nhds 0)
        (nhds (2 * periodicSiteCount L *
          uniformVacuumModalLagrangian r momentum position velocity))

theorem free_fermion_robustness : RobustnessCertificate where
  fullFreeChain := complete_first_principles_free_dirac
  readoutScope := cubical_readout_characterization
  flavorScope := cubical_flavor_classification
  nativeMass := free_fermion_native_rest_mass
  artifacts := free_fermion_lattice_artifacts
  twoCopyRestSector := free_fermion_two_copy_rest_sector
  arbitraryB := fun r B hr mode position velocity =>
    free_fermion_free_transverse_tangent_uniform_in_B
      r B hr mode position velocity

end
end LeanDirac

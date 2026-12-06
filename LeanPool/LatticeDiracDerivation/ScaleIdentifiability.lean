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

public import LeanPool.LatticeDiracDerivation.NonrelativisticLimit
public import LeanPool.LatticeDiracDerivation.UniformVacuumCurrentBridge

/-! # native rest mass and physical-scale identifiability -/

@[expose] public section


namespace LeanDirac

noncomputable section

/--
Rest-energy readout obtained by multiplying the native mass by a declared positive
conversion scale.
-/
def freeFermionPhysicalRestEnergy (nativeEnergyUnit : ℝ) : ℝ :=
  chi0 * nativeEnergyUnit

/-- Positive-energy rest state with the first two-component spin basis vector. -/
def freeFermionRestSpinUp : CubicalCell4
  | 0 => 1
  | _ => 0

/-- Positive-energy rest state with the second two-component spin basis vector. -/
def freeFermionRestSpinDown : CubicalCell4
  | 1 => 1
  | _ => 0

/-- Dimensionless inverse-mass length associated with the native free branch. -/
def freeFermionNativeComptonLength : ℝ := c19ContinuumSpeed / chi0

theorem free_fermion_native_rest_mass_is_nineteen : chi0 = 19 := by
  norm_num [chi0]

theorem free_fermion_rest_gap_is_thirty_eight : 2 * chi0 = 38 := by
  norm_num [chi0]

theorem free_fermion_rest_hamiltonian_exact (z : CubicalCell4) :
    freeFermionContinuumHamiltonian chi0 0 0 0 z =
      fun component => (chi0 : ℂ) * cubicalStandardBeta z component := by
  funext component
  fin_cases component <;>
    simp [freeFermionContinuumHamiltonian, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ]

theorem free_fermion_physical_conversion_law (nativeEnergyUnit : ℝ) :
    freeFermionPhysicalRestEnergy nativeEnergyUnit = 19 * nativeEnergyUnit := by
  simp [freeFermionPhysicalRestEnergy, chi0]

theorem free_fermion_absolute_energy_scale_not_selected :
    ∃ unitA unitB : ℝ,
      unitA ≠ unitB ∧
      freeFermionPhysicalRestEnergy unitA ≠ freeFermionPhysicalRestEnergy unitB := by
  refine ⟨1, 2, by norm_num, ?_⟩
  norm_num [freeFermionPhysicalRestEnergy, chi0]

theorem free_fermion_rest_spinors_are_positive_energy :
    (freeFermionContinuumHamiltonian chi0 0 0 0 freeFermionRestSpinUp =
        fun component => (chi0 : ℂ) * freeFermionRestSpinUp component) ∧
      (freeFermionContinuumHamiltonian chi0 0 0 0 freeFermionRestSpinDown =
        fun component => (chi0 : ℂ) * freeFermionRestSpinDown component) := by
  constructor <;> funext component <;> fin_cases component <;>
    simp [freeFermionContinuumHamiltonian, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, freeFermionRestSpinUp, freeFermionRestSpinDown]

theorem free_fermion_rest_spinor_densities_are_one :
    cubicalCell4Density freeFermionRestSpinUp = 1 ∧
      cubicalCell4Density freeFermionRestSpinDown = 1 := by
  constructor <;>
    norm_num [cubicalCell4Density, freeFermionRestSpinUp, freeFermionRestSpinDown,
      Complex.normSq, Fin.sum_univ_four]

theorem free_fermion_native_inertial_coefficient :
    (1 : ℝ) / (2 * chi0) = 1 / 38 := by
  norm_num [chi0]

theorem free_fermion_native_compton_clock_ratio :
    chi0 * freeFermionNativeComptonLength = c19ContinuumSpeed := by
  norm_num [freeFermionNativeComptonLength, chi0]
  ring

/--
Certificate for the native rest gap, two-state degeneracy, and absence of an
internally fixed SI scale.
-/
structure NativeRestMassCertificate : Prop where
  canonicalMass :
    (0 : ℝ) ≤ chi0 ∧ chi0 ^ 2 = chi0 ^ 2 ∧
      ∀ mass : ℝ, 0 ≤ mass → mass ^ 2 = chi0 ^ 2 → mass = chi0
  nativeValue : chi0 = 19
  restHamiltonian : ∀ z,
    freeFermionContinuumHamiltonian chi0 0 0 0 z =
      fun component => (chi0 : ℂ) * cubicalStandardBeta z component
  positiveRestCurrentZero : ∀ axis r, r ≠ 0 → ∀ position,
    uniformPhaseSpaceCurrent axis r (fun _ => 0)
      (uniformRestPositivePhase r position) = 0
  restGap : 2 * chi0 = 38
  physicalConversion : ∀ nativeEnergyUnit,
    freeFermionPhysicalRestEnergy nativeEnergyUnit = 19 * nativeEnergyUnit
  absoluteScaleNeedsAnchor : ∃ unitA unitB : ℝ,
    unitA ≠ unitB ∧
      freeFermionPhysicalRestEnergy unitA ≠ freeFermionPhysicalRestEnergy unitB
  explicitPositiveRestSpinors :
    (freeFermionContinuumHamiltonian chi0 0 0 0 freeFermionRestSpinUp =
        fun component => (chi0 : ℂ) * freeFermionRestSpinUp component) ∧
      (freeFermionContinuumHamiltonian chi0 0 0 0 freeFermionRestSpinDown =
        fun component => (chi0 : ℂ) * freeFermionRestSpinDown component)
  unitRestDensities :
    cubicalCell4Density freeFermionRestSpinUp = 1 ∧
      cubicalCell4Density freeFermionRestSpinDown = 1
  inertialCoefficient : (1 : ℝ) / (2 * chi0) = 1 / 38
  comptonClockRatio : chi0 * freeFermionNativeComptonLength = c19ContinuumSpeed

theorem free_fermion_native_rest_mass : NativeRestMassCertificate where
  canonicalMass := canonical_native_mass_is_chi0
  nativeValue := free_fermion_native_rest_mass_is_nineteen
  restHamiltonian := free_fermion_rest_hamiltonian_exact
  positiveRestCurrentZero := uniform_positive_rest_dirac_current_zero
  restGap := free_fermion_rest_gap_is_thirty_eight
  physicalConversion := free_fermion_physical_conversion_law
  absoluteScaleNeedsAnchor := free_fermion_absolute_energy_scale_not_selected
  explicitPositiveRestSpinors := free_fermion_rest_spinors_are_positive_energy
  unitRestDensities := free_fermion_rest_spinor_densities_are_one
  inertialCoefficient := free_fermion_native_inertial_coefficient
  comptonClockRatio := free_fermion_native_compton_clock_ratio

end
end LeanDirac

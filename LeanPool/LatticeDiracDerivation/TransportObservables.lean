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

public import LeanPool.LatticeDiracDerivation.Robustness

/-! # theorem-backed transport observables for future transport work -/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- Selected component of a three-component lattice momentum. -/
def freeFermionMomentumComponent (px py pz : ℝ) (axis : Fin 3) : ℝ :=
  if axis = 0 then px else if axis = 1 then py else pz

/-- Group-velocity component of the positive continuum energy branch. -/
def freeFermionPositiveGroupVelocity
    (energy px py pz : ℝ) (axis : Fin 3) : ℝ :=
  c19ContinuumSpeed * freeFermionMomentumComponent px py pz axis / energy

/-- Group-velocity component of the negative continuum energy branch. -/
def freeFermionNegativeGroupVelocity
    (energy px py pz : ℝ) (axis : Fin 3) : ℝ :=
  -freeFermionPositiveGroupVelocity energy px py pz axis

/-- Squared group speed of the positive or negative continuum branch. -/
def freeFermionGroupSpeedSq (energy px py pz : ℝ) : ℝ :=
  ∑ axis, freeFermionPositiveGroupVelocity energy px py pz axis ^ 2

theorem free_fermion_group_velocity_is_current_over_density
    (mass energy px py pz : ℝ)
    (hpositive : 0 < energy + mass) (henergy : energy ≠ 0)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (q : UniformCell2) (axis : Fin 3) :
    cubicalDiracCurrent axis
        (normalizedPositiveFrequencyEmbedding mass energy px py pz q) =
      freeFermionPositiveGroupVelocity energy px py pz axis *
        cubicalCell4Density
          (normalizedPositiveFrequencyEmbedding mass energy px py pz q) := by
  rw [normalized_positive_frequency_current mass energy px py pz
    hpositive hshell q axis]
  rw [normalized_positive_frequency_density mass energy px py pz
    hpositive hshell q]
  fin_cases axis <;>
    simp [freeFermionPositiveGroupVelocity, freeFermionMomentumComponent] <;>
    field_simp [henergy]

theorem free_fermion_energy_branch_reverses_group_velocity
    (energy px py pz : ℝ) (axis : Fin 3) :
    freeFermionNegativeGroupVelocity energy px py pz axis =
      -freeFermionPositiveGroupVelocity energy px py pz axis := rfl

theorem free_fermion_group_speed_sq_formula
    (energy px py pz : ℝ) (henergy : energy ≠ 0) :
    freeFermionGroupSpeedSq energy px py pz =
      c19ContinuumSpeed ^ 2 * (px ^ 2 + py ^ 2 + pz ^ 2) / energy ^ 2 := by
  simp [freeFermionGroupSpeedSq, freeFermionPositiveGroupVelocity,
    freeFermionMomentumComponent, Fin.sum_univ_succ]
  field_simp [henergy]
  ring

theorem free_fermion_group_speed_bounded_by_lattice_speed_sq
    (mass energy px py pz : ℝ) (henergy : energy ≠ 0)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) :
    freeFermionGroupSpeedSq energy px py pz ≤ c19ContinuumSpeed ^ 2 := by
  rw [free_fermion_group_speed_sq_formula energy px py pz henergy]
  have he2 : 0 < energy ^ 2 := sq_pos_of_ne_zero henergy
  have hc2 : 0 ≤ c19ContinuumSpeed ^ 2 := sq_nonneg _
  have hp : px ^ 2 + py ^ 2 + pz ^ 2 ≤ energy ^ 2 := by
    nlinarith [sq_nonneg mass]
  apply (div_le_iff₀ he2).2
  nlinarith

/--
Certificate for branch group velocities, speed bounds, and their relation to the
dispersion law.
-/
structure FreeFermionTransportObservableCertificate : Prop where
  currentIsMomentumResponse : UniformVacuumCurrentCertificate
  exactFreeChain : CompleteFreeDiracCertificate
  restCurrentZero : ∀ axis r, r ≠ 0 → ∀ position,
    uniformPhaseSpaceCurrent axis r (fun _ => 0)
      (uniformRestPositivePhase r position) = 0
  finiteC19CurrentError : ∀ momentum axis q radius,
    0 ≤ radius → (∀ coordinate, |momentum coordinate| ≤ radius) →
      |finiteC19CurrentRemainder momentum axis q| ≤
        16 * radius ^ 3 * uniformCell2Density q
  currentOverDensityVelocity : ∀ mass energy px py pz,
    0 < energy + mass → energy ≠ 0 →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 →
    ∀ q axis,
      cubicalDiracCurrent axis
          (normalizedPositiveFrequencyEmbedding mass energy px py pz q) =
        freeFermionPositiveGroupVelocity energy px py pz axis *
          cubicalCell4Density
            (normalizedPositiveFrequencyEmbedding mass energy px py pz q)
  branchVelocitySign : ∀ energy px py pz axis,
    freeFermionNegativeGroupVelocity energy px py pz axis =
      -freeFermionPositiveGroupVelocity energy px py pz axis
  speedBoundSq : ∀ mass energy px py pz,
    energy ≠ 0 → energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 →
      freeFermionGroupSpeedSq energy px py pz ≤ c19ContinuumSpeed ^ 2

theorem free_fermion_transport_observables : FreeFermionTransportObservableCertificate where
  currentIsMomentumResponse := uniform_vacuum_current_bridge
  exactFreeChain := complete_first_principles_free_dirac
  restCurrentZero := uniform_positive_rest_dirac_current_zero
  finiteC19CurrentError := finite_c19_current_remainder_bound
  currentOverDensityVelocity := free_fermion_group_velocity_is_current_over_density
  branchVelocitySign := free_fermion_energy_branch_reverses_group_velocity
  speedBoundSq := free_fermion_group_speed_bounded_by_lattice_speed_sq

end
end LeanDirac

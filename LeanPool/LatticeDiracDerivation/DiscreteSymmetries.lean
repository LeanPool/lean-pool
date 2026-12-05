/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.FiniteLorentz

/-! # discrete symmetries of the derived representation -/

@[expose] public section


namespace LeanDirac

noncomputable section

def freeFermionParity (z : CubicalCell4) : CubicalCell4 := cubicalStandardBeta z

def freeFermionChargeConjugate (z : CubicalCell4) : CubicalCell4
  | 0 => starRingEnd ℂ (z 3)
  | 1 => -starRingEnd ℂ (z 2)
  | 2 => -starRingEnd ℂ (z 1)
  | _ => starRingEnd ℂ (z 0)

def freeFermionTimeReverse (z : CubicalCell4) : CubicalCell4
  | 0 => starRingEnd ℂ (z 1)
  | 1 => -starRingEnd ℂ (z 0)
  | 2 => starRingEnd ℂ (z 3)
  | _ => -starRingEnd ℂ (z 2)

def freeFermionCPT (z : CubicalCell4) : CubicalCell4 :=
  freeFermionChargeConjugate (freeFermionParity (freeFermionTimeReverse z))

theorem free_fermion_parity_square (z : CubicalCell4) :
    freeFermionParity (freeFermionParity z) = z := by
  funext component
  fin_cases component <;> simp [freeFermionParity, cubicalStandardBeta]

theorem free_fermion_charge_conjugation_square (z : CubicalCell4) :
    freeFermionChargeConjugate (freeFermionChargeConjugate z) = z := by
  funext component
  fin_cases component <;> simp [freeFermionChargeConjugate]

theorem free_fermion_time_reversal_square (z : CubicalCell4) :
    freeFermionTimeReverse (freeFermionTimeReverse z) = fun component => -z component := by
  funext component
  fin_cases component <;> simp [freeFermionTimeReverse]

theorem free_fermion_parity_hamiltonian
    (mass px py pz : ℝ) (z : CubicalCell4) :
    freeFermionParity (freeFermionContinuumHamiltonian mass px py pz z) =
      freeFermionContinuumHamiltonian mass (-px) (-py) (-pz) (freeFermionParity z) := by
  funext component
  fin_cases component <;>
    simp [freeFermionParity, freeFermionContinuumHamiltonian,
      cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;> ring

theorem free_fermion_time_reversal_hamiltonian
    (mass px py pz : ℝ) (z : CubicalCell4) :
    freeFermionTimeReverse (freeFermionContinuumHamiltonian mass px py pz z) =
      freeFermionContinuumHamiltonian mass (-px) (-py) (-pz) (freeFermionTimeReverse z) := by
  funext component
  fin_cases component <;>
    simp [freeFermionTimeReverse, freeFermionContinuumHamiltonian,
      cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      map_add, map_mul] <;> ring

theorem free_fermion_charge_conjugation_hamiltonian
    (mass px py pz : ℝ) (z : CubicalCell4) :
    freeFermionChargeConjugate (freeFermionContinuumHamiltonian mass px py pz z) =
      fun component =>
        -freeFermionContinuumHamiltonian mass (-px) (-py) (-pz)
          (freeFermionChargeConjugate z) component := by
  funext component
  fin_cases component <;>
    simp [freeFermionChargeConjugate, freeFermionContinuumHamiltonian,
      cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      map_add, map_mul] <;> ring

theorem free_fermion_cpt_square (z : CubicalCell4) :
    freeFermionCPT (freeFermionCPT z) = z := by
  funext component
  fin_cases component <;>
    simp [freeFermionCPT, freeFermionChargeConjugate, freeFermionParity,
      freeFermionTimeReverse, cubicalStandardBeta]

theorem free_fermion_cpt_hamiltonian
    (mass px py pz : ℝ) (z : CubicalCell4) :
    freeFermionCPT (freeFermionContinuumHamiltonian mass px py pz z) =
      fun component =>
        -freeFermionContinuumHamiltonian mass (-px) (-py) (-pz)
          (freeFermionCPT z) component := by
  funext component
  fin_cases component <;>
    simp [freeFermionCPT, freeFermionChargeConjugate, freeFermionParity,
      freeFermionTimeReverse, freeFermionContinuumHamiltonian,
      cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      map_add, map_mul] <;> ring

theorem free_fermion_cpt_preserves_density (z : CubicalCell4) :
    cubicalCell4Density (freeFermionCPT z) = cubicalCell4Density z := by
  simp [cubicalCell4Density, freeFermionCPT, freeFermionChargeConjugate,
    freeFermionParity, freeFermionTimeReverse, cubicalStandardBeta,
    Complex.normSq, Fin.sum_univ_four]
  ring

theorem free_fermion_cpt_commutes_spin
    (axis : Fin 3) (z : CubicalCell4) :
    freeFermionCPT (standardCubicalSpin axis z) =
      standardCubicalSpin axis (freeFermionCPT z) := by
  funext component
  fin_cases axis <;> fin_cases component <;>
    simp [freeFermionCPT, freeFermionChargeConjugate, freeFermionParity,
      freeFermionTimeReverse, cubicalStandardBeta, standardCubicalSpin,
      standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, map_mul]

structure FreeFermionDiscreteSymmetryCertificate : Prop where
  paritySquare : ∀ z, freeFermionParity (freeFermionParity z) = z
  chargeSquare : ∀ z, freeFermionChargeConjugate (freeFermionChargeConjugate z) = z
  timeSquare : ∀ z,
    freeFermionTimeReverse (freeFermionTimeReverse z) = fun component => -z component
  parityCovariance : ∀ mass px py pz z,
    freeFermionParity (freeFermionContinuumHamiltonian mass px py pz z) =
      freeFermionContinuumHamiltonian mass (-px) (-py) (-pz) (freeFermionParity z)
  timeCovariance : ∀ mass px py pz z,
    freeFermionTimeReverse (freeFermionContinuumHamiltonian mass px py pz z) =
      freeFermionContinuumHamiltonian mass (-px) (-py) (-pz) (freeFermionTimeReverse z)
  chargeBranchExchange : ∀ mass px py pz z,
    freeFermionChargeConjugate (freeFermionContinuumHamiltonian mass px py pz z) =
      fun component =>
        -freeFermionContinuumHamiltonian mass (-px) (-py) (-pz)
          (freeFermionChargeConjugate z) component
  cptSquare : ∀ z, freeFermionCPT (freeFermionCPT z) = z
  cptCovariance : ∀ mass px py pz z,
    freeFermionCPT (freeFermionContinuumHamiltonian mass px py pz z) =
      fun component =>
        -freeFermionContinuumHamiltonian mass (-px) (-py) (-pz)
          (freeFermionCPT z) component
  cptDensity : ∀ z,
    cubicalCell4Density (freeFermionCPT z) = cubicalCell4Density z
  cptSpin : ∀ axis z,
    freeFermionCPT (standardCubicalSpin axis z) =
      standardCubicalSpin axis (freeFermionCPT z)

theorem free_fermion_discrete_symmetries : FreeFermionDiscreteSymmetryCertificate where
  paritySquare := free_fermion_parity_square
  chargeSquare := free_fermion_charge_conjugation_square
  timeSquare := free_fermion_time_reversal_square
  parityCovariance := free_fermion_parity_hamiltonian
  timeCovariance := free_fermion_time_reversal_hamiltonian
  chargeBranchExchange := free_fermion_charge_conjugation_hamiltonian
  cptSquare := free_fermion_cpt_square
  cptCovariance := free_fermion_cpt_hamiltonian
  cptDensity := free_fermion_cpt_preserves_density
  cptSpin := free_fermion_cpt_commutes_spin

end
end LeanDirac

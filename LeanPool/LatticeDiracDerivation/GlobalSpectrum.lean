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

public import LeanPool.LatticeDiracDerivation.FreeFermionFramework
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # free-fermion result global spectrum and the finite-C19 first-order obstruction

The action-derived tangent has an exact scalar finite-C19 normal-mode spectrum.
The oriented cubical first-order operator derived in the cubical Lorentz/spin
result instead squares to the quadratic (continuum) C19 symbol.  This file
proves both statements and
identifies their exact difference.  Consequently it does not relabel the
continuum Dirac root as an exact finite-lattice Hamiltonian.
-/

@[expose] public section

namespace LeanDirac

variable {Mode : Type}

noncomputable section
open Complex

/-- Exact squared normal-mode energy of the finite C19 tangent system. -/
def freeFermionExactC19EnergySq (mass : ℝ) (momentum : LatticeMomentum) : ℝ :=
  uniformVacuumModalSquare mass momentum

/-- Nonnegative square-root branch of the exact finite-C19 normal-mode energy. -/
def freeFermionExactC19PositiveEnergy (mass : ℝ) (momentum : LatticeMomentum) : ℝ :=
  Real.sqrt (freeFermionExactC19EnergySq mass momentum)

/-- Nonpositive branch of the exact finite-C19 normal-mode energy. -/
def freeFermionExactC19NegativeEnergy (mass : ℝ) (momentum : LatticeMomentum) : ℝ :=
  -freeFermionExactC19PositiveEnergy mass momentum

theorem free_fermion_exact_c19_energy_sq_eq
    (mass : ℝ) (momentum : LatticeMomentum) :
    freeFermionExactC19EnergySq mass momentum =
      mass ^ 2 + c19TransportSymbol momentum := by
  rfl

theorem free_fermion_exact_c19_energy_sq_nonnegative
    (mass : ℝ) (momentum : LatticeMomentum) :
    0 ≤ freeFermionExactC19EnergySq mass momentum := by
  exact uniform_vacuum_modal_square_nonnegative mass momentum

theorem free_fermion_exact_c19_energy_sq_ge_mass_sq
    (mass : ℝ) (momentum : LatticeMomentum) :
    mass ^ 2 ≤ freeFermionExactC19EnergySq mass momentum := by
  rw [free_fermion_exact_c19_energy_sq_eq]
  linarith [c19_transport_symbol_nonnegative momentum]

theorem free_fermion_exact_c19_positive_energy_nonnegative
    (mass : ℝ) (momentum : LatticeMomentum) :
    0 ≤ freeFermionExactC19PositiveEnergy mass momentum := by
  exact Real.sqrt_nonneg _

theorem free_fermion_exact_c19_positive_energy_square
    (mass : ℝ) (momentum : LatticeMomentum) :
    freeFermionExactC19PositiveEnergy mass momentum ^ 2 =
      freeFermionExactC19EnergySq mass momentum := by
  exact Real.sq_sqrt (free_fermion_exact_c19_energy_sq_nonnegative mass momentum)

theorem free_fermion_exact_c19_negative_energy_square
    (mass : ℝ) (momentum : LatticeMomentum) :
    freeFermionExactC19NegativeEnergy mass momentum ^ 2 =
      freeFermionExactC19EnergySq mass momentum := by
  simp [freeFermionExactC19NegativeEnergy,
    free_fermion_exact_c19_positive_energy_square]

theorem free_fermion_exact_c19_positive_energy_ge_abs_mass
    (mass : ℝ) (momentum : LatticeMomentum) :
    |mass| ≤ freeFermionExactC19PositiveEnergy mass momentum := by
  rw [freeFermionExactC19PositiveEnergy, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (free_fermion_exact_c19_energy_sq_ge_mass_sq mass momentum)

theorem free_fermion_exact_c19_massive_gap
    (mass : ℝ) (momentum : LatticeMomentum) (hmass : mass ≠ 0) :
    0 < freeFermionExactC19PositiveEnergy mass momentum := by
  have habs : 0 < |mass| := abs_pos.mpr hmass
  exact lt_of_lt_of_le habs
    (free_fermion_exact_c19_positive_energy_ge_abs_mass mass momentum)

theorem free_fermion_exact_c19_branches_are_real
    (mass : ℝ) (momentum : LatticeMomentum) :
    freeFermionExactC19NegativeEnergy mass momentum ≤ 0 ∧
      0 ≤ freeFermionExactC19PositiveEnergy mass momentum := by
  constructor
  · exact neg_nonpos.mpr (free_fermion_exact_c19_positive_energy_nonnegative _ _)
  · exact free_fermion_exact_c19_positive_energy_nonnegative _ _

theorem free_fermion_oriented_root_exact_iff_remainder_zero
    (mass : ℝ) (momentum : LatticeMomentum) :
    (∀ amplitude : CubicalCell8,
      nativeC19OrientedMassiveRoot mass momentum
          (nativeC19OrientedMassiveRoot mass momentum amplitude) =
        fun corner =>
          ((freeFermionExactC19EnergySq mass momentum : ℝ) : ℂ) *
            amplitude corner) ↔
      c19SpatialRemainder momentum = 0 := by
  constructor
  · intro hexact
    let amplitude : CubicalCell8 := fun _ => 1
    have hroot := congrFun (hexact amplitude) (0 : CubicalCorner)
    have hcontinuum := congrFun
      (native_c19_root_square_is_exact_hessian_minus_remainder
        mass momentum amplitude) (0 : CubicalCorner)
    simp only [amplitude, freeFermionExactC19EnergySq, mul_one] at hroot
    simp only [amplitude, mul_one] at hcontinuum
    rw [hcontinuum] at hroot
    have hrootReal :
        uniformVacuumModalSquare mass momentum -
            c19SpatialRemainder momentum =
          uniformVacuumModalSquare mass momentum := by
      exact_mod_cast hroot
    exact sub_eq_self.mp hrootReal
  · intro hremainder amplitude
    rw [native_c19_root_square_is_exact_hessian_minus_remainder]
    simp [freeFermionExactC19EnergySq, hremainder]

theorem free_fermion_oriented_root_exact_at_rest (mass : ℝ) :
    ∀ amplitude : CubicalCell8,
      nativeC19OrientedMassiveRoot mass (fun _ => 0)
          (nativeC19OrientedMassiveRoot mass (fun _ => 0) amplitude) =
        fun corner =>
          ((freeFermionExactC19EnergySq mass (fun _ => 0) : ℝ) : ℂ) *
            amplitude corner := by
  exact (free_fermion_oriented_root_exact_iff_remainder_zero mass (fun _ => 0)).2
    c19_spatial_remainder_zero_at_origin

/-- Brillouin-boundary momentum with first component pi and the other components zero. -/
def freeFermionPiAxisMomentum : LatticeMomentum := fun axis =>
  if axis = 0 then Real.pi else 0

theorem free_fermion_pi_axis_remainder_exact :
    c19SpatialRemainder freeFermionPiAxisMomentum = 48 - 12 * Real.pi ^ 2 := by
  rw [c19_spatial_remainder_is_bond_error_sum]
  simp [freeFermionPiAxisMomentum, c19PhaseAngle, c19Weight, c19Coord,
    Fin.sum_univ_succ, Real.cos_neg]
  ring

theorem free_fermion_pi_axis_remainder_nonzero :
    c19SpatialRemainder freeFermionPiAxisMomentum ≠ 0 := by
  rw [free_fermion_pi_axis_remainder_exact]
  nlinarith [Real.pi_gt_three]

theorem free_fermion_pi_axis_transport_exact :
    c19TransportSymbol freeFermionPiAxisMomentum = 48 := by
  rw [c19_symbol_exact_quadratic_plus_remainder,
    free_fermion_pi_axis_remainder_exact]
  simp [c19QuadraticSymbol, freeFermionPiAxisMomentum]

/-- Predicate that transport coefficients are odd under momentum reversal. -/
def FreeFermionOddTransportCoefficients {n : Nat}
    (coefficient : LatticeMomentum → Fin n → ℝ) : Prop :=
  ∀ momentum component,
    coefficient (fun axis => -momentum axis) component =
      -coefficient momentum component

/-- Predicate that transport coefficients are two-pi periodic in each momentum axis. -/
def FreeFermionAxisPeriodicTransportCoefficients {n : Nat}
    (coefficient : LatticeMomentum → Fin n → ℝ) : Prop :=
  ∀ momentum component axis,
    coefficient
        (fun other => momentum other +
          if other = axis then 2 * Real.pi else 0)
        component =
      coefficient momentum component

theorem free_fermion_odd_periodic_transport_vanishes_at_pi_axis
    {n : Nat} (coefficient : LatticeMomentum → Fin n → ℝ)
    (hodd : FreeFermionOddTransportCoefficients coefficient)
    (hperiodic : FreeFermionAxisPeriodicTransportCoefficients coefficient) :
    ∀ component, coefficient freeFermionPiAxisMomentum component = 0 := by
  intro component
  let negativePi : LatticeMomentum := fun axis =>
    -freeFermionPiAxisMomentum axis
  have hshift :
      (fun other => negativePi other +
        if other = (0 : Fin 3) then 2 * Real.pi else 0) =
        freeFermionPiAxisMomentum := by
    funext other
    fin_cases other <;> simp [negativePi, freeFermionPiAxisMomentum];
      ring
  have hperiod := hperiodic negativePi component (0 : Fin 3)
  rw [hshift] at hperiod
  have hoddAt := hodd freeFermionPiAxisMomentum component
  change coefficient negativePi component =
      -coefficient freeFermionPiAxisMomentum component at hoddAt
  rw [hoddAt] at hperiod
  linarith

theorem free_fermion_no_odd_periodic_sum_of_squares_factorization
    {n : Nat} (coefficient : LatticeMomentum → Fin n → ℝ)
    (hodd : FreeFermionOddTransportCoefficients coefficient)
    (hperiodic : FreeFermionAxisPeriodicTransportCoefficients coefficient) :
    ¬ (∀ momentum,
      ∑ component, coefficient momentum component ^ 2 =
        c19TransportSymbol momentum) := by
  intro hfactor
  have hzero := free_fermion_odd_periodic_transport_vanishes_at_pi_axis
    coefficient hodd hperiodic
  have hpi := hfactor freeFermionPiAxisMomentum
  rw [free_fermion_pi_axis_transport_exact] at hpi
  have hsumzero :
      ∑ component, coefficient freeFermionPiAxisMomentum component ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro component _
    rw [hzero component]
    norm_num
  linarith

/-- Weighted Fourier difference carried by one directed C19 bond. -/
def freeFermionC19BondDifference
    (momentum : LatticeMomentum) (direction : C19Neighbor) : ℂ :=
  (Real.sqrt (c19Weight direction) : ℂ) *
    (1 - c19Character momentum direction)

theorem free_fermion_c19_bond_difference_norm_sq
    (momentum : LatticeMomentum) (direction : C19Neighbor) :
    Complex.normSq (freeFermionC19BondDifference momentum direction) =
      c19Weight direction *
        Complex.normSq (1 - c19Character momentum direction) := by
  rw [freeFermionC19BondDifference, Complex.normSq_mul]
  simp only [Complex.normSq_ofReal]
  have hsqrt : Real.sqrt (c19Weight direction) *
      Real.sqrt (c19Weight direction) = c19Weight direction := by
    simpa [pow_two] using
      Real.sq_sqrt (le_of_lt (c19_weight_positive direction))
  rw [hsqrt]

theorem free_fermion_exact_c19_symbol_is_local_bond_sum
    (momentum : LatticeMomentum) :
    c19TransportSymbol momentum =
      ∑ direction, Complex.normSq
        (freeFermionC19BondDifference momentum direction) := by
  unfold c19TransportSymbol
  apply Finset.sum_congr rfl
  intro direction _
  rw [free_fermion_c19_bond_difference_norm_sq]

theorem free_fermion_no_global_exact_local_oriented_root :
    ¬ (∀ mass momentum amplitude,
      nativeC19OrientedMassiveRoot mass momentum
          (nativeC19OrientedMassiveRoot mass momentum amplitude) =
        fun corner =>
          ((freeFermionExactC19EnergySq mass momentum : ℝ) : ℂ) *
            amplitude corner) := by
  intro hglobal
  have hzero := (free_fermion_oriented_root_exact_iff_remainder_zero
    1 freeFermionPiAxisMomentum).1 (hglobal 1 freeFermionPiAxisMomentum)
  exact free_fermion_pi_axis_remainder_nonzero hzero

/-- Continuum squared energy formed from mass and three momentum components. -/
def freeFermionContinuumEnergySq (mass px py pz : ℝ) : ℝ :=
  mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2

/-- Standard four-component continuum Hamiltonian inherited from the cubical Clifford operators. -/
def freeFermionContinuumHamiltonian
    (mass px py pz : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  cubicalStandardHamiltonian (mass : ℂ) (px : ℂ) (py : ℂ) (pz : ℂ) z

theorem free_fermion_continuum_energy_sq_nonnegative
    (mass px py pz : ℝ) :
    0 ≤ freeFermionContinuumEnergySq mass px py pz := by
  unfold freeFermionContinuumEnergySq
  positivity

theorem free_fermion_continuum_energy_sq_pos_of_mass_pos
    (mass px py pz : ℝ) (hmass : 0 < mass) :
    0 < freeFermionContinuumEnergySq mass px py pz := by
  unfold freeFermionContinuumEnergySq
  nlinarith [sq_nonneg px, sq_nonneg py, sq_nonneg pz]

theorem free_fermion_continuum_hamiltonian_square
    (mass px py pz : ℝ) (z : CubicalCell4) :
    freeFermionContinuumHamiltonian mass px py pz
        (freeFermionContinuumHamiltonian mass px py pz z) =
      fun component =>
        (freeFermionContinuumEnergySq mass px py pz : ℂ) * z component := by
  simpa [freeFermionContinuumHamiltonian, freeFermionContinuumEnergySq,
    Complex.ofReal_pow] using
    cubical_standard_hamiltonian_square
      (mass : ℂ) (px : ℂ) (py : ℂ) (pz : ℂ) z

theorem free_fermion_continuum_hamiltonian_is_hermitian
    (mass px py pz : ℝ) (z w : CubicalCell4) :
    cubicalCell4Inner z (freeFermionContinuumHamiltonian mass px py pz w) =
      cubicalCell4Inner (freeFermionContinuumHamiltonian mass px py pz z) w := by
  apply Complex.ext <;>
    simp [cubicalCell4Inner, freeFermionContinuumHamiltonian,
      cubicalStandardHamiltonian, cubicalStandardBeta,
      cubicalStandardSpatial, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

theorem free_fermion_rest_hamiltonian_square (mass : ℝ) (z : CubicalCell4) :
    freeFermionContinuumHamiltonian mass 0 0 0
        (freeFermionContinuumHamiltonian mass 0 0 0 z) =
      fun component => (mass ^ 2 : ℂ) * z component := by
  simpa [freeFermionContinuumEnergySq] using
    free_fermion_continuum_hamiltonian_square mass 0 0 0 z

/-- Certificate comparing the exact finite-C19 spectrum with the scoped continuum Clifford root. -/
structure GlobalSpectrumCertificate : Prop where
  framework : FreeFermionFrameworkCertificate
  exactFiniteEnergyNonnegative : ∀ mass momentum,
    0 ≤ freeFermionExactC19EnergySq mass momentum
  exactFiniteMassiveGap : ∀ mass momentum, mass ≠ 0 →
    0 < freeFermionExactC19PositiveEnergy mass momentum
  exactFiniteBranchesReal : ∀ mass momentum,
    freeFermionExactC19NegativeEnergy mass momentum ≤ 0 ∧
      0 ≤ freeFermionExactC19PositiveEnergy mass momentum
  exactFiniteBranchSquares : ∀ mass momentum,
    freeFermionExactC19PositiveEnergy mass momentum ^ 2 =
        freeFermionExactC19EnergySq mass momentum ∧
      freeFermionExactC19NegativeEnergy mass momentum ^ 2 =
        freeFermionExactC19EnergySq mass momentum
  localRootObstruction : ∀ mass momentum,
    (∀ amplitude : CubicalCell8,
      nativeC19OrientedMassiveRoot mass momentum
          (nativeC19OrientedMassiveRoot mass momentum amplitude) =
        fun corner =>
          ((freeFermionExactC19EnergySq mass momentum : ℝ) : ℂ) *
            amplitude corner) ↔
      c19SpatialRemainder momentum = 0
  noGlobalExactLocalRoot :
    ¬ (∀ mass momentum amplitude,
      nativeC19OrientedMassiveRoot mass momentum
          (nativeC19OrientedMassiveRoot mass momentum amplitude) =
        fun corner =>
          ((freeFermionExactC19EnergySq mass momentum : ℝ) : ℂ) *
            amplitude corner)
  oddPeriodicLocalFactorizationNoGo : ∀ {n : Nat}
    (coefficient : LatticeMomentum → Fin n → ℝ),
    FreeFermionOddTransportCoefficients coefficient →
    FreeFermionAxisPeriodicTransportCoefficients coefficient →
    ¬ (∀ momentum,
      ∑ component, coefficient momentum component ^ 2 =
        c19TransportSymbol momentum)
  exactLocalBondDecomposition : ∀ momentum,
    c19TransportSymbol momentum =
      ∑ direction, Complex.normSq
        (freeFermionC19BondDifference momentum direction)
  energyNonnegative : ∀ mass px py pz,
    0 ≤ freeFermionContinuumEnergySq mass px py pz
  massiveGap : ∀ mass px py pz, 0 < mass →
    0 < freeFermionContinuumEnergySq mass px py pz
  exactSquare : ∀ mass px py pz z,
    freeFermionContinuumHamiltonian mass px py pz
        (freeFermionContinuumHamiltonian mass px py pz z) =
      fun component =>
        (freeFermionContinuumEnergySq mass px py pz : ℂ) * z component
  hermitian : ∀ mass px py pz z w,
    cubicalCell4Inner z (freeFermionContinuumHamiltonian mass px py pz w) =
      cubicalCell4Inner (freeFermionContinuumHamiltonian mass px py pz z) w
  restSquare : ∀ mass z,
    freeFermionContinuumHamiltonian mass 0 0 0
        (freeFermionContinuumHamiltonian mass 0 0 0 z) =
      fun component => (mass ^ 2 : ℂ) * z component

theorem free_fermion_global_spectrum : GlobalSpectrumCertificate where
  framework := free_fermion_framework_lock
  exactFiniteEnergyNonnegative := free_fermion_exact_c19_energy_sq_nonnegative
  exactFiniteMassiveGap := free_fermion_exact_c19_massive_gap
  exactFiniteBranchesReal := free_fermion_exact_c19_branches_are_real
  exactFiniteBranchSquares := fun mass momentum =>
    ⟨free_fermion_exact_c19_positive_energy_square mass momentum,
      free_fermion_exact_c19_negative_energy_square mass momentum⟩
  localRootObstruction := free_fermion_oriented_root_exact_iff_remainder_zero
  noGlobalExactLocalRoot := free_fermion_no_global_exact_local_oriented_root
  oddPeriodicLocalFactorizationNoGo :=
    free_fermion_no_odd_periodic_sum_of_squares_factorization
  exactLocalBondDecomposition := free_fermion_exact_c19_symbol_is_local_bond_sum
  energyNonnegative := free_fermion_continuum_energy_sq_nonnegative
  massiveGap := free_fermion_continuum_energy_sq_pos_of_mass_pos
  exactSquare := free_fermion_continuum_hamiltonian_square
  hermitian := free_fermion_continuum_hamiltonian_is_hermitian
  restSquare := free_fermion_rest_hamiltonian_square

end
end LeanDirac

/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LatticeDiracDerivation.BilinearCliffordClosure
public import LeanPool.LatticeDiracDerivation.CompleteCovariantObservables
public import LeanPool.LatticeDiracDerivation.CompleteDiracDerivation
public import LeanPool.LatticeDiracDerivation.ComplexStructureSelection
public import LeanPool.LatticeDiracDerivation.CubicalVectorBivectorIsometry
public import LeanPool.LatticeDiracDerivation.FinitePeriodicSector
public import LeanPool.LatticeDiracDerivation.FlavorClassification
public import LeanPool.LatticeDiracDerivation.Gauge.BondLimit
public import LeanPool.LatticeDiracDerivation.Gauge.Continuity
public import LeanPool.LatticeDiracDerivation.Gauge.NativeOverlap
public import LeanPool.LatticeDiracDerivation.Gauge.Nontrivial
public import LeanPool.LatticeDiracDerivation.Gauge.SmoothLimit
public import LeanPool.LatticeDiracDerivation.Gauge.Source
public import LeanPool.LatticeDiracDerivation.Gauge.Split
public import LeanPool.LatticeDiracDerivation.Gauge.SquareEnergy
public import LeanPool.LatticeDiracDerivation.Gauge.TimeCharge
public import LeanPool.LatticeDiracDerivation.GlobalSpectrum
public import LeanPool.LatticeDiracDerivation.LorentzSpin
public import LeanPool.LatticeDiracDerivation.Metric.OpticalBridge
public import LeanPool.LatticeDiracDerivation.MovingSpinInvariant
public import LeanPool.LatticeDiracDerivation.NormalizationClassification
public import LeanPool.LatticeDiracDerivation.RealToComplexSpinor
public import LeanPool.LatticeDiracDerivation.ScaleIdentifiability
public import LeanPool.LatticeDiracDerivation.SubstrateAction
public import LeanPool.LatticeDiracDerivation.SubstrateActionFreeDirac
public import LeanPool.LatticeDiracDerivation.SubstrateActionVariation
public import LeanPool.LatticeDiracDerivation.TransverseActionCompatibility
public import LeanPool.LatticeDiracDerivation.LegacyStatements
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_complete_dirac_derivation :
    ∀ {Site : Type}, LeanDirac.CompleteDiracDerivationCertificate Site :=
  _root_.LeanDirac.complete_dirac_derivation

public theorem problem_substrate_action_mode_to_free_dirac :
    LeanDirac.SubstrateActionModeToFreeDirac :=
  _root_.LeanDirac.substrate_action_mode_to_free_dirac

public theorem problem_substrate_transverse_action_compatibility :
    ∀ {Site : Type}, LeanDirac.TransverseActionCompatibilityCertificate Site :=
  _root_.LeanDirac.substrate_transverse_action_compatibility

public theorem problem_periodic_modal_action_hessian :
    ∀ {L : ℕ} [NeZero L] {momentum : LeanDirac.LatticeMomentum} (r : ℝ),
      r ≠ 0 →
        ∀ (mode : LeanDirac.PeriodicC19FourierMode L momentum)
          (position : LeanDirac.UniformCell2),
          LeanDirac.PeriodicModalActionHessian r mode position :=
  _root_.LeanDirac.periodic_modal_action_hessian

public theorem problem_cubical_vector_bivector_isometry :
    LeanDirac.CubicalVectorBivectorIsometryCertificate :=
  _root_.LeanDirac.cubical_vector_bivector_isometry

public theorem problem_kinetic_metric_classification :
    LeanDirac.KineticMetricClassificationCertificate :=
  _root_.LeanDirac.kinetic_metric_classification

public theorem problem_equal_inherited_metric_forces_B_one :
    ∀ (B : ℝ),
      (∀ (v : LeanDirac.C3),
          B * LeanDirac.density (LeanDirac.cubicalVectorToBivector v) =
            LeanDirac.density v) →
        B = 1 :=
  _root_.LeanDirac.equal_inherited_metric_forces_B_one

public theorem problem_reference_radial_response :
    LeanDirac.ReferenceRadialResponseCertificate :=
  _root_.LeanDirac.reference_radial_response

public theorem problem_cubical_flavor_classification :
    LeanDirac.CubicalFlavorClassificationCertificate :=
  _root_.LeanDirac.cubical_flavor_classification

public theorem problem_lorentz_spin_half_from_native_action :
    LeanDirac.LorentzSpinHalfCertificate :=
  _root_.LeanDirac.lorentz_spin_half_from_native_action

public theorem problem_complete_covariant_observables :
    LeanDirac.CompleteCovariantObservablesCertificate :=
  _root_.LeanDirac.complete_covariant_observables

public theorem problem_covariant_observable_fierz_completeness :
    ∀ (a b c d : Fin 4),
      LeanDirac.standardCell4Basis d a * LeanDirac.standardCell4Basis b c =
        LeanDirac.covariantObservableSpinorChannelNormalization *
          (LeanDirac.standardCell4Basis b a * LeanDirac.standardCell4Basis d c +
                  LeanDirac.covariantSpinorOperatorEntry
                      LeanDirac.covariantObservableGammaFive a b *
                    LeanDirac.covariantSpinorOperatorEntry
                      LeanDirac.covariantObservableGammaFive c d +
                ∑ mu : Fin 4,
                  LeanDirac.covariantSpinorOperatorEntry (LeanDirac.covariantSpinorGamma mu)
                      a b *
                    LeanDirac.covariantSpinorOperatorEntry
                      (LeanDirac.covariantObservableGammaLower mu) c d -
              ∑ mu : Fin 4,
                LeanDirac.covariantSpinorOperatorEntry
                    (LeanDirac.covariantObservableAxialUpper mu) a b *
                  LeanDirac.covariantSpinorOperatorEntry
                    (LeanDirac.covariantObservableAxialLower mu) c d +
            LeanDirac.covariantObservableTensorPairNormalization *
              ∑ mu : Fin 4,
                ∑ nu : Fin 4,
                  LeanDirac.covariantSpinorOperatorEntry
                      (LeanDirac.covariantSpinorSigma mu nu) a b *
                    LeanDirac.covariantSpinorOperatorEntry
                      (LeanDirac.covariantObservableSigmaLower mu nu) c d) :=
  _root_.LeanDirac.covariant_observable_fierz_completeness

public theorem problem_covariant_observable_on_shell_pauli_lubanski_spin_half :
    ∀ (mass energy px py pz : ℝ),
      energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 →
        ∀ (z : LeanDirac.CubicalCell4),
          LeanDirac.cubicalPauliLubanskiSquare (↑energy : ℂ)
              (LeanDirac.covariantObservableMomentum3 px py pz) z =
            fun (component : Fin 4) ↦ -(3 / 4) * (↑mass : ℂ) ^ 2 * z component :=
  _root_.LeanDirac.covariant_observable_on_shell_pauli_lubanski_spin_half

public theorem problem_free_fermion_no_global_exact_local_oriented_root :
    ¬∀ (mass : ℝ) (momentum : LeanDirac.LatticeMomentum)
        (amplitude : LeanDirac.CubicalCell8),
        LeanDirac.nativeC19OrientedMassiveRoot mass momentum
            (LeanDirac.nativeC19OrientedMassiveRoot mass momentum amplitude) =
          fun (corner : LeanDirac.CubicalCorner) ↦
          (↑(LeanDirac.freeFermionExactC19EnergySq mass momentum) : ℂ) * amplitude corner :=
  _root_.LeanDirac.free_fermion_no_global_exact_local_oriented_root

public theorem problem_free_fermion_absolute_energy_scale_not_selected :
    ∃ (unitA : ℝ) (unitB : ℝ),
      unitA ≠ unitB ∧
        LeanDirac.freeFermionPhysicalRestEnergy unitA ≠
          LeanDirac.freeFermionPhysicalRestEnergy unitB :=
  _root_.LeanDirac.free_fermion_absolute_energy_scale_not_selected

public theorem problem_realCube_spin_half :
    ∀ s : ℝ, (s ≠ 0 ∧ LeanDirac.RealCubeRotationLaw s) ↔ s = 1 / 2 :=
  _root_.LeanDirac.realCube_spin_half

public theorem problem_realCube_dirac_trajectory_iff :
    ∀ (m x y z : ℝ) (f : ℝ → LeanDirac.RealCube) (t : ℝ),
      (∃ v, HasDerivAt f v t ∧ LeanDirac.realCubeK v = LeanDirac.realCubeH m x y z (f t)) ↔
        ∃ w : LeanDirac.CubicalCell4, HasDerivAt (LeanDirac.realCubeSpinor ∘ f) w t ∧
          (fun j => Complex.I * w j) =
            LeanDirac.cubicalStandardHamiltonian m x y z (LeanDirac.realCubeSpinor (f t)) :=
  _root_.LeanDirac.realCube_dirac_trajectory_iff

public theorem problem_cube_commutant_classification :
    ∀ F : LeanDirac.CubeEnd, LeanDirac.CubeCommutes F ↔
      ∃! q : LeanDirac.CubeQuat, q.act = F :=
  _root_.LeanDirac.cube_commutant_classification

public theorem problem_cube_complex_sphere :
    ∀ J : LeanDirac.CubeEnd, LeanDirac.CubeComplex J ↔
      ∃! q : LeanDirac.CubeQuat, q.OnSphere ∧ q.act = J :=
  _root_.LeanDirac.cube_complex_sphere

public theorem problem_cube_two_generators :
    ∀ f : LeanDirac.RealCube, ∃! v : LeanDirac.CubeQuat × LeanDirac.CubeQuat,
      v.1.act (LeanDirac.cubeBasis 0) + v.2.act (LeanDirac.cubeBasis 1) = f :=
  _root_.LeanDirac.cube_two_generators

public theorem problem_cube_sphere_trajectory :
    ∀ {J : LeanDirac.CubeEnd}, LeanDirac.CubeComplex J →
      ∃ U : LeanDirac.RealCube ≃ₗ[ℝ] LeanDirac.RealCube,
        (∀ f, LeanDirac.cubeWeight (U f) = LeanDirac.cubeWeight f) ∧
        ∀ (m x y z : ℝ) (f : ℝ → LeanDirac.RealCube) (t : ℝ),
          (∃ v, HasDerivAt f v t ∧ J v = LeanDirac.realCubeH m x y z (f t)) ↔
            ∃ w : LeanDirac.CubicalCell4,
              HasDerivAt (LeanDirac.realCubeSpinor ∘ (U ∘ f)) w t ∧
              (fun j => Complex.I * w j) = LeanDirac.cubicalStandardHamiltonian m x y z
                (LeanDirac.realCubeSpinor (U (f t))) :=
  _root_.LeanDirac.cube_sphere_trajectory

public theorem problem_cube_no_preferred_unit :
    ∀ {J : LeanDirac.CubeEnd}, LeanDirac.CubeComplex J →
      ¬ (J * LeanDirac.cubeA = LeanDirac.cubeA * J ∧
        J * LeanDirac.realCubeK = LeanDirac.realCubeK * J) :=
  _root_.LeanDirac.cube_no_preferred_unit

public theorem problem_cube_oriented_entry :
    ∀ {J : LeanDirac.CubeEnd}, LeanDirac.CubeComplex J →
      (J (LeanDirac.cubeBasis 0) 3 = -1 ↔ J = LeanDirac.realCubeK) :=
  _root_.LeanDirac.cube_oriented_entry

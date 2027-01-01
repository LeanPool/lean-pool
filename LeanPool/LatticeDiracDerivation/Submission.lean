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
public import LeanPool.LatticeDiracDerivation.SpectralTails
public import LeanPool.LatticeDiracDerivation.Metric.Synchronization
public import LeanPool.LatticeDiracDerivation.Gauge.OperationalCharge
public import LeanPool.LatticeDiracDerivation.Metric.OperationalBridge
public import LeanPool.LatticeDiracDerivation.Metric.Echo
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

public theorem problem_no_section :
    ∀ s : LeanGauge.Base → LeanGauge.Total, Continuous s →
      (∀ j, LeanGauge.project (s j) = j) → False :=
  _root_.LeanGauge.no_section

public theorem problem_curved_square :
    (LeanGauge.projected 1 LeanGauge.pFrame *
      LeanGauge.projected LeanGauge.pFrame LeanGauge.qFrame *
      LeanGauge.projected LeanGauge.qFrame 1 * LeanGauge.projected 1 1).im > 0 :=
  _root_.LeanGauge.curved_square

public theorem problem_native_overlap :
    ∀ {S : Type} (p : S → LeanGauge.Q) (u : S → ℂ) (e : LeanDirac.Bond S),
      (∀ x, LeanGauge.UnitQ (p x)) →
      LeanDirac.exteriorAreaBond 19 (LeanGauge.polarized p u) e = e.weight / 2 *
        (Complex.normSq (u e.source) + Complex.normSq (u e.target) -
          2 * (star (u e.source) * LeanGauge.overlap (p e.source) (p e.target) *
            u e.target).re) :=
  _root_.LeanGauge.native_overlap

public theorem problem_cut_gap :
    ∀ {S : Type} [Fintype S] (b : S → Bool) (G : LeanDirac.C19Lattice S),
      LeanDirac.substrateC19Potential 19 (LeanGauge.cutState b) G -
        LeanDirac.substrateC19Potential 19 (LeanGauge.cutState (fun _ => false)) G =
          ∑ e, LeanGauge.cutCost b (LeanDirac.c19Bond G e) :=
  _root_.LeanGauge.cut_gap

public theorem problem_identity_variation :
    ∀ {S : Type} [Fintype S] (r : ℝ) (s v : LeanDirac.State S) (G : LeanDirac.C19Lattice S),
      LeanDirac.AnalyticHasDerivAt
        (fun t => LeanGauge.linkedPotential r (LeanDirac.stateLine s v t) G (fun _ _ => 1))
        (LeanDirac.substratePotentialFirstVariation r s v (LeanDirac.c19Bond G)) 0 :=
  _root_.LeanGauge.identity_variation

public theorem problem_local_symmetry :
    ∀ {S : Type} [Fintype S] (r : ℝ) (s : LeanDirac.State S) (G : LeanDirac.C19Lattice S)
      (L : S → S → ℂ) (g : S → ℂ), (∀ x, Complex.normSq (g x) = 1) →
        LeanGauge.linkedPotential r (LeanGauge.twist s g) G (LeanGauge.shift g L) =
          LeanGauge.linkedPotential r s G L :=
  _root_.LeanGauge.local_symmetry

public theorem problem_discrete_continuity :
    ∀ (h : ℝ) (a current : LeanGauge.Potential),
      (∀ j x, HasDerivAt (LeanGauge.localAction h a j x (current j x)) 0 0) →
      ∀ x : LeanGauge.Site4, ∑ j, LeanGauge.backward h j (current j) x = 0 :=
  _root_.LeanGauge.discrete_continuity

public theorem problem_smooth_maxwell :
    ∀ (h : ℕ → ℝ), (∀ n, 0 < h n) → Filter.Tendsto h Filter.atTop (nhds 0) →
      ∀ (a : ℕ → LeanGauge.Potential) (x : ℕ → LeanGauge.Site4) (j : LeanGauge.Axis)
        (p q : LeanGauge.Axis → LeanGauge.Slice),
        (∀ i n, LeanGauge.Samples (p i) (a n j) (x n) (h n) i i) →
        (∀ i n, LeanGauge.Samples (q i) (a n i) (x n) (h n) i j) →
        ∀ (source : ℕ → ℝ) (current : ℝ), Filter.Tendsto source Filter.atTop (nhds current) →
          (∀ n, HasDerivAt (LeanGauge.localAction (h n) (a n) j (x n) (source n)) 0 0) →
          ∑ i, LeanGauge.eta i * LeanGauge.eta j *
            ((p i).dst 0 0 - (q i).dst 0 0) = current :=
  _root_.LeanGauge.smooth_maxwell

public theorem problem_plane_preserved :
    ∀ {S E : Type} [Fintype S] [Fintype E] (h : ℝ) (b : E → LeanDirac.Bond S)
      (s : ℕ → LeanDirac.State S), LeanGauge.InPlane (s 0) → LeanGauge.InPlane (s 1) →
      (∀ n, s (n + 2) = LeanGauge.advance h b (s n) (s (n + 1))) →
      ∀ n, LeanGauge.InPlane (s n) :=
  _root_.LeanGauge.plane_preserved

public theorem problem_rank_bound :
    ∀ p : LeanGauge.Q, LeanGauge.UnitQ p → ∀ a b : Fin 4 → ℂ,
      (∀ i, (LeanGauge.frameTangent p (a i) (b i)).re = 0) →
      let K := fun i j => LeanGauge.bend (a i) (b i) (a j) (b j)
      K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2 = 0 :=
  _root_.LeanGauge.rank_bound

public theorem problem_Axial_native_density_limit :
    ∀ (T Z : ℝ → ℝ) (dt dz h : ℝ), h ≠ 0 → HasDerivAt T dt 0 → HasDerivAt Z dz 0 →
      Filter.Tendsto (LeanGauge.Axial.densityAt (fun t => T (h * t) / h) Z)
        (nhdsWithin 0 {0}ᶜ) (nhds ((dt^2 - 12 * dz^2) / 2)) :=
  _root_.LeanGauge.Axial.native_density_limit

public theorem problem_Face_ampere :
    ∀ {S : Type} [AddCommGroup S] [Fintype S] (e : LeanGauge.Face.Steps S)
      (G : LeanDirac.C19Lattice S) (h : ℝ), h ≠ 0 →
      ∀ p s t : LeanDirac.State S, t = LeanGauge.advance h (LeanDirac.c19Bond G) p s →
      ∀ (j : Fin 3) (x : S),
        (LeanGauge.Face.electric h s t j x - LeanGauge.Face.electric h p s j x) / h =
          12 * LeanGauge.Face.magneticCurl e s j x - LeanGauge.Face.current e G s j x :=
  _root_.LeanGauge.Face.ampere

public theorem problem_Face_source_without_matter :
    LeanGauge.Face.current LeanGauge.Face.axes (LeanDirac.periodicC19Geometry 2)
      LeanGauge.Face.longitudinal 2 0 = -912 :=
  _root_.LeanGauge.Face.source_without_matter

public theorem problem_Matter_continuity :
    ∀ {S E : Type} [Fintype S] [Fintype E] (h : ℝ), h ≠ 0 →
      ∀ (p s t : LeanDirac.State S) (b : E → LeanDirac.Bond S),
        t = LeanGauge.advance h b p s → ∀ x : S,
        (LeanGauge.Matter.charge h s t x - LeanGauge.Matter.charge h p s x) / h +
          LeanGauge.Matter.outward s b x = 0 :=
  _root_.LeanGauge.Matter.continuity

public theorem problem_Matter_neutral_mismatch :
    ∀ {S : Type} [AddCommGroup S] [Fintype S] (e : LeanGauge.Face.Steps S)
      (G : LeanDirac.C19Lattice S) (h q : ℝ) (x : S),
      let s := LeanGauge.uniformPair S 19 1
      LeanGauge.Face.charge e h s s x = 0 ∧ LeanGauge.Matter.charge h s s x = 0 ∧
        LeanGauge.Face.current e G s 0 x ≠ q * LeanGauge.Matter.routed e G s 0 x :=
  _root_.LeanGauge.Matter.neutral_mismatch

public theorem problem_Matter_mismatch_exists :
    ∀ {S : Type} [AddCommGroup S] [Fintype S] [Nonempty S]
      (e : LeanGauge.Face.Steps S) (G : LeanDirac.C19Lattice S) (h : ℝ), h ≠ 0 →
      ∃ s : ℕ → LeanDirac.State S,
        (∀ n, s (n + 2) = LeanGauge.advance h (LeanDirac.c19Bond G) (s n) (s (n + 1))) ∧
        ∀ (n : ℕ) (q : ℝ), q ≠ 0 →
          ¬ ∀ x, LeanGauge.Face.charge e h (s n) (s (n + 1)) x =
            q * LeanGauge.Matter.charge h (s n) (s (n + 1)) x :=
  _root_.LeanGauge.Matter.mismatch_exists

public theorem problem_Matter_paired_obstruction :
    ∀ {S : Type} [Fintype S] [AddCommGroup S] (e : LeanGauge.Face.Steps S)
      (G : LeanDirac.C19Lattice S) (s : LeanDirac.State S) (j : Fin 3) (x : S) (q : ℝ),
      q ≠ 0 → LeanGauge.Face.current e G s j x = q * LeanGauge.Matter.routed e G s j x →
      LeanGauge.Face.current e G (LeanGauge.Matter.mirror s) j x =
        q * LeanGauge.Matter.routed e G (LeanGauge.Matter.mirror s) j x →
      LeanGauge.Face.current e G s j x = 0 ∧ LeanGauge.Matter.routed e G s j x = 0 :=
  _root_.LeanGauge.Matter.paired_obstruction

public theorem problem_LocalTensor_opticalMetric :
    ∀ {r p : ℝ}, r ≠ 0 → p ≠ 0 →
      LeanMetric.LocalTensor.OpticalResult r p (r ^ 2 / 361)
        (LeanMetric.Interval.spatial (r ^ 2 / 361) (p ^ 2 / 361))
        (LeanMetric.Interval.fast (r ^ 2 / 361) (p ^ 2 / 361)) :=
  _root_.LeanMetric.LocalTensor.opticalMetric

public theorem problem_LocalTensor_rotatingBackground :
    ∀ {r p : ℝ}, 0 ≤ LeanMetric.massA r p → 0 ≤ LeanMetric.massB r p →
      ∀ {t : ℕ → ℝ}, Filter.Tendsto t Filter.atTop (nhds 0) →
        ∀ {S : Type} [Fintype S] (G : LeanDirac.C19Lattice S),
          ∀ᶠ n in Filter.atTop, ∀ m : ℕ,
            let u := LeanMetric.orbit (LeanMetric.rotor (t n) (LeanMetric.massA r p))
              (fun _ => LeanMetric.rotor (t n) (LeanMetric.massB r p))
              (fun _ : S => r) (fun _ => p)
            u (m + 2) = LeanGauge.advance (t n) (LeanDirac.c19Bond G) (u m) (u (m + 1)) :=
  _root_.LeanMetric.LocalTensor.rotatingBackground

public theorem problem_LocalTensor_realized :
    ∀ {r p : ℝ}, r ≠ 0 → p ≠ 0 →
      0 ≤ LeanMetric.massA r p → 0 ≤ LeanMetric.massB r p →
      ∀ {a e T : ℕ → ℝ} {i j k : ℝ}, i ^ 2 + j ^ 2 + k ^ 2 = 1 →
        Filter.Tendsto a Filter.atTop (nhds 0) → Filter.Tendsto e Filter.atTop (nhds 0) →
        Filter.Tendsto T Filter.atTop (nhds 0) →
        (∀ n, 0 < a n ∧ 0 < e n ∧ 0 < T n) →
        ∀ {l b : ℝ}, LeanMetric.Interval.spatial (r ^ 2 / 361) (p ^ 2 / 361) < l →
          l < LeanMetric.Interval.fast (r ^ 2 / 361) (p ^ 2 / 361) →
          LeanMetric.Interval.fast (r ^ 2 / 361) (p ^ 2 / 361) < b →
          ∀ᶠ n in Filter.atTop, ∃ y : ℝ, l < y ^ 2 ∧ y ^ 2 < b ∧
            0 < LeanMetric.LocalTensor.pitch (a n) (e n) i j k ∧
            LeanMetric.LocalTensor.Rows r p (T n * e n)
              (LeanMetric.raw19 (a n) i j k /
                (12 * LeanMetric.LocalTensor.pitch (a n) (e n) i j k ^ 2)) (T n * y) :=
  _root_.LeanMetric.LocalTensor.realized

public theorem problem_LocalTensor_speedLimit :
    ∀ {a e T y : ℕ → ℝ} {i j k f : ℝ}, i ^ 2 + j ^ 2 + k ^ 2 = 1 →
      Filter.Tendsto a Filter.atTop (nhds 0) →
      (∀ᶠ n in Filter.atTop, a n ≠ 0 ∧ e n ≠ 0 ∧ T n ≠ 0) →
      Filter.Tendsto (fun n => y n ^ 2) Filter.atTop (nhds f) →
      Filter.Tendsto (fun n => ((T n * y n) / (T n * e n) /
        (a n / LeanMetric.LocalTensor.pitch (a n) (e n) i j k)) ^ 2)
        Filter.atTop (nhds f) :=
  _root_.LeanMetric.LocalTensor.speedLimit

public theorem problem_LocalTensor_vacuumLimit :
    ∀ {x z : ℕ → ℝ}, Filter.Tendsto x Filter.atTop (nhds 1) →
      Filter.Tendsto z Filter.atTop (nhds 0) → ∀ v : Fin 4 → ℝ,
        Filter.Tendsto (fun n => LeanMetric.LocalTensor.form
          (LeanMetric.LocalTensor.metric (x n) (LeanMetric.Interval.fast (x n) (z n)))
          (v 0) (v 1) (v 2) (v 3))
          Filter.atTop (nhds (-(v 0) ^ 2 + ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2))) :=
  _root_.LeanMetric.LocalTensor.vacuumLimit

open LeanDirac Filter Topology

public theorem problem_positive_packet_convergence :
    ∀ {ι : Type} (k : ℕ → ι → LatticeMomentum)
    (q : ι → UniformCell2) (j : Fin 4) (x : ℕ → ι → ℝ) (t : ℕ → ℝ) (T : ℝ)
    (_ht : ∀ n, |t n| ≤ T) (M : ι → ℝ) (_hm : Summable M)
    (_ha : ∀ n i, ‖branchComponent (q i) j
      (freeFermionExactC19PositiveEnergy 19 (k n i), k n i)‖ ≤ M i)
    (_hb : ∀ n i, ‖branchComponent (q i) j (tangentEnergy (k n i), k n i)‖ ≤ M i)
    (r : ℕ → ι → ℝ) (_hr : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 0))
    (_band : ∀ n i d, |k n i d| ≤ r n i),
    Tendsto (fun n =>
      (∑' i, let E := freeFermionExactC19PositiveEnergy 19 (k n i)
             oscillation (canonicalSpectralMomentumReadout 19 E (k n i)
               (uniformPositiveFrequencyPhase E (q i)) j) (x n i) E (t n)) -
      (∑' i, oscillation (branchComponent (q i) j (tangentEnergy (k n i), k n i))
        (x n i) (tangentEnergy (k n i)) (t n))) atTop (𝓝 0) :=
  _root_.LeanDirac.positive_packet_convergence

open LeanMetric.Timing LeanMetric.Interval LeanMetric.LocalTensor LeanDirac LeanGauge Filter
open Topology

public theorem problem_c19_radar :
    ∀ {x z d i j k : ℝ} (_hx : 0 < x) (_hz : 0 < z) (_hd : 0 < d)
    {a e T y out back : ℕ → ℝ} (_dir : i ^ 2 + j ^ 2 + k ^ 2 = 1)
    (_ha : Tendsto a atTop (𝓝 0))
    (_nz : ∀ᶠ n in atTop, a n ≠ 0 ∧ e n ≠ 0 ∧ T n ≠ 0)
    (_branch : Tendsto (fun n => y n ^ 2) atTop (𝓝 (fast x z)))
    (_legs : ∀ᶠ n in atTop, out n + back n = 2 * d / Real.sqrt
      ((T n * y n / (T n * e n) / (a n / pitch (a n) (e n) i j k)) ^ 2)),
    Tendsto (fun n => LeanMetric.rangeRatio (Real.sqrt x * (out n + back n) / 2) d)
      atTop (𝓝 (spatial x z)) :=
  _root_.LeanMetric.Timing.c19_radar

open scoped BigOperators

public theorem problem_regional_balance :
    ∀ {S E : Type} [Fintype S] [Fintype E] (region : Finset S) (h : ℝ)
      (_hh : h ≠ 0) (p s t : State S) (b : E → Bond S)
      (_step : t = advance h b p s),
    LeanGauge.Matter.regionalCharge region h s t - LeanGauge.Matter.regionalCharge region h p s =
      -h * LeanGauge.Matter.regionalFlux region s b :=
  _root_.LeanGauge.Matter.regional_balance

public theorem problem_closed_detector_balance :
    ∀ {S E : Type} [Fintype S] [Fintype E] (h : ℝ)
      (_hh : h ≠ 0) (p s t : State S) (b : E → Bond S)
      (_step : t = advance h b p s),
    (∑ x, LeanGauge.Matter.charge h s t x) = ∑ x, LeanGauge.Matter.charge h p s x :=
  _root_.LeanGauge.Matter.closed_detector_balance

public theorem problem_zero_readout_has_zero_boundary :
    ∀ {S E : Type} [Fintype E] (region : Finset S) (s : State S) (b : E → Bond S)
      (_hz : ∀ x ∈ region, LeanGauge.Matter.outward s b x = 0),
    LeanGauge.Matter.regionalFlux region s b = 0 :=
  _root_.LeanGauge.Matter.zero_readout_has_zero_boundary

public theorem problem_operational_metric_tensor_eq :
    ∀ {x f : ℝ} (cal : LeanMetric.OperationalMetricCalibration x f),
    cal.tensor = metric x f :=
  _root_.LeanMetric.operational_metric_tensor_eq

public theorem problem_operational_metric_signature :
    ∀ {x f : ℝ} (cal : LeanMetric.OperationalMetricCalibration x f),
    cal.tensor 0 0 < 0 ∧
      (∀ i, i ≠ 0 → 0 < cal.tensor i i) ∧
      cal.tensor * dual x f = 1 ∧ dual x f * cal.tensor = 1 :=
  _root_.LeanMetric.operational_metric_signature

public theorem problem_clock_return :
    ∀ {S : Type} [DecidableEq S] (G : C19Lattice S) (x : S) [Fintype S]
      (r p h : ℝ) (z : ℂ) (_hp : p ≠ 0) (_hh : h ≠ 0)
      (_ha : admissible h (LeanMetric.massA r p)) (_hb : admissible h (LeanMetric.massB r p)),
    let a := LeanMetric.Echo.launch x r p z
    let b := LeanMetric.Echo.front G x r p h z
    let c := LeanMetric.Echo.back G x r p h z
    (∀ i, readClock h (a.psi i 2) (b.psi i 2) = |r| / 19) ∧
      readClock h (b.psi x 2) (c.psi x 2) = |r| / 19 :=
  _root_.LeanMetric.Echo.clock_return

public theorem problem_twoLegs :
    ∀ {S : Type} [DecidableEq S] (G : C19Lattice S) (x : S) [Fintype S]
      (r p h : ℝ) (z : ℂ) (d : C19Neighbor) (_hd : G.neighbor x d ≠ x)
      (_hr : r ≠ 0) (_hp : p ≠ 0) (_hh : h ≠ 0) (_hz : z ≠ 0)
      (_ha : admissible h (LeanMetric.massA r p)) (_hb : admissible h (LeanMetric.massB r p)),
    let a := LeanMetric.Echo.launch x r p z
    let b := LeanMetric.Echo.front G x r p h z
    let c := LeanMetric.Echo.back G x r p h z
    let y := G.neighbor x d
    advance h (c19Bond G) (LeanMetric.Echo.prior G x r p h z) a = b ∧
      advance h (c19Bond G) a b = c ∧
      a.chi y 0 = 0 ∧ b.chi y 0 ≠ 0 ∧ b.chi x 0 = 0 ∧
      c.chi x 0 + a.chi x 0 ≠ 0 ∧
      readClock h (a.psi y 2) (b.psi y 2) = |r| / 19 ∧
      readClock h (b.psi x 2) (c.psi x 2) = |r| / 19 :=
  _root_.LeanMetric.Echo.twoLegs

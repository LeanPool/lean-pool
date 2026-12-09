/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GinibrePoincare.Analysis.AlternativeBakryEmeryConvexGibbsLSI
public import LeanPool.GinibrePoincare.Analysis.AlternativeMatrixPoincare
public import LeanPool.GinibrePoincare.Analysis.AlternativeSlaterPoincare
public import LeanPool.GinibrePoincare.Analysis.AlternativeSpectralPoincare
public import LeanPool.GinibrePoincare.Analysis.AlternativeSpectralSupport
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceAuxiliaryEqualityAnalytic
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceAuxiliaryLocalDolbeault
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceAuxiliaryPositiveWeightUniform
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceAuxiliaryTensorGramSchmidt
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceBrascampLiebWeak
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceDynamicsGlobalCIR
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceDynamicsHunt
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceGUEEndpoints
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceMatrixWeakClosure
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceOperatorErgodicity
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceOperatorFriedrichsSquareRoot
public import LeanPool.GinibrePoincare.Analysis.CorrespondenceOperatorNumberSpectrum
public import LeanPool.GinibrePoincare.Analysis.EntireVandermondeFactorization
public import LeanPool.GinibrePoincare.Analysis.FullRadialLSIReduction
public import LeanPool.GinibrePoincare.Analysis.GaussianCanonicalDbarSolution
public import LeanPool.GinibrePoincare.Analysis.GaussianEntireSpaceClosure
public import LeanPool.GinibrePoincare.Analysis.GinibreCollisionCapacity
public import LeanPool.GinibrePoincare.Analysis.GinibreComplexCoreClosureEquivalence
public import LeanPool.GinibrePoincare.Analysis.GinibreEntireProjectionGeometry
public import LeanPool.GinibrePoincare.Analysis.GinibreEqualityWeakAffine
public import LeanPool.GinibrePoincare.Analysis.GinibreEquilibriumProcessStationarityPath
public import LeanPool.GinibrePoincare.Analysis.GinibreNonsymmetricCounterexample
public import LeanPool.GinibrePoincare.Analysis.GinibreOneParticleSpectrum
public import LeanPool.GinibrePoincare.Analysis.GinibrePointwiseCurvature
public import LeanPool.GinibrePoincare.Analysis.GinibreRadialGamma
public import LeanPool.GinibrePoincare.Analysis.GinibreRadiusNotHolomorphic
public import LeanPool.GinibrePoincare.Analysis.GinibreStochasticFullTwoRadiusRealization
public import LeanPool.GinibrePoincare.Analysis.GinibreStochasticNoncollision
public import LeanPool.GinibrePoincare.Analysis.GinibreStochasticStationaryTwoRadiusLaw
public import LeanPool.GinibrePoincare.Analysis.GinibreStochasticTransitionResolventIdentification
public import LeanPool.GinibrePoincare.Analysis.GinibreStochasticTransitionSemigroupIdentification
public import LeanPool.GinibrePoincare.Analysis.GinibreSymmetricWeakPoincare
public import LeanPool.GinibrePoincare.Analysis.GinibreTwoRadiusEquilibriumLaw
public import LeanPool.GinibrePoincare.Analysis.MatrixGaussianPoincare
public import LeanPool.GinibrePoincare.Analysis.PolynomialEigenfunctionGenerator
public import LeanPool.GinibrePoincare.Analysis.PolynomialSectorIncompleteness
public import LeanPool.GinibrePoincare.Endgame.BochnerKodairaTheoremOneTen
public import LeanPool.GinibrePoincare.Endgame.CorrespondenceCurvatureCriterion
public import LeanPool.GinibrePoincare.Endgame.FullMainAnalyticProof
public import LeanPool.GinibrePoincare.Endgame.FullMatrixLift
public import LeanPool.GinibrePoincare.Endgame.FullNonQuadraticPotential
public import LeanPool.GinibrePoincare.Endgame.FullTheoremOneNine
public import LeanPool.GinibrePoincare.Endgame.FullTheoremOneNinePointwiseGamma
public import LeanPool.GinibrePoincare.Endgame.FullTheoremOneTen
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MeasureTheory GinibrePoincare

public theorem problem_ginibre_symmetric_weak_poincare :
    ∀ {n : ℕ} (hn : 0 < n) (u : ↥(MeasureTheory.Lp ℝ 2 (GinibrePoincare.ginibreMeasure n)))
      (g :
        ↥(MeasureTheory.Lp (EuclideanSpace ℝ (Fin n × Fin 2)) 2
            (GinibrePoincare.ginibreMeasure n))),
      GinibrePoincare.IsGinibreDistributionalGradient n u g →
        GinibrePoincare.IsGinibreSymmetricWeakPair (u, g) →
          GinibrePoincare.ginibreL2Variance n hn u ≤
            GinibrePoincare.ginibreWeakEnergy n g / 2 :=
  _root_.GinibrePoincare.ginibre_symmetric_weak_poincare

public theorem problem_ginibreEquality_full_weak_affine_iff :
    ∀ {n : ℕ} (hn : 0 < n) (u : ↥(GinibrePoincare.GinibreFullValueL2 n))
      (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
      GinibrePoincare.IsGinibreDistributionalGradient n u g →
        GinibrePoincare.IsGinibreSymmetricWeakPair (u, g) →
          (GinibrePoincare.ginibreWeakEnergy n g =
             2 * GinibrePoincare.ginibreL2Variance n hn u ↔
            ∃ (a : ℝ) (c : ℂ),
             (↑(↑u :
                 GinibrePoincare.Configuration n →ₘ[GinibrePoincare.ginibreMeasure n]
                  ℝ) :
               GinibrePoincare.Configuration n → ℝ) =ᵐ[GinibrePoincare.ginibreMeasure n]
              fun (z : GinibrePoincare.Configuration n) ↦
              a + 2 * (c * GinibrePoincare.coordinateSum z).re) :=
  _root_.GinibrePoincare.ginibreEquality_full_weak_affine_iff

public theorem problem_fullTheoremOneNine_named :
    ∀ {n : ℕ} (hn : 0 < n) (u v : ↥(GinibrePoincare.ginibreFullSymmetricValues n)),
      Membership.mem (α :=
          ↥(GinibrePoincare.ginibreSymmetricL2 n) × ↥(GinibrePoincare.ginibreSymmetricL2 n))
          (GinibrePoincare.ginibreFullGenerator n hn).graph
          (((GinibrePoincare.ginibreFullSymmetricOfReal n :
               ↥(GinibrePoincare.ginibreFullSymmetricValues n) →
                ↥(GinibrePoincare.ginibreSymmetricL2 n))
              u,
             (GinibrePoincare.ginibreFullSymmetricOfReal n :
               ↥(GinibrePoincare.ginibreFullSymmetricValues n) →
                ↥(GinibrePoincare.ginibreSymmetricL2 n))
              v) :
            ↥(GinibrePoincare.ginibreSymmetricL2 n) ×
             ↥(GinibrePoincare.ginibreSymmetricL2 n)) →
        ∃ (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
          GinibrePoincare.GinibreGeneratorDeficits hn u v g :=
  _root_.GinibrePoincare.fullTheoremOneNine_named

public theorem problem_fullMainAnalyticProof :
    GinibrePoincare.SmoothGinibrePoincareStatement :=
  _root_.GinibrePoincare.fullMainAnalyticProof

public theorem problem_spectral_ginibre_symmetric_weak_poincare :
    ∀ {n : ℕ} (hn : 0 < n) (u : ↥(GinibrePoincare.GinibreFullValueL2 n))
      (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
      GinibrePoincare.IsGinibreDistributionalGradient n u g →
        GinibrePoincare.IsGinibreSymmetricWeakPair (u, g) →
          GinibrePoincare.ginibreL2Variance n hn u ≤
            GinibrePoincare.ginibreWeakEnergy n g / 2 :=
  _root_.GinibrePoincare.spectral_ginibre_symmetric_weak_poincare

public theorem problem_slater_ginibre_symmetric_weak_poincare :
    ∀ {n : ℕ} (hn : 0 < n) (u : ↥(GinibrePoincare.GinibreFullValueL2 n))
      (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
      GinibrePoincare.IsGinibreDistributionalGradient n u g →
        GinibrePoincare.IsGinibreSymmetricWeakPair (u, g) →
          GinibrePoincare.ginibreL2Variance n hn u ≤
            GinibrePoincare.ginibreWeakEnergy n g / 2 :=
  _root_.GinibrePoincare.slater_ginibre_symmetric_weak_poincare

public theorem problem_fullTheoremOneTenSchwartz :
    ∀ {n : ℕ} (hn : 0 < n) (u v : ↥(GinibrePoincare.ginibreFullSymmetricValues n)),
      Membership.mem (α :=
          ↥(GinibrePoincare.ginibreSymmetricL2 n) × ↥(GinibrePoincare.ginibreSymmetricL2 n))
          (GinibrePoincare.ginibreFullGenerator n hn).graph
          (((GinibrePoincare.ginibreFullSymmetricOfReal n :
               ↥(GinibrePoincare.ginibreFullSymmetricValues n) →
                ↥(GinibrePoincare.ginibreSymmetricL2 n))
              u,
             (GinibrePoincare.ginibreFullSymmetricOfReal n :
               ↥(GinibrePoincare.ginibreFullSymmetricValues n) →
                ↥(GinibrePoincare.ginibreSymmetricL2 n))
              v) :
            ↥(GinibrePoincare.ginibreSymmetricL2 n) ×
             ↥(GinibrePoincare.ginibreSymmetricL2 n)) →
        ∃ (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
          GinibrePoincare.IsGinibreDistributionalGradient n
             (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) g ∧
            GinibrePoincare.IsGinibreSymmetricWeakPair
              ((↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)), g) ∧
             (∀ (j : Fin n),
               GinibrePoincare.IsGaussianSchwartzDbar n
                (GinibrePoincare.ginibreDifferentialDeficitVector n hn
                 (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)))
                (GinibrePoincare.ginibreDifferentialFirstDerivative n hn g j) j) ∧
              (∀ (j k : Fin n),
                GinibrePoincare.IsGaussianSchwartzDbar n
                 (GinibrePoincare.ginibreDifferentialFirstDerivative n hn g j)
                 (GinibrePoincare.ginibreDifferentialSecondDerivative n hn g j k) k) ∧
               GinibrePoincare.ginibreWeakEnergy n g -
                  2 *
                   GinibrePoincare.ginibreL2Variance n hn
                    (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) =
                 2 *
                   ‖GinibrePoincare.ginibreFullHolomorphicRemainder n hn
                      (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^
                    2 +
                  4 / (↑n : ℝ) *
                   GinibrePoincare.ginibreDifferentialSecondEnergy n hn g ∧
                ‖(↑v : ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^ 2 -
                   2 * GinibrePoincare.ginibreWeakEnergy n g =
                  ‖(↑v : ↥(GinibrePoincare.GinibreFullValueL2 n)) +
                       HSMul.hSMul (β := ↥(GinibrePoincare.GinibreFullValueL2 n))
                        (2 : ℝ)
                        ((GinibrePoincare.ginibreFullCenter n hn :
                           ↥(GinibrePoincare.GinibreFullValueL2 n) →
                            ↥(GinibrePoincare.GinibreFullValueL2 n))
                          (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) :
                         ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^
                     2 +
                    4 *
                     ‖GinibrePoincare.ginibreFullHolomorphicRemainder n hn
                        (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^
                      2 +
                   8 / (↑n : ℝ) *
                    GinibrePoincare.ginibreDifferentialSecondEnergy n hn g ∧
                 (GinibrePoincare.ginibreWeakEnergy n g =
                   2 *
                    GinibrePoincare.ginibreL2Variance n hn
                     (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) ↔
                  ∃ (a : ℝ) (c : ℂ),
                   (↑(↑(↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) :
                       GinibrePoincare.Configuration
                         n →ₘ[GinibrePoincare.ginibreMeasure n]
                        ℝ) :
                     GinibrePoincare.Configuration n →
                      ℝ) =ᵐ[GinibrePoincare.ginibreMeasure n]
                    fun (z : GinibrePoincare.Configuration n) ↦
                    a + 2 * (c * GinibrePoincare.coordinateSum z).re) :=
  _root_.GinibrePoincare.fullTheoremOneTenSchwartz

public theorem problem_bochnerKodairaTheoremOneTen :
    ∀ {n : ℕ} (hn : 0 < n) (u v : ↥(GinibrePoincare.ginibreFullSymmetricValues n)),
      Membership.mem (α :=
          ↥(GinibrePoincare.ginibreSymmetricL2 n) × ↥(GinibrePoincare.ginibreSymmetricL2 n))
          (GinibrePoincare.ginibreFullGenerator n hn).graph
          (((GinibrePoincare.ginibreFullSymmetricOfReal n :
               ↥(GinibrePoincare.ginibreFullSymmetricValues n) →
                ↥(GinibrePoincare.ginibreSymmetricL2 n))
              u,
             (GinibrePoincare.ginibreFullSymmetricOfReal n :
               ↥(GinibrePoincare.ginibreFullSymmetricValues n) →
                ↥(GinibrePoincare.ginibreSymmetricL2 n))
              v) :
            ↥(GinibrePoincare.ginibreSymmetricL2 n) ×
             ↥(GinibrePoincare.ginibreSymmetricL2 n)) →
        ∃ (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
          GinibrePoincare.IsGinibreDistributionalGradient n
             (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) g ∧
            GinibrePoincare.IsGinibreSymmetricWeakPair
              ((↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)), g) ∧
             (∀ (j : Fin n),
               GinibrePoincare.IsGaussianSchwartzDbar n
                (GinibrePoincare.ginibreDifferentialDeficitVector n hn
                 (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)))
                (GinibrePoincare.ginibreDifferentialFirstDerivative n hn g j) j) ∧
              (∀ (j k : Fin n),
                GinibrePoincare.IsGaussianSchwartzDbar n
                 (GinibrePoincare.ginibreDifferentialFirstDerivative n hn g j)
                 (GinibrePoincare.ginibreDifferentialSecondDerivative n hn g j k) k) ∧
               GinibrePoincare.ginibreWeakEnergy n g -
                  2 *
                   GinibrePoincare.ginibreL2Variance n hn
                    (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) =
                 2 *
                   ‖GinibrePoincare.ginibreFullHolomorphicRemainder n hn
                      (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^
                    2 +
                  4 / (↑n : ℝ) *
                   GinibrePoincare.ginibreDifferentialSecondEnergy n hn g ∧
                ‖(↑v : ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^ 2 -
                  2 * GinibrePoincare.ginibreWeakEnergy n g =
                 ‖(↑v : ↥(GinibrePoincare.GinibreFullValueL2 n)) +
                      HSMul.hSMul (β := ↥(GinibrePoincare.GinibreFullValueL2 n)) (2 : ℝ)
                       ((GinibrePoincare.ginibreFullCenter n hn :
                          ↥(GinibrePoincare.GinibreFullValueL2 n) →
                           ↥(GinibrePoincare.GinibreFullValueL2 n))
                         (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) :
                        ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^
                    2 +
                   4 *
                    ‖GinibrePoincare.ginibreFullHolomorphicRemainder n hn
                       (↑u : ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^
                     2 +
                  8 / (↑n : ℝ) *
                   GinibrePoincare.ginibreDifferentialSecondEnergy n hn g :=
  _root_.GinibrePoincare.bochnerKodairaTheoremOneTen

public theorem problem_radialObservable_ginibre_gamma :
    ∀ (n : ℕ),
      2 ≤ n →
        MeasureTheory.Measure.map (GinibrePoincare.radialObservable n)
            (GinibrePoincare.ginibreMeasure n) =
          ProbabilityTheory.gammaMeasure (((↑n : ℝ) - 1) * ((↑n : ℝ) + 2) / 2) 1 :=
  _root_.GinibrePoincare.radialObservable_ginibre_gamma

public theorem problem_polynomialEigenfunction_eigenvalue_equation_atSpeed :
    ∀ (n : ℕ),
      2 ≤ n →
        ∀ (α : ℝ) (a b m : ℕ) (z : GinibrePoincare.Configuration n),
          GinibrePoincare.CollisionFree z →
            -GinibrePoincare.complexGinibrePregeneratorAtSpeed n α
               (GinibrePoincare.polynomialEigenfunction n
                { a := a, b := b, m := m :
                 GinibrePoincare.PolynomialEigenfunctionData n })
               z =
             (↑(GinibrePoincare.eigenvalueAtSpeed n α a b m) : ℂ) *
              GinibrePoincare.polynomialEigenfunction n
               { a := a, b := b, m := m : GinibrePoincare.PolynomialEigenfunctionData n }
               z :=
  _root_.GinibrePoincare.polynomialEigenfunction_eigenvalue_equation_atSpeed

public theorem problem_ginibreFullGeneratorAtSpeed_all_positive_n_spectrum_containment :
    ∀ (n : ℕ) (hn : 0 < n) (alpha : ℝ),
      0 < alpha →
        {zeta : ℂ | ∃ (k : ℕ), zeta = (↑(-2 * (alpha / (↑n : ℝ)) * (↑k : ℝ)) : ℂ)} ⊆
          GinibrePoincare.graphOperatorSpectrum
            (GinibrePoincare.ginibreFullGeneratorAtSpeed n hn alpha) :=
  _root_.GinibrePoincare.ginibreFullGeneratorAtSpeed_all_positive_n_spectrum_containment

public theorem problem_polynomialSector_incomplete :
    ∀ (n : ℕ) (hn : 2 ≤ n),
      GinibrePoincare.ginibreCenteredQuadraticL2 n hn ≠ 0 ∧
        (∀ (σ : Fin n ≃ Fin n) (z : Fin n → ℂ),
            GinibrePoincare.ginibreCenteredQuadratic n (z ∘ (⇑σ : Fin n → Fin n)) =
             GinibrePoincare.ginibreCenteredQuadratic n z) ∧
          GinibrePoincare.ginibreCenteredQuadraticL2 n hn ∈
             (GinibrePoincare.closedPolynomialSector n hn)ᗮ ∧
            GinibrePoincare.closedPolynomialSector n hn ≠ ⊤ :=
  _root_.GinibrePoincare.polynomialSector_incomplete

public theorem problem_ginibre_pointwise_bakry_emery_curvature_unbounded_below :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ (B : ℝ),
          ∃ (z : GinibrePoincare.Configuration n),
            GinibrePoincare.CollisionFree z ∧
             ∃ (j : Fin n),
              GinibrePoincare.configurationNormSq
                 (GinibrePoincare.imaginaryCoordinateDirection j) =
                1 ∧
               1 / (↑n : ℝ) *
                 GinibrePoincare.secondDirectionalDerivative
                  (GinibrePoincare.ginibreHamiltonian n)
                  (GinibrePoincare.imaginaryCoordinateDirection j) z <
                B :=
  _root_.GinibrePoincare.ginibre_pointwise_bakry_emery_curvature_unbounded_below

public theorem problem_ginibre_pointwise_mean_curvature :
    ∀ {n : ℕ},
      0 < n →
        ∀ (z : GinibrePoincare.Configuration n),
          GinibrePoincare.CollisionFree z →
            GinibrePoincare.configurationLaplacian (GinibrePoincare.ginibreHamiltonian n)
               z /
              ((↑n : ℝ) * (2 * (↑n : ℝ))) =
             2 :=
  _root_.GinibrePoincare.ginibre_pointwise_mean_curvature

public theorem problem_radial_sobolev_lsi :
    ∀ (n : ℕ),
      0 < n →
        ∀ p ∈ GinibrePoincare.radialSobolevClosure n,
          MeasureTheory.Integrable (ε := ℝ)
             (fun (z : GinibrePoincare.Configuration n) ↦
              (↑(↑p.1 :
                    GinibrePoincare.Configuration
                      n →ₘ[GinibrePoincare.ginibreMeasure n]
                     ℝ) :
                  GinibrePoincare.Configuration n → ℝ)
                 z ^
                2 *
               Real.log
                ((↑(↑p.1 :
                     GinibrePoincare.Configuration
                       n →ₘ[GinibrePoincare.ginibreMeasure n]
                      ℝ) :
                   GinibrePoincare.Configuration n → ℝ)
                  z ^
                 2))
             (GinibrePoincare.ginibreMeasure n) ∧
            GinibrePoincare.squareEntropy (GinibrePoincare.ginibreMeasure n)
              (↑(↑p.1 :
                 GinibrePoincare.Configuration n →ₘ[GinibrePoincare.ginibreMeasure n]
                  ℝ) :
               GinibrePoincare.Configuration n → ℝ) ≤
             1 / (↑n : ℝ) * ‖p.2‖ ^ 2 :=
  _root_.GinibrePoincare.radial_sobolev_lsi

public theorem problem_gaussianSchwartzDbar_entire_gap :
    ∀ {n : ℕ} (hn : 0 < n)
      (u : ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n)))
      (D : Fin n → ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n))),
      (∀ (j : Fin n), GinibrePoincare.IsGaussianSchwartzDbar n u (D j) j) →
        ‖HSub.hSub (β := ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n)))
              u
              (((↑(GinibrePoincare.gaussianEntireClosedSpace n hn) :
                   Submodule ℂ
                    ↥(MeasureTheory.Lp ℂ 2
                      (GinibrePoincare.complexGaussianMeasure
                       n))).starProjection :
                 ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n)) →
                  ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n)))
                u :
               ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n)))‖ ^
            2 ≤
          1 / (↑n : ℝ) * ∑ j : Fin n, ‖D j‖ ^ 2 :=
  _root_.GinibrePoincare.gaussianSchwartzDbar_entire_gap

public theorem problem_gaussianVolumeClosedForm_canonicalSolvability :
    ∀ {n : ℕ},
      0 < n →
        ∀ (D : Fin n → ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n))),
          GinibrePoincare.IsGaussianVolumeClosedForm n D →
            ∃ (u : ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n))),
             (∀ (j : Fin n), GinibrePoincare.IsGaussianSchwartzDbar n u (D j) j) ∧
              ‖u‖ ^ 2 ≤ 1 / (↑n : ℝ) * ∑ j : Fin n, ‖D j‖ ^ 2 ∧
               ∀
                (v :
                 ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.complexGaussianMeasure n))),
                (∀ (j : Fin n), GinibrePoincare.IsGaussianSchwartzDbar n v (D j) j) →
                 ‖u‖ ≤ ‖v‖ ∧ (‖u‖ = ‖v‖ ↔ u = v) :=
  _root_.GinibrePoincare.gaussianVolumeClosedForm_canonicalSolvability

public theorem problem_entire_alternating_vandermonde_factorization :
    ∀ {n : ℕ},
      0 < n →
        ∀ (f : GinibrePoincare.Configuration n → ℂ),
          Differentiable ℂ f →
            GinibrePoincare.IsAlternating f →
             ∃ (g : GinibrePoincare.Configuration n → ℂ),
              Differentiable ℂ g ∧
               GinibrePoincare.IsSymmetric g ∧
                ∀ (z : GinibrePoincare.Configuration n),
                 f z = GinibrePoincare.vandermonde z * g z :=
  _root_.GinibrePoincare.entire_alternating_vandermonde_factorization

public theorem problem_ginibreDivisibleEntire_real_centered_geometry :
    ∀ (n : ℕ) (hn : 0 < n) (f : ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n))),
      Star.star f = f →
        ((↑(GinibrePoincare.ginibreConstantClosedSubspace n hn) :
                Submodule ℂ
                 ↥(MeasureTheory.Lp ℂ 2
                   (GinibrePoincare.ginibreMeasure n))).starProjection :
              ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n)) →
               ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n)))
             f =
            0 →
          have h : ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n)) :=
            ((↑(GinibrePoincare.ginibreDivisibleEntireClosedSpace n hn) :
                Submodule ℂ
                 ↥(MeasureTheory.Lp ℂ 2
                   (GinibrePoincare.ginibreMeasure n))).starProjection :
              ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n)) →
               ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n)))
             f;
          have r := f - h - Star.star h;
          Inner.inner ℂ h (Star.star h) = 0 ∧
            Inner.inner ℂ h r = 0 ∧
             Inner.inner ℂ (Star.star h) r = 0 ∧
              ‖f‖ ^ 2 = 2 * ‖h‖ ^ 2 + ‖r‖ ^ 2 ∧
               Metric.infDist f
                   (↑(GinibrePoincare.ginibreDivisibleEntireClosedSpace n hn) :
                    Set
                     ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n))) ^
                  2 =
                 ‖f‖ ^ 2 / 2 + ‖r‖ ^ 2 / 2 ∧
                ‖f‖ ^ 2 / 2 ≤
                 Metric.infDist f
                   (↑(GinibrePoincare.ginibreDivisibleEntireClosedSpace n hn) :
                    Set
                     ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n))) ^
                  2 :=
  _root_.GinibrePoincare.ginibreDivisibleEntire_real_centered_geometry

public theorem problem_ginibreComplexSmoothCore_closure_equivalence :
    ∀ (n : ℕ),
      0 < n →
        closure (GinibrePoincare.ginibreGlobalComplexSmoothPairs n) =
          closure (GinibrePoincare.ginibreInteriorComplexSmoothPairs n) :=
  _root_.GinibrePoincare.ginibreComplexSmoothCore_closure_equivalence

public theorem problem_ginibreCollisionSet_capacity_zero :
    ∀ {n : ℕ},
      0 < n → GinibrePoincare.ginibreCapacity n (GinibrePoincare.collisionSet n) = 0 :=
  _root_.GinibrePoincare.ginibreCollisionSet_capacity_zero

public theorem problem_correspondenceMatrix_theorem_1_13 :
    ∀ {n : ℕ},
      0 < n →
        ∀ (F : GinibrePoincare.Configuration n → ℝ),
          ContDiff ℝ 1 F →
            (∀ (e : Fin n ≃ Fin n) (z : Fin n → ℂ), F (z ∘ (⇑e : Fin n → Fin n)) = F z) →
             GinibrePoincare.MatrixGaussianH1Function n
               (GinibrePoincare.matrixSymmetricLift n F) →
              MeasureTheory.Integrable (GinibrePoincare.matrixSpectralOverlapEnergy n F)
                (GinibrePoincare.matrixGaussianMeasure n) ∧
               MeasureTheory.Integrable (ε := ℝ)
                 (fun (z : GinibrePoincare.Configuration n) ↦
                  F z ^ 2 * Real.log (F z ^ 2))
                 (GinibrePoincare.ginibreMeasure n) ∧
                GinibrePoincare.smoothGinibreVariance n F ≤
                  2 / (↑n : ℝ) *
                   ∫ (A : Matrix (Fin n) (Fin n) ℂ),
                    GinibrePoincare.matrixSpectralOverlapEnergy n F
                     A ∂GinibrePoincare.matrixGaussianMeasure n ∧
                 GinibrePoincare.squareEntropy (GinibrePoincare.ginibreMeasure n) F ≤
                  4 / (↑n : ℝ) *
                   ∫ (A : Matrix (Fin n) (Fin n) ℂ),
                    GinibrePoincare.matrixSpectralOverlapEnergy n F
                     A ∂GinibrePoincare.matrixGaussianMeasure n :=
  _root_.GinibrePoincare.correspondenceMatrix_theorem_1_13

public theorem problem_fullMatrixLift_functional_inequalities :
    ∀ {n : ℕ},
      0 < n →
        ∀ (F : GinibrePoincare.Configuration n → ℝ),
          ContDiff ℝ 1 F →
            (∀ (σ : Fin n ≃ Fin n) (z : Fin n → ℂ), F (z ∘ (⇑σ : Fin n → Fin n)) = F z) →
             MeasureTheory.MemLp F 2 (GinibrePoincare.ginibreMeasure n) →
              MeasureTheory.Integrable (GinibrePoincare.matrixSpectralOverlapEnergy n F)
                (GinibrePoincare.matrixGaussianMeasure n) →
               MeasureTheory.Integrable (ε := ℝ)
                 (fun (z : GinibrePoincare.Configuration n) ↦
                  F z ^ 2 * Real.log (F z ^ 2))
                 (GinibrePoincare.ginibreMeasure n) ∧
                GinibrePoincare.smoothGinibreVariance n F ≤
                  2 / (↑n : ℝ) *
                   ∫ (A : Matrix (Fin n) (Fin n) ℂ),
                    GinibrePoincare.matrixSpectralOverlapEnergy n F
                     A ∂GinibrePoincare.matrixGaussianMeasure n ∧
                 GinibrePoincare.squareEntropy (GinibrePoincare.ginibreMeasure n) F ≤
                  4 / (↑n : ℝ) *
                   ∫ (A : Matrix (Fin n) (Fin n) ℂ),
                    GinibrePoincare.matrixSpectralOverlapEnergy n F
                     A ∂GinibrePoincare.matrixGaussianMeasure n :=
  _root_.GinibrePoincare.fullMatrixLift_functional_inequalities

public theorem problem_matrixSpectralLift_finite_overlap_gaussian_poincare :
    ∀ {n : ℕ},
      0 < n →
        ∀ (F : (Fin n → ℂ) → ℝ),
          Differentiable ℝ F →
            (∀ (p : Fin n ≃ Fin n) (z : Fin n → ℂ), F (z ∘ (⇑p : Fin n → Fin n)) = F z) →
             MeasureTheory.MemLp F 2 (GinibrePoincare.ginibreMeasure n) →
              MeasureTheory.Integrable (GinibrePoincare.matrixSpectralOverlapEnergy n F)
                (GinibrePoincare.matrixGaussianMeasure n) →
               GinibrePoincare.smoothGinibreVariance n F ≤
                2 / (↑n : ℝ) *
                 ∫ (A : Matrix (Fin n) (Fin n) ℂ),
                  GinibrePoincare.matrixSpectralOverlapEnergy n F
                   A ∂GinibrePoincare.matrixGaussianMeasure n :=
  _root_.GinibrePoincare.matrixSpectralLift_finite_overlap_gaussian_poincare

public theorem problem_matrixGaussian_poincare_compactC1 :
    ∀ (n : ℕ),
      0 < n →
        ∀ (F : GinibrePoincare.MatrixRealSpace n → ℝ),
          ContDiff ℝ 1 F →
            HasCompactSupport F →
             ∫ (A : Matrix (Fin n) (Fin n) ℂ),
                F A ^ 2 ∂GinibrePoincare.matrixGaussianMeasure n -
               HPow.hPow (α := ℝ)
                (∫ (A : Matrix (Fin n) (Fin n) ℂ),
                 F A ∂GinibrePoincare.matrixGaussianMeasure n)
                2 ≤
              1 / (2 * (↑n : ℝ)) *
               ∫ (A : Matrix (Fin n) (Fin n) ℂ),
                GinibrePoincare.matrixRealGradientEnergy n F
                 A ∂GinibrePoincare.matrixGaussianMeasure n :=
  _root_.GinibrePoincare.matrixGaussian_poincare_compactC1

public theorem problem_ginibreTwoRadius_equilibrium_gamma_product :
    ∀ (n : ℕ),
      2 ≤ n →
        MeasureTheory.Measure.map
            (fun (z : GinibrePoincare.Configuration n) ↦
             (GinibrePoincare.ginibreCenterSquared n z, GinibrePoincare.pairwiseRadius z))
            (GinibrePoincare.ginibreMeasure n) =
          (ProbabilityTheory.gammaMeasure 1 1).prod
            (ProbabilityTheory.gammaMeasure (↑(GinibrePoincare.recenteredGammaShape n) : ℝ)
             1) :=
  _root_.GinibrePoincare.ginibreTwoRadius_equilibrium_gamma_product

public theorem problem_ginibre_nonsymmetric_poincare_constant_lower_bound :
    ∀ (n : ℕ),
      2 ≤ n →
        ∀ (C : ℝ),
          (∀ (f : GinibrePoincare.Configuration n → ℝ),
             ContDiff ℝ ⊤ f →
              MeasureTheory.Integrable f (GinibrePoincare.ginibreMeasure n) →
               MeasureTheory.Integrable (ε := ℝ)
                 (fun (z : GinibrePoincare.Configuration n) ↦ f z ^ 2)
                 (GinibrePoincare.ginibreMeasure n) →
                MeasureTheory.Integrable (GinibrePoincare.realGradientNormSq f)
                  (GinibrePoincare.ginibreMeasure n) →
                 GinibrePoincare.smoothGinibreVariance n f ≤
                  C * GinibrePoincare.smoothGinibreEnergy n f) →
            ((↑n : ℝ) + 1) / 4 ≤ C :=
  _root_.GinibrePoincare.ginibre_nonsymmetric_poincare_constant_lower_bound

public theorem problem_ginibreSquaredNormL2_not_holomorphic :
    ∀ (n : ℕ) (hn : 0 < n),
      GinibrePoincare.ginibreSquaredNormL2 n hn ∉
        GinibrePoincare.ginibreHolomorphicAmbientClosedSpan n hn :=
  _root_.GinibrePoincare.ginibreSquaredNormL2_not_holomorphic

public theorem problem_ginibreBrownian_equilibrium_original_whole_future_stationary.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {n : ℕ},
      0 < n →
        ∀ (α : NNReal) (B : Fin n × Fin 2 → NNReal → Ω → ℝ) (P : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure P] [P.IsComplete],
          (∀ (i : Fin n × Fin 2), ProbabilityTheory.IsBrownianReal (B i) P) →
            ProbabilityTheory.iIndepFun (β := fun (_i : Fin n × Fin 2) ↦ NNReal → ℝ)
              (fun (i : Fin n × Fin 2) (ω : Ω) (t : NNReal) ↦ B i t ω) P →
             ∀ (s : NNReal),
              Eq (α := MeasureTheory.Measure (NNReal → GinibrePoincare.Configuration n))
               (MeasureTheory.Measure.map
                (fun (p : GinibrePoincare.Configuration n × Ω) (t : NNReal) ↦
                 GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ) p.1 B (s + t)
                  p.2)
                ((GinibrePoincare.ginibreMeasure n).prod P))
               (MeasureTheory.Measure.map
                (fun (p : GinibrePoincare.Configuration n × Ω) (t : NNReal) ↦
                 GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ) p.1 B t p.2)
                ((GinibrePoincare.ginibreMeasure n).prod P)) :=
  _root_.GinibrePoincare.ginibreBrownian_equilibrium_original_whole_future_stationary

public theorem problem_ginibreOriginalStochasticL2Resolvent_eq_analytic.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) (α : NNReal),
      0 < (↑α : ℝ) →
        ∀ (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
          [P.IsComplete] (B : Fin n × Fin 2 → NNReal → Ω → ℝ)
          (hB : ∀ (i : Fin n × Fin 2), ProbabilityTheory.IsBrownianReal (B i) P)
          (hiB :
            ProbabilityTheory.iIndepFun (β := fun (_i : Fin n × Fin 2) ↦ NNReal → ℝ)
             (fun (i : Fin n × Fin 2) (x : Ω) (t : NNReal) ↦ B i t x) P)
          (f : ↥(GinibrePoincare.ginibreFullSymmetricValues n)),
          GinibrePoincare.ginibreOriginalStochasticL2Resolvent hn α P B hB hiB
             ((↑α : ℝ) / (↑n : ℝ)) (↑f : ↥(GinibrePoincare.GinibreFullValueL2 n)) =
            (↑((GinibrePoincare.ginibreFullSymmetricResolvent n hn :
                ↥(GinibrePoincare.ginibreFullSymmetricValues n) →
                 ↥(GinibrePoincare.ginibreFullSymmetricValues n))
               f) :
             ↥(GinibrePoincare.GinibreFullValueL2 n)) :=
  _root_.GinibrePoincare.ginibreOriginalStochasticL2Resolvent_eq_analytic

public theorem problem_ginibreBrownianMaximalProcess_global_original_solution.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {n : ℕ},
      0 < n →
        ∀ (α : NNReal) (z : GinibrePoincare.Configuration n),
          GinibrePoincare.CollisionFree z →
            ∀ (B : Fin n × Fin 2 → NNReal → Ω → ℝ) (P : MeasureTheory.Measure Ω)
             [MeasureTheory.IsProbabilityMeasure P] [P.IsComplete]
             (hB : ∀ (i : Fin n × Fin 2), ProbabilityTheory.IsBrownianReal (B i) P),
             ProbabilityTheory.iIndepFun (β := fun (_i : Fin n × Fin 2) ↦ NNReal → ℝ)
               (fun (i : Fin n × Fin 2) (ω : Ω) (t : NNReal) ↦ B i t ω) P →
              MeasureTheory.StronglyAdapted (β := fun (_i : NNReal) ↦
                GinibrePoincare.Configuration n)
                (GinibrePoincare.ginibreBrownianAugmentedFiltration B P
                 fun (i : Fin n × Fin 2) ↦ (hB i).toIsPreBrownianReal)
                (GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ) z B) ∧
               ∀ᵐ (ω : Ω) ∂P,
                (Continuous (Y := GinibrePoincare.Configuration n) fun (t : ℝ) ↦
                  GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ) z B
                   t.toNNReal ω) ∧
                 GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ) z B 0 ω = z ∧
                  (∀ (t : ℝ),
                    0 ≤ t →
                     GinibrePoincare.CollisionFree
                      (GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ) z
                       B t.toNNReal ω)) ∧
                   GinibrePoincare.IsGinibreDrivenPath n (↑α : ℝ)
                    (GinibrePoincare.ginibreConfigurationBrownianNoise n B (↑α : ℝ)
                     ω)
                    fun (t : ℝ) ↦
                    GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ) z B
                     t.toNNReal ω :=
  _root_.GinibrePoincare.ginibreBrownianMaximalProcess_global_original_solution

public theorem problem_ginibreBrownian_full_two_radius_independent_CIR_realization.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {n : ℕ},
      2 ≤ n →
        ∀ (α : NNReal) (z : GinibrePoincare.Configuration n),
          GinibrePoincare.CollisionFree z →
            ∀ (B : Fin n × Fin 2 → NNReal → Ω → ℝ) (P : MeasureTheory.Measure Ω)
             [MeasureTheory.IsProbabilityMeasure P] [P.IsComplete]
             (hB : ∀ (i : Fin n × Fin 2), ProbabilityTheory.IsBrownianReal (B i) P),
             ProbabilityTheory.iIndepFun (β := fun (_i : Fin n × Fin 2) ↦ NNReal → ℝ)
               (fun (i : Fin n × Fin 2) (ω : Ω) (t : NNReal) ↦ B i t ω) P →
              have F :=
               GinibrePoincare.ginibreBrownianAugmentedFiltration B P
                fun (i : Fin n × Fin 2) ↦ (hB i).toIsPreBrownianReal;
              ∃ (βS : NNReal → Ω → ℝ) (βR : NNReal → Ω → ℝ),
               ProbabilityTheory.IsBrownianReal βS P ∧
                ProbabilityTheory.IsBrownianReal βR P ∧
                 ProbabilityTheory.IndepFun (β := NNReal → ℝ) (γ := NNReal → ℝ)
                   (fun (ω : Ω) (t : NNReal) ↦ βS t ω)
                   (fun (ω : Ω) (t : NNReal) ↦ βR t ω) P ∧
                  ∀ (R : ℝ),
                   GinibrePoincare.ginibreHamiltonian n z ≤ R →
                    ∀ (T : NNReal),
                     have X :=
                      GinibrePoincare.ginibreBrownianHamiltonianStoppedProcess n
                       (↑α : ℝ) z B R T;
                     have aS : NNReal → Ω → ℝ := fun (t : NNReal) (ω : Ω) ↦
                      √(8 * (↑α : ℝ) / (↑n : ℝ) *
                        GinibrePoincare.ginibreCenterSquared n (X t ω));
                     have aR : NNReal → Ω → ℝ := fun (t : NNReal) (ω : Ω) ↦
                      √(8 * (↑α : ℝ) / (↑n : ℝ) *
                        GinibrePoincare.pairwiseRadius (X t ω));
                     ∃ (JS : NNReal → Ω → ℝ) (JR : NNReal → Ω → ℝ),
                      MeasureTheory.Martingale JS F P ∧
                       MeasureTheory.Martingale JR F P ∧
                        (∀ (ω : Ω),
                          Continuous (Y := ℝ) fun (t : NNReal) ↦ JS t ω) ∧
                         (∀ (ω : Ω),
                           Continuous (Y := ℝ) fun (t : NNReal) ↦ JR t ω) ∧
                          (∀ t ≤ T,
                            Filter.Tendsto
                             (fun (k : ℕ) ↦
                              ∫ (ω : Ω),
                               (GinibrePoincare.brownianUniformLeftSum βS
                                  aS t (k + 1) ω -
                                 JS t ω) ^
                                2 ∂P)
                             Filter.atTop (nhds 0)) ∧
                           (∀ t ≤ T,
                             Filter.Tendsto
                              (fun (k : ℕ) ↦
                               ∫ (ω : Ω),
                                (GinibrePoincare.brownianUniformLeftSum
                                   βR aR t (k + 1) ω -
                                  JR t ω) ^
                                 2 ∂P)
                              Filter.atTop (nhds 0)) ∧
                            ∀ᵐ (ω : Ω) ∂P,
                             ∀
                              t ≤
                               GinibrePoincare.ginibreBrownianHamiltonianBoundedStop
                                n (↑α : ℝ) z B R T ω,
                              GinibrePoincare.ginibreCenterSquared n
                                  (X t ω) -
                                 GinibrePoincare.ginibreCenterSquared n
                                  z =
                                JS t ω +
                                 ∫ (s : ℝ) in 0..(↑t : ℝ),
                                  4 * (↑α : ℝ) / (↑n : ℝ) *
                                   (1 -
                                    GinibrePoincare.ginibreCenterSquared
                                     n (X s.toNNReal ω)) ∧
                               GinibrePoincare.pairwiseRadius (X t ω) -
                                 GinibrePoincare.pairwiseRadius z =
                                JR t ω +
                                 ∫ (s : ℝ) in 0..(↑t : ℝ),
                                  4 * (↑α : ℝ) / (↑n : ℝ) *
                                   ((↑(GinibrePoincare.recenteredGammaShape
                                       n) :
                                     ℝ) -
                                    GinibrePoincare.pairwiseRadius
                                     (X s.toNNReal ω)) :=
  _root_.GinibrePoincare.ginibreBrownian_full_two_radius_independent_CIR_realization

public theorem problem_ginibreBrownian_original_transition_eq_paper_ae.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) (α : NNReal)
      (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] [P.IsComplete]
      (B : Fin n × Fin 2 → NNReal → Ω → ℝ),
      (∀ (i : Fin n × Fin 2), ProbabilityTheory.IsBrownianReal (B i) P) →
        ProbabilityTheory.iIndepFun (β := fun (_i : Fin n × Fin 2) ↦ NNReal → ℝ)
            (fun (i : Fin n × Fin 2) (ω : Ω) (t : NNReal) ↦ B i t ω) P →
          ∀ (T : NNReal) (u : ↥(GinibrePoincare.ginibreFullSymmetricValues n))
            (v : GinibrePoincare.Configuration n → ℝ),
            (↑(↑(↑u : ↥(GinibrePoincare.GinibreFullValueL2 n)) :
                 GinibrePoincare.Configuration n →ₘ[GinibrePoincare.ginibreMeasure n]
                  ℝ) :
               GinibrePoincare.Configuration n → ℝ) =ᵐ[GinibrePoincare.ginibreMeasure n]
              v →
             Measurable v →
              ∀ (C : ℝ),
               (∀ (z : GinibrePoincare.Configuration n), ‖v z‖ ≤ C) →
                (fun (z : GinibrePoincare.Configuration n) ↦
                  ∫ (ω : Ω),
                   v
                    (GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ) z B T
                     ω) ∂P) =ᵐ[GinibrePoincare.ginibreMeasure n]
                 (↑(↑(↑((GinibrePoincare.ginibreFullRealPaperEvolution n hn α T :
                         ↥(GinibrePoincare.ginibreFullSymmetricValues n) →
                          ↥(GinibrePoincare.ginibreFullSymmetricValues n))
                        u) :
                      ↥(GinibrePoincare.GinibreFullValueL2 n)) :
                    GinibrePoincare.Configuration
                      n →ₘ[GinibrePoincare.ginibreMeasure n]
                     ℝ) :
                  GinibrePoincare.Configuration n → ℝ) :=
  _root_.GinibrePoincare.ginibreBrownian_original_transition_eq_paper_ae

public theorem problem_ginibreOriginalEquilibrium_two_radius_gamma_product.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {n : ℕ},
      2 ≤ n →
        ∀ (α : NNReal) (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
          [P.IsComplete] (B : Fin n × Fin 2 → NNReal → Ω → ℝ),
          (∀ (i : Fin n × Fin 2), ProbabilityTheory.IsBrownianReal (B i) P) →
            ProbabilityTheory.iIndepFun (β := fun (_i : Fin n × Fin 2) ↦ NNReal → ℝ)
              (fun (i : Fin n × Fin 2) (ω : Ω) (t : NNReal) ↦ B i t ω) P →
             ∀ (T : NNReal),
              MeasureTheory.Measure.map
                (fun
                  (x :
                   C((↑(Set.Icc 0 (↑T : ℝ)) : Type),
                    GinibrePoincare.Configuration n)) ↦
                 (GinibrePoincare.ginibreCenterSquared n
                   ((x :
                     (↑(Set.Icc 0 (↑T : ℝ)) : Type) →
                      GinibrePoincare.Configuration n)
                    ⟨(↑T : ℝ),
                     (⟨T.property (p := fun (r : ℝ) ↦ 0 ≤ r), le_rfl⟩ :
                      0 ≤ (↑T : ℝ) ∧ (↑T : ℝ) ≤ (↑T : ℝ))⟩),
                  GinibrePoincare.pairwiseRadius (n := n)
                   ((x :
                     (↑(Set.Icc 0 (↑T : ℝ)) : Type) →
                      GinibrePoincare.Configuration n)
                    ⟨(↑T : ℝ),
                     (⟨T.property (p := fun (r : ℝ) ↦ 0 ≤ r), le_rfl⟩ :
                      0 ≤ (↑T : ℝ) ∧ (↑T : ℝ) ≤ (↑T : ℝ))⟩)))
                (GinibrePoincare.ginibreOriginalEquilibriumPathLaw n (↑α : ℝ) T P B) =
               (ProbabilityTheory.gammaMeasure 1 1).prod
                (ProbabilityTheory.gammaMeasure
                 (↑(GinibrePoincare.recenteredGammaShape n) : ℝ) 1) :=
  _root_.GinibrePoincare.ginibreOriginalEquilibrium_two_radius_gamma_product

public theorem problem_fullNonQuadraticPotentialTheorem :
    ∀ (n : ℕ), 0 < n → GinibrePoincare.NonQuadraticPotentialTheorem n :=
  _root_.GinibrePoincare.fullNonQuadraticPotentialTheorem

public theorem problem_bakryEmeryConfigurationGibbs_square_lsi :
    ∀ (n : ℕ),
      0 < n →
        ∀ (W : GinibrePoincare.Configuration n → ℝ),
          ContDiff ℝ 2 W →
            ∀ (κ : ℝ),
             0 < κ →
              (ConvexOn ℝ (β := ℝ) Set.univ fun (x : EuclideanSpace ℝ (Fin n × Fin 2)) ↦
                W
                  (((GinibrePoincare.configurationEuclideanEquiv n).symm :
                    EuclideanSpace ℝ (Fin n × Fin 2) →
                     GinibrePoincare.Configuration n)
                   x) -
                 κ / 2 * ‖x‖ ^ 2) →
               ∀ (f : EuclideanSpace ℝ (Fin n × Fin 2) → ℝ),
                ContDiff ℝ 1 f →
                 HasCompactSupport f →
                  GinibrePoincare.squareEntropy
                    (GinibrePoincare.bakryEmeryNormalizedGibbs
                     MeasureTheory.MeasureSpace.volume
                     (W ∘
                      (⇑(GinibrePoincare.configurationEuclideanEquiv n).symm :
                       EuclideanSpace ℝ (Fin n × Fin 2) →
                        GinibrePoincare.Configuration n)))
                    f ≤
                   2 / κ *
                    @MeasureTheory.integral _ _ _ _
                     MeasureTheory.MeasureSpace.toMeasurableSpace
                     (GinibrePoincare.bakryEmeryNormalizedGibbs
                      MeasureTheory.MeasureSpace.volume
                      (W ∘
                       (⇑(GinibrePoincare.configurationEuclideanEquiv n).symm :
                        EuclideanSpace ℝ (Fin n × Fin 2) →
                         GinibrePoincare.Configuration n)))
                     fun (x : EuclideanSpace ℝ (Fin n × Fin 2)) ↦
                     ‖gradient f x‖ ^ 2 :=
  _root_.GinibrePoincare.bakryEmeryConfigurationGibbs_square_lsi

public theorem problem_fullTheoremOneNinePointwiseGamma :
    ∀ {n : ℕ} (hn : 0 < n) (f : GinibrePoincare.Configuration n → ℝ)
      (hf : GinibrePoincare.IsTheoremOneNineCore f),
      ∃ (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
        GinibrePoincare.IsGinibreDistributionalGradient n
            (GinibrePoincare.ginibreFullCoreValue hn f hf) g ∧
          GinibrePoincare.ginibreWeakEnergy n g -
              2 *
               GinibrePoincare.ginibreL2Variance n hn
                (GinibrePoincare.ginibreFullCoreValue hn f hf) =
             2 *
               ‖GinibrePoincare.ginibreFullHolomorphicRemainder n hn
                  (GinibrePoincare.ginibreFullCoreValue hn f hf)‖ ^
                2 +
              4 *
               GinibrePoincare.modeTail
                (GinibrePoincare.positiveHermiteModeMass hn
                 (GinibrePoincare.ginibreFullCenteredTransform n hn
                  (GinibrePoincare.ginibreFullCoreValue hn f hf))) ∧
            ∫ (z : GinibrePoincare.Configuration n),
               GinibrePoincare.ginibrePointwiseGammaTwo n f
                z ∂GinibrePoincare.ginibreMeasure n -
              2 * GinibrePoincare.ginibreWeakEnergy n g =
             ‖GinibrePoincare.ginibreFullCorePregenerator hn f hf +
                  HSMul.hSMul (β := ↥(GinibrePoincare.GinibreFullValueL2 n)) (2 : ℝ)
                   ((GinibrePoincare.ginibreFullCenter n hn :
                      ↥(GinibrePoincare.GinibreFullValueL2 n) →
                       ↥(GinibrePoincare.GinibreFullValueL2 n))
                     (GinibrePoincare.ginibreFullCoreValue hn f hf) :
                    ↥(GinibrePoincare.GinibreFullValueL2 n))‖ ^
                2 +
               4 *
                ‖GinibrePoincare.ginibreFullHolomorphicRemainder n hn
                   (GinibrePoincare.ginibreFullCoreValue hn f hf)‖ ^
                 2 +
              8 *
               GinibrePoincare.modeTail
                (GinibrePoincare.positiveHermiteModeMass hn
                 (GinibrePoincare.ginibreFullCenteredTransform n hn
                  (GinibrePoincare.ginibreFullCoreValue hn f hf))) :=
  _root_.GinibrePoincare.fullTheoremOneNinePointwiseGamma

public theorem problem_correspondence_poincare_iff_integrated_pointwise_curvature :
    ∀ {n : ℕ} (hn : 0 < n),
      (∀ (u : ↥(GinibrePoincare.GinibreFullValueL2 n))
          (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
          GinibrePoincare.IsGinibreDistributionalGradient n u g →
            GinibrePoincare.IsGinibreSymmetricWeakPair (u, g) →
             GinibrePoincare.ginibreL2Variance n hn u ≤
              GinibrePoincare.ginibreWeakEnergy n g / 2) ↔
        ∀ (f : GinibrePoincare.Configuration n → ℝ)
          (hf : GinibrePoincare.IsTheoremOneNineCore f),
          2 *
             GinibrePoincare.ginibreWeakEnergy n
              (GinibrePoincare.ginibreFullCoreGradient hn f hf) ≤
            ∫ (z : GinibrePoincare.Configuration n),
             GinibrePoincare.ginibrePointwiseGammaTwo n f
              z ∂GinibrePoincare.ginibreMeasure n :=
  _root_.GinibrePoincare.correspondence_poincare_iff_integrated_pointwise_curvature

public theorem problem_spectral_ginibre_full_generator_spectrum_support :
    ∀ (n : ℕ) (hn : 0 < n),
      GinibrePoincare.graphOperatorSpectrum (GinibrePoincare.ginibreFullGenerator n hn) ⊆
        {z : ℂ | z = 0 ∨ z.im = 0 ∧ z.re ≤ -2} :=
  _root_.GinibrePoincare.spectral_ginibre_full_generator_spectrum_support

public theorem problem_correspondence_ginibre_global_independent_CIR_equations.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {n : ℕ},
      2 ≤ n →
        ∀ (α : NNReal),
          0 < α →
            ∀ (z : GinibrePoincare.Configuration n),
             GinibrePoincare.CollisionFree z →
              ∀ (B : Fin n × Fin 2 → NNReal → Ω → ℝ) (P : MeasureTheory.Measure Ω)
               [MeasureTheory.IsProbabilityMeasure P] [P.IsComplete],
               (∀ (i : Fin n × Fin 2), ProbabilityTheory.IsBrownianReal (B i) P) →
                ProbabilityTheory.iIndepFun (β := fun (_i : Fin n × Fin 2) ↦ NNReal → ℝ)
                  (fun (i : Fin n × Fin 2) (ω : Ω) (t : NNReal) ↦ B i t ω) P →
                 ∃ (βS : NNReal → Ω → ℝ) (βR : NNReal → Ω → ℝ) (JS : NNReal → Ω → ℝ)
                  (JR : NNReal → Ω → ℝ),
                  ProbabilityTheory.IsBrownianReal βS P ∧
                   ProbabilityTheory.IsBrownianReal βR P ∧
                    ProbabilityTheory.IndepFun (β := NNReal → ℝ) (γ := NNReal → ℝ)
                      (fun (ω : Ω) (t : NNReal) ↦ βS t ω)
                      (fun (ω : Ω) (t : NNReal) ↦ βR t ω) P ∧
                     (∀ (t : NNReal),
                       MeasureTheory.TendstoInMeasure P
                        (fun (j : ℕ) ↦
                         GinibrePoincare.brownianUniformLeftSum βS
                          (fun (s : NNReal) (ω : Ω) ↦
                           √(8 * (↑α : ℝ) / (↑n : ℝ) *
                             GinibrePoincare.ginibreCenterSquared n
                              (GinibrePoincare.ginibreBrownianMaximalProcess
                               n (↑α : ℝ) z B s ω)))
                          t (j + 1))
                        Filter.atTop (JS t)) ∧
                      (∀ (t : NNReal),
                        MeasureTheory.TendstoInMeasure P
                         (fun (j : ℕ) ↦
                          GinibrePoincare.brownianUniformLeftSum βR
                           (fun (s : NNReal) (ω : Ω) ↦
                            √(8 * (↑α : ℝ) / (↑n : ℝ) *
                              GinibrePoincare.pairwiseRadius
                               (GinibrePoincare.ginibreBrownianMaximalProcess
                                n (↑α : ℝ) z B s ω)))
                           t (j + 1))
                         Filter.atTop (JR t)) ∧
                       (∀ (ω : Ω) (t : NNReal),
                         GinibrePoincare.ginibreCenterSquared n
                            (GinibrePoincare.ginibreBrownianMaximalProcess n
                             (↑α : ℝ) z B t ω) -
                           GinibrePoincare.ginibreCenterSquared n z =
                          JS t ω +
                           ∫ (s : ℝ) in 0..(↑t : ℝ),
                            4 * (↑α : ℝ) / (↑n : ℝ) *
                             (1 -
                              GinibrePoincare.ginibreCenterSquared n
                               (GinibrePoincare.ginibreBrownianMaximalProcess
                                n (↑α : ℝ) z B s.toNNReal ω))) ∧
                        ∀ (ω : Ω) (t : NNReal),
                         GinibrePoincare.pairwiseRadius
                            (GinibrePoincare.ginibreBrownianMaximalProcess n
                             (↑α : ℝ) z B t ω) -
                           GinibrePoincare.pairwiseRadius z =
                          JR t ω +
                           ∫ (s : ℝ) in 0..(↑t : ℝ),
                            4 * (↑α : ℝ) / (↑n : ℝ) *
                             ((↑(GinibrePoincare.recenteredGammaShape n) :
                               ℝ) -
                              GinibrePoincare.pairwiseRadius
                               (GinibrePoincare.ginibreBrownianMaximalProcess
                                n (↑α : ℝ) z B s.toNNReal ω)) :=
  _root_.GinibrePoincare.correspondence_ginibre_global_independent_CIR_equations

public theorem problem_correspondence_ginibre_continuous_strongMarkov.{u_1, u_2} :
    ∀ {Ω : Type u_1} {A : Type u_2} [_mAmbient : MeasurableSpace Ω]
      [MeasurableSpace A] {n : ℕ},
      0 < n →
        ∀ (α : NNReal)
          (z : { z : GinibrePoincare.Configuration n // GinibrePoincare.CollisionFree z })
          (B : Fin n × Fin 2 → NNReal → Ω → ℝ) (P : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure P] [P.IsComplete]
          (hB : ∀ (i : Fin n × Fin 2), ProbabilityTheory.IsBrownianReal (B i) P),
          ProbabilityTheory.iIndepFun (β := fun (_i : Fin n × Fin 2) ↦ NNReal → ℝ)
             (fun (i : Fin n × Fin 2) (ω : Ω) (t : NNReal) ↦ B i t ω) P →
            (∀ᵐ (ω : Ω) ∂P,
              Continuous (Y := GinibrePoincare.Configuration n) fun (t : NNReal) ↦
               GinibrePoincare.ginibreBrownianMaximalProcess n (↑α : ℝ)
                (↑z : GinibrePoincare.Configuration n) B t ω) ∧
             ∀ (τ : Ω → NNReal)
              (hτ :
               MeasureTheory.IsStoppingTime
                (GinibrePoincare.ginibreBrownianAugmentedFiltration B P
                 fun (i : Fin n × Fin 2) ↦ (hB i).toIsPreBrownianReal)
                fun (ω : Ω) ↦ (↑(τ ω) : WithTop NNReal))
              (t : NNReal) (Y : Ω → A),
              @Measurable _ _ hτ.measurableSpace _ Y →
               Eq.{u_2 + 1} (α :=
                MeasureTheory.Measure
                 (A ×
                  { z : GinibrePoincare.Configuration n //
                   GinibrePoincare.CollisionFree z }))
                (MeasureTheory.Measure.map
                 (fun (ω : Ω) ↦
                  (Y ω,
                   GinibrePoincare.ginibreBrownianStateProcess α z B (τ ω + t) ω))
                 P)
                (MeasureTheory.Measure.map
                 (fun
                   (p :
                    (A ×
                      { z : GinibrePoincare.Configuration n //
                       GinibrePoincare.CollisionFree z }) ×
                     GinibrePoincare.GinibreContinuousNoise n) ↦
                  (p.1.1,
                   GinibrePoincare.ginibreCanonicalStateValue (↑α : ℝ) t
                    (p.1.2, p.2)))
                 (MeasureTheory.Measure.prod
                  (MeasureTheory.Measure.map
                   (fun (ω : Ω) ↦
                    (Y ω,
                     GinibrePoincare.ginibreBrownianStateProcess α z B (τ ω) ω))
                   P)
                  (MeasureTheory.Measure.map
                   (GinibrePoincare.ginibreBrownianFullContinuousNoise n B (↑α : ℝ))
                   P))) :=
  _root_.GinibrePoincare.correspondence_ginibre_continuous_strongMarkov

public theorem problem_correspondenceOperatorEvolution_ergodic :
    ∀ {n : ℕ} (hn : 0 < n) (u : ↥(GinibrePoincare.GinibreFullComplexL2 n)),
      Filter.Tendsto
        (fun (t : NNReal) ↦
          (GinibrePoincare.correspondenceOperatorEvolution n hn t :
             ↥(GinibrePoincare.GinibreFullComplexL2 n) →
              ↥(GinibrePoincare.GinibreFullComplexL2 n))
            u)
        Filter.atTop
        (nhds
          (↑(GinibrePoincare.ginibreFullConstant n hn
              (∫ (z : GinibrePoincare.Configuration n),
               (↑(↑u :
                   GinibrePoincare.Configuration
                     n →ₘ[GinibrePoincare.ginibreMeasure n]
                    ℂ) :
                 GinibrePoincare.Configuration n → ℂ)
                z ∂GinibrePoincare.ginibreMeasure n)) :
            ↥(MeasureTheory.Lp ℂ 2 (GinibrePoincare.ginibreMeasure n)))) :=
  _root_.GinibrePoincare.correspondenceOperatorEvolution_ergodic

public theorem problem_correspondenceFriedrichsSquareRoot_domain_ordinary_H1 :
    ∀ (n : ℕ) (hn : 0 < n) (u : ↥(GinibrePoincare.GinibreFullComplexL2 n)),
      u ∈ (GinibrePoincare.correspondenceFriedrichsSquareRoot n hn).domain ↔
        (∃ (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
            GinibrePoincare.IsGinibreDistributionalGradient n
             ((GinibrePoincare.ginibreFullComplexRe n :
               ↥(GinibrePoincare.GinibreFullComplexL2 n) →
                ↥(GinibrePoincare.GinibreFullValueL2 n))
              u)
             g) ∧
          ∃ (g : ↥(GinibrePoincare.GinibreFullGradientL2 n)),
            GinibrePoincare.IsGinibreDistributionalGradient n
             ((GinibrePoincare.ginibreFullComplexIm n :
               ↥(GinibrePoincare.GinibreFullComplexL2 n) →
                ↥(GinibrePoincare.GinibreFullValueL2 n))
              u)
             g :=
  _root_.GinibrePoincare.correspondenceFriedrichsSquareRoot_domain_ordinary_H1

public theorem problem_correspondenceOperatorNumber_spectrum_iff :
    ∀ (n : ℕ) (hn : 0 < n) (z : ℂ),
      z ∈
          GinibrePoincare.graphOperatorSpectrum
            (GinibrePoincare.correspondenceOperatorNumber n hn) ↔
        ∃ (k : ℕ), z = (↑(n * k) : ℂ) :=
  _root_.GinibrePoincare.correspondenceOperatorNumber_spectrum_iff

public theorem problem_correspondenceBrascampLieb_weak_probability_variance.{u_1, u_2} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [BorelSpace E]
      [MeasureTheory.Measure.IsAddHaarMeasure.{u_1} (G := E)
          MeasureTheory.MeasureSpace.volume]
      {ι : Type u_2} [Fintype ι] [DecidableEq ι] (W u : E → ℝ)
      (G : E → ι → ℝ) (b : OrthonormalBasis ι ℝ E),
      ContDiff ℝ 2 W →
        @MeasureTheory.Integrable _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
            (GinibrePoincare.bakryEmeryGibbsWeight W) MeasureTheory.MeasureSpace.volume →
          (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
              MeasureTheory.MeasureSpace.volume fun (x : E) ↦
              GinibrePoincare.bakryEmeryGibbsWeight W x) =
             1 →
            (∀ (x : E),
              Matrix.PosDef.{u_2, 0} (n := ι)
               (GinibrePoincare.correspondenceBrascampLiebHessian W (⇑b : ι → E) x)) →
             MeasureTheory.MemLp (m0 := inst_3) u 2
               (GinibrePoincare.correspondenceBrascampLiebMeasure W) →
              (∀ (i : ι),
                GinibrePoincare.CorrespondenceBrascampLiebLocallyL2 fun (x : E) ↦
                 G x i) →
               GinibrePoincare.CorrespondenceBrascampLiebHasWeakGradient u G
                 (⇑b : ι → E) →
                @MeasureTheory.Integrable _ _ _ _ inst_3
                  (GinibrePoincare.correspondenceBrascampLiebWeakInverseEnergy W G
                   (⇑b : ι → E))
                  (GinibrePoincare.correspondenceBrascampLiebMeasure W) →
                 LE.le (α := ℝ)
                  (@MeasureTheory.integral _ _ _ _ inst_3
                   (GinibrePoincare.correspondenceBrascampLiebMeasure W)
                   fun (x : E) ↦
                   (u x -
                     @MeasureTheory.integral _ _ _ _ inst_3
                      (GinibrePoincare.correspondenceBrascampLiebMeasure W)
                      fun (y : E) ↦ u y) ^
                    2)
                  (@MeasureTheory.integral _ _ _ _ inst_3
                   (GinibrePoincare.correspondenceBrascampLiebMeasure W)
                   fun (x : E) ↦
                   GinibrePoincare.correspondenceBrascampLiebWeakInverseEnergy W G
                    (⇑b : ι → E) x) :=
  _root_.GinibrePoincare.correspondenceBrascampLieb_weak_probability_variance

public theorem problem_gueFull_C1_H1_inequalities :
    ∀ {n : ℕ},
      0 < n →
        ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
          ContDiff ℝ 1 f →
            (∀ (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
              f (GinibrePoincare.guePermute n σ x) = f x) →
             MeasureTheory.MemLp f 2 (GinibrePoincare.gueFullMeasure n) →
              MeasureTheory.MemLp (gradient f) 2 (GinibrePoincare.gueFullMeasure n) →
               MeasureTheory.Integrable (ε := ℝ)
                 (fun (x : EuclideanSpace ℝ (Fin n)) ↦ f x ^ 2 * Real.log (f x ^ 2))
                 (GinibrePoincare.gueFullMeasure n) ∧
                GinibrePoincare.squareEntropy (GinibrePoincare.gueFullMeasure n) f ≤
                  2 / (↑n : ℝ) *
                   ∫ (x : EuclideanSpace ℝ (Fin n)),
                    ‖gradient f x‖ ^ 2 ∂GinibrePoincare.gueFullMeasure n ∧
                 ∫ (x : EuclideanSpace ℝ (Fin n)),
                    f x ^ 2 ∂GinibrePoincare.gueFullMeasure n -
                   HPow.hPow (α := ℝ)
                    (∫ (x : EuclideanSpace ℝ (Fin n)),
                     f x ∂GinibrePoincare.gueFullMeasure n)
                    2 ≤
                  1 / (↑n : ℝ) *
                   ∫ (x : EuclideanSpace ℝ (Fin n)),
                    ‖gradient f x‖ ^ 2 ∂GinibrePoincare.gueFullMeasure n :=
  _root_.GinibrePoincare.gueFull_C1_H1_inequalities

public theorem problem_localDolbeault_locallyL2 :
    ∀ {n : ℕ}
    (Ω : Set (Configuration n)) (_hΩ : IsOpen Ω)
    (α : Fin n → Configuration n → ℂ)
    (_hα : ∀ j K, IsCompact K → K ⊆ Ω → MemLp (α j) 2 (volume.restrict K))
    (_hclosed : ∀ θ : Configuration n → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) θ →
      HasCompactSupport θ →
      tsupport θ ⊆ Ω → ∀ j k,
        (∫ y, dbarComponent θ k y*α j y) = ∫ y, dbarComponent θ j y*α k y)
    (x : Configuration n) (_hx : x ∈ Ω),
    ∃ U : Set (Configuration n), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∃ u : dolbeaultOrdinaryL2 n, ∀ θ : Configuration n → ℂ,
        ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ U → ∀ j,
          (∫ p, θ p*α j p) = -(∫ p, dbarComponent θ j p*u p) :=
  _root_.GinibrePoincare.localDolbeault_locallyL2

public theorem problem_positiveWeightEntire_tendstoLocallyUniformly.{u_1} :
    ∀ (n : ℕ) (w : GinibrePoincare.Configuration n → ℝ),
      Measurable w →
        (∀ (K : Set (GinibrePoincare.Configuration n)),
            IsCompact K → ∃ (c : ℝ), 0 < c ∧ ∀ z ∈ K, c ≤ w z) →
          ∀ {ι : Type u_1} {l : Filter ι}
            (U :
             ι →
              ↥(MeasureTheory.Lp ℂ 2
                (MeasureTheory.Measure.withDensity MeasureTheory.MeasureSpace.volume
                 fun (z : GinibrePoincare.Configuration n) ↦ ENNReal.ofReal (w z))))
            (u :
             ↥(MeasureTheory.Lp ℂ 2
               (MeasureTheory.Measure.withDensity MeasureTheory.MeasureSpace.volume
                fun (z : GinibrePoincare.Configuration n) ↦ ENNReal.ofReal (w z))))
            (F : ι → GinibrePoincare.Configuration n → ℂ)
            (f : GinibrePoincare.Configuration n → ℂ),
            (∀ (i : ι),
              Differentiable ℂ (F i) ∧
               F
                 i =ᵐ[MeasureTheory.Measure.withDensity
                 MeasureTheory.MeasureSpace.volume
                 fun (z : GinibrePoincare.Configuration n) ↦ ENNReal.ofReal (w z)]
                (↑(↑(U i) :
                   GinibrePoincare.Configuration
                     n →ₘ[MeasureTheory.MeasureSpace.volume.withDensity
                     fun (z : GinibrePoincare.Configuration n) ↦
                     ENNReal.ofReal (w z)]
                    ℂ) :
                 GinibrePoincare.Configuration n → ℂ)) →
             Differentiable ℂ f ∧
               f =ᵐ[MeasureTheory.Measure.withDensity MeasureTheory.MeasureSpace.volume
                 fun (z : GinibrePoincare.Configuration n) ↦ ENNReal.ofReal (w z)]
                (↑(↑u :
                   GinibrePoincare.Configuration
                     n →ₘ[MeasureTheory.MeasureSpace.volume.withDensity
                     fun (z : GinibrePoincare.Configuration n) ↦
                     ENNReal.ofReal (w z)]
                    ℂ) :
                 GinibrePoincare.Configuration n → ℂ) →
              Filter.Tendsto U l (nhds u) → TendstoLocallyUniformly F f l :=
  _root_.GinibrePoincare.positiveWeightEntire_tendstoLocallyUniformly

public theorem problem_gaussian_tensor_mixed_monomial_gramSchmidt :
    ∀ (n : ℕ) (hn : 0 < n) (i : GinibrePoincare.DegreeHermiteIndex n),
      InnerProductSpace.gramSchmidtNormed ℂ
          (fun (j : GinibrePoincare.DegreeHermiteIndex n) ↦
            GinibrePoincare.multivariateMixedMonomialL2 n hn j.val.1 j.val.2)
          i =
        GinibrePoincare.multivariateNormalizedL2 n hn i.val.1 i.val.2 :=
  _root_.GinibrePoincare.gaussian_tensor_mixed_monomial_gramSchmidt

public theorem problem_gaussianGapEqualitySpace_real_analytic_representative :
    ∀ {n : ℕ} (hn : 0 < n),
      ∀ u ∈ GinibrePoincare.gaussianGapEqualitySpace n hn,
        ∃ (f : GinibrePoincare.Configuration n → ℂ),
          (∀ (z : GinibrePoincare.Configuration n), AnalyticAt ℝ f z) ∧
            f =ᵐ[GinibrePoincare.complexGaussianMeasure n]
             (↑(↑u :
                GinibrePoincare.Configuration
                  n →ₘ[GinibrePoincare.complexGaussianMeasure n]
                 ℂ) :
              GinibrePoincare.Configuration n → ℂ) :=
  _root_.GinibrePoincare.gaussianGapEqualitySpace_real_analytic_representative

/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinSemigroup
public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinStein
public import LeanPool.StochasticAnalysisToolkit.DonskerVaradhan
public import LeanPool.StochasticAnalysisToolkit.GaussianSteinCharacterization
public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionPi
public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionL2
public import LeanPool.StochasticAnalysisToolkit.HoeffdingProducts
public import LeanPool.StochasticAnalysisToolkit.KLDivergenceInvertible
public import LeanPool.StochasticAnalysisToolkit.KLDivergencePi
public import LeanPool.StochasticAnalysisToolkit.KLDivergenceSufficiency
public import LeanPool.StochasticAnalysisToolkit.KolmogorovSmoothWasserstein
public import LeanPool.StochasticAnalysisToolkit.KolmogorovMultivariate
public import LeanPool.StochasticAnalysisToolkit.KolmogorovConvex
public import LeanPool.StochasticAnalysisToolkit.PoissonDistribution
public import LeanPool.StochasticAnalysisToolkit.PoissonInfiniteProduct
public import LeanPool.StochasticAnalysisToolkit.PoissonRandomMeasureEntropy
public import LeanPool.StochasticAnalysisToolkit.PoissonRelativeEntropy
public import LeanPool.StochasticAnalysisToolkit.PoissonTransport
public import LeanPool.StochasticAnalysisToolkit.SubgaussianTransport
public import LeanPool.StochasticAnalysisToolkit.UStatisticVariance
public import LeanPool.StochasticAnalysisToolkit.LindebergFellerConverse
public import LeanPool.StochasticAnalysisToolkit.ProductFourthMoment
public import LeanPool.StochasticAnalysisToolkit.GaussianSteinKolmogorov
public import LeanPool.StochasticAnalysisToolkit.GaussianDeconvolution
public import LeanPool.StochasticAnalysisToolkit.DoblerPeccatiConstant
public import LeanPool.StochasticAnalysisToolkit.Kakutani
public import LeanPool.StochasticAnalysisToolkit.KolmogorovConvexCorrelated
public import LeanPool.StochasticAnalysisToolkit.MalliavinClarkInfinite
public import LeanPool.StochasticAnalysisToolkit.PoissonKakutani
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropy
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntegral
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessUniqueness
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationIsometry
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationLocal
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovInfinity
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessPoissonExponential
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessHellingerDichotomy
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovStoppingUnbounded
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropyVariationalUnbounded
public import LeanPool.StochasticAnalysisToolkit.PoissonSteinChen
public import LeanPool.StochasticAnalysisToolkit.PoissonLocalDependence
public import LeanPool.StochasticAnalysisToolkit.PoissonRandomMeasureBennett
public import LeanPool.StochasticAnalysisToolkit.PolyaUniformConvergence
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityExistence
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessDynkin
public import LeanPool.StochasticAnalysisToolkit.JumpPathCalculus
public import LeanPool.StochasticAnalysisToolkit.RioMartingaleMoments
public import LeanPool.StochasticAnalysisToolkit.StrictPast
public import LeanPool.StochasticAnalysisToolkit.PredictableTime
public import LeanPool.StochasticAnalysisToolkit.FiniteVariation
public import LeanPool.StochasticAnalysisToolkit.SupermartingaleConvergence
public import LeanPool.StochasticAnalysisToolkit.OptionalSampling
public import LeanPool.StochasticAnalysisToolkit.LocalMartingale
public import LeanPool.StochasticAnalysisToolkit.StoppingCharacterization
public import LeanPool.StochasticAnalysisToolkit.OneJump
public import LeanPool.StochasticAnalysisToolkit.PredictableProjectionMartingale
public import LeanPool.StochasticAnalysisToolkit.Compensator
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessCompensatedIntegral
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessWatanabePoisson
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessHawkesHalfLineGeneral
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropyRate
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessLevyItoJumps
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessClockInvertibility
public import LeanPool.StochasticAnalysisToolkit.FourierCarlson
public import LeanPool.StochasticAnalysisToolkit.StepKernelAverage
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMoments
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessSuperposition
public import LeanPool.StochasticAnalysisToolkit.MeasureIsomorphismGluing
public import LeanPool.StochasticAnalysisToolkit.MeasureIsomorphism
public import LeanPool.StochasticAnalysisToolkit.MonotoneRearrangement
public import LeanPool.StochasticAnalysisToolkit.ConditionalGap
public import LeanPool.StochasticAnalysisToolkit.AdaptedInverse
public import LeanPool.StochasticAnalysisToolkit.InfiniteProductDensity
public import LeanPool.StochasticAnalysisToolkit.MonotoneCorrelation
public import LeanPool.StochasticAnalysisToolkit.PoissonStoppingSetConditionalLaw
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.DiscreteMalliavin
open scoped ENNReal NNReal

public theorem problem_wasserstein_gaussianReal_le :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (_hp : IsProbWeights p) {F : (∀ i, Ω i) → ℝ} (_hF : expect p F = 0),
      ipm {h : ℝ → ℝ | LipschitzWith 1 h} (law p F) (gaussianReal 0 1) ≤
        ENNReal.ofReal ((1 + √(2 / Real.pi)) * gradientDiscrepancy p F (-pseudoInv p F) +
          resamplingError p F (-pseudoInv p F)) :=
  _root_.ProbabilityTheory.DiscreteMalliavin.wasserstein_gaussianReal_le

public theorem problem_abs_expect_deriv_sub_mul_le :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (_hp : IsProbWeights p) {F : (∀ i, Ω i) → ℝ} (_hF : expect p F = 0)
      {f f' : ℝ → ℝ} {A : ℝ} {B : ℝ≥0} (_hf : ∀ x, HasDerivAt f (f' x) x)
      (_hA : ∀ x, |f' x| ≤ A) (_hB : LipschitzWith B f'),
      |expect p (fun x => f' (F x) - F x * f (F x))| ≤
        A * gradientDiscrepancy p F (-pseudoInv p F) +
          B / 2 * resamplingError p F (-pseudoInv p F) :=
  _root_.ProbabilityTheory.DiscreteMalliavin.abs_expect_deriv_sub_mul_le

public theorem problem_lipschitzWith_deriv_steinSolution :
    ∀ {K : ℝ≥0} {h : ℝ → ℝ} (_hh : LipschitzWith K h),
      LipschitzWith (2 * K) (deriv (steinSolution h)) :=
  _root_.ProbabilityTheory.lipschitzWith_deriv_steinSolution

public theorem problem_abs_deriv_steinSolution_le :
    ∀ {K : ℝ≥0} {h : ℝ → ℝ} (_hh : LipschitzWith K h) (w : ℝ),
      |deriv (steinSolution h) w| ≤ (1 + √(2 / Real.pi)) * K :=
  _root_.ProbabilityTheory.abs_deriv_steinSolution_le

public theorem problem_abs_deriv_steinSolution_le_sqrt_two_div_pi :
    ∀ {K : ℝ≥0} {h : ℝ → ℝ} (_hh : LipschitzWith K h) (w : ℝ),
      |deriv (steinSolution h) w| ≤ √(2 / Real.pi) * K :=
  _root_.ProbabilityTheory.abs_deriv_steinSolution_le_sqrt_two_div_pi

public theorem problem_abs_measureReal_Iio_sub_le_sqrt :
    ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {C d : ℝ} (_hC : 0 ≤ C) (_hμ : μ ≤ ENNReal.ofReal C • volume) (_hd0 : 0 ≤ d)
      (_hd : ∀ h : ℝ → ℝ, LipschitzWith 1 h → |∫ t, h t ∂ν - ∫ t, h t ∂μ| ≤ d)
      (x : ℝ), |ν.real (Set.Iio x) - μ.real (Set.Iio x)| ≤ √(2 * C * d) :=
  _root_.MeasureTheory.abs_measureReal_Iio_sub_le_sqrt

public theorem problem_integration_by_parts :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (F : (∀ i, Ω i) → ℝ)
      (U : ι → (∀ i, Ω i) → ℝ),
      ∑ a, expect p (grad p a F * U a) = expect p (F * divergence p U) :=
  _root_.ProbabilityTheory.DiscreteMalliavin.integration_by_parts

public theorem problem_sum_hoeffding :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (_hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ),
      ∑ S, hoeffding p S F = F :=
  _root_.ProbabilityTheory.DiscreteMalliavin.sum_hoeffding

public theorem problem_numberOp_eq_iff_chaos :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (_hp : IsProbWeights p) (k : ℕ)
      (F : (∀ i, Ω i) → ℝ),
      numberOp p F = -((k : ℝ) • F) ↔ chaos p k F = F :=
  _root_.ProbabilityTheory.DiscreteMalliavin.numberOp_eq_iff_chaos

public theorem problem_covariance_eq :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (_hp : IsProbWeights p) (F G : (∀ i, Ω i) → ℝ),
      expect p (F * G) - expect p F * expect p G =
      ∑ a, expect p (grad p a F * grad p a (-pseudoInv p G)) :=
  _root_.ProbabilityTheory.DiscreteMalliavin.covariance_eq

public theorem problem_integral_sq_sum_coeff_prod_centered :
    ∀ {Ω ι : Type*} {_mΩ : MeasurableSpace Ω} {μ : Measure Ω}
      {X : ι → Ω → ℝ} (_hX : iIndepFun X μ) (_mX : ∀ i, Measurable (X i))
      (C : ℝ) (_hC : ∀ i ω, |X i ω| ≤ C) (m : ι → ℝ) (_hm : ∀ i, ∫ ω, X i ω ∂μ = m i)
      (T : Finset (Finset ι)) (a : Finset ι → ℝ),
      ∫ ω, (∑ J ∈ T, a J * ∏ i ∈ J, (X i ω - m i)) ^ 2 ∂μ =
        ∑ J ∈ T, a J ^ 2 * ∏ i ∈ J, ∫ ω, (X i ω - m i) ^ 2 ∂μ :=
  _root_.ProbabilityTheory.integral_sq_sum_coeff_prod_centered

public theorem problem_integral_mul_poissonMeasure :
    ∀ (r : ℝ≥0) (f : ℕ → ℝ),
      ∫ n, (n : ℝ) * f n ∂(poissonMeasure r) = r * ∫ n, f (n + 1) ∂(poissonMeasure r) :=
  _root_.ProbabilityTheory.integral_mul_poissonMeasure

public theorem problem_pi_poissonMeasure_eq_withDensity :
    ∀ {ι : Type*} [Fintype ι] {l : ι → ℝ≥0} (_hl : ∀ i, l i ≠ 0) (m : ι → ℝ≥0),
      Measure.pi (fun i ↦ poissonMeasure (m i)) =
        (Measure.pi (fun i ↦ poissonMeasure (l i))).withDensity
          (fun n ↦ ENNReal.ofReal (∏ i, poissonLR (l i) (m i) (n i))) :=
  _root_.ProbabilityTheory.pi_poissonMeasure_eq_withDensity

public theorem problem_klDiv_map_eq_of_ae_leftInverse.{u, v} :
    ∀ {Ω : Type u} {_mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}
      [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Ω' : Type v} {_mΩ' : MeasurableSpace Ω'}
      {Y : Ω → Ω'} {Z : Ω' → Ω}
      (_hY : Measurable Y) (_hZ : Measurable Z)
      (_hμ : ∀ᵐ ω ∂μ, Z (Y ω) = ω) (_hν : ∀ᵐ ω ∂ν, Z (Y ω) = ω),
      InformationTheory.klDiv (μ.map Y) (ν.map Y) = InformationTheory.klDiv μ ν :=
  _root_.InformationTheory.klDiv_map_eq_of_ae_leftInverse

public theorem problem_isGreatest_integral_sub_toReal_klDiv.{u} :
    ∀ {Ω : Type u} {_mΩ : MeasurableSpace Ω} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
      {f : Ω → ℝ} (_hfρ : Integrable (fun x ↦ Real.exp (f x)) ρ)
      (_hf : Integrable (fun x ↦ Real.exp (f x) * f x) ρ),
      IsGreatest {r | ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ μ ≪ ρ ∧ Integrable f μ ∧
        Integrable (MeasureTheory.llr μ ρ) μ ∧
          r = ∫ x, f x ∂μ - (InformationTheory.klDiv μ ρ).toReal}
        (Real.log (∫ x, Real.exp (f x) ∂ρ)) :=
  _root_.InformationTheory.isGreatest_integral_sub_toReal_klDiv

public theorem problem_klDiv_poissonMeasure :
    ∀ {a b : NNReal} (_ha : 0 < a) (_hb : 0 < b),
      InformationTheory.klDiv (ProbabilityTheory.poissonMeasure a)
        (ProbabilityTheory.poissonMeasure b) =
          ENNReal.ofReal (a * Real.log ((a : ℝ) / b) - a + b) :=
  _root_.InformationTheory.klDiv_poissonMeasure

public theorem problem_klDiv_pi_poissonMeasure :
    ∀ {ι : Type*} [Fintype ι] {a b : ι → ℝ≥0} (_ha : ∀ i, 0 < a i) (_hb : ∀ i, 0 < b i),
      InformationTheory.klDiv (Measure.pi fun i ↦ ProbabilityTheory.poissonMeasure (a i))
        (Measure.pi fun i ↦ ProbabilityTheory.poissonMeasure (b i)) =
          ENNReal.ofReal (∑ i, InformationTheory.poissonEntropyTerm (a i) (b i)) :=
  _root_.InformationTheory.klDiv_pi_poissonMeasure

public theorem problem_poissonLaw_withDensity_eq :
    ∀ {X : Type*} [MeasurableSpace X] (Λ : Measure X) [IsFiniteMeasure Λ]
      {φ : X → ℝ≥0∞} (_hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
      (_hφ0 : ∀ x, φ x ≠ 0) (_hφt : ∀ x, φ x ≠ ∞),
      (Λ.withDensity φ).poissonLaw = Λ.poissonLaw.withDensity (Measure.poissonLawDensity Λ φ) :=
  _root_.MeasureTheory.Measure.poissonLaw_withDensity_eq

public theorem problem_klDiv_poissonLaw_withDensity :
    ∀ {X : Type*} [MeasurableSpace X] (Λ : Measure X) [IsFiniteMeasure Λ]
      {φ : X → ℝ≥0∞} (_hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
      (_hφ0 : ∀ x, φ x ≠ 0) (_hφt : ∀ x, φ x ≠ ∞)
      (_hlog : Integrable (fun x ↦ (φ x).toReal * Real.log (φ x).toReal) Λ),
      InformationTheory.klDiv (Λ.withDensity φ).poissonLaw Λ.poissonLaw =
        ENNReal.ofReal
          (∫ x, ((φ x).toReal * Real.log (φ x).toReal - (φ x).toReal + 1) ∂Λ) :=
  _root_.InformationTheory.klDiv_poissonLaw_withDensity

public theorem problem_covariance_eq_sum_hoeffding :
    ∀ {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [Fintype ι] [DecidableEq ι]
      {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {F G : (∀ i, Ω i) → ℝ}
      (_hF : ProductMalliavin.BddMeasurable F) (_hG : ProductMalliavin.BddMeasurable G),
      ∫ x, F x * G x ∂Measure.pi μ - (∫ x, F x ∂Measure.pi μ) * ∫ x, G x ∂Measure.pi μ =
        ∑ S ∈ univ.erase ∅, ∫ x, ProductMalliavin.hoeffding μ S F x *
          ProductMalliavin.hoeffding μ S G x ∂Measure.pi μ :=
  _root_.ProbabilityTheory.ProductMalliavin.covariance_eq_sum_hoeffding

public theorem problem_klDiv_map_eq_iff :
    ∀ {𝓧 𝓨 : Type*} {_m𝓧 : MeasurableSpace 𝓧} {_m𝓨 : MeasurableSpace 𝓨}
      {μ ν : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Y : 𝓧 → 𝓨}
      (_hY : Measurable Y) (_hKL : InformationTheory.klDiv μ ν ≠ ∞),
      InformationTheory.klDiv (μ.map Y) (ν.map Y) = InformationTheory.klDiv μ ν ↔
        ∃ g : 𝓨 → ℝ≥0∞, Measurable g ∧ μ = ν.withDensity (g ∘ Y) :=
  _root_.InformationTheory.klDiv_map_eq_iff

public theorem problem_integral_sub_integral_le_sqrt_klDiv :
    ∀ {α : Type*} {_mα : MeasurableSpace α} {μ ρ : Measure α} [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ρ] {f : α → ℝ} {c : ℝ≥0} (_hfμ : Integrable f μ)
      (_hf : HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ρ) c ρ)
      (_hKL : InformationTheory.klDiv μ ρ ≠ ∞),
      ∫ x, f x ∂μ - ∫ x, f x ∂ρ ≤ √(2 * c * (InformationTheory.klDiv μ ρ).toReal) :=
  _root_.InformationTheory.integral_sub_integral_le_sqrt_klDiv

public theorem problem_abs_measureReal_Iio_sub_le_rpow :
    ∀ {k : ℕ} (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C δ : ℝ}
      (_hC : 0 ≤ C) (_hμ : μ ≤ ENNReal.ofReal C • volume)
      (_hd : ∀ h ∈ smoothClass k, |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ) (_hδ0 : 0 ≤ δ)
      (_hδ1 : δ ≤ 1) (t : ℝ),
      |ν.real (Set.Iio t) - μ.real (Set.Iio t)| ≤
        (C + smoothTransitionBound k) * δ ^ (1 / ((k : ℝ) + 1)) :=
  _root_.MeasureTheory.abs_measureReal_Iio_sub_le_rpow

public theorem problem_variance_uStatistic :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω₀ : Type*} [Fintype Ω₀] {q : Ω₀ → ℝ}
      (_hq : IsProbWeights fun _ : ι => q) (h : Multiset Ω₀ → ℝ) {k : ℕ}
      (_hk : k ≤ Fintype.card ι),
      DiscreteMalliavin.variance (fun _ : ι => q)
          (((Fintype.card ι).choose k : ℝ)⁻¹ • ∑ S ∈ powersetCard k univ, uKernel h S) =
        ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ c ∈ Icc 1 k,
          (k.choose c * (Fintype.card ι - k).choose (k - c) : ℝ) * uSigma ι q h k c :=
  _root_.ProbabilityTheory.DiscreteMalliavin.variance_uStatistic

public theorem problem_mgf_sub_integral_pi_poissonMeasure_le :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ≥0) {F : (ι → ℕ) → ℝ}
      (_hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) {t : ℝ} (_ht : 0 ≤ t),
      mgf (fun x ↦ F x - ∫ y, F y ∂(Measure.pi fun i ↦ poissonMeasure (r i)))
          (Measure.pi fun i ↦ poissonMeasure (r i)) t ≤
        Real.exp ((∑ i, (r i : ℝ)) * (Real.exp t - t - 1)) :=
  _root_.ProbabilityTheory.mgf_sub_integral_pi_poissonMeasure_le

public theorem problem_mul_klFun_le_toReal_klDiv_poissonMeasure :
    ∀ {r : ℝ≥0} {ν : Measure ℕ} [IsProbabilityMeasure ν] {g : ℕ → ℝ} (_hr : 0 < r)
      (_hg : ∀ k, |g (k + 1) - g k| ≤ 1)
      (_hKL : InformationTheory.klDiv ν (poissonMeasure r) ≠ ∞),
      r * InformationTheory.klFun
          (1 + |∫ k, g k ∂ν - ∫ k, g k ∂(poissonMeasure r)| / r) ≤
        (InformationTheory.klDiv ν (poissonMeasure r)).toReal :=
  _root_.InformationTheory.mul_klFun_le_toReal_klDiv_poissonMeasure

public theorem problem_mul_klFun_le_toReal_klDiv_pi_poissonMeasure :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ≥0} (_hr : 0 < ∑ i, (r i : ℝ))
      {ν : Measure (ι → ℕ)} [IsProbabilityMeasure ν] {F : (ι → ℕ) → ℝ}
      (_hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1)
      (_hKL : InformationTheory.klDiv ν (Measure.pi fun i ↦ poissonMeasure (r i)) ≠ ∞),
      (∑ i, (r i : ℝ)) * InformationTheory.klFun
          (1 + |∫ y, F y ∂ν - ∫ y, F y ∂(Measure.pi fun i ↦ poissonMeasure (r i))| /
            ∑ i, (r i : ℝ)) ≤
        (InformationTheory.klDiv ν (Measure.pi fun i ↦ poissonMeasure (r i))).toReal :=
  _root_.InformationTheory.mul_klFun_le_toReal_klDiv_pi_poissonMeasure

public theorem problem_mul_klFun_le_toReal_klDiv_poissonLaw :
    ∀ {ι X : Type*} [MeasurableSpace X] [DecidableEq ι] [Finite ι] (Λ : Measure X)
      [IsFiniteMeasure Λ] (_hΛ : 0 < (Λ Set.univ).toReal) {A : ι → Set X}
      (_hA : ∀ i, MeasurableSet (A i)) (_hd : Pairwise (Function.onFun Disjoint A))
      {F : (ι → ℕ) → ℝ} (_hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1)
      {ν : Measure (Measure X)} [IsProbabilityMeasure ν]
      (_hKL : InformationTheory.klDiv ν Λ.poissonLaw ≠ ∞),
      (Λ Set.univ).toReal * InformationTheory.klFun
          (1 + |∫ ξ, F (cellCounts A ξ) ∂ν - ∫ ξ, F (cellCounts A ξ) ∂Λ.poissonLaw| /
            (Λ Set.univ).toReal) ≤
        (InformationTheory.klDiv ν Λ.poissonLaw).toReal :=
  _root_.InformationTheory.mul_klFun_le_toReal_klDiv_poissonLaw

public theorem problem_integral_sq_eq_sum_hoeffding :
    ∀ {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [Fintype ι] [DecidableEq ι]
      {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {F : (∀ i, Ω i) → ℝ}
      (_hF : MemLp F 2 (Measure.pi μ)),
      ∫ x, F x ^ 2 ∂Measure.pi μ =
        ∑ S, ∫ x, ProductMalliavin.hoeffding μ S F x ^ 2 ∂Measure.pi μ :=
  _root_.ProbabilityTheory.ProductMalliavin.integral_sq_eq_sum_hoeffding

public theorem problem_tendsto_eLpNorm_sum_hoeffdingKeep_sub :
    ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
      [∀ n, IsProbabilityMeasure (μ n)] {F : (∀ n, Ω n) → ℝ}
      (_hF : MemLp F 2 (Measure.infinitePi μ)),
      Filter.Tendsto (fun n => eLpNorm
          (∑ S ∈ (Finset.Iic n).powerset, ProductMalliavin.hoeffdingKeep μ S F - F) 2
          (Measure.infinitePi μ)) Filter.atTop (nhds 0) :=
  _root_.ProbabilityTheory.ProductMalliavin.tendsto_eLpNorm_sum_hoeffdingKeep_sub

public theorem problem_abs_measureReal_orthant_sub_le_sqrt :
    ∀ {ι : Type*} [Fintype ι] (μ ν : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν] {C δ : ℝ} (_hC : 0 ≤ C) (_hδ : 0 ≤ δ)
      (_hμ : ∀ i, μ.map (fun x => x i) ≤ ENNReal.ofReal C • volume)
      (_hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h → |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ)
      (t : ι → ℝ),
      |ν.real (Set.univ.pi fun i => Set.Iio (t i)) - μ.real (Set.univ.pi fun i => Set.Iio (t i))| ≤
        2 * √(2 * Fintype.card ι * C * δ) :=
  _root_.MeasureTheory.abs_measureReal_orthant_sub_le_sqrt

public theorem problem_abs_measureReal_convex_pi_sub_le :
    ∀ {ι : Type*} [Fintype ι] (m : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)]
      (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] {C δ : ℝ} (_hC : 0 ≤ C) (_hδ : 0 ≤ δ)
      (_hm : ∀ i, m i ≤ ENNReal.ofReal C • volume)
      (_hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h →
        |∫ x, h x ∂ν - ∫ x, h x ∂(Measure.pi m)| ≤ δ)
      {K : Set (ι → ℝ)} (_hK : Convex ℝ K) (_hKm : MeasurableSet K),
      |ν.real K - (Measure.pi m).real K| ≤ 4 * Fintype.card ι * √(C * δ) :=
  _root_.MeasureTheory.abs_measureReal_convex_pi_sub_le

public theorem problem_hoeffding_eq_of_sum :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (_hp : IsProbWeights p) {W : Finset ι → (∀ i, Ω i) → ℝ}
      (_hW : ∀ S, IsHoeffdingTerm p S (W S)) {F : (∀ i, Ω i) → ℝ} (_hF : F = ∑ S, W S)
      (S : Finset ι),
      hoeffding p S F = W S :=
  _root_.ProbabilityTheory.DiscreteMalliavin.hoeffding_eq_of_sum

public theorem problem_ouSemigroup_eq_resample :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (_hp : IsProbWeights p) (t : ℝ) (F : (∀ i, Ω i) → ℝ),
      ouSemigroup p t F = resample p univ t F :=
  _root_.ProbabilityTheory.DiscreteMalliavin.ouSemigroup_eq_resample

public theorem problem_integral_ouSemigroup :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} {F : (∀ i, Ω i) → ℝ} (_hF : expect p F = 0) (x : ∀ i, Ω i),
      ∫ t in Set.Ioi 0, ouSemigroup p t F x = -pseudoInv p F x :=
  _root_.ProbabilityTheory.DiscreteMalliavin.integral_ouSemigroup

public theorem problem_ouSemigroup_grad_eq_resample :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
      {p : ∀ i, Ω i → ℝ} (_hp : IsProbWeights p) (a : ι) (t : ℝ) (F : (∀ i, Ω i) → ℝ),
      ouSemigroup p t (grad p a F) =
        Real.exp (-t) • resample p (univ.erase a) t (grad p a F) :=
  _root_.ProbabilityTheory.DiscreteMalliavin.ouSemigroup_grad_eq_resample

public theorem problem_mutuallySingular_infinitePi_poissonMeasure :
    ∀ {m φ : ℝ≥0} (_hm : 0 < m) (_hφ : φ ≠ 1),
      Measure.infinitePi (fun _ : ℕ => poissonMeasure m) ⟂ₘ
        Measure.infinitePi (fun _ : ℕ => poissonMeasure (φ * m)) :=
  _root_.ProbabilityTheory.mutuallySingular_infinitePi_poissonMeasure

public theorem problem_infinitePi_poissonMeasure_eq_withDensity :
    ∀ {m φ : ℕ → ℝ≥0} (_hm : ∀ i, m i ≠ 0) {I : Finset ℕ} (_hφ : ∀ i ∉ I, φ i = 1),
      Measure.infinitePi (fun i ↦ poissonMeasure (φ i * m i)) =
        (Measure.infinitePi (fun i ↦ poissonMeasure (m i))).withDensity
          (fun ω ↦ ENNReal.ofReal (∏ i ∈ I, poissonLR (m i) (φ i * m i) (ω i))) :=
  _root_.ProbabilityTheory.infinitePi_poissonMeasure_eq_withDensity

public theorem problem_infinitePi_poissonMeasure_equivalent_iff :
    ∀ {m φ : ℕ → ℝ≥0} (_hm : ∀ i, m i ≠ 0) (_hφ0 : ∀ i, 0 < φ i) {K : ℕ} {m₀ g : ℝ≥0}
      (_hmK : ∀ i, K ≤ i → m i = m₀) (_hφK : ∀ i, K ≤ i → φ i = g),
      (Measure.infinitePi (fun i ↦ poissonMeasure (φ i * m i)) ≪
          Measure.infinitePi (fun i ↦ poissonMeasure (m i)) ∧
        Measure.infinitePi (fun i ↦ poissonMeasure (m i)) ≪
          Measure.infinitePi (fun i ↦ poissonMeasure (φ i * m i))) ↔ g = 1 :=
  _root_.ProbabilityTheory.infinitePi_poissonMeasure_equivalent_iff

public theorem problem_lindeberg_of_tendstoInDistribution_sum :
    ∀ {Ω : ℕ → Type*} {_mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
      [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ} {ι : ℕ → Type*}
      [∀ n, Fintype (ι n)] {X : (n : ℕ) → ι n → Ω n → ℝ}
      (_hY : HasLaw Y (gaussianReal 0 1) P') (_hindep : ∀ n, iIndepFun (X n) (P n))
      (_hL2 : ∀ n i, MemLp (X n i) 2 (P n)) (_h0 : ∀ n i, (P n)[X n i] = 0)
      (_hvar : ∀ᶠ n in Filter.atTop, ∑ i, Var[X n i; P n] = 1)
      (_hmax : ∀ δ > 0, ∀ᶠ n in Filter.atTop, ∀ i, Var[X n i; P n] ≤ δ)
      (_hclt : TendstoInDistribution (fun n ω ↦ ∑ i, X n i ω) Filter.atTop Y P P'),
      ∀ ε > 0, Filter.Tendsto
        (fun n ↦ ∑ i, (P n)[{ω | ε ≤ |X n i ω|}.indicator (fun ω ↦ X n i ω ^ 2)])
        Filter.atTop (nhds 0) :=
  _root_.ProbabilityTheory.lindeberg_of_tendstoInDistribution_sum

public theorem problem_tendstoInDistribution_sum_iff_lindeberg :
    ∀ {Ω : ℕ → Type*} {_mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
      [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ} {ι : ℕ → Type*}
      [∀ n, Fintype (ι n)] {X : (n : ℕ) → ι n → Ω n → ℝ}
      (_hY : HasLaw Y (gaussianReal 0 1) P') (_hindep : ∀ n, iIndepFun (X n) (P n))
      (_hL2 : ∀ n i, MemLp (X n i) 2 (P n)) (_h0 : ∀ n i, (P n)[X n i] = 0)
      (_hvar : ∀ᶠ n in Filter.atTop, ∑ i, Var[X n i; P n] = 1)
      (_hmax : ∀ δ > 0, ∀ᶠ n in Filter.atTop, ∀ i, Var[X n i; P n] ≤ δ),
      TendstoInDistribution (fun n ω ↦ ∑ i, X n i ω) Filter.atTop Y P P' ↔
        ∀ ε > 0, Filter.Tendsto
          (fun n ↦ ∑ i, (P n)[{ω | ε ≤ |X n i ω|}.indicator (fun ω ↦ X n i ω ^ 2)])
          Filter.atTop (nhds 0) :=
  _root_.ProbabilityTheory.tendstoInDistribution_sum_iff_lindeberg

public theorem problem_abs_integral_sub_gaussianReal_le_fourthMoment_pi :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
      {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {F : (∀ i, Ω i) → ℝ}
      (_hFm : Measurable F) (_hF4 : MemLp F 4 (Measure.pi μ)) {k : ℕ} (_hk : 1 ≤ k)
      (_hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (F x - ProductMalliavin.condOn μ {a} F x) = k * F x)
      (_hq : ∀ S : Finset ι, 2 * k < #S →
        ProductMalliavin.hoeffding μ S (fun x => F x ^ 2 - 1) =ᵐ[Measure.pi μ] 0)
      (_h2 : ∫ x, F x ^ 2 ∂Measure.pi μ = 1) {h : ℝ → ℝ} (_hh : LipschitzWith 1 h),
      |∫ x, h (F x) ∂Measure.pi μ - ∫ z, h z ∂gaussianReal 0 1| ≤
        √(2 / Real.pi) * √((∫ x, F x ^ 4 ∂Measure.pi μ - 3) / 3 +
          ProductMalliavin.remainderPi μ F / (12 * k)) +
          √(ProductMalliavin.remainderPi μ F / (2 * k)) :=
  _root_.ProbabilityTheory.ProductMalliavin.abs_integral_sub_gaussianReal_le_fourthMoment_pi

public theorem problem_steinSolution_indicator_Iic :
    ∀ (z : ℝ), steinSolution ((Set.Iic z).indicator 1) = steinKolmogorov z :=
  _root_.ProbabilityTheory.steinSolution_indicator_Iic

public theorem problem_abs_steinKolmogorovDeriv_le :
    ∀ (z w : ℝ), |steinKolmogorovDeriv z w| ≤ 1 :=
  _root_.ProbabilityTheory.abs_steinKolmogorovDeriv_le

public theorem problem_tendstoInDistribution_gaussian_of_mul_add_mul :
    ∀ {Ω : ℕ → Type*} {_mΩ : ∀ k, MeasurableSpace (Ω k)} {μ : (k : ℕ) → Measure (Ω k)}
      [∀ k, IsProbabilityMeasure (μ k)] {U V : (k : ℕ) → Ω k → ℝ}
      (_hind : ∀ k, IndepFun (U k) (V k) (μ k))
      (_hU2 : ∀ k, MemLp (U k) 2 (μ k)) (_hV2 : ∀ k, MemLp (V k) 2 (μ k))
      (_hU1 : ∀ k, ∫ ω, U k ω ^ 2 ∂μ k ≤ 1) (_hV1 : ∀ k, ∫ ω, V k ω ^ 2 ∂μ k ≤ 1)
      {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (_ha : Filter.Tendsto a Filter.atTop (nhds a₀))
      (_hb : Filter.Tendsto b Filter.atTop (nhds b₀))
      (_hab : a₀ ^ 2 + b₀ ^ 2 = 1) (_hb₀ : b₀ ≠ 0)
      (_hU : a₀ = 0 ∨ TendstoInDistribution U Filter.atTop id μ (gaussianReal 0 1))
      (_hS : TendstoInDistribution (fun k ω => a k * U k ω + b k * V k ω) Filter.atTop id μ
        (gaussianReal 0 1)),
      TendstoInDistribution V Filter.atTop id μ (gaussianReal 0 1) :=
  _root_.ProbabilityTheory.tendstoInDistribution_gaussian_of_mul_add_mul

public theorem problem_integral_steinOperator_eq_zero_iff :
    ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ] (_hμ : Integrable id μ) {a b c : ℝ}
      (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c),
      (∀ F ∈ steinClass a b c, ∫ x, (F.2.1 x - x * F.1 x) ∂μ = 0) ↔ μ = gaussianReal 0 1 :=
  _root_.ProbabilityTheory.integral_steinOperator_eq_zero_iff

public theorem problem_dpConstant_two :
    DoblerPeccati.dpConstant 2 = 19 :=
  _root_.ProbabilityTheory.DoblerPeccati.dpConstant_two

public theorem problem_centralBinom_coeff_lt_dpConstant :
    ∀ {k : ℕ} (_hk : 1 ≤ k),
      ((6 * (2 * k - 1) * ((2 * k - 2).choose (k - 1) + 2) : ℕ) : ℚ) <
        12 * (DoblerPeccati.dpConstant k + 2 * k) :=
  _root_.ProbabilityTheory.DoblerPeccati.centralBinom_coeff_lt_dpConstant

public theorem problem_abs_measureReal_convex_sub_gaussian_map_le :
    ∀ {ι : Type*} [Fintype ι] (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (ν : Measure (ι → ℝ))
      [IsProbabilityMeasure ν] {δ : ℝ} (_hδ : 0 ≤ δ)
      (_hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h →
        |∫ x, h x ∂ν - ∫ x, h x ∂((Measure.pi fun _ : ι => gaussianReal 0 1).map A)| ≤ δ)
      {K : Set (ι → ℝ)} (_hK : Convex ℝ K) (_hKm : MeasurableSet K),
      |ν.real K - ((Measure.pi fun _ : ι => gaussianReal 0 1).map A).real K| ≤
        2 * Fintype.card ι * √(2 * (‖(A.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * δ)) :=
  _root_.MeasureTheory.abs_measureReal_convex_sub_gaussian_map_le

public theorem problem_kakutani_rnDeriv :
    ∀ {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)}
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
      (_hac : ∀ i, ν i ≪ μ i),
      (Measure.infinitePi ν ≪ Measure.infinitePi μ ↔
        Summable fun i ↦ 1 - ∫ x, √((ν i).rnDeriv (μ i) x).toReal ∂μ i) ∧
      (Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔
        ¬ Summable fun i ↦ 1 - ∫ x, √((ν i).rnDeriv (μ i) x).toReal ∂μ i) :=
  _root_.ProbabilityTheory.Kakutani.kakutani_rnDeriv

public theorem problem_infinitePi_equivalent_or_mutuallySingular :
    ∀ {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)}
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
      (_hac : ∀ i, ν i ≪ μ i) (_hac' : ∀ i, μ i ≪ ν i),
      (Measure.infinitePi ν ≪ Measure.infinitePi μ ∧
        Measure.infinitePi μ ≪ Measure.infinitePi ν) ∨
        Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν :=
  _root_.ProbabilityTheory.Kakutani.infinitePi_equivalent_or_mutuallySingular

public theorem problem_infinitePi_poissonMeasure_absolutelyContinuous_iff :
    ∀ {m r : ℕ → ℝ≥0} (_hm : ∀ i, m i ≠ 0),
      Measure.infinitePi (fun i ↦ poissonMeasure (r i)) ≪
          Measure.infinitePi (fun i ↦ poissonMeasure (m i)) ↔
        Summable fun i ↦ (√(m i : ℝ) - √(r i : ℝ)) ^ 2 :=
  _root_.ProbabilityTheory.Kakutani.infinitePi_poissonMeasure_absolutelyContinuous_iff

public theorem problem_poissonLaw_withDensity_absolutelyContinuous_iff :
    ∀ {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ] {φ : X → ℝ≥0∞}
      (_hφ : Measurable φ) (_hφ0 : ∀ x, φ x ≠ 0) (_hφt : ∀ x, φ x ≠ ∞)
      [SigmaFinite (Λ.withDensity φ)],
      (Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw ↔
        ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞ :=
  _root_.MeasureTheory.Measure.poissonLaw_withDensity_absolutelyContinuous_iff

public theorem problem_poissonLaw_withDensity_equivalent_or_mutuallySingular :
    ∀ {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ] {φ : X → ℝ≥0∞}
      (_hφ : Measurable φ) (_hφ0 : ∀ x, φ x ≠ 0) (_hφt : ∀ x, φ x ≠ ∞)
      [SigmaFinite (Λ.withDensity φ)],
      ((Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw ∧
        Λ.poissonLaw ≪ (Λ.withDensity φ).poissonLaw) ∨
        Λ.poissonLaw ⟂ₘ (Λ.withDensity φ).poissonLaw :=
  _root_.MeasureTheory.Measure.poissonLaw_withDensity_equivalent_or_mutuallySingular

public theorem problem_lintegral_comp_map_mul_rnDeriv_poissonLaw :
    ∀ {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ] {φ : X → ℝ≥0∞}
      (_hφ : Measurable φ) (_hφ0 : ∀ x, φ x ≠ 0) (_hφt : ∀ x, φ x ≠ ∞)
      [SigmaFinite (Λ.withDensity φ)]
      (_h : ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞) {γ : X → X}
      (_hγ : Measurable γ) (_hmap : (Λ.withDensity φ).map γ = Λ) {f : Measure X → ℝ≥0∞}
      (_hf : Measurable f),
      ∫⁻ ξ, f (ξ.map γ) * (Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ ∂Λ.poissonLaw =
        ∫⁻ ξ, f ξ ∂Λ.poissonLaw :=
  _root_.MeasureTheory.Measure.lintegral_comp_map_mul_rnDeriv_poissonLaw

public theorem problem_tendsto_eLpNorm_clark_condExp :
    ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
      [∀ n, IsProbabilityMeasure (μ n)] {F : (∀ n, Ω n) → ℝ}
      (_hF : MemLp F 2 (Measure.infinitePi μ)),
      Filter.Tendsto (fun n => eLpNorm (fun x => ∑ a ∈ range n, (Measure.infinitePi μ)[F -
          (Measure.infinitePi μ)[F | ProductMalliavin.sigmaExcept Ω a] | Filtration.piLE a] x -
          (F x - ∫ y, F y ∂Measure.infinitePi μ)) 2 (Measure.infinitePi μ)) Filter.atTop
        (nhds 0) :=
  _root_.ProbabilityTheory.ProductMalliavin.tendsto_eLpNorm_clark_condExp

public theorem problem_markedSurvival_eq_expNeg :
    ∀ {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure G]
      (_hL : ∀ t, MarkedPointProcess.markedHazard G ({t} ×ˢ Set.univ) = 0) (t : ℝ≥0∞),
      G (Set.Ici t ×ˢ Set.univ) =
        ENNReal.expNeg (MarkedPointProcess.markedHazard G (Set.Iio t ×ˢ Set.univ)) :=
  _root_.ProbabilityTheory.MarkedPointProcess.markedSurvival_eq_expNeg

public theorem problem_existsUnique_mpp_markedHazard :
    ∀ {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
      [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [StandardBorelSpace E] [Nonempty E]
      [IsProbabilityMeasure μ₀] (z₀ : E)
      (_hG : ∀ n y, ∀ᵐ q ∂(G n y), (y (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
      (_hGz : ∀ n y, ∀ᵐ q ∂(G n y), q.1 = ⊤ → q.2 = z₀),
      ∃! Q : ProbabilityMeasure (ℕ → ℝ≥0∞ × E),
        (∀ᵐ ω ∂(Q : Measure (ℕ → ℝ≥0∞ × E)), ∀ n,
          MarkedPointProcess.seqTime n ω < MarkedPointProcess.seqTime (n + 1) ω ∨
            MarkedPointProcess.seqTime (n + 1) ω = ⊤) ∧
        (∀ n, ∀ᵐ ω ∂(Q : Measure (ℕ → ℝ≥0∞ × E)),
          MarkedPointProcess.seqTime (n + 1) ω = ⊤ → MarkedPointProcess.seqMark (n + 1) ω = z₀) ∧
        (Q : Measure (ℕ → ℝ≥0∞ × E)).map (fun ω => ω 0) = μ₀ ∧
        ∀ n, ∀ᵐ y ∂((Q : Measure (ℕ → ℝ≥0∞ × E)).map (MarkedPointProcess.mppHist
            MarkedPointProcess.seqTime MarkedPointProcess.seqMark n)),
          MarkedPointProcess.markedHazard (condDistrib
              (MarkedPointProcess.mppNext MarkedPointProcess.seqTime MarkedPointProcess.seqMark n)
              (MarkedPointProcess.mppHist MarkedPointProcess.seqTime MarkedPointProcess.seqMark n)
              (Q : Measure (ℕ → ℝ≥0∞ × E)) y) =
            MarkedPointProcess.markedHazard (G n y) :=
  _root_.ProbabilityTheory.MarkedPointProcess.existsUnique_mpp_markedHazard

public theorem problem_martingale_mppCompensatedIntegral :
    ∀ {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      {_mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
      [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
      (_hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) {f : (ℝ≥0∞ × Ω) × E → ℝ}
      (_hf : Measurable[(MarkedPointProcess.mppFiltration hT hZ).predictable.prod inferInstance] f)
      (_hfin : ∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ q in Set.Iic (t : ℝ≥0∞) ×ˢ Set.univ, ‖f ((q.1, ω), q.2)‖ₑ
        ∂(MarkedPointProcess.mppCompensator T Z P ω) ∂P ≠ ⊤),
      Martingale (fun (t : ℝ≥0) ω => MarkedPointProcess.mppCompensatedIntegral T Z P f
          (Set.Iic (t : ℝ≥0∞) ×ˢ Set.univ) ω)
        (MarkedPointProcess.mppFiltrationNNReal hT hZ) P :=
  _root_.ProbabilityTheory.MarkedPointProcess.martingale_mppCompensatedIntegral

public theorem problem_ae_eq_mppCompensator_of_isCompensator :
    ∀ {E Ω : Type*} [MeasurableSpace E] {_mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
      {Z : ℕ → Ω → E} [StandardBorelSpace E] [Nonempty E] {P : Measure Ω} [IsFiniteMeasure P]
      (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
      (_hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) {ν' : Ω → Measure (ℝ≥0∞ × E)}
      (κ' : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)) [∀ n, IsSFiniteKernel (κ' n)]
      (_hκ' : ∀ᵐ ω ∂P, ∀ n, (ν' ω).restrict (Set.Ioc (T n ω) (T (n + 1) ω) ×ˢ Set.univ) =
        (κ' n (MarkedPointProcess.mppHist T Z n ω)).restrict
          (Set.Ioc (T n ω) (T (n + 1) ω) ×ˢ Set.univ))
      (_hout : ∀ᵐ ω ∂P, ν' ω (⋃ n, Set.Ioc (T n ω) (T (n + 1) ω) ×ˢ Set.univ)ᶜ = 0)
      (_hν' : ∀ H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞,
        Measurable[(MarkedPointProcess.mppFiltration hT hZ).predictable.prod inferInstance] H →
        ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(MarkedPointProcess.mppCounting T Z ω) ∂P =
          ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(ν' ω) ∂P),
      ∀ᵐ ω ∂P, ν' ω = MarkedPointProcess.mppCompensator T Z P ω :=
  _root_.ProbabilityTheory.MarkedPointProcess.ae_eq_mppCompensator_of_isCompensator

public theorem problem_eq_mppLaw_girsanovKernel_iff :
    ∀ {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
      {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} [StandardBorelSpace E] [Nonempty E]
      [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
      (hy : ∀ n, Measurable (y n)) {z₀ : E}
      (hadm : ∀ n x, MarkedPointProcess.GirsanovAdmissible (G n x) (fun q => y n (x, q)) z₀)
      (_hfin : ∀ n x, ∀ t < ⊤,
        (MarkedPointProcess.markedHazard (G n x)).withDensity (fun q => y n (x, q))
          (Set.Iio t ×ˢ Set.univ) < ⊤)
      {Q : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure Q]
      (_hQz : ∀ n, ∀ᵐ ω ∂Q,
        MarkedPointProcess.seqTime (n + 1) ω = ⊤ → MarkedPointProcess.seqMark (n + 1) ω = z₀),
      letI := fun n => MarkedPointProcess.isMarkovKernel_girsanovKernel (G n) (hy n) (hadm n)
      Q = MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel (G n) (y n)) μ₀ ↔
        Q.map (fun ω => ω 0) = μ₀ ∧
        ∀ n, ∀ᵐ x ∂(Q.map (MarkedPointProcess.mppHist MarkedPointProcess.seqTime
            MarkedPointProcess.seqMark n)),
          MarkedPointProcess.markedHazard (condDistrib
              (MarkedPointProcess.mppNext MarkedPointProcess.seqTime MarkedPointProcess.seqMark n)
              (MarkedPointProcess.mppHist MarkedPointProcess.seqTime MarkedPointProcess.seqMark n)
              Q x) =
            (MarkedPointProcess.markedHazard (G n x)).withDensity fun q => y n (x, q) :=
  _root_.ProbabilityTheory.MarkedPointProcess.eq_mppLaw_girsanovKernel_iff

public theorem problem_klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum :
    ∀ {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
      {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} [MeasurableSingletonClass E]
      [∀ n, IsMarkovKernel (G n)]
      {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (_hy : ∀ n, Measurable (y n)) {z₀ : E}
      (_hadm : ∀ n x, MarkedPointProcess.GirsanovAdmissible (G n x) (fun q => y n (x, q)) z₀)
      {ε C : ℝ≥0} (_hε : ε ≠ 0) (_hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (_hyC : ∀ n p, y n p ≤ C)
      (n : ℕ),
      letI := fun k => MarkedPointProcess.isMarkovKernel_girsanovKernel (G k) (_hy k) (_hadm k)
      InformationTheory.klDiv
          ((MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel (G n) (y n))
            μ₀).map (MarkedPointProcess.mppHist MarkedPointProcess.seqTime
              MarkedPointProcess.seqMark n))
          ((MarkedPointProcess.mppLaw G μ₀).map (MarkedPointProcess.mppHist
            MarkedPointProcess.seqTime MarkedPointProcess.seqMark n)) =
        ∑ k ∈ Finset.range n, ∫⁻ ω, (∫⁻ p in Set.Iio (MarkedPointProcess.seqTime (k + 1) ω) ×ˢ
            Set.univ, ENNReal.ofReal (InformationTheory.klFun (y k (MarkedPointProcess.mppHist
              MarkedPointProcess.seqTime MarkedPointProcess.seqMark k ω, p)).toReal)
            ∂MarkedPointProcess.markedHazard (G k (MarkedPointProcess.mppHist
              MarkedPointProcess.seqTime MarkedPointProcess.seqMark k ω)))
          ∂MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel (G n) (y n)) μ₀ :=
  _root_.ProbabilityTheory.MarkedPointProcess.klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum

public theorem problem_exists_condExp_mppRepresentation_isometry_of_memLp :
    ∀ {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      {_mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
      [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
      (_hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
      (_hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
        condDistrib (MarkedPointProcess.mppNext T Z k) (MarkedPointProcess.mppHist T Z k) P
          (MarkedPointProcess.mppHist T Z k ω) ({s} ×ˢ Set.univ) = 0)
      (_hexpl : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => T n ω) Filter.atTop (nhds ⊤))
      {h : Ω → ℝ} (_hh : MemLp h 2 P),
      ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
        Measurable[(MarkedPointProcess.mppFiltration hT hZ).predictable.prod inferInstance] W ∧
        (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
          IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Set.Iic t ×ˢ Set.univ)
            (MarkedPointProcess.mppCounting T Z ω) ∧
          IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Set.Iic t ×ˢ Set.univ)
            (MarkedPointProcess.mppCompensator T Z P ω)) ∧
        (∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P, T 0 ω ≤ t →
          (P[h | MarkedPointProcess.mppFiltration hT hZ t]) ω =
            (P[h | MeasurableSpace.comap (MarkedPointProcess.mppHist T Z 0) inferInstance]) ω +
              MarkedPointProcess.mppCompensatedIntegral T Z P W (Set.Iic t ×ˢ Set.univ) ω) ∧
        (∀ t, t ≠ ⊤ →
          ∫⁻ ω, ENNReal.ofReal
              (MarkedPointProcess.mppCompensatedIntegral T Z P W (Set.Iic t ×ˢ Set.univ) ω ^ 2)
              ∂P =
            ∫⁻ ω, ∫⁻ q in Set.Iic t ×ˢ Set.univ, ENNReal.ofReal (W ((q.1, ω), q.2) ^ 2)
              ∂(MarkedPointProcess.mppCompensator T Z P ω) ∂P) ∧
        (∀ t, t ≠ ⊤ →
          ∫⁻ ω in {ω | T 0 ω ≤ t}, ENNReal.ofReal
              (((P[h | MarkedPointProcess.mppFiltration hT hZ t]) ω -
                (P[h | MeasurableSpace.comap (MarkedPointProcess.mppHist T Z 0) inferInstance])
                  ω) ^ 2) ∂P =
            ∫⁻ ω, ∫⁻ q in Set.Iic t ×ˢ Set.univ, ENNReal.ofReal (W ((q.1, ω), q.2) ^ 2)
              ∂(MarkedPointProcess.mppCompensator T Z P ω) ∂P) :=
  _root_.ProbabilityTheory.MarkedPointProcess.exists_condExp_mppRepresentation_isometry_of_memLp

public theorem problem_exists_mppRepresentation_of_martingale :
    ∀ {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      {_mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
      [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
      (_hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
      (_hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
        condDistrib (MarkedPointProcess.mppNext T Z k) (MarkedPointProcess.mppHist T Z k) P
          (MarkedPointProcess.mppHist T Z k ω) ({s} ×ˢ Set.univ) = 0)
      (_hexpl : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => T n ω) Filter.atTop (nhds ⊤))
      (_hT0 : ∀ᵐ ω ∂P, T 0 ω = 0) {M : ℝ≥0 → Ω → ℝ}
      (_hM : Martingale M (MarkedPointProcess.mppFiltrationNNReal hT hZ) P),
      ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
        Measurable[(MarkedPointProcess.mppFiltration hT hZ).predictable.prod inferInstance] W ∧
        (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
          IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Set.Iic t ×ˢ Set.univ)
            (MarkedPointProcess.mppCounting T Z ω) ∧
          IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Set.Iic t ×ˢ Set.univ)
            (MarkedPointProcess.mppCompensator T Z P ω)) ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
          M t ω = M 0 ω + MarkedPointProcess.mppCompensatedIntegral T Z P W
            (Set.Iic (t : ℝ≥0∞) ×ˢ Set.univ) ω :=
  _root_.ProbabilityTheory.MarkedPointProcess.exists_mppRepresentation_of_martingale

public theorem problem_uniformIntegrable_iff_girsanovKernel_absolutelyContinuous :
    ∀ {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
      {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} [∀ n, IsMarkovKernel (G n)]
      [∀ n, IsMarkovKernel (MarkedPointProcess.girsanovKernel (G n) (y n))]
      {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
      {L : ℝ≥0 → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞} (_hy : ∀ n, Measurable (y n))
      (_hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
      (_hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(MarkedPointProcess.mppLaw
          (fun n => MarkedPointProcess.girsanovKernel (G n) (y n)) μ₀),
        ∃ n, (t : ℝ≥0∞) < MarkedPointProcess.seqTime n ω)
      (_hLm : ∀ t, StronglyMeasurable[MarkedPointProcess.mppFiltrationNNReal
        (MarkedPointProcess.measurable_seqTime (E := E)) MarkedPointProcess.measurable_seqMark t]
          fun ω => (L t ω).toReal)
      (_hL : ∀ t, L t =ᵐ[MarkedPointProcess.mppLaw G μ₀]
        MarkedPointProcess.mppGirsanovDensityAt G y t),
      UniformIntegrable (fun t ω => (L t ω).toReal) 1 (MarkedPointProcess.mppLaw G μ₀) ↔
        (MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel (G n) (y n))
            μ₀).trim (iSup_le (MarkedPointProcess.mppFiltrationNNReal
              (MarkedPointProcess.measurable_seqTime (E := E))
              MarkedPointProcess.measurable_seqMark).le) ≪
          (MarkedPointProcess.mppLaw G μ₀).trim (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) :=
  MarkedPointProcess.uniformIntegrable_iff_girsanovKernel_absolutelyContinuous

public theorem problem_girsanovKernel_poissonMPPKernel_equivalent_of_hellinger :
    ∀ {E : Type*} [MeasurableSpace E] {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}
      {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] [IsFiniteMeasure ν]
      [MeasurableSingletonClass E] (z₀ : E) (_hφ : Measurable φ) (_hε : ε ≠ 0) (_hC : C ≠ ⊤)
      (_hφε : ∀ q, ε ≤ φ q) (_hφC : ∀ q, φ q ≤ C)
      [∀ n, IsMarkovKernel (MarkedPointProcess.girsanovKernel
        (MarkedPointProcess.poissonMPPKernel ν z₀ n) fun p => φ p.2)]
      {s₀ : ℝ≥0∞} (_hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
      (_hHel : ∫⁻ q in Set.Ioi s₀ ×ˢ Set.univ, ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2)
        ∂(MarkedPointProcess.ennvolume.prod ν) ≠ ⊤),
      (MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel
          (MarkedPointProcess.poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) ≪
        (MarkedPointProcess.mppLaw (MarkedPointProcess.poissonMPPKernel ν z₀) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) ∧
      (MarkedPointProcess.mppLaw (MarkedPointProcess.poissonMPPKernel ν z₀) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) ≪
        (MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel
          (MarkedPointProcess.poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) :=
  MarkedPointProcess.girsanovKernel_poissonMPPKernel_equivalent_of_hellinger

public theorem problem_girsanovKernel_poissonMPPKernel_mutuallySingular :
    ∀ {E : Type*} [MeasurableSpace E] {ν : Measure E} {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}
      {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] [IsFiniteMeasure ν]
      [MeasurableSingletonClass E] (z₀ : E) (_hφ : Measurable φ) (_hε : ε ≠ 0) (_hC : C ≠ ⊤)
      (_hφε : ∀ q, ε ≤ φ q) (_hφC : ∀ q, φ q ≤ C)
      [∀ n, IsMarkovKernel (MarkedPointProcess.girsanovKernel
        (MarkedPointProcess.poissonMPPKernel ν z₀ n) fun p => φ p.2)]
      {s₀ : ℝ≥0∞} (_hμ₀ : ∀ᵐ q ∂μ₀, q.1 = s₀)
      (_hHinf : ∫⁻ q in Set.Ioi s₀ ×ˢ Set.univ, ENNReal.ofReal ((√(φ q).toReal - 1) ^ 2)
        ∂(MarkedPointProcess.ennvolume.prod ν) = ⊤),
      (MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel
          (MarkedPointProcess.poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) ⟂ₘ
        (MarkedPointProcess.mppLaw (MarkedPointProcess.poissonMPPKernel ν z₀) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) :=
  MarkedPointProcess.girsanovKernel_poissonMPPKernel_mutuallySingular

public theorem problem_girsanovKernel_poissonMPPKernel_equivalent_iff :
    ∀ {E : Type*} [MeasurableSpace E] {ν : Measure E}
      {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C : ℝ≥0∞}
      [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
      [IsProbabilityMeasure μ₀] (z₀ : E) (_hy : ∀ n, Measurable (y n)) (_hε : ε ≠ 0)
      (_hC : C ≠ ⊤) (_hyε : ∀ n p, ε ≤ y n p) (_hyC : ∀ n p, y n p ≤ C)
      [∀ n, IsMarkovKernel (MarkedPointProcess.girsanovKernel
        (MarkedPointProcess.poissonMPPKernel ν z₀ n) (y n))],
      ((MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel
          (MarkedPointProcess.poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) ≪
        (MarkedPointProcess.mppLaw (MarkedPointProcess.poissonMPPKernel ν z₀) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) ∧
      (MarkedPointProcess.mppLaw (MarkedPointProcess.poissonMPPKernel ν z₀) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) ≪
        (MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel
          (MarkedPointProcess.poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le)) ↔
      MarkedPointProcess.IsMPPHellingerFinite ν y
          (MarkedPointProcess.mppLaw (MarkedPointProcess.poissonMPPKernel ν z₀) μ₀) ∧
        MarkedPointProcess.IsMPPHellingerFinite ν y
          (MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel
            (MarkedPointProcess.poissonMPPKernel ν z₀ n) (y n)) μ₀) :=
  MarkedPointProcess.girsanovKernel_poissonMPPKernel_equivalent_iff

public theorem problem_girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_subset :
    ∀ {E : Type*} [MeasurableSpace E] {ν : Measure E}
      {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C : ℝ≥0∞}
      [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n))
      (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
      {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
      {τ : (ℕ → ℝ≥0∞ × E) → WithTop ℝ≥0}
      (hτ : IsStoppingTime (MarkedPointProcess.mppFiltrationNNReal
        (MarkedPointProcess.measurable_seqTime (E := E)) MarkedPointProcess.measurable_seqMark) τ)
      {F : Set (ℕ → ℝ≥0∞ × E)} (_hF : MeasurableSet[hτ.measurableSpace] F)
      (_hFτ : F ⊆ {ω | τ ω ≠ ⊤}),
      letI := fun n => MarkedPointProcess.isMarkovKernel_girsanovKernel
        (MarkedPointProcess.poissonMPPKernel ν z₀ n) (hy n)
        fun x => MarkedPointProcess.girsanovAdmissible_poissonNextKernel z₀ hε hC
          (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
      MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel
          (MarkedPointProcess.poissonMPPKernel ν z₀ n) (y n)) μ₀ F =
        ∫⁻ ω in F, MarkedPointProcess.poissonPredGirsanovDensityAt ν y (τ ω) ω
          ∂(MarkedPointProcess.mppLaw (MarkedPointProcess.poissonMPPKernel ν z₀) μ₀) :=
  MarkedPointProcess.girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_subset

public theorem problem_isLUB_integral_sub_toReal_klDiv :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
      (_hf : Measurable f) (_hexp : Integrable (fun ω => Real.exp (f ω)) P),
      IsLUB {v : ℝ | ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧
        InformationTheory.klDiv Q P ≠ ⊤ ∧ Integrable f Q ∧
          v = ∫ ω, f ω ∂Q - (InformationTheory.klDiv Q P).toReal}
        (Real.log (∫ ω, Real.exp (f ω) ∂P)) :=
  _root_.InformationTheory.isLUB_integral_sub_toReal_klDiv

public theorem problem_abs_steinSolution_succ_sub_le :
    ∀ {r : ℝ≥0} (A : Set ℕ) (_hr : 0 < r) (m : ℕ),
      |PoissonDeclumping.ChenStein.steinSolution r A (m + 2) -
          PoissonDeclumping.ChenStein.steinSolution r A (m + 1)| ≤ (1 - Real.exp (-r)) / r :=
  _root_.ProbabilityTheory.abs_steinSolution_succ_sub_le

public theorem problem_abs_measureReal_sum_mem_sub_poissonMeasure_le :
    ∀ {Ω ι : Type*} {_mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℕ} (_hXm : ∀ i, Measurable (X i))
      (_hX1 : ∀ i ω, X i ω ≤ 1) {N : ι → Finset ι} (_hN : ∀ i, i ∈ N i)
      (_hind : ∀ i, IndepFun (X i) (∑ j ∈ (N i)ᶜ, X j) P) {r : ℝ≥0} (_hr : 0 < r)
      (_hrX : (r : ℝ) = ∑ i, ∫ ω, (X i ω : ℝ) ∂P) (A : Set ℕ),
      |P.real {ω | ∑ i, X i ω ∈ A} - (poissonMeasure r).real A| ≤
        min 1 (1 / (r : ℝ)) *
          (∑ i, ∑ j ∈ N i, (∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, (X j ω : ℝ) ∂P +
            ∑ i, ∑ j ∈ (N i).erase i, ∫ ω, (X i ω * X j ω : ℝ) ∂P) :=
  _root_.ProbabilityTheory.abs_measureReal_sum_mem_sub_poissonMeasure_le

public theorem problem_cgf_sub_integral_le :
    ∀ {X : Type*} [MeasurableSpace X] {F : Measure X → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
      (_h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) (_hFm : Measurable F)
      (_hF : ∀ ξ x, |F (ξ + Measure.dirac x) - F ξ| ≤ 1) {t : ℝ} (_ht : 0 ≤ t),
      cgf (fun ω ↦ F (N ω) - ∫ ω', F (N ω') ∂P) P t ≤
        (Λ Set.univ).toReal * (Real.exp t - t - 1) :=
  _root_.ProbabilityTheory.IsPoissonRandomMeasure.cgf_sub_integral_le

public theorem problem_tendstoUniformly_cdf_of_tendsto :
    ∀ {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
      [NullSingletonClass (μ : Measure ℝ)] (_h : Filter.Tendsto μs l (nhds μ)),
      TendstoUniformly (fun i => cdf (μs i : Measure ℝ)) (cdf (μ : Measure ℝ)) l :=
  _root_.MeasureTheory.ProbabilityMeasure.tendstoUniformly_cdf_of_tendsto

public theorem problem_exists_hasPredictableIntensity :
    ∀ {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (ν : Measure E)
      [IsFiniteMeasure ν] {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0}
      (_hy : ∀ n, Measurable (y n)) {ε C : ℝ≥0} (_hε : 0 < ε) (_hyε : ∀ n p, ε ≤ y n p)
      (_hyC : ∀ n p, y n p ≤ C),
      ∃ (P : Measure (ℕ → ℝ≥0∞ × E)) (𝓕 : Filtration ℝ≥0∞ inferInstance)
        (T : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞) (Z : ℕ → (ℕ → ℝ≥0∞ × E) → E)
        (lam : (ℝ≥0∞ × (ℕ → ℝ≥0∞ × E)) × E → ℝ≥0), IsProbabilityMeasure P ∧
        (∀ τ, 0 ≤ τ → MarkedPointProcess.HasPredictableIntensity P 𝓕 (fun n => T (n + 1))
          (fun n => Z (n + 1)) ν lam τ) ∧
        (∀ ω, T 0 ω = 0) ∧ (∀ x, ε ≤ lam x ∧ lam x ≤ C) ∧
        ∀ n ω t z, T n ω < t → t ≤ T (n + 1) ω →
          lam ((t, ω), z) = y n (MarkedPointProcess.mppHist T Z n ω, (t, z)) :=
  _root_.ProbabilityTheory.MarkedPointProcess.exists_hasPredictableIntensity

public theorem problem_integral_apply_path_of_ae_finite :
    ∀ {Ω E V : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [NormedAddCommGroup V]
      [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
      [SecondCountableTopology V] {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞}
      {Z : ℕ → Ω → E} {ν : Measure E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}
      (_H : MarkedPointProcess.HasPredictableIntensity P 𝓕 T Z ν lam τ)
      {c : (ℝ≥0∞ × Ω) × E → V} (_hc : Measurable[MarkedPointProcess.predictableMark 𝓕] c)
      {β : ℝ≥0∞ × Ω → V} (_hβ : Measurable[𝓕.predictable] β) [IsProbabilityMeasure P] [SFinite ν]
      (_hτ : 0 ≤ τ)
      (_hcount : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N)
      (_hcfin : ∫⁻ ω, ∫⁻ q, ‖c ((ENNReal.ofReal q.1, ω), q.2)‖ₑ *
        lam ((ENNReal.ofReal q.1, ω), q.2) ∂((volume.restrict (Set.Ioc 0 τ)).prod ν) ∂P ≠ ⊤)
      (_hβfin : ∫⁻ ω, (∫⁻ s in Set.Ioc 0 τ, ‖β (ENNReal.ofReal s, ω)‖ₑ) ∂P ≠ ⊤) (x₀ : V)
      {f : V → ℝ} {f' : V → V →L[ℝ] ℝ} (_hf : ∀ x, HasFDerivAt f (f' x) x) (_hf' : Continuous f')
      {L : ℝ} (_hL : ∀ x, ‖f' x‖ ≤ L),
      Integrable (fun ω => f (MarkedPointProcess.pathAt T Z c β x₀ τ ω)) P ∧
      ∫ ω, f (MarkedPointProcess.pathAt T Z c β x₀ τ ω) ∂P = f x₀ +
        (∫ ω, (∫ s in 0..τ, f' (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal s, ω))
          (β (ENNReal.ofReal s, ω))) ∂P) +
        ∫ ω, ∫ q, (f (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal q.1, ω) +
              c ((ENNReal.ofReal q.1, ω), q.2)) -
            f (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal q.1, ω))) *
              lam ((ENNReal.ofReal q.1, ω), q.2)
          ∂((volume.restrict (Set.Ioc 0 τ)).prod ν) ∂P :=
  MarkedPointProcess.HasPredictableIntensity.integral_apply_path_of_ae_finite

public theorem problem_apply_eq_add_sum_jump_add_integral :
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : V → ℝ}
      {f' : V → V →L[ℝ] ℝ} {U : Set V} (_hU : IsOpen U) (_hf : ∀ x ∈ U, HasFDerivAt f (f' x) x)
      (_hf' : ContinuousOn f' U) {b : ℝ → V} {τ : ℝ} (_hb : IntervalIntegrable b volume 0 τ)
      (_h0τ : 0 ≤ τ) (x₀ : V) (t : ℕ → ℝ) (j : ℕ → V) (N : ℕ) (_ht0 : ∀ i < N, 0 ≤ t i)
      (_htτ : ∀ i < N, t i ≤ τ) (_hmono : ∀ i k, i < k → k < N → t i < t k) {x : ℝ → V}
      (_hx : ∀ s ∈ Set.Icc 0 τ, x s = x₀ + ∑ i ∈ Finset.range N, (if t i < s then j i else 0) +
        ∫ r in 0..s, b r)
      (_hxU : ∀ s ∈ Set.Icc 0 τ, x s ∈ U) (_hjU : ∀ i < N, x (t i) + j i ∈ U),
      IntervalIntegrable (fun s => f' (x s) (b s)) volume 0 τ ∧
      f (x₀ + ∑ i ∈ Finset.range N, j i + ∫ r in 0..τ, b r) =
        f x₀ + ∑ i ∈ Finset.range N, (f (x (t i) + j i) - f (x (t i))) +
          ∫ s in 0..τ, f' (x s) (b s) :=
  _root_.MeasureTheory.apply_eq_add_sum_jump_add_integral

public theorem problem_eLpNorm_martingale_sq_le :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
      [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ} (_hM : Martingale M ℱ μ) {p : ℝ} (_hp : 2 ≤ p)
      (_hLp : ∀ n, MemLp (M n) (ENNReal.ofReal p) μ) (n : ℕ),
      eLpNorm (M n) (ENNReal.ofReal p) μ ^ 2 ≤ eLpNorm (M 0) (ENNReal.ofReal p) μ ^ 2 +
        ENNReal.ofReal (p - 1) *
          ∑ i ∈ Finset.range n, eLpNorm (M (i + 1) - M i) (ENNReal.ofReal p) μ ^ 2 :=
  _root_.ProbabilityTheory.eLpNorm_martingale_sq_le

public theorem problem_strictPast_eq_iSup :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {σ : ℕ → Ω → WithTop ℝ≥0}
      {τ : Ω → WithTop ℝ≥0} (h : TauCeti.IsAnnouncingSequence ℱ σ τ),
      ℱ.strictPast τ = ⨆ n, (h.isStoppingTime n).measurableSpace :=
  _root_.TauCeti.IsAnnouncingSequence.strictPast_eq_iSup

public theorem problem_isPredictableTime_debut :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [SFinite P]
      [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : Set (ℝ≥0 × Ω)}
      (_hA : MeasurableSet[𝓕.predictable] A)
      (_hgraph : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, TauCeti.debut A ω = t → (t, ω) ∈ A),
      MeasureTheory.IsPredictableTime 𝓕 (TauCeti.debut A) :=
  _root_.MeasurableSet.isPredictableTime_debut

public theorem problem_exists_ae_tendsto_of_isRightContinuous :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
      {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (_hX : Supermartingale X 𝓕 μ)
      (_hbdd : BddAbove (Set.range fun t ↦ ∫ ω, (X t ω)⁻ ∂μ))
      (_hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)),
      ∃ Y : Ω → ℝ, StronglyMeasurable[⨆ t, 𝓕 t] Y ∧ Integrable Y μ ∧
        ∀ᵐ ω ∂μ, Filter.Tendsto (X · ω) Filter.atTop (nhds (Y ω)) :=
  _root_.MeasureTheory.Supermartingale.exists_ae_tendsto_of_isRightContinuous

public theorem problem_condExp_stoppedValueTerminal_ae_le_restrict_le :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
      {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {Y : Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}
      (_hX : Supermartingale X 𝓕 μ) (_hprog : IsStronglyProgressive 𝓕 X)
      (_hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (_hXY : ∀ t, μ[Y | 𝓕 t] ≤ᵐ[μ] X t)
      (hσ : IsStoppingTime 𝓕 σ) (_hτ : IsStoppingTime 𝓕 τ),
      μ[stoppedValueTerminal X (𝓕.limitProcess X μ) τ | hσ.measurableSpace]
        ≤ᵐ[μ.restrict {ω | σ ω ≤ τ ω}] stoppedValueTerminal X (𝓕.limitProcess X μ) σ :=
  _root_.MeasureTheory.Supermartingale.condExp_stoppedValueTerminal_ae_le_restrict_le

public theorem problem_isUniformlyIntegrableMartingale_iff_uniformIntegrable_stoppedValue :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {μ : Measure Ω}
      {X : ℝ≥0 → Ω → ℝ} [IsFiniteMeasure μ]
      (_hloc : LocallyStopped (IsUniformlyIntegrableMartingale · 𝓕 μ) 𝓕 X μ)
      (_hadp : StronglyAdapted 𝓕 X) (_hcadlag : ∀ ω, IsCadlag (X · ω)),
      IsUniformlyIntegrableMartingale X 𝓕 μ ↔ UniformIntegrable
        (fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ ∧ ∀ ω, τ ω ≠ ⊤} ↦
          stoppedValue X τ.val) 1 μ :=
  _root_.MeasureTheory.isUniformlyIntegrableMartingale_iff_uniformIntegrable_stoppedValue

public theorem problem_isUniformlyIntegrableMartingale_iff_integral_stoppedValueTerminal :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
      {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} [IsFiniteMeasure μ] (_hadp : StronglyAdapted 𝓕 X)
      (_hcadlag : ∀ ω, IsCadlag (X · ω))
      (_hξ : ∀ᵐ ω ∂μ, Filter.Tendsto (X · ω) Filter.atTop (nhds (ξ ω))),
      IsUniformlyIntegrableMartingale X 𝓕 μ ↔ ∀ τ, IsStoppingTime 𝓕 τ →
        Integrable (stoppedValueTerminal X ξ τ) μ ∧
          ∫ ω, stoppedValueTerminal X ξ τ ω ∂μ = ∫ ω, X 0 ω ∂μ :=
  _root_.MeasureTheory.isUniformlyIntegrableMartingale_iff_integral_stoppedValueTerminal

public theorem problem_existsUnique_isIncreasingProcess_sub :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ}
      (_hA : IsFiniteVariationProcess ℱ A),
      ∃! BC : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ),
        IsIncreasingProcess ℱ BC.1 ∧ IsIncreasingProcess ℱ BC.2 ∧ A = BC.1 - BC.2 ∧
          BC.1 + BC.2 = variationProcess A :=
  _root_.MeasureTheory.IsFiniteVariationProcess.existsUnique_isIncreasingProcess_sub

public theorem problem_isStronglyPredictable_variationProcess :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ}
      (_hA : IsStronglyPredictable ℱ A) (_hc : ∀ ω, IsRightContinuous (A · ω)),
      IsStronglyPredictable ℱ (variationProcess A) :=
  _root_.MeasureTheory.IsStronglyPredictable.variationProcess

public theorem problem_isUniformlyIntegrableMartingale_indicator_le_iff :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {μ : Measure Ω}
      {T : Ω → WithTop ℝ≥0} {Z : Ω → ℝ} [IsFiniteMeasure μ] (hT : IsStoppingTime 𝓕 T)
      (_hZm : StronglyMeasurable[hT.measurableSpace] Z) (_hZ : Integrable Z μ),
      IsUniformlyIntegrableMartingale
          (fun t : ℝ≥0 ↦ {ω | T ω ≤ (t : WithTop ℝ≥0)}.indicator Z) 𝓕 μ ↔
        ∀ᵐ ω ∂μ, 0 < T ω → T ω < ⊤ → μ[Z | 𝓕.strictPast T] ω = 0 :=
  _root_.MeasureTheory.IsStoppingTime.isUniformlyIntegrableMartingale_indicator_le_iff

public theorem problem_isStronglyPredictable_leftLim :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
      (_hX : Adapted 𝓕 X) (_hc : ∀ ω, IsCadlag (X · ω)),
      IsStronglyPredictable 𝓕 fun t ω ↦ Function.leftLim (X · ω) t :=
  _root_.MeasureTheory.Adapted.isStronglyPredictable_leftLim

public theorem problem_isCompensator_iff :
    ∀ {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
      {A B : ℝ≥0 → Ω → ℝ} [IsFiniteMeasure P] (_hA : IsIncreasingProcess ℱ A)
      (_hAl : LocallyStopped (IsIntegrableIncreasingProcess ℱ · P) ℱ A P)
      (_hB : IsIncreasingProcess ℱ B)
      (_hBl : LocallyStopped (IsIntegrableIncreasingProcess ℱ · P) ℱ B P),
      IsCompensator ℱ A B P ↔ IsStronglyPredictable ℱ B ∧ A 0 =ᵐ[P] B 0 ∧
        LocallyStopped (IsUniformlyIntegrableMartingale · ℱ P) ℱ (A - B) P :=
  MeasureTheory.isCompensator_iff

public theorem problem_eLpNorm_compensatedL2Integral :
    ∀ {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
      {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞} [SigmaFinite ν] {H : (ℝ≥0 × Ω) × E → ℝ} [IsFiniteMeasure P]
      (_h : MarkedPointProcess.HasRandomMeasureIntensity P ℱ ξ ν ψ)
      (_hξ : MarkedPointProcess.IsAdaptedRandomMeasure P ℱ ξ)
      (_hs : ∀ᵐ ω ∂P, MarkedPointProcess.IsTimeSimple (ξ ω))
      (_hH : Measurable[ℱ.predictable.prod inferInstance] H)
      (_hH2 : MemLp H 2 (MarkedPointProcess.compensatorMeasure P ν ψ)),
      eLpNorm (MarkedPointProcess.compensatedL2Integral P ξ ν ψ H) 2 P =
        eLpNorm H 2 (MarkedPointProcess.compensatorMeasure P ν ψ) :=
  MarkedPointProcess.HasRandomMeasureIntensity.eLpNorm_compensatedL2Integral

public theorem problem_isPoissonRandomMeasure :
    ∀ {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
      [IsProbabilityMeasure P] [SigmaFinite ν]
      (_h : MarkedPointProcess.HasRandomMeasureIntensity P ℱ ξ ν 1) (_hξ : Measurable ξ)
      (_hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
      (_hsimple : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ ω ({t} ×ˢ Set.univ) ≤ 1),
      TauCeti.Probability.IsPoissonRandomMeasure P ξ (TauCeti.nnvolume.prod ν) :=
  MarkedPointProcess.HasRandomMeasureIntensity.isPoissonRandomMeasure

public theorem problem_trim_iSup_mppLaw_hawkesFactor_mutuallySingular :
    ∀ {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {ν : Measure E}
      [IsFiniteMeasure ν] {μ : E → ℝ≥0∞} {h : ℝ≥0∞ × E × E → ℝ≥0∞} (z₀ : E)
      (_hμ : Measurable μ) (_hh : Measurable h) (_hμfin : ∫⁻ z, μ z ∂ν ≠ ⊤)
      (_hμpos : ∫⁻ z, μ z ∂ν ≠ 0) {c : ℝ≥0∞} (_hc : c < 1)
      (_hhc : ∀ z', ∫⁻ q, h (q.1, q.2, z') ∂(MarkedPointProcess.ennvolume.prod ν) ≤ c)
      (_hμtop : ∀ z, μ z ≠ ⊤) (_hhtop : ∀ q, h q ≠ ⊤)
      [∀ n, IsMarkovKernel (MarkedPointProcess.girsanovKernel
        (MarkedPointProcess.poissonMPPKernel ν z₀ n) (MarkedPointProcess.hawkesFactor μ h n))]
      (_hnot : ¬ ((∀ᵐ z ∂ν, μ z = 1) ∧
        ∀ᵐ z' ∂ν, ∫⁻ q, h (q.1, q.2, z') ∂(MarkedPointProcess.ennvolume.prod ν) = 0)),
      (MarkedPointProcess.mppLaw (fun n => MarkedPointProcess.girsanovKernel
          (MarkedPointProcess.poissonMPPKernel ν z₀ n) (MarkedPointProcess.hawkesFactor μ h n))
          (Measure.dirac (0, z₀))).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) ⟂ₘ
        (MarkedPointProcess.mppLaw (MarkedPointProcess.poissonMPPKernel ν z₀)
          (Measure.dirac (0, z₀))).trim
          (iSup_le (MarkedPointProcess.mppFiltrationNNReal
            (MarkedPointProcess.measurable_seqTime (E := E))
            MarkedPointProcess.measurable_seqMark).le) :=
  MarkedPointProcess.trim_iSup_mppLaw_hawkesFactor_mutuallySingular

public theorem problem_iSup_mppIntensityEnergy_sub_eq_zero_iff :
    ∀ {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
      {ν : Measure E} {𝓕 𝓖 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
      {a b : (ℝ≥0∞ × Ω) × E → ℝ≥0} [IsFiniteMeasure P] [IsFiniteMeasure ν]
      (_hG : ∀ τ : ℝ, MarkedPointProcess.HasPredictableIntensity P 𝓖 T Z ν a τ)
      (_hF : ∀ τ : ℝ, MarkedPointProcess.HasPredictableIntensity P 𝓕 T Z ν b τ) (_hle : 𝓕 ≤ 𝓖)
      (_hfin : ∀ S : ℝ, MarkedPointProcess.mppIntensityEnergy P ν S a ≠ ⊤),
      ⨆ S : ℝ, MarkedPointProcess.mppIntensityEnergy P ν S a -
          MarkedPointProcess.mppIntensityEnergy P ν S b = 0 ↔
        ∀ S : ℝ, a =ᵐ[MarkedPointProcess.mppHorizonMeasure P ν S] b :=
  MarkedPointProcess.iSup_mppIntensityEnergy_sub_eq_zero_iff

public theorem problem_hasIndepIncrements_levyJumpProcess :
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
      {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ ι)}
      [SigmaFinite ν]
      (_h : TauCeti.Probability.IsPoissonRandomMeasure P N (TauCeti.nnvolume.prod ν))
      (_hν : MarkedPointProcess.IsLevyMeasure ν),
      HasIndepIncrements (MarkedPointProcess.levyJumpProcess P N ν) P :=
  MarkedPointProcess.IsPoissonRandomMeasure.hasIndepIncrements_levyJumpProcess

public theorem problem_clockMarkInverse_clockMarkPath_of_mem :
    ∀ {E : Type*} [MeasurableSpace E] {θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞}
      {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}
      (_hθ : ∀ t, Measurable[MarkedPointProcess.mppFiltration
        (MarkedPointProcess.measurable_cutTime (E := E)) MarkedPointProcess.measurable_seqMark t]
        fun ω => θ ω t)
      (_hleft : ∀ n x (q : ℝ≥0∞ × E), ginv n (x, q.1, g n (x, q)) = q.2) (z₀ : E)
      {ω : ℕ → ℝ≥0∞ × E} (_h1 : ω ∈ MarkedPointProcess.mppIncreasing MarkedPointProcess.seqTime)
      (_h2 : MarkedPointProcess.seqTime 0 ω = 0),
      MarkedPointProcess.clockMarkInverse θ ginv z₀ (MarkedPointProcess.clockMarkPath θ g ω) = ω :=
  MarkedPointProcess.clockMarkInverse_clockMarkPath_of_mem

public theorem problem_sq_integral_norm_fourier_le :
    ∀ {K K' : ℝ → ℂ} (_hd : ∀ x, HasDerivAt K (K' x) x) (_h1 : Integrable K) (_h2 : MemLp K 2)
      (_h1' : Integrable K') (_h2' : MemLp K' 2),
      Integrable (FourierTransform.fourier K) ∧
        (∫ x, ‖FourierTransform.fourier K x‖) ^ 2 ≤ √(∫ x, ‖K x‖ ^ 2) * √(∫ x, ‖K' x‖ ^ 2) :=
  _root_.MeasureTheory.sq_integral_norm_fourier_le

public theorem problem_exists_symm_step_kernel_of_bounds :
    ∀ {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
      (_hsmall : ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (κ : X → Fin m), Measurable κ ∧
        ∀ i, ρ.real (κ ⁻¹' {i}) ≤ η)
      {f : X × X → ℝ} (_mf : Measurable f) (_hs : ∀ x y, f (x, y) = f (y, x)) {M : ℝ}
      (_hM0 : 0 ≤ M) (_hM : ∀ p, |f p| ≤ M) {v : ℝ} (_hv : 0 < v)
      (_h2 : ∫ p, f p ^ 2 ∂(ρ.prod ρ) = v) {r η : ℝ} (_hr0 : 0 ≤ r)
      (_hr : ∀ᵐ x ∂ρ, ∫ y, f (x, y) ^ 2 ∂ρ ≤ r) (_hη : 0 < η)
      (_hop : ∀ u : X → ℝ, Measurable u → (∃ B, ∀ x, |u x| ≤ B) →
        ∫ x, (∫ y, f (x, y) * u y ∂ρ) ^ 2 ∂ρ ≤ η ^ 2 * ∫ x, u x ^ 2 ∂ρ) {δ : ℝ} (_hδ : 0 < δ)
      {q : ℝ} (_hq : 1 < q),
      ∃ (n : ℕ) (π : X → Fin n) (A : Fin n → Fin n → ℝ), Measurable π ∧
        (∀ a b, A a b = A b a) ∧ (∀ a, A a a = 0) ∧ (∀ a b, |A a b| ≤ q * M) ∧
        (∀ a, ∑ b, A a b ^ 2 * MeasureTheory.cellWeight ρ π b ≤ q ^ 2 * r) ∧
        (∀ ξ : Fin n → ℝ, ∑ a, MeasureTheory.cellWeight ρ π a *
            (∑ b, A a b * (MeasureTheory.cellWeight ρ π b * ξ b)) ^ 2 ≤
          q ^ 2 * η ^ 2 * ∑ a, MeasureTheory.cellWeight ρ π a * ξ a ^ 2) ∧
        ∑ a, MeasureTheory.cellWeight ρ π a *
          ∑ b, A a b ^ 2 * MeasureTheory.cellWeight ρ π b = v ∧
        ∫ p, |f p - A (π p.1) (π p.2)| ∂(ρ.prod ρ) ≤ δ :=
  _root_.MeasureTheory.exists_symm_step_kernel_of_bounds

public theorem problem_marking :
    ∀ {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F]
      {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
      {ν : Measure E} {τ : ℝ} [SFinite P] [SFinite ν] {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0}
      (_H : MarkedPointProcess.HasPredictableIntensity P 𝓕 T Z ν lam τ) (ρ : Measure F)
      [IsProbabilityMeasure ρ],
      MarkedPointProcess.HasPredictableIntensity (P.prod (Measure.infinitePi fun _ : ℕ => ρ))
        (MarkedPointProcess.markFiltration 𝓕 T) (fun n p => T n p.1)
        (fun n p => (Z n p.1, p.2 n)) (ν.prod ρ) (fun x => lam ((x.1.1, x.1.2.1), x.2.1)) τ :=
  _root_.ProbabilityTheory.MarkedPointProcess.HasPredictableIntensity.marking

public theorem problem_thin :
    ∀ {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
      {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {ν : Measure E}
      {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ} [SFinite P] [SFinite ν]
      (_H : MarkedPointProcess.HasPredictableIntensity P 𝓕 T Z ν lam τ) (K : ℝ≥0),
      MarkedPointProcess.HasPredictableIntensity (P.prod MarkedPointProcess.thinLaw)
        (MarkedPointProcess.markFiltration 𝓕 T) (MarkedPointProcess.thinTime T Z lam K)
        (MarkedPointProcess.thinMark T Z lam K) ν
        (fun x => min (lam ((x.1.1, x.1.2.1), x.2)) K) τ :=
  _root_.ProbabilityTheory.MarkedPointProcess.HasPredictableIntensity.thin

public theorem problem_super :
    ∀ {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {Ω' : Type*}
      {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
      [IsProbabilityMeasure P'] {𝓕 : Filtration ℝ≥0∞ mΩ} {𝓖 : Filtration ℝ≥0∞ mΩ'}
      {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {T' : ℕ → Ω' → ℝ≥0∞} {Z' : ℕ → Ω' → E} {ν : Measure E}
      [SFinite ν] {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {lam' : (ℝ≥0∞ × Ω') × E → ℝ≥0} {τ : ℝ}
      {D : Set (ℝ≥0∞ × E)} (_H : MarkedPointProcess.HasPredictableIntensity P 𝓕 T Z ν lam τ)
      (_H' : MarkedPointProcess.HasPredictableIntensity P' 𝓖 T' Z' ν lam' τ)
      (_hN : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal τ ↔ n < N)
      (_hN' : ∀ᵐ ω' ∂P', ∃ N : ℕ, ∀ n, T' n ω' ≤ ENNReal.ofReal τ ↔ n < N)
      (_hD : MeasurableSet D),
      MarkedPointProcess.HasPredictableIntensity (P.prod P')
        (MarkedPointProcess.prodFiltration 𝓕 𝓖) (MarkedPointProcess.superTime T Z T' Z' D)
        (MarkedPointProcess.superMark T Z T' Z' D) ν
        (fun x => lam ((x.1.1, x.1.2.1), x.2) +
          D.indicator (fun _ => lam' ((x.1.1, x.1.2.2), x.2)) (x.1.1, x.2)) τ :=
  _root_.ProbabilityTheory.MarkedPointProcess.HasPredictableIntensity.super

public theorem problem_lintegral_pointCount_pow_ne_top :
    ∀ {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
      [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
      {ν : Measure E} [IsFiniteMeasure ν] {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}
      (_H : MarkedPointProcess.HasPredictableIntensity P 𝓕 T Z ν lam τ) {C : ℝ≥0}
      (_hC : ∀ x, lam x ≤ C) (p : ℕ),
      ∫⁻ ω, (1 + ∑' n, (if T n ω ≤ ENNReal.ofReal τ then 1 else 0)) ^ p ∂P ≠ ⊤ :=
  ProbabilityTheory.MarkedPointProcess.HasPredictableIntensity.lintegral_pointCount_pow_ne_top

public theorem problem_integral_apply_path_of_growth :
    ∀ {Ω E V : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
      {ν : Measure E} [IsFiniteMeasure ν] {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}
      (_H : MarkedPointProcess.HasPredictableIntensity P 𝓕 T Z ν lam τ) {C : ℝ≥0}
      (_hC : ∀ x, lam x ≤ C) [NormedAddCommGroup V] [NormedSpace ℝ V]
      {c : (ℝ≥0∞ × Ω) × E → V} {β : ℝ≥0∞ × Ω → V} {c₀ b₀ : ℝ} [CompleteSpace V]
      [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
      (_hc : Measurable[MarkedPointProcess.predictableMark 𝓕] c)
      (_hβ : Measurable[𝓕.predictable] β) (_hc₀ : ∀ x, ‖c x‖ ≤ c₀) (_hb₀ : ∀ x, ‖β x‖ ≤ b₀)
      (_hτ : 0 ≤ τ) (x₀ : V) {f : V → ℝ} {f' : V → V →L[ℝ] ℝ}
      (_hf : ∀ x, HasFDerivAt f (f' x) x) (_hf' : Continuous f') {L : ℝ} {p : ℕ}
      (_hL : ∀ x, ‖f' x‖ ≤ L * (1 + ‖x‖) ^ p),
      Integrable (fun ω => f (MarkedPointProcess.pathAt T Z c β x₀ τ ω)) P ∧
      Integrable (fun r : Ω × ℝ =>
        f' (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal r.2, r.1))
          (β (ENNReal.ofReal r.2, r.1))) (P.prod (volume.restrict (Set.Ioc 0 τ))) ∧
      Integrable (fun r : Ω × (ℝ × E) =>
        (f (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal r.2.1, r.1) +
            c ((ENNReal.ofReal r.2.1, r.1), r.2.2)) -
          f (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal r.2.1, r.1))) *
          lam ((ENNReal.ofReal r.2.1, r.1), r.2.2))
        (P.prod ((volume.restrict (Set.Ioc 0 τ)).prod ν)) ∧
      ∫ ω, f (MarkedPointProcess.pathAt T Z c β x₀ τ ω) ∂P = f x₀ +
        (∫ ω, (∫ s in 0..τ, f' (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal s, ω))
          (β (ENNReal.ofReal s, ω))) ∂P) +
        ∫ ω, ∫ q, (f (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal q.1, ω) +
              c ((ENNReal.ofReal q.1, ω), q.2)) -
            f (MarkedPointProcess.leftPath T Z c β x₀ (ENNReal.ofReal q.1, ω))) *
              lam ((ENNReal.ofReal q.1, ω), q.2)
          ∂((volume.restrict (Set.Ioc 0 τ)).prod ν) ∂P :=
  _root_.ProbabilityTheory.MarkedPointProcess.HasPredictableIntensity.integral_apply_path_of_growth

public theorem problem_exists_measurableEquiv_of_ae_leftInverse :
    ∀ {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableSpace Y] [StandardBorelSpace Y] (_hX : ¬ Countable X) (_hY : ¬ Countable Y)
      {κ : A → Measure X} {ρ : A → Measure Y} {μ : Measure X} {μ' : Measure Y} [SFinite μ]
      [SFinite μ'] (_hκ : ∀ a, κ a ≪ μ) (_hρ : ∀ a, ρ a ≪ μ') {u : A × X → Y} {v : A × Y → X}
      (_hu : Measurable u) (_hv : Measurable v) (_huρ : ∀ a, (κ a).map (fun x => u (a, x)) = ρ a)
      (_hvu : ∀ a, ∀ᵐ x ∂κ a, v (a, u (a, x)) = x),
      ∃ T : A × X ≃ᵐ A × Y, (∀ p, (T p).1 = p.1) ∧ (∀ a, ∀ᵐ x ∂κ a, (T (a, x)).2 = u (a, x)) ∧
        ∀ a, (κ a).map (fun x => (T (a, x)).2) = ρ a :=
  _root_.MeasureTheory.exists_measurableEquiv_of_ae_leftInverse

public theorem problem_exists_measurableEquiv_map_kernel :
    ∀ {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableSpace Y] [StandardBorelSpace Y] (_hX : ¬ Countable X) (_hY : ¬ Countable Y)
      {κ : Kernel A X} [IsSFiniteKernel κ] {ρ : Kernel A Y} [IsSFiniteKernel ρ] {μ : Measure X}
      [SFinite μ] [NullSingletonClass μ] {μ' : Measure Y} [SFinite μ'] [NullSingletonClass μ']
      (_hκ : ∀ a, κ a ≪ μ) (_hρ : ∀ a, ρ a ≪ μ') {s : A × X → ℕ} (_hs : Measurable s)
      (_hsκ : ∀ a n, κ a {x | s (a, x) ≤ n} ≠ ∞) {s' : A × Y → ℕ} (_hs' : Measurable s')
      (_hsρ : ∀ a n, ρ a {y | s' (a, y) ≤ n} ≠ ∞) (_h : ∀ a, κ a Set.univ = ρ a Set.univ),
      ∃ T : A × X ≃ᵐ A × Y, (∀ p, (T p).1 = p.1) ∧
        ∀ a, (κ a).map (fun x => (T (a, x)).2) = ρ a :=
  _root_.MeasureTheory.exists_measurableEquiv_map_kernel

public theorem problem_exists_measurableEquiv_map_withDensity :
    ∀ {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] [StandardBorelSpace X] {ν : Measure X}
      [SigmaFinite ν] [NullSingletonClass ν] {J : A × X → ℝ≥0} (_hJ : Measurable J)
      (_h : ∀ a, ∫⁻ x, J (a, x) ∂ν = ν Set.univ),
      ∃ T : A × X ≃ᵐ A × X, (∀ p, (T p).1 = p.1) ∧
        ∀ a, (ν.withDensity fun x => (J (a, x) : ℝ≥0∞)).map (fun x => (T (a, x)).2) = ν :=
  _root_.MeasureTheory.exists_measurableEquiv_map_withDensity

public theorem problem_exists_measurableEquiv_map_eq :
    ∀ {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (_hX : ¬ Countable X) (_hY : ¬ Countable Y) {μ : Measure X}
      [SigmaFinite μ] [NullSingletonClass μ] {ν : Measure Y} [SigmaFinite ν]
      [NullSingletonClass ν] (_h : μ Set.univ = ν Set.univ),
      ∃ e : X ≃ᵐ Y, μ.map e = ν :=
  _root_.MeasureTheory.exists_measurableEquiv_map_eq

public theorem problem_lintegral_ofReal_comp_sub_le_of_monotone :
    ∀ {μ : Measure ℝ} [SFinite μ] {c : ℝ → ℝ} (_hc : ConvexOn ℝ Set.univ c) (_hc0 : c 0 = 0)
      (_hcnn : ∀ z, 0 ≤ c z) {T₀ T : ℝ → ℝ} (_hT₀ : Monotone T₀) (_hT : Measurable T)
      (_hlaw : μ.map T = μ.map T₀) (_hμ : ∀ s, μ (Set.Ici s) = ∞ → μ (Set.Iio s) = 0)
      (_hν : ∀ s, μ.map T₀ (Set.Ici s) = ∞ → μ.map T₀ (Set.Iio s) = 0),
      ∫⁻ x, ENNReal.ofReal (c (x - T₀ x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (c (x - T x)) ∂μ :=
  _root_.MeasureTheory.lintegral_ofReal_comp_sub_le_of_monotone

public theorem problem_ae_eq_of_lintegral_ofReal_comp_sub_le :
    ∀ {μ : Measure ℝ} [SFinite μ] [NullSingletonClass μ] {c : ℝ → ℝ}
      (_hc : StrictConvexOn ℝ Set.univ c) (_hc0 : c 0 = 0) (_hcnn : ∀ z, 0 ≤ c z) {T₀ T : ℝ → ℝ}
      (_hT₀ : Monotone T₀) (_hT : Measurable T) (_hlaw : μ.map T = μ.map T₀)
      (_hμ : ∀ s, μ (Set.Ici s) = ∞ → μ (Set.Iio s) = 0)
      (_hν : ∀ s, μ.map T₀ (Set.Ici s) = ∞ → μ.map T₀ (Set.Iio s) = 0)
      (_hle : ∫⁻ x, ENNReal.ofReal (c (x - T x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (c (x - T₀ x)) ∂μ)
      (_hfin : ∫⁻ x, ENNReal.ofReal (c (x - T₀ x)) ∂μ ≠ ∞),
      T =ᵐ[μ] T₀ :=
  _root_.MeasureTheory.ae_eq_of_lintegral_ofReal_comp_sub_le

public theorem problem_ae_ae_eq_of_lintegral_lintegral_ofReal_comp_sub_le :
    ∀ {P : Type*} [MeasurableSpace P] {κ : Measure P} {μ : Kernel P ℝ} [IsSFiniteKernel μ]
      {c : ℝ → ℝ} (_hc : StrictConvexOn ℝ Set.univ c) (_hc0 : c 0 = 0) (_hcnn : ∀ z, 0 ≤ c z)
      {T₀ T : P → ℝ → ℝ} (_hT₀ : ∀ p, Monotone (T₀ p)) (_hT₀m : Measurable (Function.uncurry T₀))
      (_hT : Measurable (Function.uncurry T))
      (_hlaw : ∀ᵐ p ∂κ, (μ p).map (T p) = (μ p).map (T₀ p))
      (_hμ : ∀ᵐ p ∂κ, ∀ s, μ p (Set.Ici s) = ∞ → μ p (Set.Iio s) = 0)
      (_hν : ∀ᵐ p ∂κ, ∀ s, (μ p).map (T₀ p) (Set.Ici s) = ∞ → (μ p).map (T₀ p) (Set.Iio s) = 0)
      (_hdiff : ∀ᵐ p ∂κ, ∀ x, μ p {x} = 0)
      (_hle : ∫⁻ p, ∫⁻ x, ENNReal.ofReal (c (x - T p x)) ∂μ p ∂κ ≤ ∫⁻ p, ∫⁻ x, ENNReal.ofReal
          (c (x - T₀ p x)) ∂μ p ∂κ)
      (_hfin : ∫⁻ p, ∫⁻ x, ENNReal.ofReal (c (x - T₀ p x)) ∂μ p ∂κ ≠ ∞),
      ∀ᵐ p ∂κ, T p =ᵐ[μ p] T₀ p :=
  _root_.MeasureTheory.ae_ae_eq_of_lintegral_lintegral_ofReal_comp_sub_le

public theorem problem_lintegral_klFun_eq_add_klGap :
    ∀ {α : Type*} {m m₀ : MeasurableSpace α} {μ : Measure[m₀] α} (hm : m ≤ m₀)
      [SigmaFinite (μ.trim hm)] {J : α → ℝ≥0∞} (_hJ : Measurable[m₀] J) (_hJt : ∀ᵐ x ∂μ, J x ≠ ∞)
      (_hKt : ∀ᵐ x ∂μ, μ⁻[J | m] x ≠ ∞),
      ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (J x).toReal) ∂μ =
        ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (μ⁻[J | m] x).toReal) ∂μ +
        ∫⁻ x, klGap (J x) (μ⁻[J | m] x) ∂μ :=
  _root_.MeasureTheory.lintegral_klFun_eq_add_klGap

public theorem problem_lintegral_klGap_eq_zero_iff :
    ∀ {α : Type*} {m m₀ : MeasurableSpace α} {μ : Measure[m₀] α} (hm : m ≤ m₀)
      [SigmaFinite (μ.trim hm)] {J : α → ℝ≥0∞} (_hJ : Measurable[m₀] J) (_hJt : ∀ᵐ x ∂μ, J x ≠ ∞)
      (_hKt : ∀ᵐ x ∂μ, μ⁻[J | m] x ≠ ∞),
      ∫⁻ x, klGap (J x) (μ⁻[J | m] x) ∂μ = 0 ↔ J =ᵐ[μ] μ⁻[J | m] :=
  _root_.MeasureTheory.lintegral_klGap_eq_zero_iff

public theorem problem_measurable_eventually_of_ae_inverse :
    ∀ {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure Q]
      (_hPQ : P ≪ Q) (_hQP : Q ≪ P) {U V : Ω → Ω} (_hU : Measurable U) (_hV : Measurable V)
      (_hUP : P.map U ≪ P) (_hVP : P.map V ≪ P) (_hUV : ∀ᵐ ω ∂P, U (V ω) = ω)
      (_hVU : ∀ᵐ ω ∂P, V (U ω) = ω) (_hm : m ≤ mΩ) (_hm' : m' ≤ mΩ)
      (_hgen : mΩ ≤ eventuallyMeasurableSpace (m ⊔ m') (ae P))
      (_hUm : Measurable[eventuallyMeasurableSpace m (ae P), m] U)
      (_hind : Indep m (m'.comap U) Q),
      Measurable[eventuallyMeasurableSpace m (ae P), m] V :=
  _root_.MeasureTheory.measurable_eventually_of_ae_inverse

public theorem problem_exists_predictable_comp_ae_eq :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {V : Ω → Ω}
      (_hV : ∀ t, Measurable[eventuallyMeasurableSpace (ℱ t) (ae P), ℱ t] V) {X : ℝ≥0 × Ω → ℝ}
      (_hX : Measurable[ℱ.predictable] X),
      ∃ Z : ℝ≥0 × Ω → ℝ, Measurable[ℱ.predictable] Z ∧
        ∀ᵐ ω ∂P, ∀ s, Z (s, ω) = X (s, V ω) :=
  _root_.MeasureTheory.exists_predictable_comp_ae_eq

public theorem problem_exists_measure_eq_setLIntegral_of_martingale :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {D : ℕ → (ℕ → Ω) → ℝ≥0∞} (_hD : ∀ n, Measurable[firstCoordinates Ω n] (D n))
      (_h1 : ∫⁻ y, D 0 y ∂(Measure.infinitePi fun _ : ℕ => P) = 1)
      (_hmart : ∀ n A, MeasurableSet[firstCoordinates Ω n] A → ∫⁻ y in A, D (n + 1) y
          ∂(Measure.infinitePi fun _ : ℕ => P) = ∫⁻ y in A, D n y
          ∂(Measure.infinitePi fun _ : ℕ => P)),
      ∃ Q : Measure (ℕ → Ω), IsProbabilityMeasure Q ∧ ∀ n A,
        MeasurableSet[firstCoordinates Ω n] A →
        Q A = ∫⁻ y in A, D n y ∂(Measure.infinitePi fun _ : ℕ => P) :=
  _root_.ProbabilityTheory.exists_measure_eq_setLIntegral_of_martingale

public theorem problem_lintegral_exp_centered_le :
    ∀ {X : Type*} [MeasurableSpace X] [Preorder X] {μ : Measure X} [IsProbabilityMeasure μ]
      {A B : X → ℝ} (_hμ : IsHarris μ) (_hAm : Measurable A) (_hBm : Measurable B)
      (_hA : Monotone A) (_hB : Monotone B) (_hAi : Integrable A μ) (_hBi : Integrable B μ)
      (s : ℝ),
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * (A x - ∫ y, A y ∂μ))) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (s * (A x + B x - ∫ y, A y + B y ∂μ))) ∂μ :=
  _root_.ProbabilityTheory.IsHarris.lintegral_exp_centered_le

public theorem problem_variance_le_variance_add :
    ∀ {X : Type*} [MeasurableSpace X] [Preorder X] {μ : Measure X} [IsProbabilityMeasure μ]
      {A B : X → ℝ} (_hμ : IsHarris μ) (_hAm : Measurable A) (_hBm : Measurable B)
      (_hA : Monotone A) (_hB : Monotone B) (_hA2 : MemLp A 2 μ) (_hB2 : MemLp B 2 μ),
      Var[A; μ] ≤ Var[fun x => A x + B x; μ] :=
  _root_.ProbabilityTheory.IsHarris.variance_le_variance_add

public theorem problem_condExp_stoppingSet :
    ∀ {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {N : Ω → Measure X} {Λ : Measure X} [MeasurableSpace.CountablyGenerated X] [SigmaFinite Λ]
      (_h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {B : ℕ → Set X}
      (_hB : ∀ n, MeasurableSet (B n)) (_hBm : Monotone B) (_hBU : ⋃ n, B n = Set.univ)
      (_hN : ∀ ω, N ω ∈ TauCeti.Probability.PoissonStoppingSet.configurations B)
      {Z : Measure X → Set X} (_hZ : TauCeti.Probability.IsStoppingSetOn
        (TauCeti.Probability.PoissonStoppingSet.configurations B) Z)
      {A : Set (Measure X)} (_hA : MeasurableSet A),
      P[((fun ω => (N ω).restrict (Z (N ω))ᶜ) ⁻¹' A).indicator (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω => (N ω).restrict (Z (N ω))) inferInstance] =ᵐ[P]
      fun ω => (Λ.restrict (Z (N ω))ᶜ).poissonLaw.real A :=
  _root_.TauCeti.Probability.IsPoissonRandomMeasure.condExp_stoppingSet

public theorem problem_lintegral_restrict_stoppingSet :
    ∀ {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
      (_h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {C : Set (Measure X)}
      (_hC : MeasurableSet C) (_hNC : ∀ᵐ ω ∂P, N ω ∈ C)
      (_hCadd : ∀ μ ∈ C, ∀ x, μ + Measure.dirac x ∈ C) {Z : Measure X → Set X}
      (_hZ : TauCeti.Probability.IsStoppingSetOn C Z) {F : Measure X → ℝ≥0∞} (_hF : Measurable F)
      {f : X → ℝ≥0∞} (_hf : Measurable f),
      ∫⁻ ω, F ((N ω).restrict (Z (N ω))) *
        (ENNReal.expNeg (∫⁻ x in (Z (N ω))ᶜ, f x ∂N ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω, F ((N ω).restrict (Z (N ω))) *
        (ENNReal.expNeg (∫⁻ x in (Z (N ω))ᶜ, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) ∂P :=
  _root_.TauCeti.Probability.IsPoissonRandomMeasure.lintegral_restrict_stoppingSet

public theorem problem_lintegral_factorialMeasure_mecke :
    ∀ {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X}
      {Λ : Measure X} [SigmaFinite Λ] [MeasurableEq X]
      (_h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) (k : ℕ)
      {f : (Fin k → X) × Measure X → ℝ≥0∞} (_hf : Measurable f),
      ∫⁻ ω, ∫⁻ x, f (x, N ω) ∂TauCeti.Probability.PoissonMecke.factorialMeasure (N ω) k ∂P =
        ∫⁻ x, ∫⁻ ω, f (x, N ω + ∑ i, Measure.dirac (x i)) ∂P ∂Measure.pi fun _ => Λ :=
  _root_.TauCeti.Probability.IsPoissonRandomMeasure.lintegral_factorialMeasure_mecke

public theorem problem_lintegral_pi_injective_mecke_of_diffuse :
    ∀ {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X}
      {Λ : Measure X} [SigmaFinite Λ] [MeasurableEq X]
      (_h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) (_hdiff : ∀ x, Λ {x} = 0) (k : ℕ)
      {f : (Fin k → X) × Measure X → ℝ≥0∞} (_hf : Measurable f),
      ∫⁻ ω, ∫⁻ x in {x | Function.Injective x}, f (x, N ω) ∂Measure.pi (fun _ => N ω) ∂P =
        ∫⁻ x, ∫⁻ ω, f (x, N ω + ∑ i, Measure.dirac (x i)) ∂P ∂Measure.pi fun _ => Λ :=
  _root_.TauCeti.Probability.IsPoissonRandomMeasure.lintegral_pi_injective_mecke_of_diffuse

public theorem problem_factorialMeasure_sum_dirac :
    ∀ {X : Type*} [MeasurableSpace X] [MeasurableEq X] {ι : Type*} (x : ι → X)
      [SigmaFinite (Measure.sum fun i => Measure.dirac (x i))] (k : ℕ),
      TauCeti.Probability.PoissonMecke.factorialMeasure
          (Measure.sum fun i => Measure.dirac (x i)) k =
        Measure.sum fun e : Fin k ↪ ι => Measure.dirac (x ∘ e) :=
  _root_.TauCeti.Probability.PoissonMecke.factorialMeasure_sum_dirac

/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.CentredBernoulliMoments
public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavin
public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinChaos
public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinMcDiarmid
public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinSemigroup
public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinStein
public import LeanPool.StochasticAnalysisToolkit.DoblerPeccatiConstant
public import LeanPool.StochasticAnalysisToolkit.DonskerVaradhan
public import LeanPool.StochasticAnalysisToolkit.GaussianDeconvolution
public import LeanPool.StochasticAnalysisToolkit.GaussianSteinCharacterization
public import LeanPool.StochasticAnalysisToolkit.GaussianSteinKolmogorov
public import LeanPool.StochasticAnalysisToolkit.GaussianSteinLipschitz
public import LeanPool.StochasticAnalysisToolkit.HarrisBernoulli
public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionL2
public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionPi
public import LeanPool.StochasticAnalysisToolkit.HoeffdingHasSum
public import LeanPool.StochasticAnalysisToolkit.HoeffdingProducts
public import LeanPool.StochasticAnalysisToolkit.HoeffdingProjectionL2
public import LeanPool.StochasticAnalysisToolkit.InfinitePiKernel
public import LeanPool.StochasticAnalysisToolkit.IntegralProbabilityMetric
public import LeanPool.StochasticAnalysisToolkit.KLDivergenceInvertible
public import LeanPool.StochasticAnalysisToolkit.KLDivergencePi
public import LeanPool.StochasticAnalysisToolkit.KLDivergenceSufficiency
public import LeanPool.StochasticAnalysisToolkit.Kakutani
public import LeanPool.StochasticAnalysisToolkit.KolmogorovConvex
public import LeanPool.StochasticAnalysisToolkit.KolmogorovConvexCorrelated
public import LeanPool.StochasticAnalysisToolkit.KolmogorovMultivariate
public import LeanPool.StochasticAnalysisToolkit.KolmogorovSmoothWasserstein
public import LeanPool.StochasticAnalysisToolkit.LindebergFellerConverse
public import LeanPool.StochasticAnalysisToolkit.LocalDensityMartingale
public import LeanPool.StochasticAnalysisToolkit.MalliavinClarkInfinite
public import LeanPool.StochasticAnalysisToolkit.MalliavinInfinitePi
public import LeanPool.StochasticAnalysisToolkit.MalliavinL2
public import LeanPool.StochasticAnalysisToolkit.PoissonBennett
public import LeanPool.StochasticAnalysisToolkit.PoissonChangeOfIntensity
public import LeanPool.StochasticAnalysisToolkit.PoissonDistribution
public import LeanPool.StochasticAnalysisToolkit.PoissonGirsanovMapping
public import LeanPool.StochasticAnalysisToolkit.PoissonInfiniteProduct
public import LeanPool.StochasticAnalysisToolkit.PoissonKakutani
public import LeanPool.StochasticAnalysisToolkit.PoissonRandomMeasureEntropy
public import LeanPool.StochasticAnalysisToolkit.PoissonRandomMeasureGirsanov
public import LeanPool.StochasticAnalysisToolkit.PoissonRelativeEntropy
public import LeanPool.StochasticAnalysisToolkit.PoissonTransport
public import LeanPool.StochasticAnalysisToolkit.ProductFourthMoment
public import LeanPool.StochasticAnalysisToolkit.SlutskyL2
public import LeanPool.StochasticAnalysisToolkit.SubgaussianTransport
public import LeanPool.StochasticAnalysisToolkit.UStatisticVariance

/-!
# Discrete Malliavin–Stein calculus for independent random variables

Source: doi:10.1016/j.spa.2018.07.019
Authors: Michel Hua
Status: verified
Main declarations: `ProbabilityTheory.DiscreteMalliavin.wasserstein_gaussianReal_le`,
  `ProbabilityTheory.DiscreteMalliavin.abs_expect_deriv_sub_mul_le`,
  `ProbabilityTheory.lipschitzWith_deriv_steinSolution`,
  `ProbabilityTheory.abs_deriv_steinSolution_le`,
  `ProbabilityTheory.abs_deriv_steinSolution_le_sqrt_two_div_pi`,
  `MeasureTheory.abs_measureReal_Iio_sub_le_sqrt`,
  `ProbabilityTheory.DiscreteMalliavin.integration_by_parts`,
  `ProbabilityTheory.DiscreteMalliavin.sum_hoeffding`,
  `ProbabilityTheory.DiscreteMalliavin.numberOp_eq_iff_chaos`,
  `ProbabilityTheory.DiscreteMalliavin.covariance_eq`,
  `ProbabilityTheory.integral_sq_sum_coeff_prod_centered`,
  `ProbabilityTheory.integral_mul_poissonMeasure`,
  `ProbabilityTheory.pi_poissonMeasure_eq_withDensity`,
  `InformationTheory.klDiv_map_eq_of_ae_leftInverse`,
  `InformationTheory.isGreatest_integral_sub_toReal_klDiv`,
  `InformationTheory.klDiv_poissonMeasure`, `InformationTheory.klDiv_pi_poissonMeasure`,
  `MeasureTheory.Measure.poissonLaw_withDensity_eq`,
  `InformationTheory.klDiv_poissonLaw_withDensity`,
  `ProbabilityTheory.ProductMalliavin.covariance_eq_sum_hoeffding`,
  `InformationTheory.klDiv_map_eq_iff`, `InformationTheory.integral_sub_integral_le_sqrt_klDiv`,
  `MeasureTheory.abs_measureReal_Iio_sub_le_rpow`,
  `ProbabilityTheory.DiscreteMalliavin.variance_uStatistic`,
  `ProbabilityTheory.mgf_sub_integral_pi_poissonMeasure_le`,
  `InformationTheory.mul_klFun_le_toReal_klDiv_poissonMeasure`,
  `InformationTheory.mul_klFun_le_toReal_klDiv_pi_poissonMeasure`,
  `InformationTheory.mul_klFun_le_toReal_klDiv_poissonLaw`,
  `ProbabilityTheory.ProductMalliavin.integral_sq_eq_sum_hoeffding`,
  `ProbabilityTheory.ProductMalliavin.tendsto_eLpNorm_sum_hoeffdingKeep_sub`,
  `MeasureTheory.abs_measureReal_orthant_sub_le_sqrt`,
  `MeasureTheory.abs_measureReal_convex_pi_sub_le`,
  `ProbabilityTheory.DiscreteMalliavin.hoeffding_eq_of_sum`,
  `ProbabilityTheory.DiscreteMalliavin.ouSemigroup_eq_resample`,
  `ProbabilityTheory.DiscreteMalliavin.integral_ouSemigroup`,
  `ProbabilityTheory.DiscreteMalliavin.ouSemigroup_grad_eq_resample`,
  `ProbabilityTheory.mutuallySingular_infinitePi_poissonMeasure`,
  `ProbabilityTheory.infinitePi_poissonMeasure_eq_withDensity`,
  `ProbabilityTheory.infinitePi_poissonMeasure_equivalent_iff`,
  `ProbabilityTheory.lindeberg_of_tendstoInDistribution_sum`,
  `ProbabilityTheory.tendstoInDistribution_sum_iff_lindeberg`,
  `ProbabilityTheory.ProductMalliavin.abs_integral_sub_gaussianReal_le_fourthMoment_pi`,
  `ProbabilityTheory.steinSolution_indicator_Iic`, `ProbabilityTheory.abs_steinKolmogorovDeriv_le`,
  `ProbabilityTheory.tendstoInDistribution_gaussian_of_mul_add_mul`,
  `ProbabilityTheory.integral_steinOperator_eq_zero_iff`,
  `ProbabilityTheory.DoblerPeccati.dpConstant_two`,
  `ProbabilityTheory.DoblerPeccati.centralBinom_coeff_lt_dpConstant`,
  `MeasureTheory.abs_measureReal_convex_sub_gaussian_map_le`,
  `ProbabilityTheory.Kakutani.kakutani_rnDeriv`,
  `ProbabilityTheory.Kakutani.infinitePi_equivalent_or_mutuallySingular`,
  `ProbabilityTheory.Kakutani.infinitePi_poissonMeasure_absolutelyContinuous_iff`,
  `MeasureTheory.Measure.poissonLaw_withDensity_absolutelyContinuous_iff`,
  `MeasureTheory.Measure.poissonLaw_withDensity_equivalent_or_mutuallySingular`,
  `MeasureTheory.Measure.lintegral_comp_map_mul_rnDeriv_poissonLaw`,
  `ProbabilityTheory.ProductMalliavin.tendsto_eLpNorm_clark_condExp`
Tags: malliavin-calculus, steins-method, poisson-distribution, kullback-leibler, probability-metrics
MSC: 60E05, 60H07, 60G55, 94A17, 60F05, 60E15
-/

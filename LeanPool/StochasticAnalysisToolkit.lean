/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavin
public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinChaos
public import LeanPool.StochasticAnalysisToolkit.DonskerVaradhan
public import LeanPool.StochasticAnalysisToolkit.HoeffdingProducts
public import LeanPool.StochasticAnalysisToolkit.IntegralProbabilityMetric
public import LeanPool.StochasticAnalysisToolkit.KLDivergenceInvertible
public import LeanPool.StochasticAnalysisToolkit.PoissonChangeOfIntensity
public import LeanPool.StochasticAnalysisToolkit.PoissonDistribution
public import LeanPool.StochasticAnalysisToolkit.PoissonRelativeEntropy

/-!
# Stochastic analysis toolkit

Source: doi:10.1016/j.spa.2018.07.019
Authors: Michel Hua
Status: verified
Main declarations: `MeasureTheory.abs_measureReal_Iio_sub_le_sqrt`,
  `ProbabilityTheory.DiscreteMalliavin.integration_by_parts`,
  `ProbabilityTheory.DiscreteMalliavin.sum_hoeffding`,
  `ProbabilityTheory.DiscreteMalliavin.numberOp_eq_iff_chaos`,
  `ProbabilityTheory.DiscreteMalliavin.covariance_eq`,
  `ProbabilityTheory.integral_sq_sum_coeff_prod_centered`,
  `ProbabilityTheory.integral_mul_poissonMeasure`,
  `ProbabilityTheory.pi_poissonMeasure_eq_withDensity`,
  `InformationTheory.klDiv_map_eq_of_ae_leftInverse`,
  `InformationTheory.isGreatest_integral_sub_toReal_klDiv`, `InformationTheory.klDiv_poissonMeasure`
Tags: malliavin-calculus, poisson-distribution, kullback-leibler, probability-metrics
MSC: 60E05, 60H07, 60G55, 94A17, 60F05
-/

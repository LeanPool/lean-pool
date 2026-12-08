/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.AnalysisAndProbabilityToolkit.AdjacentSequences
public import LeanPool.AnalysisAndProbabilityToolkit.DeMoivreLaplace
public import LeanPool.AnalysisAndProbabilityToolkit.DuhamelFormula
public import LeanPool.AnalysisAndProbabilityToolkit.GeometricDistributionMoments
public import LeanPool.AnalysisAndProbabilityToolkit.HyperplaneDistance
public import LeanPool.AnalysisAndProbabilityToolkit.SolidOfRevolutionVolume

/-!
# Duhamel's formula, adjacent sequences, volumes, hyperplanes and two laws

Source: url:https://github.com/Commutator-IO/maths-articles
Authors: Michel Hua
Status: verified
Main declarations: `Monotone.exists_tendsto_of_antitone_of_tendsto_sub`,
  `ProbabilityTheory.tendstoInDistribution_binomial`, `eq_exp_smul_mul_integral_of_hasDerivAt`,
  `ProbabilityTheory.variance_id_geometricMeasure`,
  `EuclideanGeometry.dist_orthogonalProjection_eq_abs_inner_div_norm`,
  `EuclideanSpace.volume_solidOfRevolution`
Tags: linear-odes, adjacent-sequences, de-moivre-laplace, geometric-law, hyperplanes, volume
MSC: 34A30, 40A05, 60F05, 60E05, 51M04, 28A75
-/

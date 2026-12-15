/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

module

public import LeanPool.CutoffRigidity.ConvexInteractionTheorem
public import LeanPool.CutoffRigidity.EuclideanGaussianSplitting
public import LeanPool.CutoffRigidity.Friedrichs.FormContraction
public import LeanPool.CutoffRigidity.Friedrichs.FriedrichsKernel
public import LeanPool.CutoffRigidity.Friedrichs.ChartEnergy
public import LeanPool.CutoffRigidity.Friedrichs.ChartGradientLimit
public import LeanPool.CutoffRigidity.Friedrichs.ChartWeakGradient
public import LeanPool.CutoffRigidity.Friedrichs.ChartRegularity
public import LeanPool.CutoffRigidity.Friedrichs.SemigroupSmoothing
public import LeanPool.CutoffRigidity.Friedrichs.ChartWeakEquation
public import LeanPool.CutoffRigidity.Friedrichs.ChartRepresentatives
public import LeanPool.CutoffRigidity.Friedrichs.ChartTestPairing
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionConservativity
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionResolventLaplace
public import LeanPool.CutoffRigidity.EllipticRegularity.GlobalHigherRegularity
public import LeanPool.CutoffRigidity.EllipticRegularity.WeightedEquation
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionPositivity
public import LeanPool.CutoffRigidity.GaussianTransport.RiemannianLowerBound
public import LeanPool.CutoffRigidity.RiemannianSplitting.Extra.SplitPotential

/-!
# Gaussian splitting and convex interaction for rigid diffusions

Source: arxiv:2412.15969v5, url:https://github.com/djalilchafai/cutoff-rigidity-diffusions/tree/f3bf3663cfe743aaf74cd76bb2a7076c816a176f
Authors: Djalil Chafaï
Status: verified
Main declarations: `CutoffRigidity.normalized_convexInteraction_theorem`,
  `CutoffRigidity.euclidean_gaussian_splitting`,
  `CutoffRigidity.Paper.riemannian_gaussian_splitting`,
  `CutoffRigidity.Riemann.lower_of_gaussian_projection_moments`,
  `CutoffRigidity.Paper.riemannian_transport_lower_of_moments`,
  `CutoffRigidity.Riemann.Diff.FormData.E_resolvent`,
  `CutoffRigidity.Riemann.Diff.FormData.eq_resolvent_of_weak`,
  `CutoffRigidity.Riemann.Diff.FormData.tendsto_euler`,
  `CutoffRigidity.Riemann.Diff.FormData.semigroup_integral_D`,
  `CutoffRigidity.Riemann.Diff.FormData.contraction_energy`,
  `CutoffRigidity.Riemann.Diff.FormData.resolvent_fixed_of_comparison`,
  `CutoffRigidity.Riemann.Diff.diffFormData`,
  `CutoffRigidity.Riemann.Diff.diffusion_resolvent_nonneg`,
  `CutoffRigidity.Riemann.Diff.diffusion_semigroup_nonneg`,
  `CutoffRigidity.Riemann.Diff.oneL2_mem_diffusion_form_zero_energy`,
  `CutoffRigidity.Riemann.Diff.diffusion_resolvent_one`,
  `CutoffRigidity.Riemann.Diff.diffusion_semigroup_one`,
  `CutoffRigidity.Riemann.Diff.diffusion_semigroup_mapsTo_zero_one`,
  `CutoffRigidity.Riemann.Diff.diffusion_semigroup_preserves_integral`,
  `CutoffRigidity.L2Kernel.HasContinuousRepresentatives.locally_bounded`,
  `CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_integral`,
  `CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_add`,
  `CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_markov`,
  `CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_invariant`,
  `CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_dynkin`,
  `CutoffRigidity.Riemann.Diff.FormData.resolvent_eq_laplace`,
  `CutoffRigidity.Riemann.Diff.diffusion_resolvent_laplace`,
  `CutoffRigidity.Riemann.Diff.global_regularity`,
  `CutoffRigidity.Riemann.Diff.weak_solution_smooth`, `CutoffRigidity.Riemann.Diff.locL2_chart`,
  `CutoffRigidity.Riemann.Diff.exists_smooth_of_chart_smooth`,
  `CutoffRigidity.Riemann.Diff.contDiffOn_chartCoeff`,
  `CutoffRigidity.Riemann.Diff.carre_chart_formula`,
  `CutoffRigidity.Riemann.Diff.weightedChartCoeff_uniform_ellipticity`,
  `CutoffRigidity.Riemann.Diff.chartExtend_mem`, `CutoffRigidity.Riemann.Diff.inner_lp_chartTestFn`,
  `CutoffRigidity.Riemann.Diff.coreEnergy_chartTestFn`,
  `CutoffRigidity.Riemann.Diff.chartGrad_lintegral_le`,
  `CutoffRigidity.Riemann.Diff.exists_gradient_limit`,
  `CutoffRigidity.Riemann.Diff.exists_chart_weak_gradient`,
  `CutoffRigidity.Riemann.Diff.chart_weak_equation`,
  `CutoffRigidity.Riemann.Diff.memLp_chartNu_restrict`,
  `CutoffRigidity.Riemann.Diff.exists_smooth_of_friedrichs_weak_equation`,
  `CutoffRigidity.Riemann.Diff.chartLocSob_resolvent`,
  `CutoffRigidity.Riemann.Diff.smooth_rep_semigroup`,
  `CutoffRigidity.Riemann.Diff.friedrichsKernel_markov_dynkin`
Tags: curvature, spectral-gap, gaussian-factorization, gibbs-measures
MSC: 60J60, 47D07, 53C21
-/

/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GaussianFourthMoment.FourthMoment

/-!
# Quantitative fourth moment theorem on Gaussian Wiener chaos

Source: arxiv:1203.4147, doi:10.1007/978-3-319-00321-4_1, url:https://arxiv.org/abs/1203.4147
Authors: Google DeepMind
Status: verified
Main declarations: `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_fourthMoment`,
  `ProbabilityTheory.wassersteinEDist_one_isonormal_le_fourthMoment`,
  `ProbabilityTheory.fourthMoment_steinWeight_variance_le`,
  `ProbabilityTheory.three_le_integral_pow_four_of_mem_isonormalWienerChaos`
Tags: fourth moment theorem, wiener chaos, malliavin calculus, stein method
MSC: 60F05, 60H07, 60G15
-/

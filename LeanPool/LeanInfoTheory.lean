/-
Copyright (c) 2026 École polytechnique fédérale de Lausanne (EPFL). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Serhat Emre Coban
-/

module

public import LeanPool.LeanInfoTheory.Shannon

/-!
# Finite information theory, hypothesis testing, and coding

Source: arxiv:2612.03923, url:https://github.com/serhatemrecoban/LeanInfoTheory/tree/d12af2d34d49ee493f55c8924cebff815b2953be
Authors: Serhat Emre Coban
Status: verified
Main declarations: `PMF.BinaryTest.exists_likelihoodThresholdTest`,
  `LeanInfoTheory.Shannon.exists_blockChannelCode_errorProbability_le_of_infoDensityThreshold`,
  `LeanInfoTheory.Shannon.isLUB_isAchievableRate`,
  `LeanInfoTheory.Shannon.exists_sourceChannelCode_tendsto_errorProbability_zero`,
  `LeanInfoTheory.Shannon.entropy_le_channelCapacity_of_tendsto_sourceChannelErrorProbability`,
  `LeanInfoTheory.Shannon.optimalPrefixLength_iid_div_bounds`,
  `LeanInfoTheory.Shannon.iid_toOuterMeasure_typeClass`
Tags: probability, information-theory, coding-theory, hypothesis-testing
MSC: 94A17, 94A15, 62G10
-/

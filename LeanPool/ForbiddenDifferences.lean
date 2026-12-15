/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ForbiddenDifferences.RuzsaMeasure
public import LeanPool.ForbiddenDifferences.Compatibility
public import LeanPool.ForbiddenDifferences.PrimeFormula
public import LeanPool.ForbiddenDifferences.SquareShiftOne
public import LeanPool.ForbiddenDifferences.SquareShiftTwo
public import LeanPool.ForbiddenDifferences.CliqueCascade

/-!
# Forbidden differences, intersectivity, and clique certificates

Source: arxiv:2508.03650v1, url:https://arxiv.org/abs/2508.03650v1
Authors: Google DeepMind
Status: verified
Main declarations: `ForbiddenDifferences.tendsto_forbidDiffMax_div`,
  `ForbiddenDifferences.exists_natDiffFree_upperNaturalDensity_eq`,
  `ForbiddenDifferences.exists_locallyIntersective_not_intersective`,
  `ForbiddenDifferences.forbidDiffMax_primeSet`,
  `ForbiddenDifferences.forbidDiffMax_posSquareSet_add_one`,
  `ForbiddenDifferences.intersectivityMeasure_posSquareSet_add_two_le`,
  `ForbiddenDifferences.forbidDiffMax_primeSubOne_eq_table2PrimeSubOneValue`
Tags: additive combinatorics, intersective sets, natural density, clique certificates
MSC: 11B30, 05C69, 68W30
-/

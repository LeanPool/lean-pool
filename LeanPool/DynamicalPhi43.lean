/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool from scottnarmstrong/RegularityStructures at 280380b2cd13. -/

module

public import LeanPool.DynamicalPhi43.Phi43.TheoremA
public import LeanPool.DynamicalPhi43.Phi43Statements.ClassicalSolutionContinuity
public import LeanPool.DynamicalPhi43.Phi43Statements.ClassicalSolutionMeasurability
public import LeanPool.DynamicalPhi43.Phi43Statements.ClassicalWellPosed
public import LeanPool.DynamicalPhi43.Phi43Statements.ConstantsFinite
public import LeanPool.DynamicalPhi43.Phi43Statements.Proposition31
public import LeanPool.DynamicalPhi43.Phi43Statements.RegularisedNoiseExistsUnique
public import LeanPool.DynamicalPhi43.Phi43Statements.Steps.ClosureNormEquiv
public import LeanPool.DynamicalPhi43.Phi43Statements.Steps.ConstantsComparison
public import LeanPool.DynamicalPhi43.Phi43Statements.WhiteNoiseExists

/-!
# Local convergence of the renormalised dynamical Φ⁴₃ model

Source: arxiv:1303.5113v4, doi:10.1007/s00222-014-0505-4, url:https://github.com/scottnarmstrong/RegularityStructures/tree/280380b2cd1323a557c76c2b7483bd234ff4b651
Authors: Scott Armstrong
Status: verified
Main declarations: `RegularityStructures.Phi43.theoremA`,
  `RegularityStructures.Phi43.Statements.proposition31`,
  `RegularityStructures.Phi43.Statements.exists_whiteNoise`,
  `RegularityStructures.Phi43.Statements.regularisedNoise_exists_unique`,
  `RegularityStructures.Phi43.Statements.constants_finite`,
  `RegularityStructures.Phi43.Statements.classicalSolution_exists_unique`,
  `RegularityStructures.Phi43.Statements.constantsComparison`,
  `RegularityStructures.Phi43.Statements.closureNorm_equiv_littlewoodPaley`
Tags: stochastic-pdes, regularity-structures, renormalisation, gaussian-analysis
MSC: 60H17, 60H15, 81T08
-/

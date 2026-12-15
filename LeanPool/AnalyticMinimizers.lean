/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AnalyticMinimizers.CalculusOfVariations.LocalMinimizer.Analytic

/-!
# Analytic regularity of scalar energy minimizers

Source: url:https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/PDE/CalculusOfVariations/LocalMinimizer/Analytic.lean
Authors: Robert Joseph George, Changhe Yang, Peicong Song, Thomas Y. Hou, Anima Anandkumar
Status: verified
Main declarations: `PDE.CalculusOfVariations.exists_analytic_of_isLocalMinimizerOn`,
  `PDE.CalculusOfVariations.exists_analytic_minimizer_prescribed_boundary`
Tags: elliptic regularity, calculus of variations, Sobolev spaces, analytic functions
MSC: 35B65, 35J20, 49N60
-/

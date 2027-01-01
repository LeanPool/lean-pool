/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.OddZetaValues.MixedTate.HoffmanBasis
public import LeanPool.OddZetaValues.MixedTate.RiemannZetaValues
public import LeanPool.OddZetaValues.MixedTate.ZagierMZV

/-!
# Odd zeta values and the Hoffman basis

Source: url:https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md
Authors: OpenAI
Status: verified
Main declarations:
  `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`,
  `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`,
  `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg`,
  `OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_seven`,
  `OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_nine`,
  `OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_eleven`,
  `OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_odd`,
  `OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.transcendental_three`,
  `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`
Tags: algebraic-independence, multiple-zeta-values, transcendence, riemann-zeta-function
MSC: 11M32, 11J81
-/

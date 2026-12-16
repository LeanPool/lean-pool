/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.ABCConjecture.TauCetiBridge
public import LeanPool.ABCConjecture.Effective.Main
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.SharpHigherAbc
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.MinimalException

/-!
# The abc conjecture and effective bounds

Source: url:https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md
Authors: OpenAI
Status: verified
Main declarations: `OAI.NumberTheory.ABC.abc`, `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`,
  `OAI.NumberTheory.ABC.abc.variants.quality`, `OAI.NumberTheory.ABC.Effective.log_radical_bound`,
  `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`,
  `OAI.NumberTheory.ABC.Effective.strict_cutoff`,
  `OAI.NumberTheory.ABC.Effective.optimal_multiplier`,
  `OAI.NumberTheory.ABC.Effective.primrec_maximizers`,
  `OAI.NumberTheory.ABC.Effective.primrec_optimum`,
  `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`,
  `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`
Tags: diophantine-equations, height-functions, primitive-recursion
MSC: 11D75, 11G50
-/

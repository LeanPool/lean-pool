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

/-!
## Sources for the supporting arguments

`WJ` in the supporting modules refers to the classical Witt-jet development
published in OpenAI's *The abc conjecture*. The one-target strategy is also
discussed there in §13.2, with the companion argument in Appendix A of OpenAI's
*Vojta’s conjecture and strong Bombieri–Lang*.

The four abc comparator files linked from the project card specify the Lean
endpoints. The higher abc and four-term statements use their respective
comparators as references. The supporting Lean modules describe the
relative Jacobian, linear-forms, and exceptional-curve arguments.
-/

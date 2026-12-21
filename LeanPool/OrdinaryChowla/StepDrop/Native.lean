/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Assemble
public import LeanPool.OrdinaryChowla.AdaptiveStep.Refilter
public import LeanPool.OrdinaryChowla.Vertical.Native

/-! # A biased polynomial orbit factors through a rational subgroup

The middle polynomial has all logarithmic coefficients in a rational
Lie subalgebra of controlled height. No element of its realification
that is central in the ambient group can act on the observable with
a nontrivial scalar multiplier.

The proof descends the degree after freezing the two outer factors.
At each descent the new observable is a pullback identity on the whole
intermediate group. The return uses a filtered rational linear section
for both outer factors and solves the group identity for the middle.
Consequently the induction depth is independent of the dimension.
-/

@[expose] public section

namespace Chowla.StepDrop

universe u

theorem criterion (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C :=
  criterion_of_inputs Chowla.Vertical.top_frequency Chowla.AdaptiveStep.refilter s

end Chowla.StepDrop

/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/

module

public import LeanPool.SetsOfUniqueness.InteriorSolution
public import LeanPool.SetsOfUniqueness.UnionSolution

/-!
# The Interior and Union Problems for sets of uniqueness

Source: url:https://hexagonmath.org/pdf/2612.10825v1
Authors: Peter Burton
Status: verified
Main declarations: `SetsOfUniqueness.isSetOfUniqueness_of_forall_isClosed_subset`,
  `SetsOfUniqueness.isSetOfUniqueness_iUnion_of_borel`,
  `Uniq.isSetOfUniqueness_union_iUnion_of_borel`
Tags: trigonometric-series, harmonic-analysis, descriptive-set-theory
MSC: 42A63, 03E15
-/
/-!
# The interior and union theorems for sets of uniqueness

A trigonometric series whose symmetric partial sums tend to zero outside a set
of uniqueness has all coefficients zero. Every set whose closed subsets have
this property has it as well. The property also survives countable Borel unions.

The union proof uses Sven Manthe's formalization of Martin's Borel determinacy
theorem from Lean Pool. The Fourier-analytic development uses Mathlib.
-/

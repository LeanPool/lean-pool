/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Probability.ConditionalProbability

/-! The anchored interval sum in MQR (2.16). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The inverse backward difference based at the integer site `a`. -/
@[expose] noncomputable def anchoredDifferenceInverse (a : ℤ) (f : ℤ → ℝ) (z : ℤ) : ℝ :=
  if a ≤ z then -∑ w ∈ Finset.Ioc a z, f w else ∑ w ∈ Finset.Ioc z a, f w

open Classical in
theorem anchoredDifferenceInverse_apply_anchor (a : ℤ) (f : ℤ → ℝ) :
    anchoredDifferenceInverse a f a = 0 := by
  simp only [anchoredDifferenceInverse, le_rfl, ite_eq_left, Finset.Ioc_self, Finset.sum_empty,
    neg_zero]

end KPZDirectedLandscape.TASEP

/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.Uniformization.SpecialPeriods8

/-!
# Norm of a complex interpolation coefficient
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace

namespace Mathoverflow1973

public theorem SpecialPeriods.EllipticAttachingMeridians.norm_one_sub_coe_interval_mo1973_23381
    (s : unitInterval) : ‖(((1 - (s : ℝ) : ℝ) : ℂ))‖ = 1 - (s : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.property.2)]

end Mathoverflow1973

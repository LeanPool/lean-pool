/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Complex.Conformal
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.Threefold.SpecialPeriods5
public import LeanPool.HopfProblem.CuspFibre.CuspCentralHomology1

/-!
# Nonvanishing of a real shift on the upper half-plane
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap Convolution ENNReal EuclideanSpace
  Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
  UpperHalfPlane

namespace Mathoverflow1973

public theorem SpecialPeriods.BetaTorsor.tau_sub_one_ne_zero_mo1973_17984 (τ : ℍ → ℍ) (z : ℍ) :
    (τ z : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by simpa only [Complex.ofReal_one] using (τ z).ne_ofReal 1)

end Mathoverflow1973

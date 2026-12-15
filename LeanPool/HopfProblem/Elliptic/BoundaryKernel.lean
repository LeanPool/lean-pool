/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.Foundations.TwoOpenTransition
public import LeanPool.HopfProblem.Pi1.FundamentalGroupVanKampen2

/-!
# Kernel of a normalized boundary map
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace

namespace Mathoverflow1973

public theorem Elliptic.HigherHomology.shortExtension_normalized_boundary_ker {M : Type*}
    [AddCommGroup M] [modM : Module ℤ M] {B : Type*} [AddCommGroup B] [Module ℤ B] (d : M →ₗ[ℤ] B)
    (eB : B ≃ₗ[ℤ] ℤ) : LinearMap.ker (eB.toLinearMap.comp d) = LinearMap.ker d := by
  ext x
  change eB (d x) = 0 ↔ d x = 0
  exact eB.map_eq_zero_iff

end Mathoverflow1973

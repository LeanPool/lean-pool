/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Topology.UniformSpace.Uniformizable
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Analysis.Convex.GaugeRescale
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.Foundations.InvariantSubsetQuotient

/-!
# Subtraction with reversed orientation
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace

namespace Mathoverflow1973

public theorem SecondHurewicz.SimplyConnected.subdivision_eq_sub_of_eq_add {A : Type*} [AddGroup A]
    {a b c d : A} (h : a = b + c) (hc : c = -d) : a = b - d :=
  h.trans ((congrArg (fun z => b + z) hc).trans (sub_eq_add_neg b d).symm)

end Mathoverflow1973

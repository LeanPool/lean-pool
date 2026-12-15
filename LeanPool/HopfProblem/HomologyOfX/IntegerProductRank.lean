/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.Foundations.TrianglePeriodFamilyHomologySplitting
public import LeanPool.HopfProblem.PeriodFamily.Core4

/-!
# Rank of a finite product of integer modules
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace

namespace Mathoverflow1973

public theorem ThreefoldHomologyFreeProducts.finrank_pi_int {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] [∀ i, Module.Free ℤ (M i)]
    [∀ i, Module.Finite ℤ (M i)] [piModule : Module ℤ (∀ i, M i)] :
    Module.finrank ℤ (∀ i, M i) = ∑ i, Module.finrank ℤ (M i) := by
  have h : piModule = Pi.module ι M ℤ := Subsingleton.elim _ _
  cases h
  exact Module.finrank_pi_fintype ℤ

end Mathoverflow1973

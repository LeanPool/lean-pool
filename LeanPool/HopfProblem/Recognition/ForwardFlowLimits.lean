/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.Foundations.TwoAffineCharts

/-!
# Forward limits of a time-shifted flow
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace

namespace Mathoverflow1973

public theorem MorseCancel.flow_time_atTop_limit_iff {M : Type*} [TopologicalSpace M] (F : Flow ℝ M)
    (d : ℝ) (x p : M) :
    Filter.Tendsto (fun t => F t (F d x)) Filter.atTop (𝓝 p) ↔
      Filter.Tendsto (fun t => F t x) Filter.atTop (𝓝 p) := by
  have hshift {x p : M} (d : ℝ) (h : Filter.Tendsto (fun t => F t x) Filter.atTop (𝓝 p)) :
    Filter.Tendsto (fun t => F t (F d x)) Filter.atTop (𝓝 p) := by
    simpa only [Function.comp_def, id_eq, F.map_add] using
      h.comp (Filter.tendsto_atTop_add_const_right Filter.atTop d Filter.tendsto_id)
  constructor
  · intro h
    simpa only [← F.map_add, neg_add_cancel, F.map_zero_apply] using hshift (-d) h
  · exact hshift d

end Mathoverflow1973

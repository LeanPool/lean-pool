/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # Completeness of a compatible left-invariant distance -/

@[expose] public section

open Filter Topology Metric
namespace LiYau

theorem complete_left (X : Type*) [MetricSpace X] [Group X] [IsTopologicalGroup X]
    [LocallyCompactSpace X] [IsIsometricSMul X X] : CompleteSpace X := by
  have : IsLeftUniformGroup X := by
    constructor
    apply Filter.ext
    intro S
    rw [Metric.uniformity_basis_dist.mem_iff,((Metric.nhds_basis_ball (x:=(1:X))).comap _).mem_iff]
    have e (x y : X) : dist (x⁻¹ * y) 1 = dist x y := by
      rw [← dist_mul_left x (x⁻¹*y) 1,mul_inv_cancel_left,mul_one,dist_comm]
    simp only [Set.subset_def,Set.mem_preimage,mem_ball,e,Set.mem_ofPred_eq]
  exact IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace X

end LiYau

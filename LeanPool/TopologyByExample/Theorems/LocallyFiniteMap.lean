/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.LocallyFinite

/-!
# Locally finite families as maps into a uniform function space

A bounded family of continuous real functions, each zero outside a member of a
locally finite family, defines a continuous map into the uniform function
metric. Near any point only finitely many coordinates can be nonzero.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped BoundedContinuousFunction

namespace TopologyByExample

variable {X ι : Type*} [TopologicalSpace X] [TopologicalSpace ι] [DiscreteTopology ι]

/-- A uniformly bounded family gives a pointwise map into bounded functions on a discrete index. -/
def boundedFamilyMap (f : ι → C(X, ℝ)) (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1) :
    X → ι →ᵇ ℝ := fun x ↦
  BoundedContinuousFunction.mkOfDiscrete (fun i ↦ f i x) 1
    (fun i j ↦ Real.dist_le_of_mem_Icc_01 (hf i x) (hf j x))

/-- Evaluation of the bounded family map is the original coordinate function. -/
@[simp] theorem boundedFamilyMap_apply (f : ι → C(X, ℝ)) (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1)
    (x : X) (i : ι) : boundedFamilyMap f hf x i = f i x := rfl

/-- Local finiteness of supports upgrades coordinatewise continuity to uniform-metric continuity. -/
theorem continuous_boundedFamilyMap (f : ι → C(X, ℝ)) (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1)
    (U : ι → Set X) (hU : LocallyFinite U) (hzero : ∀ i x, x ∉ U i → f i x = 0) :
    Continuous (boundedFamilyMap f hf) := by
  apply continuous_iff_continuousAt.2
  intro x
  refine (nhds_basis_closedBall.tendsto_right_iff).2 fun ε hε ↦ ?_
  obtain ⟨V, hxV, hfin⟩ := hU x
  have hcoord : ∀ᶠ y in 𝓝 x, ∀ i ∈ {i | (U i ∩ V).Nonempty},
      dist (f i y) (f i x) ≤ ε := by
    apply (eventually_all_finite hfin).2
    intro i _
    exact (f i).continuous.continuousAt (closedBall_mem_nhds _ hε)
  filter_upwards [hxV, hcoord] with y hyV hy
  apply (BoundedContinuousFunction.dist_le hε.le).2
  intro i
  by_cases hi : (U i ∩ V).Nonempty
  · exact hy i hi
  · have hix : x ∉ U i := fun hx ↦ hi ⟨x, hx, mem_of_mem_nhds hxV⟩
    have hiy : y ∉ U i := fun hy ↦ hi ⟨y, hy, hyV⟩
    simp only [boundedFamilyMap_apply, hzero i x hix, hzero i y hiy, dist_self]
    exact hε.le

end TopologyByExample

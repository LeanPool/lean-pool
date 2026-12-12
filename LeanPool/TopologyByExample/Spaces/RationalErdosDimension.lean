/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ErdosProperties
public import LeanPool.TopologyByExample.Theorems.HilbertNormGraph
public import LeanPool.TopologyByExample.Operators.Product
public import Mathlib.Topology.InductiveDimension.Functions

/-!
# The small inductive dimension of rational-coordinate Erdős space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace Metric
open scoped lp

namespace TopologyByExample.ErdosSpace

/-- The rational coordinates of a point on a metric sphere. -/
def sphereCoordinates (c : ErdosSpace) (r : ℝ) : sphere c r → (ℕ → ℚ) :=
  fun x i ↦ coordinate x.val i

/-- The rational-coordinate map on a sphere is continuous. -/
theorem continuous_sphereCoordinates (c : ErdosSpace) (r : ℝ) :
    Continuous (sphereCoordinates c r) := by
  apply continuous_pi
  intro i
  apply Rat.isEmbedding_coe_real.isInducing.continuous_iff.mpr
  simpa only [Function.comp_def, sphereCoordinates, coordinate_cast] using
    (continuous_coordinate i).comp continuous_subtype_val

/-- On a metric sphere, rational coordinates determine the norm topology. -/
theorem isInducing_sphereCoordinates (c : ErdosSpace) (r : ℝ) :
    IsInducing (sphereCoordinates c r) := by
  let g : (ℕ → ℚ) → (ℕ → ℝ) × ℝ :=
    fun v ↦ (fun i ↦ (v i : ℝ) - inclusion c i, r)
  have hgcoord (i : ℕ) : Continuous (fun v : ℕ → ℚ ↦ (v i : ℝ) - inclusion c i) :=
    (Rat.isEmbedding_coe_real.continuous.comp (continuous_apply i)).sub continuous_const
  have hg : Continuous g := (continuous_pi hgcoord).prodMk continuous_const
  have hi : Isometry (fun x : sphere c r ↦ inclusion x.val - inclusion c) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_sub_right]
    rfl
  have he : g ∘ sphereCoordinates c r =
      HilbertNormGraph.graph ∘ (fun x : sphere c r ↦ inclusion x.val - inclusion c) := by
    funext x
    apply Prod.ext
    · ext i
      simp [g, sphereCoordinates, HilbertNormGraph.graph]
    · change r = ‖x.val - c‖
      simpa only [mem_sphere, dist_eq_norm] using x.property.symm
  exact IsInducing.of_comp (continuous_sphereCoordinates c r) hg
    (he ▸ (HilbertNormGraph.isEmbedding_graph.comp hi.isEmbedding).isInducing)

/-- Every metric sphere in rational-coordinate Erdős space is zero-dimensional. -/
instance sphere_zeroDimensional (c : ErdosSpace) (r : ℝ) :
    ZeroDimensionalSpace (sphere c r) :=
  (isInducing_sphereCoordinates c r).hasSmallInductiveDimensionLT inferInstance

/-- The frontier of a metric ball in Erdős space is zero-dimensional. -/
instance frontier_ball_zeroDimensional (c : ErdosSpace) (r : ℝ) :
    ZeroDimensionalSpace (frontier (ball c r)) :=
  (IsEmbedding.inclusion frontier_ball_subset_sphere).isInducing.hasSmallInductiveDimensionLT
    (sphere_zeroDimensional c r)

/-- Rational-coordinate Erdős space has small inductive dimension at most one. -/
instance smallInductiveDimensionLE_one : HasSmallInductiveDimensionLE ErdosSpace 1 := by
  let B : Set (Set ErdosSpace) := {U | ∃ c r, U = ball c r}
  have hB : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro U ⟨c, r, rfl⟩
      exact isOpen_ball
    · intro x U hx hU
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
      exact ⟨ball x r, ⟨x, r, rfl⟩, mem_ball_self hr, hsub⟩
  exact .succ 1 B hB (by rintro U ⟨c, r, rfl⟩; infer_instance)

/-- Rational-coordinate Erdős space has small inductive dimension exactly one. -/
theorem smallInductiveDimension_eq_one : smallInductiveDimension ErdosSpace = 1 :=
  smallInductiveDimension_eq 1 smallInductiveDimensionLE_one not_zeroDimensionalSpace

end TopologyByExample.ErdosSpace

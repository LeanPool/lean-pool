/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.MetricGraph.Geometry

/-!
# Affine extension of vertex functions to the metric graph

The edge-intersection lemma makes interpolation independent of the incident
edge chosen at a shared vertex. Edge domination then extends to every finite
fractional walk, with multiplicity and zero weights retained.
-/

@[expose] public noncomputable section

open Set unitInterval
open scoped NNReal

namespace AhlbergHoffman.Strict.MetricGraph

theorem toPlane_injective : Function.Injective toPlane := by
  intro u v h
  have h0 := congrArg (fun x : Plane => x 0) h
  have h1 := congrArg (fun x : Plane => x 1) h
  apply Prod.ext
  · change (u.1 : ℝ) = (v.1 : ℝ) at h0
    exact_mod_cast h0
  · change (u.2 : ℝ) = (v.2 : ℝ) at h1
    exact_mod_cast h1

/-- Embedding of a lattice vertex as a point of the metric graph. -/
def vertex (u : ℤ × ℤ) : MetricGraphPoint :=
  ⟨toPlane u, u, u + (1, 0), Shape.adj (by simp [Shape.IsStep]), left_mem_segment ℝ _ _⟩

/-- A point described by an incident edge and its fraction. -/
structure Representation (x : MetricGraphPoint) where
  /-- Lattice endpoint with affine coordinate zero. -/
  startVertex : ℤ × ℤ
  /-- Lattice endpoint with affine coordinate one. -/
  endVertex : ℤ × ℤ
  adjacent : grid.Adj startVertex endVertex
  /-- Affine coordinate of the represented point between the two endpoints. -/
  fraction : I
  point_eq : x.val = AffineMap.lineMap (toPlane startVertex) (toPlane endVertex) (fraction : ℝ)

theorem exists_representation (x : MetricGraphPoint) : Nonempty (Representation x) := by
  obtain ⟨u, v, huv, hx⟩ := x.property
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, heq⟩ := hx
  exact ⟨⟨u, v, huv, ⟨t, ht⟩, heq.symm⟩⟩

/-- A choice of lattice edge and affine coordinate representing the given point. -/
def representation (x : MetricGraphPoint) : Representation x :=
  Classical.choice (exists_representation x)

/-- Linear interpolation of a vertex function along the representing edge. -/
def affineValue (f : (ℤ × ℤ) → ℝ) {x : MetricGraphPoint} (r : Representation x) : ℝ :=
  (1 - (r.fraction : ℝ)) * f r.startVertex + (r.fraction : ℝ) * f r.endVertex

theorem affineValue_at_vertex (f : (ℤ × ℤ) → ℝ) {x : MetricGraphPoint}
    (r : Representation x) {z : ℤ × ℤ} (hx : x.val = toPlane z) : affineValue f r = f z := by
  have hne : toPlane r.startVertex ≠ toPlane r.endVertex :=
    fun h => r.adjacent.ne (toPlane_injective h)
  have hm : toPlane z ∈ segment ℝ (toPlane r.startVertex) (toPlane r.endVertex) := by
    rw [← hx, r.point_eq]
    exact lineMap_mem_segment ℝ _ _ r.fraction.property
  rcases (vertex_mem_segment_iff r.adjacent).1 hm with hz | hz
  · have ht : (r.fraction : ℝ) = 0 :=
      (AffineMap.lineMap_eq_left_iff.1 (r.point_eq.symm.trans (hx.trans (congrArg toPlane
        hz)))).resolve_left hne
    simp only [affineValue, ht, sub_zero, one_mul, zero_mul, add_zero, hz]
  · have ht : (r.fraction : ℝ) = 1 :=
      (AffineMap.lineMap_eq_right_iff.1 (r.point_eq.symm.trans (hx.trans (congrArg toPlane
        hz)))).resolve_left hne
    simp only [affineValue, ht, sub_self, zero_mul, one_mul, zero_add, hz]

theorem affineValue_eq (f : (ℤ × ℤ) → ℝ) {x : MetricGraphPoint}
    (r s : Representation x) : affineValue f r = affineValue f s := by
  by_cases h0 : x.val = toPlane r.startVertex
  · exact (affineValue_at_vertex f r h0).trans (affineValue_at_vertex f s h0).symm
  by_cases h1 : x.val = toPlane r.endVertex
  · exact (affineValue_at_vertex f r h1).trans (affineValue_at_vertex f s h1).symm
  have hr : x.val ∈ segment ℝ (toPlane r.startVertex) (toPlane r.endVertex) := by
    rw [r.point_eq]
    exact lineMap_mem_segment ℝ _ _ r.fraction.property
  have hs : x.val ∈ segment ℝ (toPlane s.startVertex) (toPlane s.endVertex) := by
    rw [s.point_eq]
    exact lineMap_mem_segment ℝ _ _ s.fraction.property
  have he := edge_eq_of_interior r.adjacent s.adjacent hr hs h0 h1
  have hne : toPlane r.startVertex ≠ toPlane r.endVertex :=
    fun h => r.adjacent.ne (toPlane_injective h)
  rcases Sym2.eq_iff.1 he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have ht : (r.fraction : ℝ) = (s.fraction : ℝ) := by
      apply AffineMap.lineMap_injective ℝ hne
      exact r.point_eq.symm.trans (by simpa only [← hu, ← hv] using s.point_eq)
    simp only [affineValue, ← hu, ← hv, ht]
  · have ht : (r.fraction : ℝ) = 1 - (s.fraction : ℝ) := by
      apply AffineMap.lineMap_injective ℝ hne
      rw [AffineMap.lineMap_apply_one_sub]
      exact r.point_eq.symm.trans (by simpa only [← hu, ← hv] using s.point_eq)
    simp only [affineValue, ← hu, ← hv, ht]
    ring

/-- The affine extension along each actual lattice edge. -/
def interpolate (f : (ℤ × ℤ) → ℝ) (x : MetricGraphPoint) : ℝ :=
  affineValue f (representation x)

theorem interpolate_eq (f : (ℤ × ℤ) → ℝ) {x : MetricGraphPoint} (r : Representation x) :
    interpolate f x = affineValue f r := affineValue_eq f _ _

theorem interpolate_vertex (f : (ℤ × ℤ) → ℝ) (z : ℤ × ℤ) :
    interpolate f (vertex z) = f z := affineValue_at_vertex f _ rfl

/-- Edge representation of the initial point of a metric-graph step. -/
def startRepresentation {x y : MetricGraphPoint} (step : MetricGraphStep x y) : Representation x :=
  ⟨step.startVertex, step.endVertex, step.adjacent, step.startFraction, by
    simpa only [AffineMap.lineMap_apply_module] using step.start_eq⟩

/-- Edge representation of the terminal point of a metric-graph step. -/
def endRepresentation {x y : MetricGraphPoint} (step : MetricGraphStep x y) : Representation y :=
  ⟨step.startVertex, step.endVertex, step.adjacent, step.endFraction, by
    simpa only [AffineMap.lineMap_apply_module] using step.end_eq⟩

theorem interpolate_step_le (ω : Config) (f : (ℤ × ℤ) → ℝ)
    (hf : ∀ u v (h : grid.Adj u v), |f v - f u| ≤ (ω ⟨s(u, v), h⟩ : ℝ))
    {x y : MetricGraphPoint} (step : MetricGraphStep x y) :
    |interpolate f y - interpolate f x| ≤ (metricGraphStepCost ω step : ℝ) := by
  rw [interpolate_eq f (startRepresentation step), interpolate_eq f (endRepresentation step)]
  have heq : affineValue f (endRepresentation step) - affineValue f (startRepresentation step) =
      ((step.endFraction : ℝ) - (step.startFraction : ℝ)) *
        (f step.endVertex - f step.startVertex) := by
    simp only [affineValue, startRepresentation, endRepresentation]
    ring
  rw [heq, abs_mul]
  have h := mul_le_mul_of_nonneg_left (hf _ _ step.adjacent)
    (abs_nonneg ((step.endFraction : ℝ) - (step.startFraction : ℝ)))
  simpa only [metricGraphStepCost, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs] using h

/-- Every fractional walk dominates the change of any edge-dominated vertex function. -/
theorem interpolate_walk_le (ω : Config) (f : (ℤ × ℤ) → ℝ)
    (hf : ∀ u v (h : grid.Adj u v), |f v - f u| ≤ (ω ⟨s(u, v), h⟩ : ℝ))
    {x y : MetricGraphPoint} (path : MetricGraphWalk x y) :
    |interpolate f y - interpolate f x| ≤ (metricGraphWalkCost ω path : ℝ) := by
  induction path with
  | nil => simp [metricGraphWalkCost]
  | @cons x y z step tail ih =>
    have h := abs_sub_le (interpolate f z) (interpolate f y) (interpolate f x)
    have hs := interpolate_step_le ω f hf step
    change _ ≤ ((metricGraphStepCost ω step + metricGraphWalkCost ω tail : ℝ≥0) : ℝ)
    rw [NNReal.coe_add]
    linarith only [h, hs, ih]

end AhlbergHoffman.Strict.MetricGraph

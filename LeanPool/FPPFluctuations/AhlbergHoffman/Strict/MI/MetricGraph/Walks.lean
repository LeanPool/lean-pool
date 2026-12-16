/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.MetricGraph.Interpolation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.RayGlue
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial

/-!
# Metric-graph walks and lattice restriction

Vertex-distance potentials extend affinely and are dominated by every fractional route.
Conversely, each lattice walk lifts with exactly the same cost.
-/

@[expose] public noncomputable section

open Set unitInterval
open scoped NNReal

namespace AhlbergHoffman.Strict.MetricGraph

/-- Concatenation of two metric-graph walks that share an endpoint. -/
def append {x y z : MetricGraphPoint} (p : MetricGraphWalk x y) (q : MetricGraphWalk y z) :
    MetricGraphWalk x z := match p with
  | .nil _ => q
  | .cons step tail => .cons step (append tail q)

theorem walkCost_append (ω : Config) {x y z : MetricGraphPoint}
    (p : MetricGraphWalk x y) (q : MetricGraphWalk y z) :
    metricGraphWalkCost ω (append p q) = metricGraphWalkCost ω p + metricGraphWalkCost ω q := by
  induction p with
  | nil => simp [append, metricGraphWalkCost]
  | cons step tail ih => simp only [append, metricGraphWalkCost, ih, add_assoc]

/-- Traversal of the same lattice edge segment in the opposite direction. -/
def reverseStep {x y : MetricGraphPoint} (s : MetricGraphStep x y) : MetricGraphStep y x :=
  ⟨s.startVertex, s.endVertex, s.adjacent, s.endFraction, s.startFraction, s.end_eq, s.start_eq⟩

/-- Metric-graph walk obtained by reversing its order and direction of traversal. -/
def reverse {x y : MetricGraphPoint} (p : MetricGraphWalk x y) : MetricGraphWalk y x := match p with
  | .nil x => .nil x
  | .cons step tail => append (reverse tail) (.cons (reverseStep step) (.nil _))

/-- Metric-graph step traversing one lattice edge from endpoint to endpoint. -/
def vertexStep {u v : ℤ × ℤ} (h : grid.Adj u v) : MetricGraphStep (vertex u) (vertex v) :=
  ⟨u, v, h, 0, 1, by simp [vertex], by simp [vertex]⟩

/-- Metric-graph walk obtained by lifting each lattice edge of the given walk. -/
def liftWalk {u v : ℤ × ℤ} (p : grid.Walk u v) : MetricGraphWalk (vertex u) (vertex v) :=
  match p with
  | .nil => .nil _
  | .cons h p => .cons (vertexStep h) (liftWalk p)

theorem walkCost_liftWalk (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    metricGraphWalkCost ω (liftWalk p) = walkCost ω p := by
  induction p with
  | nil => simp [liftWalk, metricGraphWalkCost, walkCost]
  | cons h p ih =>
    simp [liftWalk, metricGraphWalkCost, metricGraphStepCost, vertexStep, ih, Shape.walkCost_cons]

theorem nonempty_latticeWalk (u v : ℤ × ℤ) : Nonempty (grid.Walk u v) := by
  have hc : grid.Connected := by
    rw [Glue.grid_eq_squareLattice]
    exact Planar.squareLattice_connected
  exact hc.preconnected u v

/-- Step from a metric-graph point to the initial vertex of its representing edge. -/
def toStartStep {x : MetricGraphPoint} (r : Representation x) :
    MetricGraphStep x (vertex r.startVertex) :=
  ⟨r.startVertex, r.endVertex, r.adjacent, r.fraction, 0, by
    simpa only [AffineMap.lineMap_apply_module] using r.point_eq, by simp [vertex]⟩

instance nonempty_walk (x y : MetricGraphPoint) : Nonempty (MetricGraphWalk x y) := by
  obtain ⟨p⟩ := nonempty_latticeWalk (representation x).startVertex (representation y).startVertex
  exact ⟨.cons (toStartStep (representation x))
    (append (liftWalk p) (.cons (reverseStep (toStartStep (representation y))) (.nil _)))⟩

theorem passageTime_le_walkCost (ω : Config) {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    metricGraphPassageTime ω x y ≤ metricGraphWalkCost ω p := ciInf_le (OrderBot.bddBelow _) p

theorem abs_vertexDistance_sub_le (ω : Config) (z u v : ℤ × ℤ) (huv : grid.Adj u v) :
    |(passageTime ω z v : ℝ) - (passageTime ω z u : ℝ)| ≤ (ω ⟨s(u, v), huv⟩ : ℝ) := by
  have he : passageTime ω u v ≤ ω ⟨s(u, v), huv⟩ := by
    simpa [walkCost] using Shape.passageTime_le_walkCost ω (SimpleGraph.Walk.cons huv .nil)
  have h1 := Shape.passageTime_triangle ω z u v
  have h2 := Shape.passageTime_triangle ω z v u
  rw [Shape.passageTime_symm ω v u] at h2
  have he' : (passageTime ω u v : ℝ) ≤ ω ⟨s(u, v), huv⟩ := NNReal.coe_le_coe.2 he
  have h1' : (passageTime ω z v : ℝ) ≤ passageTime ω z u + passageTime ω u v :=
    NNReal.coe_le_coe.2 h1
  have h2' : (passageTime ω z u : ℝ) ≤ passageTime ω z v + passageTime ω u v :=
    NNReal.coe_le_coe.2 h2
  exact abs_le.2 ⟨by linarith only [h2', he'], by linarith only [h1', he']⟩

/-- Fractional routes give exactly the original passage time on lattice vertices. -/
theorem passageTime_vertex (ω : Config) (u v : ℤ × ℤ) :
    metricGraphPassageTime ω (vertex u) (vertex v) = passageTime ω u v := by
  apply le_antisymm
  · let : Nonempty (grid.Walk u v) := nonempty_latticeWalk u v
    apply le_ciInf
    intro p
    exact (passageTime_le_walkCost ω (liftWalk p)).trans_eq (walkCost_liftWalk ω p)
  · apply le_ciInf
    intro path
    have h := interpolate_walk_le ω (fun z => (passageTime ω u z : ℝ))
      (abs_vertexDistance_sub_le ω u) path
    rw [interpolate_vertex, interpolate_vertex, Shape.passageTime_self, NNReal.coe_zero,
      sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h
    exact NNReal.coe_le_coe.1 h

end AhlbergHoffman.Strict.MetricGraph

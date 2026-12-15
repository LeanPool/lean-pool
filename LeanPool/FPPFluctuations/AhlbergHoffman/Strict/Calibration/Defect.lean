/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.Main
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.MetricGraph.Interpolation

/-! # Fractional calibration and nonnegative path defect

Paths retain every edge occurrence, including repeated edges and zero-cost traversals.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Calibration

/-- Interpolate the increments from the origin along the metric graph. -/
def graphPotential (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (x : MetricGraphPoint) : ℝ :=
  MetricGraph.interpolate (fun z => B ω 0 z) x

/-- The difference of the interpolated potential between two graph points. -/
def graphIncrement (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (x y : MetricGraphPoint) : ℝ :=
  graphPotential B ω y - graphPotential B ω x

/-- The cost of a metric-graph walk minus its potential increment. -/
def pathDefect (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) {x y : MetricGraphPoint} (path : MetricGraphWalk x y) : ℝ :=
  (metricGraphWalkCost ω path : ℝ) - graphIncrement B ω x y

theorem graphIncrement_add (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (x y z : MetricGraphPoint) :
    graphIncrement B ω x z = graphIncrement B ω x y + graphIncrement B ω y z := by
  simp only [graphIncrement]
  ring

theorem passageTime_le_adjacent_weight (ω : Config) {u v : ℤ × ℤ} (huv : grid.Adj u v) :
    (passageTime ω u v : ℝ) ≤ (ω ⟨s(u, v), huv⟩ : ℝ) := by
  have hh := Glue.passageTime_le ω (SimpleGraph.Walk.cons huv (.nil))
  simpa only [walkCost, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, SimpleGraph.Dart.edge] using
    (show (passageTime ω u v : ℝ) ≤ (walkCost ω (SimpleGraph.Walk.cons huv (.nil)) : ℝ)
      from by exact_mod_cast hh)

theorem IsCalibration.ae_edge_domination {P : Measure Config} {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : IsCalibration P h B) :
    ∀ᵐ ω ∂P, ∀ u v (huv : grid.Adj u v),
      |B ω 0 v - B ω 0 u| ≤ (ω ⟨s(u, v), huv⟩ : ℝ) := by
  filter_upwards [hB.identities] with ω hω
  intro u v huv
  have he := hω.1 0 u v
  have he' : B ω 0 v - B ω 0 u = B ω u v := by linarith only [he]
  rw [he']
  exact (hω.2.1 u v).trans (passageTime_le_adjacent_weight ω huv)

theorem IsCalibration.ae_pathDefect_nonneg {P : Measure Config} {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : IsCalibration P h B) :
    ∀ᵐ ω ∂P, ∀ (x y : MetricGraphPoint) (path : MetricGraphWalk x y),
      0 ≤ pathDefect B ω path := by
  filter_upwards [hB.ae_edge_domination] with ω hω
  intro x y path
  have hh := MetricGraph.interpolate_walk_le ω (fun z => B ω 0 z) hω path
  exact sub_nonneg.mpr ((le_abs_self _).trans hh)

end AhlbergHoffman.Strict.Calibration

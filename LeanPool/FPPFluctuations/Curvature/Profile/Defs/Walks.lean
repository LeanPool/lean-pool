/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic

/-! Transverse span, first visits, and segment costs of lattice walks. -/

@[expose] public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- The range of `P` on the vertices of a walk (`span_P`, d:region pl:2373–2378). -/
noncomputable def transverseSpan (t : ℝ) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) : ℝ :=
  ⨆ u : π.support.toFinset, ⨆ w : π.support.toFinset,
    |lineOffset t 0 (u : Vertex 1) - lineOffset t 0 (w : Vertex 1)|

/-- Index of the first vertex of `π` in column `c` (`π.length + 1` if there is none). -/
def firstHitIndex {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (c : ℤ) : ℕ :=
  π.support.findIdx (fun z => decide (z.1 = c))

/-- Cost of the steps `i, …, j − 1` of a walk. -/
noncomputable def segmentCost (ω : Config 1) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    (i j : ℕ) : ℝ :=
  (((π.darts.drop i).take (j - i)).map fun d => (ω ⟨d.edge, d.edge_mem⟩ : ℝ)).sum

end FPPCurvature

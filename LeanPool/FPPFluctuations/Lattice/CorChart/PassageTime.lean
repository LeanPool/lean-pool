/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Restricted passage times on arbitrary sets of physical edges. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corStripEdges_zero (a b : ℤ) : corStripEdges 0 a b = stripEdgeSet a b := by
  ext e
  simp only [corStripEdges, stripEdgeSet, corInStrip, corColumn, zero_mul, add_zero]

theorem corTime_zero_chart (a b : ℤ) (ω : Config 1) (u v : Vertex 1) :
    corTime 0 a b ω u v = stripTime a b ω u v := by
  rw [corTime, corStripEdges_zero]
  rfl

theorem corWalkIn.nil (A : Set (Edge 1)) (u : Vertex 1) :
    corWalkIn A (Walk.nil : (latticeGraph 1).Walk u u) := by
  simp [corWalkIn]

theorem corWalkIn.mono {A B : Set (Edge 1)} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : corWalkIn A p) (hAB : A ⊆ B) :
    corWalkIn B p :=
  fun d hd => hAB (hp d hd)

theorem corWalkIn.append {A : Set (Edge 1)} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hp : corWalkIn A p) (hq : corWalkIn A q) : corWalkIn A (p.append q) := by
  intro d hd
  rw [Walk.darts_append, List.mem_append] at hd
  exact hd.elim (hp d) (hq d)

theorem corWalkIn.reverse {A : Set (Edge 1)} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : corWalkIn A p) : corWalkIn A p.reverse := by
  intro d hd
  simpa only [Dart.edge_symm] using hp d.symm (Walk.mem_darts_reverse.mp hd)

theorem corWalkIn.bypass {A : Set (Edge 1)} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : corWalkIn A p) : corWalkIn A p.bypass :=
  fun d hd => hp d (p.darts_bypass_subset_darts hd)

theorem measurable_corTimeIn (A : Set (Edge 1)) (u v : Vertex 1) :
    Measurable (fun ω : Config 1 => corTimeIn A ω u v) :=
  Measurable.iInf fun p => Measurable.iInf fun _ => (measurable_walkCost p).coe_nnreal_ennreal

theorem corTimeIn_le_walkCost {A : Set (Edge 1)} (ω : Config 1) {u v : Vertex 1}
    {γ : (latticeGraph 1).Walk u v} (h : corWalkIn A γ) :
    corTimeIn A ω u v ≤ (walkCost ω γ : ℝ≥0∞) :=
  iInf₂_le γ h

theorem corTimeIn_triangle (A : Set (Edge 1)) (ω : Config 1) (u v w : Vertex 1) :
    corTimeIn A ω u w ≤ corTimeIn A ω u v + corTimeIn A ω v w := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun p hp q hq => ?_
  simpa only [walkCost_append, ENNReal.coe_add] using
    corTimeIn_le_walkCost ω (corWalkIn.append hp hq)

private theorem corTimeIn_le_reverse (A : Set (Edge 1)) (ω : Config 1) (u v : Vertex 1) :
    corTimeIn A ω u v ≤ corTimeIn A ω v u := by
  refine le_iInf₂ fun p hp => ?_
  simpa only [walkCost_reverse] using corTimeIn_le_walkCost ω (corWalkIn.reverse hp)

theorem corTimeIn_symm (A : Set (Edge 1)) (ω : Config 1) (u v : Vertex 1) :
    corTimeIn A ω u v = corTimeIn A ω v u :=
  le_antisymm (corTimeIn_le_reverse A ω u v) (corTimeIn_le_reverse A ω v u)

theorem corTimeIn_anti {A B : Set (Edge 1)} (hAB : A ⊆ B) (ω : Config 1) (u v : Vertex 1) :
    corTimeIn B ω u v ≤ corTimeIn A ω u v :=
  le_iInf₂ fun _ hp => corTimeIn_le_walkCost ω (corWalkIn.mono hp hAB)

theorem corTimeIn_congr {A : Set (Edge 1)} {ω ξ : Config 1} (h : ∀ e ∈ A, ω e = ξ e)
    (u v : Vertex 1) : corTimeIn A ω u v = corTimeIn A ξ u v := by
  unfold corTimeIn
  refine iInf_congr fun p => iInf_congr fun hp => ?_
  congr 1
  apply walkCost_congr
  intro e he
  rw [Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, heq⟩ := he
  have hedge : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  exact h e (hedge ▸ hp d hd)

end FPPLattice

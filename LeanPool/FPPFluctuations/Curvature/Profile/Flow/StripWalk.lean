/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Basic.NNReal.Basic

/-! The finite induced lattice graph used by the assignment formulation. -/

@[expose] public section

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal

namespace FPPCurvature

/-- An induced-graph step whose underlying lattice edge belongs to the strip. -/
def flowStripAdj (a b : ℤ) {V : Finset (Vertex 1)} (x y : V) : Prop :=
  ∃ h : (latticeGraph 1).Adj x.val y.val, (⟨s(x.val, y.val), h⟩ : Edge 1) ∈ stripEdgeSet a b

/-- The nonnegative step cost. The assignment's diagonal consists of unused vertices. -/
noncomputable def flowStepCost (ω : Config 1) (x y : Vertex 1) : ℝ := by
  classical
  exact if h : (latticeGraph 1).Adj x y then (ω ⟨s(x, y), h⟩ : ℝ) else 0

theorem flowStepCost_nonneg (ω : Config 1) (x y : Vertex 1) : 0 ≤ flowStepCost ω x y := by
  unfold flowStepCost
  split
  · exact NNReal.coe_nonneg _
  · exact le_rfl

theorem flowStepCost_self (ω : Config 1) (x : Vertex 1) : flowStepCost ω x x = 0 := by
  simp [flowStepCost]

/-- Inclusion of the finite induced graph in the lattice. -/
abbrev flowLatticeInclusion (V : Finset (Vertex 1)) :
    (latticeGraph 1).induce (V : Set (Vertex 1)) →g latticeGraph 1 :=
  (Embedding.induce (V : Set (Vertex 1))).toHom

theorem flow_support_map_iff {V : Finset (Vertex 1)} {x y : V}
    (p : ((latticeGraph 1).induce (V : Set (Vertex 1))).Walk x y) (z : V) :
    z.val ∈ (p.map (flowLatticeInclusion V)).support ↔ z ∈ p.support := by
  rw [Walk.support_map, List.mem_map]
  exact ⟨fun ⟨v, hv, he⟩ => Subtype.ext he ▸ hv, fun hz => ⟨z, hz, rfl⟩⟩

theorem flow_map_strip_iff {V : Finset (Vertex 1)} {x y : V}
    (p : ((latticeGraph 1).induce (V : Set (Vertex 1))).Walk x y) (a b : ℤ) :
    IsStripWalk a b (p.map (flowLatticeInclusion V)) ↔
      ∀ d ∈ p.darts, flowStripAdj a b d.fst d.snd := by
  unfold IsStripWalk
  rw [Walk.darts_map]
  constructor
  · intro h d hd
    exact ⟨(flowLatticeInclusion V).map_adj d.adj, h _ (List.mem_map_of_mem hd)⟩
  · intro h d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨_, hs⟩ := h e he
    exact hs

theorem flow_step_sum_eq {V : Finset (Vertex 1)} {x y : V}
    (p : ((latticeGraph 1).induce (V : Set (Vertex 1))).Walk x y) (ω : Config 1) :
    (p.darts.map (fun d => flowStepCost ω d.fst.val d.snd.val)).sum =
      (walkCost ω (p.map (flowLatticeInclusion V)) : ℝ) := by
  simp only [walkCost, NNReal.coe_list_sum, Walk.darts_map, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro d _
  have hd : (latticeGraph 1).Adj d.fst.val d.snd.val := (flowLatticeInclusion V).map_adj d.adj
  simp only [flowStepCost, dite_eq_left hd]
  rfl

end FPPCurvature

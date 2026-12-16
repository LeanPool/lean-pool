/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FinCases

/-!
# Run chains and defects of planar walks

An oriented run records its traversed edges. A chain places a single lattice
step between successive runs and requires the recorded edge sets to be disjoint.
The defect count is computed along the dart list, so it counts traversals with
multiplicity.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance
open CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

/-- The four unit steps of `ℤ²`, `+e₁`, `+e₂`, `-e₁`, `-e₂`. -/
@[expose] def unitStep4 : Fin 4 → Vertex 1
  | 0 => (1, 0)
  | 1 => (0, fun _ => 1)
  | 2 => (-1, 0)
  | 3 => (0, fun _ => -1)

private theorem unitStep4_eq_pos_transverse : unitStep4 1 = unitStep (some 0) true := by
  refine Prod.ext rfl (funext fun i => ?_)
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [unitStep4, unitStep]

private theorem unitStep4_eq_neg_transverse : unitStep4 3 = unitStep (some 0) false := by
  refine Prod.ext rfl (funext fun i => ?_)
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [unitStep4, unitStep]

/-- Every lattice adjacency is a translate of one of the four enumerated steps. -/
theorem exists_eq_add_unitStep4_of_adj {x y : Vertex 1} (h : (latticeGraph 1).Adj x y) :
    ∃ d : Fin 4, y = x + unitStep4 d := by
  obtain ⟨axis, sign, rfl⟩ := latticeGraph_adj_iff.1 h
  cases axis with
  | none =>
    cases sign
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  | some i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases sign
    · exact ⟨3, by rw [unitStep4_eq_neg_transverse]⟩
    · exact ⟨1, by rw [unitStep4_eq_pos_transverse]⟩

/-- Each enumerated step gives a lattice adjacency. -/
theorem adj_add_unitStep4 (x : Vertex 1) (d : Fin 4) :
    (latticeGraph 1).Adj x (x + unitStep4 d) := by
  apply latticeGraph_adj_iff.2
  fin_cases d
  · exact ⟨none, true, rfl⟩
  · exact ⟨some 0, true, congrArg (x + ·) unitStep4_eq_pos_transverse⟩
  · exact ⟨none, false, rfl⟩
  · exact ⟨some 0, false, congrArg (x + ·) unitStep4_eq_neg_transverse⟩

/-- The edges of a walk, as a finset of lattice edges. -/
@[expose] noncomputable def walkEdgeFinset {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) : Finset (Edge 1) := by
  classical
  exact (γ.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)).toFinset

/-- `RunChain x v j A`: `A` is the edge set of a chain from `x` to `v` made of at most `j + 1`
oriented runs (oriented walks) with pairwise disjoint edge sets, consecutive runs separated by one
unit step. The set `A` is the union of the run edges. -/
inductive RunChain : Vertex 1 → Vertex 1 → ℕ → Finset (Edge 1) → Prop
  | run {x v : Vertex 1} {j : ℕ} (γ : (latticeGraph 1).Walk x v) (hγ : IsOrientedWalk γ) :
      RunChain x v j (walkEdgeFinset γ)
  | cons {x y v : Vertex 1} {j : ℕ} {B : Finset (Edge 1)} (γ : (latticeGraph 1).Walk x y)
      (hγ : IsOrientedWalk γ) (d : Fin 4) (hB : RunChain (y + unitStep4 d) v j B)
      (hdisj : Disjoint (walkEdgeFinset γ) B) :
      RunChain x v (j + 1) (walkEdgeFinset γ ∪ B)

/-- The defects of a walk for a set `good` of edges: the darts that are not an oriented step along
a good edge. -/
@[expose] noncomputable def defectCount (good : Edge 1 → Prop) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) : ℕ := by
  classical
  exact (γ.darts.filter fun d => ¬ (IsOrientedStep d.fst d.snd ∧ good ⟨d.edge, d.edge_mem⟩)).length

/-- The empty walk has no defects. -/
@[simp] theorem defectCount_nil (good : Edge 1 → Prop) (x : Vertex 1) :
    defectCount good (SimpleGraph.Walk.nil : (latticeGraph 1).Walk x x) = 0 := rfl

/-- An initial good oriented step leaves the defect count unchanged. -/
theorem defectCount_cons_of_good (good : Edge 1 → Prop) {x y v : Vertex 1}
    (h : (latticeGraph 1).Adj x y) (γ : (latticeGraph 1).Walk y v)
    (hs : IsOrientedStep x y ∧ good ⟨s(x, y), h⟩) :
    defectCount good (.cons h γ) = defectCount good γ := by
  classical
  simp only [defectCount, SimpleGraph.Walk.darts_cons]
  rw [List.filter_cons_of_neg]
  change ¬ (decide (¬ (IsOrientedStep x y ∧ good ⟨s(x, y), h⟩)) = true)
  simpa only [decide_eq_true_eq, not_not] using hs

/-- An initial step that fails either requirement contributes one defect. -/
theorem defectCount_cons_of_defect (good : Edge 1 → Prop) {x y v : Vertex 1}
    (h : (latticeGraph 1).Adj x y) (γ : (latticeGraph 1).Walk y v)
    (hs : ¬ (IsOrientedStep x y ∧ good ⟨s(x, y), h⟩)) :
    defectCount good (.cons h γ) = defectCount good γ + 1 := by
  classical
  simp only [defectCount, SimpleGraph.Walk.darts_cons]
  rw [List.filter_cons_of_pos]
  · simp only [List.length_cons]
  · exact decide_eq_true hs

/-- A chain remains valid when the defect budget increases. -/
theorem RunChain.mono {x v : Vertex 1} {j k : ℕ} {A : Finset (Edge 1)} (h : RunChain x v j A)
    (hjk : j ≤ k) : RunChain x v k A := by
  induction h generalizing k with
  | run γ hγ => exact .run γ hγ
  | cons γ hγ d _ hdisj ih =>
    cases k with
    | zero => omega
    | succ k => exact .cons γ hγ d (ih (Nat.le_of_succ_le_succ hjk)) hdisj

end FPPCurvature.Oriented

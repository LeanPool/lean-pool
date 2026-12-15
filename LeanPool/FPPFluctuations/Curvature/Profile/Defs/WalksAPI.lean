/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
import LeanPool.FPPFluctuations.Lattice.RegPaths
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Bounds on transverse span, the first-hit specification, and additivity of segment costs. -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- Every pair of vertices of the walk contributes a displacement bounded by the span. -/
theorem le_transverseSpan (t : ℝ) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {u w : Vertex 1} (hu : u ∈ π.support) (hw : w ∈ π.support) :
    |lineOffset t 0 u - lineOffset t 0 w| ≤ transverseSpan t π := by
  let u' : π.support.toFinset := ⟨u, List.mem_toFinset.mpr hu⟩
  let w' : π.support.toFinset := ⟨w, List.mem_toFinset.mpr hw⟩
  unfold transverseSpan
  calc
    _ ≤ ⨆ v : π.support.toFinset, |lineOffset t 0 u' - lineOffset t 0 v| :=
      le_ciSup (finite_range _).bddAbove w'
    _ ≤ _ := le_ciSup (f := fun q : π.support.toFinset =>
      ⨆ v : π.support.toFinset, |lineOffset t 0 q - lineOffset t 0 v|)
      (finite_range _).bddAbove u'

theorem transverseSpan_nonneg (t : ℝ) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) :
    0 ≤ transverseSpan t π :=
  (abs_nonneg _).trans (le_transverseSpan t π π.start_mem_support π.start_mem_support)

/-- A column between the endpoints has a first visit, and all earlier vertices miss it. -/
theorem firstHitIndex_spec {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (c : ℤ)
    (hx : x.1 ≤ c) (hy : c ≤ y.1) :
    firstHitIndex π c ≤ π.length ∧ (π.getVert (firstHitIndex π c)).1 = c ∧
      ∀ i < firstHitIndex π c, (π.getVert i).1 ≠ c := by
  obtain ⟨v, hv⟩ := regFirstHit_exists π hx hy
  have hmem : vtx c v ∈ π.support :=
    List.mem_of_find?_eq_some (show π.support.find? (fun z => z.1 == c) = _ from hv)
  have hcol : (vtx c v).1 = c := rfl
  have hidx : firstHitIndex π c < π.support.length :=
    List.findIdx_lt_length_of_exists ⟨vtx c v, hmem, decide_eq_true hcol⟩
  have hle : firstHitIndex π c ≤ π.length := by
    rw [π.length_support] at hidx
    omega
  refine ⟨hle, ?_, ?_⟩
  · rw [π.getVert_eq_support_getElem hle]
    exact of_decide_eq_true (List.findIdx_getElem (w := hidx))
  · intro i hi
    have hi' : i ≤ π.length := (Nat.le_of_lt hi).trans hle
    rw [π.getVert_eq_support_getElem hi']
    exact of_decide_eq_false (List.not_of_lt_findIdx hi)

/-- Consecutive index intervals concatenate, including when a bound exceeds the walk length. -/
theorem segmentCost_add (ω : Config 1) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    segmentCost ω π i j + segmentCost ω π j k = segmentCost ω π i k := by
  have hsplit : (π.darts.drop i).take (k - i) =
      (π.darts.drop i).take (j - i) ++ (π.darts.drop j).take (k - j) := by
    have hsum : k - i = (j - i) + (k - j) := by omega
    rw [hsum, List.take_add, List.drop_drop, show i + (j - i) = j by omega]
  simp only [segmentCost, hsplit, List.map_append, List.sum_append]

/-- The full index interval counts each dart with its multiplicity. -/
theorem segmentCost_zero_length (ω : Config 1) {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) :
    segmentCost ω π 0 π.length = (walkCost ω π : ℝ) := by
  simp only [segmentCost, Nat.sub_zero, List.drop_zero, ← π.length_darts, List.take_length,
    walkCost]
  rw [NNReal.coe_list_sum, List.map_map]
  rfl

end FPPCurvature

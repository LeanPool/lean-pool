/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! The boundary darts of the recorded row segments in y:hit (pl:4806–4824). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Layer bounds for the first and last darts of a nonempty layered segment. -/
theorem splice_segment_boundary_layers {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {i j : ℕ} (hij : i < j) (hj : j ≤ p.darts.length)
    (hp : IsLayeredWalk L a b ((p.drop i).take (j - i))) :
    a ≤ layerOf L ⟨(getElem p.darts i (by omega)).edge, (getElem p.darts i (by omega)).edge_mem⟩ ∧
      layerOf L ⟨(getElem p.darts (j - 1) (by omega)).edge,
        (getElem p.darts (j - 1) (by omega)).edge_mem⟩ < b := by
  have hm (n : ℕ) (hin : i ≤ n) (hnj : n < j) :
      getElem p.darts n (by omega) ∈ ((p.drop i).take (j - i)).darts := by
    rw [Walk.darts_take, Walk.darts_drop]
    have hn : n - i < ((p.darts.drop i).take (j - i)).length := by
      rw [List.length_take, List.length_drop]
      omega
    have hei : i + (n - i) = n := by omega
    simpa only [List.getElem_take, List.getElem_drop, hei] using List.getElem_mem hn
  exact ⟨(hp.1 _ (hm i le_rfl hij)).2.1, (hp.1 _ (hm (j - 1) (by omega) (by omega))).2.2⟩

end FPPCurvature

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Locating a shared edge in the required prefix or suffix by its layer (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A traversed edge of a layered walk is eligible and lies in the walk's layer interval. -/
theorem splice_edge_layer_bounds {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    {x : Edge 1} (hx : x ∈ walkEdgeSet p) :
    ¬ IsJoiningVertical L x ∧ a ≤ layerOf L x ∧ layerOf L x < b := by
  change x.val ∈ p.edges at hx
  rw [Walk.edges_eq_map_darts, List.mem_map] at hx
  obtain ⟨d, hd, he⟩ := hx
  exact (Subtype.ext he : (⟨d.edge, d.edge_mem⟩ : Edge 1) = x) ▸ hp.1 d hd

/-- An edge in a layered concatenation below the transition is traversed by its prefix. -/
theorem splice_edge_in_prefix {L : ℕ} {a b : ℤ} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (hq : IsLayeredWalk L a b q) {x : Edge 1}
    (hx : x ∈ walkEdgeSet (p.append q)) (hlt : layerOf L x < a) :
    x ∈ walkEdgeSet p := by
  change x.val ∈ (p.append q).edges at hx
  rw [Walk.edges_append, List.mem_append] at hx
  exact hx.resolve_right fun he => (not_le_of_gt hlt) (splice_edge_layer_bounds q hq he).2.1

/-- An edge in a layered concatenation at or above the transition is traversed by its suffix. -/
theorem splice_edge_in_suffix {L : ℕ} {a b : ℤ} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (hp : IsLayeredWalk L a b p) {x : Edge 1}
    (hx : x ∈ walkEdgeSet (p.append q)) (hle : b ≤ layerOf L x) :
    x ∈ walkEdgeSet q := by
  change x.val ∈ (p.append q).edges at hx
  rw [Walk.edges_append, List.mem_append] at hx
  exact hx.resolve_left fun he => (not_lt_of_ge hle) (splice_edge_layer_bounds p hp he).2.2

/-- The option's ordinary pieces use edges of its underlying full walk when the walks have the
same concatenated dart list. -/
theorem splice_edge_in_combined {L d m i : ℕ} {κ : OptionKind} (V : FullWalk L m)
    (W : OptionWalk L d m i κ) (hV : V.walk.darts = (W.pre.darts ++ W.mid.darts) ++ W.post.darts)
    {x : Edge 1} (hx : x ∈ walkEdgeSet W.pre ∨ x ∈ walkEdgeSet W.post) :
    x ∈ walkEdgeSet V.walk := by
  change x.val ∈ V.walk.edges
  rw [Walk.edges_eq_map_darts, hV, List.map_append, List.map_append, ← Walk.edges_eq_map_darts,
    ← Walk.edges_eq_map_darts, ← Walk.edges_eq_map_darts]
  exact List.mem_append.mpr (hx.elim (fun h => Or.inl (List.mem_append.mpr (Or.inl h))) Or.inr)

end FPPCurvature

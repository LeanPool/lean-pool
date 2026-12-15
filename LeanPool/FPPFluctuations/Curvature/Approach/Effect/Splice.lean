/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Splicing layered walks within their shared layer copies. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem approach_append_overlapping_layer {L : ℕ} {i j l : ℤ} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hi : i ≤ l) (hj : l < j)
    (hp : IsLayeredWalk L i (l + 1) p) (hq : IsLayeredWalk L l j q) :
    IsLayeredWalk L i j (p.append q) :=
  approach_layered_append (hp.mono le_rfl (by omega)) (hq.mono hi le_rfl)
    (fun d hd e he => (show layerOf L ⟨d.edge, d.edge_mem⟩ ≤ l from by
      have := (hp.1 d hd).2.2
      omega).trans (hq.1 e he).2.1)

theorem approach_split_layer_bounds {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {a u v b : Vertex 1}
    (p : (latticeGraph 1).Walk a u) (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v b) (h : IsLayeredWalk L i j (p.append (q.append r)))
    (hq : ¬q.Nil) :
    ∃ l k : ℤ, i ≤ l ∧ l ≤ k ∧ k < j ∧
      l * L ≤ u.1 ∧ u.1 ≤ (l + 1) * L ∧ k * L ≤ v.1 ∧ v.1 ≤ (k + 1) * L ∧
      IsLayeredWalk L i (l + 1) p ∧ IsLayeredWalk L l (k + 1) q ∧
      IsLayeredWalk L k j r := by
  let d := q.firstDart hq
  let e := q.lastDart hq
  let l := layerOf L ⟨d.edge, d.edge_mem⟩
  let k := layerOf L ⟨e.edge, e.edge_mem⟩
  have hd : d ∈ q.darts := q.firstDart_mem_darts hq
  have he : e ∈ q.darts := q.lastDart_mem_darts hq
  have hsub : q.darts.Sublist (p.append (q.append r)).darts := by
    simp only [Walk.darts_append]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hlq := approach_layered_sublist h hsub
  have hordered := hlq.2
  rw [List.pairwise_map] at hordered
  have hfirst (z : (latticeGraph 1).Dart) (hz : z ∈ q.darts) :
      l ≤ layerOf L ⟨z.edge, z.edge_mem⟩ := by
    dsimp only [l]
    rw [show d = q.darts.head (Walk.darts_eq_nil.not.mpr hq) from q.firstDart_eq_head_darts hq]
    exact hordered.rel_head_of_rel_head_head hz le_rfl
  have hlast (z : (latticeGraph 1).Dart) (hz : z ∈ q.darts) :
      layerOf L ⟨z.edge, z.edge_mem⟩ ≤ k := by
    dsimp only [k]
    rw [show e = q.darts.getLast (Walk.darts_eq_nil.not.mpr hq) from q.lastDart_eq_getLast_darts hq]
    exact hordered.rel_getLast_of_rel_getLast_getLast hz le_rfl
  have hu : u ∈ d.edge := by
    rw [q.edge_firstDart hq]
    exact Sym2.mem_mk_left _ _
  have hv : v ∈ e.edge := by
    rw [q.edge_lastDart hq]
    exact Sym2.mem_mk_right _ _
  obtain ⟨hu₀, hu₁⟩ := approach_dart_endpoints hL d (hlq.1 d hd).1 hu
  obtain ⟨hv₀, hv₁⟩ := approach_dart_endpoints hL e (hlq.1 e he).1 hv
  refine ⟨l, k, (hlq.1 d hd).2.1, hfirst e he, (hlq.1 e he).2.2, hu₀, hu₁, hv₀, hv₁,
    ⟨?_, ?_⟩, ⟨?_, hlq.2⟩, ⟨?_, ?_⟩⟩
  · intro z hz
    have hz' := h.1 z (by rw [Walk.darts_append]; exact List.mem_append_left _ hz)
    refine ⟨hz'.1, hz'.2.1, Int.lt_add_one_iff.mpr (approach_dart_layers_ordered h hz ?_)⟩
    rw [Walk.darts_append]
    exact List.mem_append_left _ hd
  · exact (approach_layered_sublist h (by
      rw [Walk.darts_append]; exact List.sublist_append_left _ _)).2
  · intro z hz
    exact ⟨(hlq.1 z hz).1, hfirst z hz, Int.lt_add_one_iff.mpr (hlast z hz)⟩
  · intro z hz
    have hz' := h.1 z (by
      rw [Walk.darts_append, Walk.darts_append]
      exact List.mem_append_right _ (List.mem_append_right _ hz))
    rw [Walk.append_assoc] at h
    exact ⟨hz'.1, approach_dart_layers_ordered h
      (by rw [Walk.darts_append]; exact List.mem_append_right _ he) hz, hz'.2.2⟩
  · exact (approach_layered_sublist h (by
      rw [Walk.darts_append, Walk.darts_append]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _))).2

end FPPCurvature

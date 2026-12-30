/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Splitting layered walks at a shared edge in either orientation (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem splice_dart_layer_le {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L a b p)
    {i j : ℕ} (hi : i < p.darts.length) (hj : j < p.darts.length) (hij : i ≤ j) :
    layerOf L ⟨(getElem p.darts i hi).edge, (getElem p.darts i hi).edge_mem⟩ ≤
      layerOf L ⟨(getElem p.darts j hj).edge, (getElem p.darts j hj).edge_mem⟩ := by
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (List.pairwise_map.mp hp.2) _ _ hi hj hij

private theorem splice_take_drop_layered {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L a b p)
    (i : ℕ) (hi : i < p.darts.length) (k : ℕ) (hik : i ≤ k) (hki : k ≤ i + 1) :
    let l := layerOf L ⟨(getElem p.darts i hi).edge, (getElem p.darts i hi).edge_mem⟩
    IsLayeredWalk L a (l + 1) (p.take k) ∧ IsLayeredWalk L l b (p.drop k) := by
  dsimp only
  constructor
  · rw [IsLayeredWalk, Walk.darts_take]
    refine ⟨?_, hp.2.sublist ((List.take_sublist (l := p.darts) k).map _)⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjk : j < k := by
      rw [List.length_take] at hj
      exact hj.trans_le (min_le_left _ _)
    have hj' : j < p.darts.length := by omega
    rw [List.getElem_take]
    obtain ⟨hn, ha, _⟩ := hp.1 _ (List.getElem_mem hj')
    exact ⟨hn, ha, (splice_dart_layer_le hp hj' hi (by omega)).trans_lt (lt_add_one _)⟩
  · rw [IsLayeredWalk, Walk.darts_drop]
    refine ⟨?_, hp.2.sublist ((List.drop_sublist (l := p.darts) k).map _)⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : k + j < p.darts.length := by
      rw [List.length_drop] at hj
      omega
    rw [List.getElem_drop]
    obtain ⟨hn, _, hb⟩ := hp.1 _ (List.getElem_mem hj')
    exact ⟨hn, splice_dart_layer_le hp hi hj' (by omega), hb⟩

private theorem splice_split_at_edge_vertex {L : ℕ} {a b : ℤ} {u v x : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    {e : Edge 1} (he : e ∈ walkEdgeSet p) (hx : x ∈ (e : Sym2 (Vertex 1))) :
    ∃ (l : (latticeGraph 1).Walk u x) (r : (latticeGraph 1).Walk x v),
      l.append r = p ∧ IsLayeredWalk L a (layerOf L e + 1) l ∧
        IsLayeredWalk L (layerOf L e) b r := by
  change (e : Sym2 (Vertex 1)) ∈ p.edges at he
  rw [Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, he⟩ := List.mem_map.mp he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have he' : (⟨(getElem p.darts i hi).edge, (getElem p.darts i hi).edge_mem⟩ : Edge 1) = e :=
    Subtype.ext he
  subst e
  have hx' : x = (getElem p.darts i hi).fst ∨ x = (getElem p.darts i hi).snd :=
    Sym2.mem_iff.mp hx
  obtain ⟨k, hk, hki, hv⟩ : ∃ k : ℕ, i ≤ k ∧ k ≤ i + 1 ∧ p.getVert k = x := by
    rcases hx' with rfl | rfl
    · exact ⟨i, le_rfl, Nat.le_succ i, (congrArg (fun d : (latticeGraph 1).Dart =>
      d.fst) (Walk.darts_getElem_eq_getVert i hi)).symm⟩
    · exact ⟨i + 1, Nat.le_succ i, le_rfl,
        (congrArg (fun d : (latticeGraph 1).Dart => d.snd) (Walk.darts_getElem_eq_getVert i
          hi)).symm⟩
  obtain ⟨hl, hr⟩ := splice_take_drop_layered hp i hi k hk hki
  subst x
  exact ⟨p.take k, p.drop k, Walk.append_take_drop_eq p k, hl, hr⟩

/-- Split two layered walks at the same endpoint of a common edge. Both crossed concatenations are
layered, even if the walks traverse the edge in opposite directions. -/
theorem splice_layered_walks_at_edge {L : ℕ} {a b c d : ℤ} {u v u' v' : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk u' v')
    (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L c d q)
    {e : Edge 1} (hep : e ∈ walkEdgeSet p) (heq : e ∈ walkEdgeSet q) :
    ∃ (x : Vertex 1) (p₁ : (latticeGraph 1).Walk u x) (p₂ : (latticeGraph 1).Walk x v)
      (q₁ : (latticeGraph 1).Walk u' x) (q₂ : (latticeGraph 1).Walk x v'),
      x ∈ (e : Sym2 (Vertex 1)) ∧ p₁.append p₂ = p ∧ q₁.append q₂ = q ∧
      IsLayeredWalk L a (layerOf L e + 1) p₁ ∧ IsLayeredWalk L (layerOf L e) b p₂ ∧
      IsLayeredWalk L c (layerOf L e + 1) q₁ ∧ IsLayeredWalk L (layerOf L e) d q₂ ∧
      IsLayeredWalk L a d (p₁.append q₂) ∧ IsLayeredWalk L c b (q₁.append p₂) := by
  have range {u v : Vertex 1} {a b : ℤ} {p : (latticeGraph 1).Walk u v}
      (hp : IsLayeredWalk L a b p) (he : e ∈ walkEdgeSet p) :
      a ≤ layerOf L e ∧ layerOf L e < b := by
    change (e : Sym2 (Vertex 1)) ∈ p.edges at he
    rw [Walk.edges_eq_map_darts] at he
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
    have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext hde
    exact he' ▸ (hp.1 _ hd).2
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 (Vertex 1)) := by
    cases e.val using Sym2.ind with
    | mk x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  obtain ⟨p₁, p₂, hp', hp₁, hp₂⟩ := splice_split_at_edge_vertex p hp hep hx
  obtain ⟨q₁, q₂, hq', hq₁, hq₂⟩ := splice_split_at_edge_vertex q hq heq hx
  obtain ⟨ha, hb⟩ := range hp hep
  obtain ⟨hc, hd⟩ := range hq heq
  exact ⟨x, p₁, p₂, q₁, q₂, hx, hp', hq', hp₁, hp₂, hq₁, hq₂,
    outside_append_overlap ha hd hp₁ hq₂, outside_append_overlap hc hb hq₁ hp₂⟩

end FPPCurvature

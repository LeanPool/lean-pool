/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Walks

/-! Splitting a walk at the first or last edge changed by a box. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An edge in a lattice walk, with the adjacency proof included. -/
@[expose] def tubesDartEdge (d : (latticeGraph 1).Dart) : Edge 1 := ⟨d.edge, d.edge_mem⟩

theorem tubes_split_first {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (test : (latticeGraph 1).Dart → Prop) (hπ : ∃ d ∈ π.darts, test d) :
    ∃ (x y : Vertex 1) (h : (latticeGraph 1).Adj x y)
      (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk y v),
      π = p.append (q.cons h) ∧ test ⟨(x, y), h⟩ ∧ ∀ d ∈ p.darts, ¬ test d := by
  induction π with
  | nil => simp at hπ
  | @cons u x v h q ih =>
    by_cases hd : test ⟨(u, x), h⟩
    · exact ⟨u, x, h, .nil, q, rfl, hd, by simp⟩
    · obtain ⟨y, z, hyz, p, q', he, hh, hp⟩ := ih (by simpa [Walk.darts_cons, hd] using hπ)
      refine ⟨y, z, hyz, p.cons h, q', ?_, hh, ?_⟩
      · change q.cons h = (p.append (q'.cons hyz)).cons h
        rw [he]
      · simpa only [Walk.darts_cons, List.forall_mem_cons] using And.intro hd hp

theorem tubes_split_last {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (test : (latticeGraph 1).Dart → Prop) (hπ : ∃ d ∈ π.darts, test d) :
    ∃ (x y : Vertex 1) (h : (latticeGraph 1).Adj x y)
      (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk y v),
      π = p.append (q.cons h) ∧ test ⟨(x, y), h⟩ ∧ ∀ d ∈ q.darts, ¬ test d := by
  induction π with
  | nil => simp at hπ
  | @cons u x v h q ih =>
    by_cases hq : ∃ d ∈ q.darts, test d
    · obtain ⟨y, z, hyz, p, q', he, hh, hq'⟩ := ih hq
      refine ⟨y, z, hyz, p.cons h, q', ?_, hh, hq'⟩
      change q.cons h = (p.append (q'.cons hyz)).cons h
      rw [he]
    · refine ⟨u, x, h, .nil, q, rfl, ?_, fun d hd htest => hq ⟨d, hd, htest⟩⟩
      obtain ⟨d, hd, ht⟩ := hπ
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ht
      · exact (hq ⟨d, hd, ht⟩).elim

theorem tubes_layered_sublist {u v x y : Vertex 1} {π : (latticeGraph 1).Walk u v}
    {p : (latticeGraph 1).Walk x y} {L : ℕ} {a b : ℤ}
    (hπ : IsLayeredWalk L a b π) (hp : p.darts.Sublist π.darts) :
    IsLayeredWalk L a b p :=
  ⟨fun d hd => hπ.1 d (hp.subset hd), hπ.2.sublist (hp.map _)⟩

/-- The layer of the intervening edge bounds the layers in the prefix and suffix. -/
theorem tubes_layered_split {u v x y : Vertex 1} {L : ℕ} {a b : ℤ}
    {h : (latticeGraph 1).Adj x y} {p : (latticeGraph 1).Walk u x} {q : (latticeGraph 1).Walk y v}
    (hw : IsLayeredWalk L a b (p.append (q.cons h))) :
    let k := layerOf L (tubesDartEdge ⟨(x, y), h⟩)
    IsLayeredWalk L a (k + 1) (p.append ((Walk.nil : (latticeGraph 1).Walk y y).cons h)) ∧
      IsLayeredWalk L k b q := by
  intro k
  have hk : ¬ IsJoiningVertical L (tubesDartEdge ⟨(x, y), h⟩) ∧ a ≤ k ∧ k < b :=
    hw.1 _ (by
      simp only [Walk.darts_append, Walk.darts_cons, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inl trivial))
  have hord := hw.2
  rw [Walk.darts_append, Walk.darts_cons, List.map_append, List.pairwise_append, List.map_cons,
    List.pairwise_cons] at hord
  have hp := tubes_layered_sublist hw (p := p.append (Walk.nil.cons h)) (by
    simp only [Walk.darts_append, Walk.darts_cons, Walk.darts_nil]
    exact (List.singleton_sublist.mpr List.mem_cons_self).append_left _)
  have hq := tubes_layered_sublist hw (p := q) (by
    simp only [Walk.darts_append, Walk.darts_cons]
    exact (List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))
  refine ⟨⟨fun d hd => ?_, hp.2⟩, ⟨fun d hd => ?_, hq.2⟩⟩
  · obtain ⟨hn, ha, _⟩ := hp.1 d hd
    refine ⟨hn, ha, ?_⟩
    rw [Walk.darts_append, Walk.darts_cons, Walk.darts_nil, List.mem_append, List.mem_singleton]
      at hd
    rcases hd with hd | rfl
    · exact (hord.2.2 _ (List.mem_map_of_mem hd) _ List.mem_cons_self).trans_lt (lt_add_one _)
    · exact lt_add_one _
  · obtain ⟨hn, _, hb⟩ := hq.1 d hd
    exact ⟨hn, hord.2.1.1 _ (List.mem_map_of_mem hd), hb⟩

theorem tubes_cost_eq_of_darts (μ : PtNorm 1) (t : ℝ) {ω η : Config 1}
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (h : ∀ d ∈ p.darts, ω (tubesDartEdge d) = η (tubesDartEdge d)) :
    reducedCost μ t (deriv (slopeCost μ) t) ω p =
      reducedCost μ t (deriv (slopeCost μ) t) η p := by
  let G : Set (Edge 1) := tubesDartEdge '' { d | d ∈ p.darts }
  exact variation_reducedCost_congr μ t _ p (G := G) (fun d hd => ⟨d, hd, rfl⟩)
    (fun _ ⟨d, hd, he⟩ => he ▸ h d hd)

end FPPCurvature

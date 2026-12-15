/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Exploration.Frontier
import LeanPool.FPPFluctuations.Lattice.Exploration.Balls
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! A finite history gives finite frontier scores on only finitely many edges. This guarantees
that minimum selection is defined by the same ordering on every possible transcript. -/

public section

open Set
open scoped NNReal

namespace FPPLattice

open CurvatureVariance SimpleGraph

private theorem stripTrace_finite_endpoints (z : Sym2 (Vertex 1)) :
    {x | x ∈ z}.Finite := by
  induction z using Sym2.inductionOn with
  | _ u v =>
    exact ((finite_singleton v).insert u).subset fun x hx =>
      mem_insert_iff.mpr (Sym2.mem_iff.mp hx)

private theorem stripTrace_finite_frontier {a b : ℤ} {D : Set (Edge 1)} (hD : D.Finite)
    (ω : Config 1) (S : Finset (Vertex 1)) (o : Vertex 1 → ℝ) :
    {e | explorationFrontierTime a b D ω S o e < ⊤}.Finite := by
  let V := (S : Set (Vertex 1)) ∪ ⋃ f ∈ D, {x | x ∈ (f : Sym2 (Vertex 1))}
  have hV : V.Finite := S.finite_toSet.union
    (hD.biUnion fun f _ => stripTrace_finite_endpoints f.val)
  refine (exploration_finite_incident_edges hV).subset fun e he => ?_
  by_contra h
  have ht : ⊤ ≤ explorationFrontierTime a b D ω S o e := by
    apply le_iInf
    intro _
    apply le_iInf₂
    intro x hx
    apply le_iInf₂
    intro s hs
    apply le_iInf₂
    intro p hp
    have hxV : x ∈ V := by
      by_cases hn : p.Nil
      · exact Or.inl (hn.eq ▸ hs)
      · let d := p.lastDart hn
        have hd := hp.2 d (p.lastDart_mem_darts hn)
        exact Or.inr (mem_biUnion hd (Sym2.mem_mk_right p.penultimate x))
    exact (h ⟨x, hxV, hx⟩).elim
  exact he.not_ge ht

/-- Among unread edge-family pairs there is a least tentative score, for every assignment of
the finitely many known weights. If all scores are infinite, every unread pair minimizes. -/
theorem stripTrace_exists_min_score {a b : ℤ} (hab : a + 2 ≤ b) {D : Set (Edge 1)}
    (hD : D.Finite) (ω : Config 1)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) :
    let score : stripEdgeSet a b × Bool → EReal :=
      fun p => explorationFrontierTime a b D ω (S p.2) (o p.2) p.1.val
    ∃ p : stripEdgeSet a b × Bool, p.1.val ∉ D ∧
      ∀ q : stripEdgeSet a b × Bool, q.1.val ∉ D → score p ≤ score q := by
  let score : stripEdgeSet a b × Bool → EReal :=
    fun p => explorationFrontierTime a b D ω (S p.2) (o p.2) p.1.val
  let C := {p : stripEdgeSet a b × Bool | p.1.val ∉ D ∧ score p < ⊤}
  change ∃ p : stripEdgeSet a b × Bool, p.1.val ∉ D ∧
    ∀ q : stripEdgeSet a b × Bool, q.1.val ∉ D → score p ≤ score q
  by_cases hC : C.Nonempty
  · have hE : (⋃ l : Bool, {e | explorationFrontierTime a b D ω (S l) (o l) e < ⊤}).Finite :=
      finite_iUnion fun l => stripTrace_finite_frontier hD ω (S l) (o l)
    have hCfin : C.Finite := by
      refine ((hE.preimage Subtype.val_injective.injOn).prod (finite_univ (α := Bool))).subset ?_
      exact fun p hp => ⟨mem_iUnion.mpr ⟨p.2, hp.2⟩, mem_univ _⟩
    obtain ⟨p, hp, hmin⟩ := Set.exists_min_image C score hCfin hC
    refine ⟨p, hp.1, fun q hq => ?_⟩
    by_cases h : score q < ⊤
    · exact hmin q ⟨hq, h⟩
    · rw [top_unique (le_of_not_gt h)]
      exact le_top
  · obtain ⟨e, he, heD⟩ := (stripEdgeSet_infinite hab).exists_notMem_finite hD
    refine ⟨(⟨e, he⟩, true), heD, fun q hq => ?_⟩
    have hqTop : score q = ⊤ := top_unique (le_of_not_gt fun h => hC ⟨q, hq, h⟩)
    rw [hqTop]
    exact le_top

end FPPLattice

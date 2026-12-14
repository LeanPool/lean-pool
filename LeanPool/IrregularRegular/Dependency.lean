/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.EdgeSelection
import Mathlib.Tactic

/-! Counting the potentially dependent events in Lemma 5.2. -/

@[expose] public section

open Finset
open scoped Sym2

namespace IrregularRegular

/-- The closed neighborhood, including the vertex itself. -/
def closedNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

/-- The set of labels determining the candidate status of an edge with endpoints `u,v`. -/
def candidateLabels {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V := closedNbr G u ∪ closedNbr G v

private theorem closedNbr_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} :
    u ∈ closedNbr G v → v ∈ closedNbr G u := by
  simp only [closedNbr, mem_insert, SimpleGraph.mem_neighborFinset]
  exact fun h => h.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr (G.symm.symm _ _ h'))

private theorem card_closedNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d) (v : V) :
    (closedNbr G v).card = d + 1 := by
  rw [closedNbr, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree, hG v]

/-- Edges which may be dependent on an edge `uv`: those having an endpoint in
one of the closed neighborhoods of vertices in the label set of `uv`. -/
def dependentEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset (Sym2 V) :=
  (candidateLabels G u v).biUnion fun w => (closedNbr G w).biUnion (fun x => G.incidenceFinset x)

/-- The dependence neighborhood has size at most `2 d (d+1)^2`. -/
theorem card_dependentEdges_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d) (u v : V) :
    (dependentEdges G u v).card ≤ 2 * d * (d + 1) ^ 2 := by
  have hf (w : V) : ((closedNbr G w).biUnion (fun x => G.incidenceFinset x)).card ≤ (d + 1) * d :=
    by
    calc
      _ ≤ (closedNbr G w).card * d := card_biUnion_le_card_mul _ _ _ (fun x _ => by
        rw [G.card_incidenceFinset_eq_degree, hG x])
      _ = _ := by rw [card_closedNbr G hG]
  have hl : (candidateLabels G u v).card ≤ 2 * (d + 1) := by
    unfold candidateLabels
    exact (card_union_le _ _).trans_eq (by rw [card_closedNbr G hG, card_closedNbr G hG, two_mul])
  unfold dependentEdges
  calc
    _ ≤ (candidateLabels G u v).card * ((d + 1) * d) :=
      card_biUnion_le_card_mul _ _ _ (fun w _ => hf w)
    _ ≤ (2 * (d + 1)) * ((d + 1) * d) := Nat.mul_le_mul_right _ hl
    _ = _ := by ring

/-- When two candidate label sets overlap, the second edge lies in the first
edge's dependence neighborhood. -/
theorem mem_dependentEdges_of_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x y : V) (he : G.Adj x y)
    (h : ¬Disjoint (candidateLabels G u v) (candidateLabels G x y)) :
    s(x, y) ∈ dependentEdges G u v := by
  rw [disjoint_left] at h
  push Not at h
  obtain ⟨w, hw, hw'⟩ := h
  refine mem_biUnion.mpr ⟨w, hw, ?_⟩
  rcases mem_union.mp hw' with hx | hy
  · refine mem_biUnion.mpr ⟨x, closedNbr_symm G hx, ?_⟩
    rw [SimpleGraph.incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨by simpa using he, Sym2.mem_mk_left x y⟩
  · refine mem_biUnion.mpr ⟨y, closedNbr_symm G hy, ?_⟩
    rw [SimpleGraph.incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨by simpa using he, Sym2.mem_mk_right x y⟩

end IrregularRegular

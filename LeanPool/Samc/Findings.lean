/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

/-
Modified from designbynumbers/samc-lean for Lean Pool.
The original MIT copyright and permission notice follows.

MIT License

Copyright (c) 2026 Jason Cantarella and Seth Nelson

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/

module

public import LeanPool.Samc.SwapBasics
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # A six-cycle counterexample to a local completion claim -/

public section

namespace Samc.Findings

open SimpleGraph

/-- The six-cycle used to check the first local-picture claim in 2.5. -/
@[expose] def hexagon : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6

instance : DecidableRel hexagon.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.cycleGraph 6).Adj)

/-- Delete 01 and 23: the black edge 12 joins two endpoints. -/
@[expose] def twoGapState : SimpleGraph (Fin 6) :=
  hexagon.deleteEdges ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 6)))

instance : DecidableRel twoGapState.Adj :=
  inferInstanceAs (DecidableRel (hexagon.deleteEdges
    ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 6)))).Adj)

private lemma degree_eq_filter_card {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) [Fintype (H.neighborSet v)] :
    H.degree v = (Finset.univ.filter (H.Adj v)).card := by
  apply congrArg Finset.card
  ext w
  simp

lemma twoGapState_degrees (v : Fin 6) [Fintype (twoGapState.neighborSet v)] :
    twoGapState.degree v = if v.val < 4 then 1 else 2 := by
  rw [degree_eq_filter_card]
  fin_cases v <;> decide

lemma twoGapState_endpoint (v : Fin 6) : Endpoint twoGapState v ↔ v.val < 4 := by
  unfold Endpoint
  rw [twoGapState_degrees]
  split_ifs <;> simp_all

lemma twoGapState_isState : IsState hexagon 2 twoGapState := by
  classical
  refine ⟨SimpleGraph.deleteEdges_le _, ?_, ?_⟩
  · intro v
    rw [twoGapState_degrees]
    split_ifs <;> simp
  · have hfilter : Finset.univ.filter (Endpoint twoGapState) = {0, 1, 2, 3} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoGapState_endpoint]
      fin_cases v <;> decide
    change (Finset.univ.filter (Endpoint twoGapState)).card = 4
    rw [hfilter]
    decide

lemma hexagon_standing : StandingHypotheses hexagon hexagon 2 := by
  refine ⟨by decide, SimpleGraph.connected_cycleGraph_add_one, ?_, ?_, ?_⟩
  · refine ⟨⟨fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
    intro v w h
    fin_cases v <;> fin_cases w <;> revert h <;> decide
  · refine ⟨le_rfl, ?_⟩
    intro v
    have h := SimpleGraph.cycleGraph_degree_three_le (n := 3) (v := v)
    convert h using 1
    exact congrArg (@SimpleGraph.degree (Fin 6) hexagon v) (Subsingleton.elim _ _)
  · intro C
    have : Subsingleton hexagon.ConnectedComponent :=
      (SimpleGraph.connected_cycleGraph_add_one (n := 5)).preconnected
        |>.subsingleton_connectedComponent
    have hs : C.supp = Set.univ := by
      ext v
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [hs]
    simp

/-- This example meets the maximal-neighborhood hypothesis independently of
the unproved paper results: every state here has exactly four edges. -/
lemma twoGapState_maximal :
    IsMaximalNeighborhood hexagon hexagon 2 (neighborhood hexagon hexagon 2 twoGapState) := by
  apply maximalNeighborhood_of_overlap_bound twoGapState_isState
  intro Δ hΔ
  have hcardΔ := hΔ.card_edges_add
  have hcardΓ := twoGapState_isState.card_edges_add
  rw [q_eq_card_edges_of_le twoGapState_isState.1]
  have hq := q_le_card_edges hexagon Δ
  omega

/-- The black neighbor of endpoint 1 is endpoint 2, contradicting the solid
(non-endpoint) neighbor in the paper's claimed Case 1 local picture. -/
lemma completion_picture_counterexample :
    StandingHypotheses hexagon hexagon 2 ∧ IsState hexagon 2 twoGapState ∧
    IsMaximalNeighborhood hexagon hexagon 2 (neighborhood hexagon hexagon 2 twoGapState) ∧
    Endpoint twoGapState 1 ∧ Endpoint twoGapState 2 ∧
    Black hexagon twoGapState s(1, 2) := by
  refine ⟨hexagon_standing, twoGapState_isState, twoGapState_maximal, ?_, ?_, ?_⟩
  · exact (twoGapState_endpoint 1).mpr (by decide)
  · exact (twoGapState_endpoint 2).mpr (by decide)
  · constructor <;> unfold Occupied <;> decide

/-- The solid black neighbor in the claimed Case 1 picture cannot be
required of every endpoint, even at a maximal neighborhood. -/
lemma completion_picture_claim_false :
    ¬ (∀ x y : Fin 6, Endpoint twoGapState x → Black hexagon twoGapState s(x, y) →
      ¬ Endpoint twoGapState y) := by
  intro h
  obtain ⟨_, _, _, h1, h2, h12⟩ := completion_picture_counterexample
  exact h 1 2 h1 h12 h2

end Samc.Findings

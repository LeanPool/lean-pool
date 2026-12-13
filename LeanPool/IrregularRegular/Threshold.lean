/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Graph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-! The paper's threshold graph, candidates, and the deterministic locality of one label change. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace IrregularRegular

/-- Retain exactly the original edges whose endpoint labels sum to at least one. -/
def thresholdGraph {V : Type*} (G : SimpleGraph V) (x : V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ 1 ≤ x u + x v
  symm := ⟨fun u v h => ⟨G.symm.symm u v h.1,
    by simpa only [add_comm (x v) (x u)] using h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

noncomputable instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    DecidableRel (thresholdGraph G x).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ 1 ≤ x u + x v))

/-- Every threshold graph is a spanning subgraph of the original graph. -/
theorem thresholdGraph_le {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    thresholdGraph G x ≤ G := fun _ _ h => h.1

/-- Candidate tests use the neighbor counts after ignoring the distinguished edge.
The boolean is true for a present edge (a deletion candidate). -/
def IsCandidate {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel H.Adj] (u v : V) (a b : ℕ) (present : Bool) : Prop :=
  let l := ((H.neighborFinset u).erase v).card
  let r := ((H.neighborFinset v).erase u).card
  G.Adj u v ∧ (H.Adj u v ↔ present = true) ∧ ((l = a ∧ r = b) ∨ (l = b ∧ r = a))

/-- A threshold decision does not change when both endpoint labels stay fixed. -/
theorem threshold_adj_congr {V : Type*} (G : SimpleGraph V) {x y : V → ℝ} {u v : V}
    (hu : x u = y u) (hv : x v = y v) :
    (thresholdGraph G x).Adj u v ↔ (thresholdGraph G y).Adj u v := by
  change (G.Adj u v ∧ 1 ≤ x u + x v) ↔ (G.Adj u v ∧ 1 ≤ y u + y v)
  rw [hu, hv]

/-- Candidate membership depends only on the two closed neighborhoods. -/
theorem threshold_candidate_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) (u v : V)
    (hxy : ∀ w, w = u ∨ w = v ∨ G.Adj u w ∨ G.Adj v w → x w = y w)
    (a b : ℕ) (present : Bool) :
    IsCandidate G (thresholdGraph G x) u v a b present ↔
    IsCandidate G (thresholdGraph G y) u v a b present := by
  have hu := hxy u (Or.inl rfl)
  have hv := hxy v (Or.inr (Or.inl rfl))
  have hleft : (thresholdGraph G x).neighborFinset u = (thresholdGraph G y).neighborFinset u := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    by_cases h : G.Adj u w
    · exact threshold_adj_congr G hu (hxy w (Or.inr (Or.inr (Or.inl h))))
    · exact ⟨fun h' => (h h'.1).elim, fun h' => (h h'.1).elim⟩
  have hright : (thresholdGraph G x).neighborFinset v = (thresholdGraph G y).neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    by_cases h : G.Adj v w
    · exact threshold_adj_congr G hv (hxy w (Or.inr (Or.inr (Or.inr h))))
    · exact ⟨fun h' => (h h'.1).elim, fun h' => (h h'.1).elim⟩
  simp only [IsCandidate, hleft, hright, threshold_adj_congr G hu hv]

end IrregularRegular

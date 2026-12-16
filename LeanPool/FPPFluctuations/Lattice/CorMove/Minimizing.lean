/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Strict family labels and optimal costs at vertices of a minimizing route. -/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem cor_move_support_in_strip {k N : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hu : corInStrip k 0 N u)
    (hp : corWalkIn (corStripEdges k 0 N) p) {x : Vertex 1} (hx : x ∈ p.support) :
    corInStrip k 0 N x := by
  induction p with
  | nil => simpa using (Walk.mem_support_nil_iff.mp hx) ▸ hu
  | @cons u v w h p ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · have he := hp ⟨(u, v), h⟩ (by simp)
      exact ih (he.1 v (Sym2.mem_mk_right _ _)) (fun d hd => hp d (by simp [hd])) hx

theorem cor_move_best_le_vertex {k N : ℤ} (S T : Set ℤ) (G H f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) {x : Vertex 1} (hx : corInStrip k 0 N x) :
    corBest k N S T G H f c ω ≤
      corArrivalMin k N S T G H c ω x + corExit k N f ω x :=
  iInf_le (fun y : {y : Vertex 1 // corInStrip k 0 N y} =>
    corArrivalMin k N S T G H c ω y + corExit k N f ω y) ⟨x, hx⟩

theorem cor_move_arrival_le_walk {k N : ℤ} (I : Set ℤ) (G : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) {i : ℤ} (hi : i ∈ I) {x : Vertex 1}
    (p : (latticeGraph 1).Walk (corVtx k 0 i) x) (hp : corWalkIn (corStripEdges k 0 N) p) :
    corArrival k N I G c ω x ≤ ((G i + c + (walkCost ω p : ℝ) : ℝ) : EReal) := by
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
  exact (iInf_le _ (⟨i, hi⟩ : I)).trans
    (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hp)) _)

theorem cor_move_exit_le_walk {k N j : ℤ} (f : ℤ → ℝ) (ω : Config 1) {x : Vertex 1}
    (p : (latticeGraph 1).Walk x (corVtx k N j)) (hp : corWalkIn (corStripEdges k 0 N) p) :
    corExit k N f ω x ≤ (((walkCost ω p : ℝ) + f j : ℝ) : EReal) := by
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
  exact (iInf_le _ j).trans
    (add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hp)) _)

theorem cor_move_minimizing_vertex {k N : ℤ} (hN : 0 ≤ N) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (c : ℝ) (ω : Config 1) (a : Bool) {i j : ℤ}
    (p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j))
    (hi : if a then i ∈ S else i ∈ T) (hp : corWalkIn (corStripEdges k 0 N) p)
    (hmin : (((if a then G i else H i + c) + (walkCost ω p : ℝ) + f j : ℝ) : EReal) =
      corBest k N (↑S) (↑T) G H f c ω)
    (htie : ∀ x : Vertex 1, corInStrip k 0 N x →
      corArrival k N (↑S) G 0 ω x ≠ corArrival k N (↑T) H c ω x)
    {x : Vertex 1} (hx : x ∈ p.support) :
    corInStrip k 0 N x ∧
      corArrivalMin k N (↑S) (↑T) G H c ω x + corExit k N f ω x =
        corBest k N (↑S) (↑T) G H f c ω ∧
      (if a then corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x
        else corArrival k N (↑T) H c ω x < corArrival k N (↑S) G 0 ω x) := by
  classical
  have hs := cor_move_support_in_strip p (cor_contact_inStrip_left hN i) hp hx
  let pre := p.takeUntil x hx
  let post := p.dropUntil x hx
  have hpre : corWalkIn (corStripEdges k 0 N) pre :=
    fun d hd => hp d (p.darts_takeUntil_subset_darts hx hd)
  have hpost : corWalkIn (corStripEdges k 0 N) post :=
    fun d hd => hp d (p.darts_dropUntil_subset_darts hx hd)
  let A := corArrival k N (↑S) G 0 ω x
  let B := corArrival k N (↑T) H c ω x
  let r : ℝ := (if a then G i else H i + c) + (walkCost ω pre : ℝ)
  let s : ℝ := (walkCost ω post : ℝ) + f j
  have hsum : (r : EReal) + (s : EReal) = corBest k N (↑S) (↑T) G H f c ω := by
    have hc : walkCost ω pre + walkCost ω post = walkCost ω p := by
      rw [← walkCost_append]
      exact congrArg (walkCost ω) (p.take_spec hx)
    rw [← EReal.coe_add, ← hmin, EReal.coe_eq_coe_iff]
    dsimp [r, s]
    rw [← hc, NNReal.coe_add]
    ring
  have hchosen : (if a then A else B) ≤ (r : EReal) := by
    cases a
    · exact cor_move_arrival_le_walk (↑T) H c ω hi pre hpre
    · simpa only [Bool.true_eq, ite_true, add_zero, A, r] using
        (cor_move_arrival_le_walk (↑S) G 0 ω hi pre hpre)
  have hD : min A B ≤ (if a then A else B) := by
    cases a
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hE : corExit k N f ω x ≤ (s : EReal) := cor_move_exit_le_walk f ω post hpost
  have hU : corBest k N (↑S) (↑T) G H f c ω ≤ min A B + corExit k N f ω x :=
    cor_move_best_le_vertex (↑S) (↑T) G H f c ω hs
  refine ⟨hs, le_antisymm ((add_le_add (hD.trans hchosen) hE).trans_eq hsum) hU, ?_⟩
  have hstrict : ¬ min A B < (if a then A else B) := fun h =>
    (hU.trans (add_le_add_right hE _)).not_gt
      ((EReal.add_lt_add_right_coe (h.trans_le hchosen) s).trans_eq hsum)
  have hAB : A ≠ B := htie x hs
  change if a then A < B else B < A
  cases a
  · exact lt_of_not_ge fun h => hstrict ((min_le_left _ _).trans_lt (h.lt_of_ne hAB))
  · exact lt_of_not_ge fun h => hstrict ((min_le_right _ _).trans_lt (h.lt_of_ne hAB.symm))

end FPPLattice

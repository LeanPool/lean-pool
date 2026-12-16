/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorMove.Defs
import LeanPool.FPPFluctuations.Lattice.CorMove.Charges
import LeanPool.FPPFluctuations.Lattice.CorMove.Minimizing
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Transfer of a simple minimizing route, charging each visited tail at most once. -/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP CurvatureVariance.Infra.Percolation

private theorem cor_move_walkCost_le_support_sum (ω ξ : Config 1)
    (g : Vertex 1 → ℝ≥0∞) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : p.IsPath)
    (h : ∀ d ∈ p.darts, (ξ ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) ≤
      (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) + g d.fst) :
    (walkCost ξ p : ℝ≥0∞) ≤ walkCost ω p + ∑ z ∈ p.support.toFinset, g z := by
  classical
  induction p with
  | nil => exact zero_le
  | @cons u v w hadj p ih =>
    have hn := (Walk.isPath_def _).mp hp
    rw [Walk.support_cons, List.nodup_cons] at hn
    have hh := h ⟨(u, v), hadj⟩ (by simp)
    have ht := ih ((Walk.isPath_def _).mpr hn.2) (fun d hd => h d (by simp [hd]))
    rw [walkCost_cons, walkCost_cons, ENNReal.coe_add, ENNReal.coe_add,
      Walk.support_cons, List.toFinset_cons,
      Finset.sum_insert (fun hu => hn.1 (List.mem_toFinset.mp hu))]
    exact (add_le_add hh ht).trans_eq (by ac_rfl)

private theorem cor_move_walk_shift_mem {k N σ : ℤ} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : corWalkIn (corStripEdges k 0 N) p) :
    corWalkIn (corStripEdges k 0 N) (p.map (latticeShift (corVtx k 0 σ)).toHom) := by
  intro d hd
  rw [Walk.darts_map, List.mem_map] at hd
  obtain ⟨d', hd', rfl⟩ := hd
  exact cor_move_shift_mem_strip (hp d' hd')

private theorem cor_move_best_le_walk {k N : ℤ} (hN : 0 ≤ N)
    (S T : Set ℤ) (G H f : ℤ → ℝ) (c : ℝ) (ω : Config 1)
    (a : Bool) {i j : ℤ} (hi : if a then i ∈ S else i ∈ T)
    (p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j))
    (hp : corWalkIn (corStripEdges k 0 N) p) :
    corBest k N S T G H f c ω ≤
      (if a then (G i : EReal) else ((H i + c : ℝ) : EReal)) +
        ((walkCost ω p : ℝ≥0∞) : EReal) + (f j : EReal) := by
  have hu := cor_move_best_le_vertex S T G H f c ω (cor_contact_inStrip_left (k := k) hN i)
  have he := cor_move_exit_le_walk f ω p hp
  have ha : corArrivalMin k N S T G H c ω (corVtx k 0 i) ≤
      (if a then (G i : EReal) else ((H i + c : ℝ) : EReal)) := by
    unfold corArrivalMin
    cases a
    · refine (min_le_right _ _).trans ?_
      simpa [walkCost] using
        cor_move_arrival_le_walk (k := k) (N := N) T H c ω hi Walk.nil (corWalkIn.nil _ _)
    · refine (min_le_left _ _).trans ?_
      simpa [walkCost] using
        cor_move_arrival_le_walk (k := k) (N := N) S G 0 ω hi Walk.nil (corWalkIn.nil _ _)
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real] at he
  exact (hu.trans (add_le_add ha he)).trans_eq (add_assoc _ _ _).symm

theorem cor_move_pathwise {k N σ : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (hσ : |σ| = 1)
    (S T : Finset ℤ) (G H f : ℤ → ℝ) (c : ℝ) (ω ξ : Config 1)
    (htie : ∀ x : Vertex 1, corInStrip k 0 N x →
      corArrival k N (↑S) G 0 ω x ≠ corArrival k N (↑T) H c ω x)
    (hcopy : ∀ e ∈ corStripEdges k 0 N, ∃ e' ∈ corStripEdges k 0 N,
      let dst := fun d => corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω d) d
      dst e' = dst e ∧ ξ (dst e) = ω e')
    (a : Bool) (i j : ℤ)
    (p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j))
    (hi : if a then i ∈ S else i ∈ T) (hp : p.IsPath)
    (hpin : corWalkIn (corStripEdges k 0 N) p)
    (hmin : (((if a then G i else H i + c) + (walkCost ω p : ℝ) + f j : ℝ) : EReal) =
      corBest k N (↑S) (↑T) G H f c ω) :
    corBest k N ((fun i : ℤ => i + σ) '' (↑S : Set ℤ)) (↑T) G H f c ξ ≤
      corBest k N (↑S) (↑T) G H f c ω + (corShiftCharge k N S T G H f c ω : EReal) +
        ((if a then G (i + σ) - G i + f (j + σ) - f j else 0 : ℝ) : EReal) := by
  classical
  let g := corMoveVertexCharge k N S T G H f c ω
  let ξ' : Config 1 := fun e => ξ (corShiftDest k σ a e)
  have hv := fun x hx => cor_move_minimizing_vertex (by omega : 0 ≤ N)
    S T G H f c ω a p hi hpin hmin htie (x := x) hx
  have hd (d : (latticeGraph 1).Dart) (hd : d ∈ p.darts) :
      (ξ' ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) ≤ (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) + g d.fst := by
    have hu := hv d.fst (p.dart_fst_mem_support_of_mem_darts hd)
    have hw := hv d.snd (p.dart_snd_mem_support_of_mem_darts hd)
    have hl := cor_move_label_of_endpoints (e := ⟨d.edge, d.edge_mem⟩) a
      (fun x hx => (Sym2.mem_iff.mp hx).elim (fun h => h ▸ hu.2.2) (fun h => h ▸ hw.2.2))
    obtain ⟨e', he', heq, hweight⟩ := hcopy _ (hpin d hd)
    change corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω e') e' =
      corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω ⟨d.edge, d.edge_mem⟩) _ at heq
    change ξ (corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω ⟨d.edge, d.edge_mem⟩) _) =
      ω e' at hweight
    rw [hl] at heq hweight
    change (ξ (corShiftDest k σ a _) : ℝ≥0∞) ≤ _
    rw [hweight]
    exact cor_move_donor_charge hk hN hσ S T G H f c ω htie d a hu.1 hu.2.1 hu.2.2 he' heq
  have hsum : ∑' x, g x = corShiftCharge k N S T G H f c ω := by
    simp only [g, corMoveVertexCharge, corShiftCharge]
  have hcost : (walkCost ξ' p : ℝ≥0∞) ≤ walkCost ω p + corShiftCharge k N S T G H f c ω :=
    (cor_move_walkCost_le_support_sum ω ξ' g p hp hd).trans
      (add_le_add_right ((sum_le_tsum (f := g) _).trans_eq hsum) _)
  have hc : ((walkCost ξ' p : ℝ≥0∞) : EReal) ≤
      ((walkCost ω p : ℝ≥0∞) : EReal) + (corShiftCharge k N S T G H f c ω : EReal) := by
    rw [← EReal.coe_ennreal_add]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hcost
  cases a
  · have hb := cor_move_best_le_walk (by omega : 0 ≤ N)
      ((fun z : ℤ => z + σ) '' (↑S : Set ℤ)) (↑T) G H f c ξ false hi p hpin
    change _ ≤ ((H i + c : ℝ) : EReal) + ((walkCost ξ' p : ℝ≥0∞) : EReal) + (f j : EReal) at hb
    refine hb.trans ((add_le_add_left (add_le_add_right hc _) _).trans_eq ?_)
    rw [← hmin]
    simp only [Bool.false_eq_true, ite_false, EReal.coe_zero, add_zero, EReal.coe_add,
      EReal.coe_nnreal_eq_coe_real]
    ac_rfl
  · have hp' := cor_move_walk_shift_mem (σ := σ) p hpin
    have hm (l z : ℤ) : latticeShift (corVtx k 0 σ) (corVtx k l z) = corVtx k l (z + σ) :=
      cor_move_vtx_add_shift k l z σ
    let q := p.map (latticeShift (corVtx k 0 σ)).toHom
    let q' := q.copy (hm 0 i) (hm N j)
    have hq' : corWalkIn (corStripEdges k 0 N) q' := by
      intro d hd
      exact hp' d (by simpa only [q', Walk.darts_copy] using hd)
    have hqcost : walkCost ξ q' = walkCost ξ' p := by
      change walkCost ξ (q.copy (hm 0 i) (hm N j)) = _
      rw [CurvatureVariance.Infra.Geodesics.walkCost_copy, walkCost_map_latticeShift]
      rfl
    have hi' : i + σ ∈ (fun i : ℤ => i + σ) '' (↑S : Set ℤ) := ⟨i, hi, rfl⟩
    have hb := cor_move_best_le_walk (by omega : 0 ≤ N)
      ((fun z : ℤ => z + σ) '' (↑S : Set ℤ)) (↑T) G H f c ξ true hi' q' hq'
    rw [hqcost] at hb
    refine hb.trans ((add_le_add_left (add_le_add_right hc _) _).trans_eq ?_)
    rw [← hmin]
    simp only [ite_true, EReal.coe_add, EReal.coe_nnreal_eq_coe_real]
    have he : G (i + σ) + f (j + σ) =
        G i + f j + (G (i + σ) - G i + f (j + σ) - f j) := by ring
    have he' := congrArg (fun r : ℝ => (r : EReal)) he
    simp only [EReal.coe_add] at he'
    calc
      _ = ((walkCost ω p : ℝ) : EReal) + (corShiftCharge k N S T G H f c ω : EReal) +
          ((G (i + σ) : EReal) + (f (j + σ) : EReal)) := by ac_rfl
      _ = _ := by
        rw [he']
        ac_rfl

end FPPLattice

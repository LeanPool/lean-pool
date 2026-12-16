/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.LatticeGraph
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Visits at intermediate cuts for the two directions of l:center (pl:3776–3803). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem center_adj_column_bounds {u v : Vertex 1} (h : (latticeGraph 1).Adj u v) :
    u.1 ≤ min u.1 v.1 + 1 ∧ v.1 ≤ min u.1 v.1 + 1 := by
  rcases latticeGraph_adj.mp h with rfl | rfl | ⟨_, rfl | rfl⟩ <;>
    simp only [Prod.fst_add, Prod.fst_sub, add_zero, sub_zero] <;> omega

private theorem center_dart_predicate (L : ℕ) (c : ℤ) (hL : 0 < (L : ℤ))
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (i : ℕ) (hi : i < p.darts.length) :
    c ≤ layerOf L ⟨p.darts[i].edge, p.darts[i].edge_mem⟩ ↔
      c * L ≤ min (p.getVert i).1 (p.getVert (i + 1)).1 := by
  rw [p.darts_getElem_eq_getVert i hi]
  exact Int.le_ediv_iff_mul_le hL

private theorem center_dart_below (L : ℕ) (c : ℤ) (hL : 0 < (L : ℤ))
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (i : ℕ) (hi : i < p.darts.length)
    (hc : ¬ c ≤ layerOf L ⟨p.darts[i].edge, p.darts[i].edge_mem⟩) :
    (p.getVert i).1 ≤ c * L ∧ (p.getVert (i + 1)).1 ≤ c * L := by
  have hm := lt_of_not_ge (mt (center_dart_predicate L c hL p i hi).mpr hc)
  have he := center_adj_column_bounds (p.adj_getVert_succ (p.length_darts ▸ hi))
  omega

private theorem center_dart_above (L : ℕ) (c : ℤ) (hL : 0 < (L : ℤ))
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (i : ℕ) (hi : i < p.darts.length)
    (hc : c ≤ layerOf L ⟨p.darts[i].edge, p.darts[i].edge_mem⟩) :
    c * L ≤ (p.getVert i).1 ∧ c * L ≤ (p.getVert (i + 1)).1 :=
  le_min_iff.mp ((center_dart_predicate L c hL p i hi).mp hc)

/-- The transition vertex at a cut strictly between the endpoints has the height used by
`walkCutHeight`. All earlier vertices lie weakly to the left of the cut and all later vertices
lie weakly to its right. -/
theorem center_walkCutHeight_spec {L : ℕ} (hL : 0 < L) {a b c : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    (hu : u.1 < c * L) (hv : c * L < v.1) :
    ∃ i ≤ p.length, p.getVert i = cutSite L c (walkCutHeight L c p) ∧
      (∀ j < i, (p.getVert j).1 ≤ c * L) ∧
      (∀ j, i ≤ j → j ≤ p.length → c * L ≤ (p.getVert j).1) := by
  have hLZ : 0 < (L : ℤ) := by exact_mod_cast hL
  let pred (d : (latticeGraph 1).Dart) := decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  let i := p.darts.findIdx pred
  have hbefore (j : ℕ) (hj : j < i) (hj' : j < p.darts.length) :
      ¬ c ≤ layerOf L ⟨p.darts[j].edge, p.darts[j].edge_mem⟩ :=
    of_decide_eq_false (List.not_of_lt_findIdx (xs := p.darts) (p := pred) hj)
  have hlen : i ≤ p.darts.length := List.findIdx_le_length
  have hi : i < p.darts.length := by
    by_contra! h
    have hp0 : 0 < p.length := by
      by_contra! hh
      have hz := p.getVert_of_length_le hh
      rw [Walk.getVert_zero] at hz
      exact (lt_asymm hu (hz ▸ hv)).elim
    have hj : p.length - 1 < p.darts.length := by rw [p.length_darts]; omega
    obtain ⟨_, hlast⟩ := center_dart_below L c hLZ p _ hj (hbefore _ (by omega) hj)
    rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at hlast
    exact (not_lt_of_ge hlast) hv
  have hafter (j : ℕ) (hj : i ≤ j) (hj' : j < p.darts.length) :
      c ≤ layerOf L ⟨p.darts[j].edge, p.darts[j].edge_mem⟩ := by
    have hat : c ≤ layerOf L ⟨p.darts[i].edge, p.darts[i].edge_mem⟩ :=
      of_decide_eq_true (List.findIdx_getElem (xs := p.darts) (p := pred) (w := hi))
    rcases hj.eq_or_lt with rfl | hj
    · exact hat
    · have hpair := List.pairwise_iff_getElem.mp hp.2 i j
        (by simpa only [List.length_map] using hi)
        (by simpa only [List.length_map] using hj') hj
      simp only [List.getElem_map] at hpair
      exact hat.trans hpair
  have hile : i ≤ p.length := by rw [← p.length_darts]; omega
  have hlo := (center_dart_above L c hLZ p i hi (hafter i le_rfl hi)).1
  have hi0 : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Walk.getVert_zero] at hlo
    exact (not_lt_of_ge hlo) hu
  have hprev : i - 1 < p.darts.length := by omega
  have hhi := (center_dart_below L c hLZ p _ hprev (hbefore _ (by omega) hprev)).2
  rw [show i - 1 + 1 = i by omega] at hhi
  refine ⟨i, hile, ?_, ?_, ?_⟩
  · apply Prod.ext
    · exact le_antisymm hhi hlo
    · funext q
      rw [Subsingleton.elim q 0]
      rfl
  · intro j hj
    have hj' : j < p.darts.length := hj.trans hi
    exact (center_dart_below L c hLZ p j hj' (hbefore j hj hj')).1
  · intro j hij hjle
    by_cases hj : j < p.length
    · have hj' : j < p.darts.length := p.length_darts.symm ▸ hj
      exact (center_dart_above L c hLZ p j hj' (hafter j hij hj')).1
    · rw [show j = p.length by omega, p.getVert_length]
      exact hv.le

end FPPCurvature

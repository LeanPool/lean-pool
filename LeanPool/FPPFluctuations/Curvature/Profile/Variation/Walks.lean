/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! First-visit pieces, their edge disjointness and cost, and locality of the costs. -/

public section

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal BigOperators

namespace FPPCurvature

theorem variation_firstHit_mono {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {m : ℕ} (cut : ℕ → ℤ) (hx : x.1 = cut 0) (hy : y.1 = cut m)
    (hc : ∀ j < m, cut j < cut (j + 1)) :
    Monotone (fun i : Fin (m + 1) => firstHitIndex π (cut i)) := by
  have hcut : StrictMono (fun i : Fin (m + 1) => cut i) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => hc i i.isLt
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · apply Nat.le_of_lt
    have h := reg_firstHit_index_lt π
      (hx.symm ▸ hcut.monotone (Fin.zero_le i))
      (hcut hij) (hy.symm ▸ hcut.monotone (Fin.le_last j))
    simpa only [firstHitIndex, Bool.beq_eq_decide_eq] using h

theorem variation_firstHit_start {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) :
    firstHitIndex π x.1 = 0 := by
  induction π <;> simp [firstHitIndex, Walk.support, List.findIdx_cons]

theorem variation_cost_segment {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    (ω : Config 1) {i j : ℕ} (hij : i ≤ j) :
    (walkCost ω (scLargeLowerSegment π hij) : ℝ) = segmentCost ω π i j := by
  unfold scLargeLowerSegment segmentCost
  rw [CurvatureVariance.Infra.Geodesics.walkCost_copy]
  simp only [walkCost, Walk.darts_take, Walk.darts_drop, NNReal.coe_list_sum, List.map_map]
  rfl

theorem variation_segment_edges_disjoint {x y : Vertex 1} {π : (latticeGraph 1).Walk x y}
    (hp : π.IsPath) {i j k l : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    List.Disjoint (scLargeLowerSegment π hij).edges (scLargeLowerSegment π hkl).edges := by
  have hd : List.Disjoint (π.edges.take j) (π.edges.drop j) := by
    have hh := hp.isTrail.edges_nodup
    rw [← List.take_append_drop j π.edges] at hh
    exact fun e he hf => (List.nodup_append.mp hh).2.2 e he e hf rfl
  intro e he hf
  simp only [scLargeLowerSegment, Walk.edges_copy, Walk.edges_take, Walk.edges_drop] at he hf
  rw [List.take_drop, Nat.add_sub_of_le hij] at he
  have hf' := List.mem_of_mem_take hf
  rw [show k = j + (k - j) by omega, ← List.drop_drop] at hf'
  exact hd (List.mem_of_mem_drop he) (List.mem_of_mem_drop hf')

theorem variation_reducedCost_segments (μ : PtNorm 1) (t p : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {m : ℕ} (cut : Fin (m + 1) → ℕ) (hzero : cut 0 = 0) (hmono : Monotone cut) :
    (∑ i : Fin m, reducedCost μ t p ω
      (scLargeLowerSegment π (hmono i.castSucc_le_succ))) +
      reducedCost μ t p ω (π.drop (cut (Fin.last m))) = reducedCost μ t p ω π := by
  have hline (u v : Vertex 1) :
      tangentLine μ t p (v - u) = tangentLine μ t p v - tangentLine μ t p u := by
    simp only [tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  simp only [reducedCost, hline, Finset.sum_sub_distrib]
  have htan := scLargeLower_sum_sub (fun i => tangentLine μ t p (π.getVert (cut i)))
  rw [Finset.sum_sub_distrib, hzero, Walk.getVert_zero] at htan
  have hcost := scLargeLower_cost_segments π ω cut hzero hmono
  linarith only [hcost, htan]

theorem variation_segmentCost_congr {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {G : Set (Edge 1)} (hG : ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G)
    {ω ω' : Config 1} (h : ∀ e ∈ G, ω e = ω' e) (i j : ℕ) :
    segmentCost ω π i j = segmentCost ω' π i j := by
  unfold segmentCost
  congr 1
  apply List.map_congr_left
  intro d hd
  rw [h _ (hG d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))]

theorem variation_reducedCost_congr (μ : PtNorm 1) (t p : ℝ)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {G : Set (Edge 1)} (hG : ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G)
    {ω ω' : Config 1} (h : ∀ e ∈ G, ω e = ω' e) :
    reducedCost μ t p ω π = reducedCost μ t p ω' π := by
  unfold reducedCost
  rw [← segmentCost_zero_length, ← segmentCost_zero_length]
  rw [variation_segmentCost_congr π hG h]

end FPPCurvature

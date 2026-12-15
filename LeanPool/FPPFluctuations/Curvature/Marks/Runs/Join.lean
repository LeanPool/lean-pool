/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Segments
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Completion
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! Joining a portion of a run to connections from the neighboring anchors. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

theorem runs_append_noncuts {L : ℕ} (hL : 1 ≤ L) {u z v : Vertex 1} {a b : ℤ}
    (hz : ¬ (L : ℤ) ∣ z.1)
    {p : ChannelWalk u z} {q : ChannelWalk z v}
    (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L a b q) :
    IsLayeredWalk L a b (p.append q) := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Walk.darts_append, List.mem_append] at hd
    exact hd.elim (hp.1 d) (hq.1 d)
  rw [Walk.darts_append, List.map_append, List.pairwise_append]
  refine ⟨hp.2, hq.2, fun _ hd _ he => ?_⟩
  obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
  obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
  have hpn := Walk.darts_eq_nil.not.mp (List.ne_nil_of_mem hd')
  have hqn := Walk.darts_eq_nil.not.mp (List.ne_nil_of_mem he')
  let d' := p.lastDart hpn
  let e' := q.firstDart hqn
  have h₁ : layerOf L (tubesDartEdge d) ≤ layerOf L (tubesDartEdge d') := by
    simpa only [List.getLast_map, Walk.getLast_darts_eq_lastDart, tubesDartEdge, d'] using
      hp.2.rel_getLast (List.mem_map_of_mem hd')
  have h₂ : layerOf L (tubesDartEdge e') ≤ layerOf L (tubesDartEdge e) := by
    simpa only [List.head_map, Walk.head_darts_eq_firstDart, tubesDartEdge, e'] using
      hq.2.rel_head (List.mem_map_of_mem he')
  have hm₁ : z ∈ d'.edge := by
    rw [show d' = p.lastDart hpn from rfl, Walk.edge_lastDart]
    exact Sym2.mem_mk_right _ _
  have hm₂ : z ∈ e'.edge := by
    rw [show e' = q.firstDart hqn from rfl, Walk.edge_firstDart]
    exact Sym2.mem_mk_left _ _
  have hd' := ((inLayer_iff_mem_stripEdgeSet hL _ _).mp
    ⟨(hp.1 d' (p.lastDart_mem_darts hpn)).1, rfl⟩).1 z hm₁
  have he' := ((inLayer_iff_mem_stripEdgeSet hL _ _).mp
    ⟨(hq.1 e' (q.firstDart_mem_darts hqn)).1, rfl⟩).1 z hm₂
  refine h₁.trans ((le_of_not_gt fun hlt => ?_).trans h₂)
  have hh := mul_le_mul_of_nonneg_right (show layerOf L (tubesDartEdge e') + 1 ≤
    layerOf L (tubesDartEdge d') by omega) (Int.natCast_nonneg L)
  have heq := le_antisymm he'.2 (hh.trans hd'.1)
  exact hz ⟨_, by rw [heq, mul_comm]⟩

theorem runs_dart_not_two_cuts {L : ℕ} (hL : 2 ≤ L) (d : (latticeGraph 1).Dart)
    (hn : ¬ IsJoiningVertical L (tubesDartEdge d)) :
    ¬ ((L : ℤ) ∣ d.fst.1 ∧ (L : ℤ) ∣ d.snd.1) := by
  obtain ⟨⟨u, v⟩, huv⟩ := d
  change (latticeGraph 1).Adj u v at huv
  rintro ⟨hu, hv⟩
  change (L : ℤ) ∣ u.1 at hu
  change (L : ℤ) ∣ v.1 at hv
  have hdiff : |v.1 - u.1| ≤ 1 := by
    rcases latticeGraph_adj.mp huv with rfl | rfl | ⟨j, rfl | rfl⟩ <;>
      simp only [Prod.fst_add, Prod.fst_sub, add_zero, sub_zero, add_sub_cancel_left,
        sub_sub_cancel_left, sub_self, abs_neg, abs_one, abs_zero, zero_le_one, le_refl]
  have he : u.1 = v.1 := by
    by_contra hne
    have hdvd : (L : ℤ) ∣ |v.1 - u.1| := by
      by_cases hpos : 0 ≤ v.1 - u.1
      · rw [abs_of_nonneg hpos]
        exact dvd_sub hv hu
      · rw [abs_of_nonpos (le_of_not_ge hpos), neg_sub]
        exact dvd_sub hu hv
    have hh := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) hdvd
    omega
  exact hn ⟨he, by change (L : ℤ) ∣ min u.1 v.1; rwa [he, min_self]⟩

namespace ChannelWalk

variable {u v : Vertex 1} (p : ChannelWalk u v)

theorem runs_dart_ends (i : ℕ) (hi : i < p.darts.length) :
    (getElem p.darts i hi).fst = p.getVert i ∧ (getElem p.darts i hi).snd = p.getVert (i + 1) := by
  rw [Walk.darts_getElem_eq_getVert]
  exact ⟨rfl, rfl⟩

theorem runs_segment_cost_ge_of_single (T : TubeSetup) (ω : Config 1)
    {i : ℕ} (hi : i < p.length) {B : ℝ}
    (hB : ∀ {x y : Vertex 1}, (latticeGraph 1).Adj x y →
      tangentLine T.μ T.t (deriv (slopeCost T.μ) T.t) (y - x) ≤ B) :
    -B ≤ T.cost ω (p.segment i (i + 1) (Nat.le_succ i)) := by
  unfold TubeSetup.cost reducedCost
  have hnon := NNReal.coe_nonneg (walkCost ω (p.segment i (i + 1) (Nat.le_succ i)))
  linarith only [hnon, hB (p.adj_getVert_succ hi)]

theorem runs_segment_band {L : ℕ} {a b : ℤ}
    (hp : IsLayeredWalk L a b p)
    {i j : ℕ} (hij : i ≤ j) :
    IsLayeredWalk L a b (p.segment i j hij) :=
  tubes_layered_sublist hp (p.runs_segment_sublist hij)

theorem runs_segment_band_between {L : ℕ} {a b : ℤ}
    (hp : IsLayeredWalk L a b p) {i j : ℕ} (hij : i ≤ j)
    (hi : i < p.darts.length) (hj : j < p.darts.length)
    {a' b' : ℤ}
    (ha : a' ≤ layerOf L (tubesDartEdge (getElem p.darts i hi)))
    (hb : layerOf L (tubesDartEdge (getElem p.darts j hj)) < b') :
    IsLayeredWalk L a' b' (p.segment i (j + 1) (hij.trans (Nat.le_succ j))) := by
  have hq := p.runs_segment_band hp (show i ≤ j + 1 by omega)
  refine ⟨fun d hd => ?_, hq.2⟩
  obtain ⟨k, hk, hik, hkj, rfl⟩ := (p.runs_segment_mem_darts _).mp hd
  exact ⟨(hq.1 _ hd).1, ha.trans (p.runs_dart_layer_mono hp hik hi hk),
    (p.runs_dart_layer_mono hp (by omega) hk hj).trans_lt hb⟩

end ChannelWalk
end FPPCurvature

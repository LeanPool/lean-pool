/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Setup
public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Connections
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Completing the initial at the last changed edge before the current interval. -/

public section

namespace FPPCurvature.TubeSetup

open CurvatureVariance FPPLattice SimpleGraph Filter CurvatureVariance.Infra.FPP

variable {T : TubeSetup}

theorem tubes_tangent_unit_bound (μ : PtNorm 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ {u v : Vertex 1}, (latticeGraph 1).Adj u v →
      tangentLine μ t (deriv (slopeCost μ) t) (v - u) ≤ B := by
  let c := μ.val (pt2 0 1)
  have hc : 0 ≤ c := apply_nonneg μ.val _
  have hd (t : ℝ) : |deriv (slopeCost μ) t| ≤ c := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lip' hc (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ x t)
  refine ⟨|slopeCost μ 0| + 3 * c, by positivity, ?_⟩
  intro t ht u v huv
  have hh : |slopeCost μ t - slopeCost μ 0| ≤ c * |t| := by
    simpa only [sub_zero] using abs_slopeCost_sub_le μ t 0
  have hg : |slopeCost μ t| ≤ |slopeCost μ 0| + c := by
    linarith only [abs_sub_abs_le_abs_sub (slopeCost μ t) (slopeCost μ 0),
      hh, mul_le_mul_of_nonneg_left ht hc]
  have hj (j : Fin 1) : j = 0 := Subsingleton.elim _ _
  obtain ⟨hx, hy⟩ : |((v.1 - u.1 : ℤ) : ℝ)| ≤ 1 ∧ |((v.2 0 - u.2 0 : ℤ) : ℝ)| ≤ 1 := by
    rcases latticeGraph_adj.mp huv with rfl | rfl | ⟨j, rfl | rfl⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
        Pi.zero_apply, add_zero, sub_zero, add_sub_cancel_left, sub_sub_cancel_left, sub_self,
        Int.cast_one, Int.cast_neg, Int.cast_zero, abs_neg, abs_one, abs_zero, le_refl, zero_le_one,
        hj, Pi.single_eq_same, and_self]
  let x := ((v.1 - u.1 : ℤ) : ℝ)
  let y := ((v.2 0 - u.2 0 : ℤ) : ℝ)
  have htxy : |y - t * x| ≤ 2 := by
    have hh := abs_sub_le y 0 (t * x)
    rw [sub_zero, zero_sub, abs_neg, abs_mul] at hh
    linarith only [hh, hy, mul_le_mul ht hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  have h₁ : slopeCost μ t * x ≤ |slopeCost μ t| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx)
  have h₂ : deriv (slopeCost μ) t * (y - t * x) ≤ c * 2 := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul (hd t) htxy (abs_nonneg _) hc)
  change slopeCost μ t * x + deriv (slopeCost μ) t * (y - t * x) ≤ _
  linarith only [h₁, h₂, hg]

private theorem tubes_noncuts_append {u z v : Vertex 1} {a b : ℤ}
    (hL : 1 ≤ T.L) (hz : ¬ (T.L : ℤ) ∣ z.1)
    {p : (latticeGraph 1).Walk u z} {q : (latticeGraph 1).Walk z v}
    (hp : IsLayeredWalk T.L a b p) (hq : IsLayeredWalk T.L a b q) :
    IsLayeredWalk T.L a b (p.append q) := by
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
  have h₁ : layerOf T.L (tubesDartEdge d) ≤ layerOf T.L (tubesDartEdge d') := by
    simpa only [List.getLast_map, Walk.getLast_darts_eq_lastDart, tubesDartEdge, d'] using
      hp.2.rel_getLast (List.mem_map_of_mem hd')
  have h₂ : layerOf T.L (tubesDartEdge e') ≤ layerOf T.L (tubesDartEdge e) := by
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
  have hh := mul_le_mul_of_nonneg_right (show layerOf T.L (tubesDartEdge e') + 1 ≤
    layerOf T.L (tubesDartEdge d') by omega) (Int.natCast_nonneg T.L)
  have heq := le_antisymm he'.2 (hh.trans hd'.1)
  exact hz ⟨_, by rw [heq, mul_comm]⟩

private theorem tubes_other_end_noncut (hL : 2 ≤ T.L) {u v : Vertex 1}
    (h : (latticeGraph 1).Adj u v) (hn : ¬ IsJoiningVertical T.L (tubesDartEdge ⟨(u, v), h⟩))
    (hv : (T.L : ℤ) ∣ v.1) : ¬ (T.L : ℤ) ∣ u.1 := by
  intro hu
  have he : u.1 = v.1 := by
    by_contra hne
    have hdiff : |v.1 - u.1| ≤ 1 := by
      rcases latticeGraph_adj.mp h with rfl | rfl | ⟨j, rfl | rfl⟩ <;>
        simp only [Prod.fst_add, Prod.fst_sub, add_zero, sub_zero, add_sub_cancel_left,
          sub_sub_cancel_left, sub_self, abs_neg, abs_one, abs_zero, zero_le_one, le_refl]
    have hdvd : (T.L : ℤ) ∣ |v.1 - u.1| := by
      by_cases hpos : 0 ≤ v.1 - u.1
      · rw [abs_of_nonneg hpos]
        exact dvd_sub hv hu
      · rw [abs_of_nonpos (le_of_not_ge hpos), neg_sub]
        exact dvd_sub hu hv
    have hh := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) hdvd
    omega
  exact hn ⟨he, by change (T.L : ℤ) ∣ min u.1 v.1; rwa [he, min_self]⟩

theorem tubes_complete_before (h : T.Fits) (hL : 2 ≤ T.L)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh)
    {i n : ℕ} (hi : i < n) (hn : n ≤ T.K) (s : ℕ → Fin 2)
    {x y : Vertex 1} (hxy : (latticeGraph 1).Adj x y)
    (p : (latticeGraph 1).Walk (T.anchor 0) x)
    (hp : IsLayeredWalk T.L (T.cut 0) (T.cut (i + 1)) (p.append (Walk.nil.cons hxy)))
    (ht : ∀ v ∈ (p.append (Walk.nil.cons hxy)).support, T.inTube v)
    (hedge : tubesDartEdge ⟨(x, y), hxy⟩ ∈ T.boxEdges i)
    (hPQ : 0 ≤ T.PK * T.Qs)
    (hunit : tangentLine T.μ T.t (deriv (slopeCost T.μ) T.t) (y - x) ≤ T.PK * T.Qs) :
    T.value s (i + 1) ≤ ((T.cost (T.field s n) (p.append (Walk.nil.cons hxy)) +
      2 * (T.PK * T.Qs) : ℝ) : EReal) := by
  let initial := p.append (Walk.nil.cons hxy)
  have hx : x ∈ T.sites i := hedge.2 _ (Sym2.mem_mk_left _ _)
  have hy : y ∈ T.sites i := hedge.2 _ (Sym2.mem_mk_right _ _)
  have hmon := T.tubes_cut_mono (Nat.zero_le i)
  have hfield := tubes_field_below h s ((Nat.succ_le_of_lt hi).trans hn) hs
  have complete {z : Vertex 1} (q : (latticeGraph 1).Walk (T.anchor 0) z)
      (hq : IsLayeredWalk T.L (T.cut 0) (T.cut (i + 1)) q) (hqt : ∀ v ∈ q.support, T.inTube v)
      (hz : z ∈ T.sites i) (hzc : ¬ (T.L : ℤ) ∣ z.1) :
      T.value s (i + 1) ≤ ((T.cost (T.field s n) q + T.PK * T.Qs : ℝ) : EReal) := by
    obtain ⟨a, ha, hat, hac⟩ := (tubes_connectors h (hi.trans_le hn) hs.1 hz).2
    have ha' := ha.mono hmon le_rfl
    have hwalk := tubes_noncuts_append h.layer_pos hzc hq ha'
    have hwalkt (v : Vertex 1) (hv : v ∈ (q.append a).support) : T.inTube v := by
      rw [Walk.support_append, List.mem_append] at hv
      exact hv.elim (hqt _) (fun hv => hat _ (List.mem_of_mem_tail hv))
    refine (T.tubes_value_le s _ hwalk hwalkt).trans ?_
    rw [EReal.coe_le_coe_iff, tubes_cost_append]
    have he := tubes_cost_eq_of_darts T.μ T.t q (fun d hd =>
      (tubes_field_agrees_prefix h s hi (hq.1 d hd).2.2).symm)
    change T.cost (T.field s (i + 1)) q = T.cost (T.field s n) q at he
    rw [he]
    exact add_le_add_right ((approach_reducedCost_mono T.μ T.t _ hfield a).trans hac) _
  by_cases hyc : (T.L : ℤ) ∣ y.1
  · have hxc := tubes_other_end_noncut hL hxy hedge.1 hyc
    have hp' : IsLayeredWalk T.L (T.cut 0) (T.cut (i + 1)) p := tubes_layered_sublist hp (by
      rw [Walk.darts_append]; exact List.sublist_append_left _ _)
    have hc := complete p hp' (fun v hv => ht v (Walk.support_subset_support_append_left _ _ hv))
      hx hxc
    refine hc.trans ?_
    rw [EReal.coe_le_coe_iff, tubes_cost_append]
    have hstep : -(T.PK * T.Qs) ≤ T.cost (T.field s n) (Walk.nil.cons hxy) := by
      unfold cost reducedCost
      have hnon := NNReal.coe_nonneg (walkCost (T.field s n) (Walk.nil.cons hxy))
      linarith only [hunit, hnon]
    linarith only [hstep]
  · have hc := complete initial hp ht hy hyc
    refine hc.trans ?_
    rw [EReal.coe_le_coe_iff]
    change T.cost (T.field s n) initial + T.PK * T.Qs ≤ T.cost (T.field s n) initial + 2 * (T.PK *
      T.Qs)
    linarith only [hPQ]

end FPPCurvature.TubeSetup

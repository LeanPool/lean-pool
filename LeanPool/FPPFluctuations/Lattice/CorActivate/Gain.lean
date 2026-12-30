/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
import LeanPool.FPPFluctuations.Lattice.CorActivate.Walk
import LeanPool.FPPFluctuations.Lattice.CorActivate.Fine
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Replacing the old tail between the first and last box visits by the
translated fast crossing and its two fine upper connectors. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem corActivate_norm_sub_shift (μ : PtNorm 1) (a b e : Vertex 1) :
    μ.val (point (a + e - b)) ≤ μ.val (point (a - b)) + μ.val (point e) := by
  simpa only [add_sub_right_comm a e b, point_add] using
    (map_add_le_add μ.val (point (a - b)) (point e))

private theorem corActivate_norm_shift_sub (μ : PtNorm 1) (a b e : Vertex 1) :
    μ.val (point (a - (b + e))) ≤ μ.val (point (a - b)) + μ.val (point e) := by
  rw [← sub_sub, sub_eq_add_neg (a - b), point_add, point_neg]
  exact (map_add_le_add μ.val _ _).trans_eq (by rw [map_neg_eq_map])

theorem corActivate_tail_gain {μ : PtNorm 1} {k N : ℤ} (hk : |k| ≤ 1)
    {x y p t e : Vertex 1} {r s : ℕ} (hrs : r ≤ s) {h u saving : ℝ} (hh : 0 ≤ h)
    {ω ξ : Config 1}
    (hout : ∀ f ∈ corStripEdges k 0 N \ corInternalEdges (corBox k x r), ω f = ξ f)
    (hω : corFineLower μ k N x r s h ∅ ω) (hξ : corFineUpper μ k N x r u ξ)
    (hp : corInStrip k 0 N p) (ht : corInStrip k 0 N t)
    (hbx : x ∈ corBox k x r) (hby : y ∈ corBox k x r)
    (hx' : x + e ∈ corBox k x r) (hy' : y + e ∈ corBox k x r)
    (hxs : corInStrip k 0 N (x + e)) (hys : corInStrip k 0 N (y + e))
    (α : (latticeGraph 1).Walk p x) (β : (latticeGraph 1).Walk x y)
    (δ : (latticeGraph 1).Walk y t) (hα : corWalkIn (corStripEdges k 0 N) α)
    (hβ : corWalkIn (corStripEdges k 0 N) β) (hδ : corWalkIn (corStripEdges k 0 N) δ)
    {fast : (latticeGraph 1).Walk (x + e) (y + e)} (hf : corWalkIn (corStripEdges k 0 N) fast)
    (hfCost : (walkCost ξ fast : ℝ) ≤ μ.val (point (y - x)) - saving + h) :
    ∃ γ : (latticeGraph 1).Walk p t, corWalkIn (corStripEdges k 0 N) γ ∧
      (walkCost ξ γ : ℝ) ≤ (walkCost ω ((α.append β).append δ) : ℝ) -
        saving + (4 * h + 2 * u + 2 * μ.val (point e)) := by
  let B := corBox k x r
  obtain ⟨a, ha, pre, amid, hαeq, hpre⟩ :=
    corActivate_exists_first_visit B α ⟨x, α.end_mem_support, hbx⟩
  obtain ⟨b, hb, post, dmid, hδeq, hpost⟩ :=
    corActivate_exists_first_visit B δ.reverse ⟨y, δ.reverse.end_mem_support, hby⟩
  have haWalk : corWalkIn (corStripEdges k 0 N) (pre.append amid) := by rwa [hαeq]
  have hbWalk : corWalkIn (corStripEdges k 0 N) (post.append dmid) := by
    rw [hδeq]
    exact hδ.reverse
  obtain ⟨hpreStrip, hamid⟩ := (corActivate_walkIn_append_iff _ _).mp haWalk
  obtain ⟨hpostStrip, hdmid⟩ := (corActivate_walkIn_append_iff _ _).mp hbWalk
  have has := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
    (B := {v | corInStrip k 0 N v})
    (fun _ he => he.1) hpreStrip hp pre.end_mem_support
  have hbs := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
    (B := {v | corInStrip k 0 N v})
    (fun _ he => he.1) hpostStrip ht post.end_mem_support
  obtain ⟨first, _, hfirst, hfc⟩ := hξ _ ha _ hx' has hxs
  obtain ⟨last, _, hlast, hlc⟩ := hξ _ hy' _ hb hys hbs
  have hloA := corActivate_fine_lower_walk hk hrs hh hω ha hbx (γ := amid)
    (by rwa [sdiff_empty])
  have hloB := corActivate_fine_lower_walk hk hrs hh hω hbx hby (γ := β)
    (by rwa [sdiff_empty])
  have hloC := corActivate_fine_lower_walk hk hrs hh hω hby hb (γ := dmid.reverse)
    (by rw [sdiff_empty]; exact hdmid.reverse)
  have hcPre := corActivate_cost_congr hout (corActivate_walkIn_avoid hpreStrip hpre)
  have hcPost := corActivate_cost_congr hout (corActivate_walkIn_avoid hpostStrip hpost)
  have hδeq' : δ = dmid.reverse.append post.reverse := by
    rw [← Walk.reverse_append, hδeq, Walk.reverse_reverse]
  refine ⟨(((pre.append first).append fast).append last).append post.reverse,
    (((hpreStrip.append (hfirst.mono inter_subset_left)).append hf).append
      (hlast.mono inter_subset_left)).append hpostStrip.reverse, ?_⟩
  rw [← hαeq, hδeq']
  simp only [walkCost_append, walkCost_reverse, NNReal.coe_add, ← hcPre, ← hcPost] at ⊢ hloC
  linarith only [hloA, hloB, hloC, hfc, hlc, hfCost,
    corActivate_norm_sub_shift μ x a e, corActivate_norm_shift_sub μ b y e]

end FPPLattice

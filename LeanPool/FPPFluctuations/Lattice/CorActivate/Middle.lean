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
import LeanPool.FPPFluctuations.Lattice.CorTube.Cuts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Any near-optimal route with its terminal piece beyond the tube must contain
a cheap in-box crossing in its prefix. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem corActivate_middle_stays {μ : PtNorm 1} {k N : ℤ} (hk : |k| ≤ 1)
    {x : Vertex 1} {r s : ℕ} (hrs : r ≤ s) {h : ℝ} (hh : 0 ≤ h)
    {B : Set (Vertex 1)} (hB : B ⊆ corBox k x r) {ξ : Config 1}
    (hξ : corFineLower μ k N x r s h (corInternalEdges B) ξ)
    {a b : Vertex 1} (ha : a ∈ B) (_hb : b ∈ B)
    (hsep : ∀ v ∈ B, ∀ w : Vertex 1, corRadius k (w - x) = r →
      μ.val (point (b - a)) < μ.val (point (w - v)) - h)
    {β : (latticeGraph 1).Walk a b} (hβ : corWalkIn (corStripEdges k 0 N) β)
    (hcost : (walkCost ξ β : ℝ) ≤ μ.val (point (b - a))) :
    corWalkIn (corFillEdges k N x r) β := by
  suffices hs : ∀ w ∈ β.support, w ∈ corBox k x r by
    exact fun d hd => ⟨hβ d hd, corTube_walkIn_of_support_subset β hs d hd⟩
  intro w hw
  by_contra h
  have hw' : r ≤ corRadius k (w - x) := le_of_lt (lt_of_not_ge h)
  classical
  let δ := β.takeUntil w hw
  obtain ⟨i, _, hi, _⟩ := corActivate_exists_first_radius hk δ (hB ha) hw'
  have hδ : corWalkIn (corStripEdges k 0 N) δ :=
    fun d hd => hβ d (β.darts_takeUntil_subset_darts hw hd)
  let α := (δ.take i).reverse
  obtain ⟨v, hv, rev, post, he, hrev⟩ :=
    corActivate_exists_first_visit B α ⟨a, α.end_mem_support, ha⟩
  have hα : corWalkIn (corStripEdges k 0 N) α := (corActivate_walkIn_take_drop hδ i).1.reverse
  have hr : corWalkIn (corStripEdges k 0 N) rev :=
    ((corActivate_walkIn_append_iff rev post).mp (he ▸ hα :
      corWalkIn (corStripEdges k 0 N) (rev.append post))).1
  have hr' := (corActivate_walkIn_avoid hr hrev).reverse
  have hlow := corActivate_fine_lower_walk hk hrs hh hξ (hB hv) (show δ.getVert i ∈ corBox k x r
    from hi.le) hr'
  rw [walkCost_reverse] at hlow
  have h₁ : walkCost ξ rev ≤ walkCost ξ (δ.take i) := by
    rw [← walkCost_reverse ξ (δ.take i)]
    change _ ≤ walkCost ξ α
    rw [← he, walkCost_append]
    exact le_self_add
  have h₂ : walkCost ξ (δ.take i) ≤ walkCost ξ δ := by
    conv_rhs => rw [← δ.append_take_drop_eq i, walkCost_append]
    exact le_self_add
  have h₃ : walkCost ξ δ ≤ walkCost ξ β := by
    have H := β.take_spec hw
    rw [← H, walkCost_append]
    exact le_self_add
  exact ((hsep v hv _ hi).trans_le (hlow.trans
    ((NNReal.coe_le_coe.mpr (h₁.trans (h₂.trans h₃))).trans hcost))).false

theorem corActivate_middle_of_route {μ : PtNorm 1} {k N : ℤ} (hk : |k| ≤ 1)
    {x : Vertex 1} {r s : ℕ} (hrs : r ≤ s) {h u saving margin optimum allowance : ℝ}
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hmargin : allowance + 3 * u + 2 * h ≤ margin)
    (hsaving : margin < saving)
    {B : Set (Vertex 1)} (hB : B ⊆ corBox k x r) {ω ξ : Config 1}
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges (corBox k x r), ω e = ξ e)
    (hω : corFineUpper μ k N x r u ω)
    (hξ : corFineLower μ k N x r s h (corInternalEdges B) ξ)
    (hsep : ∀ a ∈ B, ∀ b ∈ B, ∀ v ∈ B, ∀ w : Vertex 1, corRadius k (w - x) = r →
      μ.val (point (b - a)) < μ.val (point (w - v)) - h)
    {source middle target : Vertex 1} (hsource : corInStrip k 0 N source)
    (α : (latticeGraph 1).Walk source middle) (δ : (latticeGraph 1).Walk middle target)
    (hα : corWalkIn (corStripEdges k 0 N) α) (hδ : corWalkIn (corStripEdges k 0 N) δ)
    (havoidδ : ∀ v ∈ δ.support, v ∉ B) {offer terminal : ℝ}
    (hopt : ∀ p : (latticeGraph 1).Walk source target, corWalkIn (corStripEdges k 0 N) p →
      optimum ≤ offer + (walkCost ω p : ℝ) + terminal)
    (hroute : offer + (walkCost ξ (α.append δ) : ℝ) + terminal ≤
      optimum - saving + allowance) :
    ∃ a : B, ∃ b : B, ∃ β : (latticeGraph 1).Walk a.val b.val,
      β.IsPath ∧ corWalkIn (corFillEdges k N x r) β ∧ β.edges ⊆ α.edges ∧
        (walkCost ξ β : ℝ) ≤ μ.val (point (b.val - a.val)) - (saving - margin) := by
  have hrep {v w} (hv : corInStrip k 0 N v) {p : (latticeGraph 1).Walk v w}
      (hp : corWalkIn (corStripEdges k 0 N \ corInternalEdges B) p) :=
    corActivate_replace_avoiding hk hrs hh hu hout hξ hω hv hp
  have hδA := corActivate_walkIn_avoid hδ
    (fun d hd => havoidδ d.fst (δ.dart_fst_mem_support_of_mem_darts hd))
  have hvis : ∃ v ∈ α.support, v ∈ B := by
    by_contra! h
    have hαA := corActivate_walkIn_avoid hα
      (fun d hd => h d.fst (α.dart_fst_mem_support_of_mem_darts hd))
    obtain ⟨γ, hγ, hc⟩ := hrep hsource (hαA.append hδA)
    have H := hopt γ hγ
    linarith only [hroute, hmargin, hsaving, hu, hh, hc, H]
  obtain ⟨a, ha, b, hb, pre, β, post, he, hpre, hpost⟩ :=
    corActivate_exists_between_visits B α hvis
  have H := (corActivate_walkIn_append_iff _ _).mp (he ▸ hα :
    corWalkIn (corStripEdges k 0 N) ((pre.append β).append post))
  obtain ⟨hpreS, hβ⟩ := (corActivate_walkIn_append_iff _ _).mp H.1
  have hpostS := H.2
  have has := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
    (B := {v | corInStrip k 0 N v})
    (fun _ hz => hz.1) hpreS hsource pre.end_mem_support
  have hbs := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
    (B := {v | corInStrip k 0 N v})
    (fun _ hz => hz.1) hβ has β.end_mem_support
  have hpostA : corWalkIn (corStripEdges k 0 N \ corInternalEdges B) post := by
    simpa only [Walk.reverse_reverse] using
      (corActivate_walkIn_avoid hpostS.reverse hpost).reverse
  obtain ⟨pre', hpre', hprec⟩ := hrep hsource (corActivate_walkIn_avoid hpreS hpre)
  obtain ⟨post', hpost', hpostc⟩ := hrep hbs (hpostA.append hδA)
  obtain ⟨join, _, hjoin, hjoinc⟩ := hω _ (hB ha) _ (hB hb) has hbs
  have hopt' := hopt ((pre'.append join).append post')
    ((hpre'.append (hjoin.mono inter_subset_left)).append hpost')
  rw [← he] at hroute
  simp only [walkCost_append, NNReal.coe_add] at hopt' hpostc hroute
  have hcheap : (walkCost ξ β : ℝ) ≤ μ.val (point (b - a)) - (saving - margin) := by
    linarith only [hroute, hopt', hpostc, hprec, hjoinc, hmargin]
  have hstay := corActivate_middle_stays hk hrs hh hB hξ ha hb (hsep a ha b hb) hβ
    (hcheap.trans (sub_le_self _ (sub_nonneg.mpr hsaving.le)))
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, β.bypass, β.bypass_isPath, hstay.bypass, ?_,
    (NNReal.coe_le_coe.mpr (walkCost_bypass_le ξ β)).trans hcheap⟩
  intro e hm
  rw [← he, Walk.edges_append, Walk.edges_append]
  exact List.mem_append_left _ (List.mem_append_right _ (β.edges_bypass_subset_edges hm))

end FPPLattice

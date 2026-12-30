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
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorTube.Cuts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton

/-! The fine lower test controls excursions, and fine upper connectors
replace the part of a walk between its first and last box visits. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corActivate_fine_lower_walk {μ : PtNorm 1} {k N : ℤ} (hk : |k| ≤ 1)
    {x : Vertex 1} {r s : ℕ} (hrs : r ≤ s) {h : ℝ} (hh : 0 ≤ h)
    {A : Set (Edge 1)} {ω : Config 1}
    (htest : corFineLower μ k N x r s h A ω) {u v : Vertex 1}
    (hu : u ∈ corBox k x r) (hv : v ∈ corBox k x r)
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn (corStripEdges k 0 N \ A) γ) :
    μ.val (point (v - u)) - h ≤ (walkCost ω γ : ℝ) := by
  by_cases hstay : ∀ w ∈ γ.support, w ∈ corBox k x s
  · have hγ' : corWalkIn (corFillEdges k N x s \ A) γ := by
      intro d hd
      exact ⟨⟨(hγ d hd).1, corTube_walkIn_of_support_subset γ hstay d hd⟩, (hγ d hd).2⟩
    exact EReal.coe_le_coe_iff.mp
      ((htest.1 u hu v hv).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (corTimeIn_le_walkCost ω hγ')))
  · push Not at hstay
    obtain ⟨w, hw, hw'⟩ := hstay
    classical
    let δ := γ.takeUntil w hw
    have hu' : corRadius k (u - x) ≤ s := (show corRadius k (u - x) ≤ r from hu).trans hrs
    have hwle : s ≤ corRadius k (w - x) := le_of_lt (lt_of_not_ge hw')
    obtain ⟨i, _, hi, hbox⟩ := corActivate_exists_first_radius hk δ hu' hwle
    have hδ : corWalkIn (corStripEdges k 0 N \ A) δ :=
      fun d hd => hγ d (γ.darts_takeUntil_subset_darts hw hd)
    have htake := (corActivate_walkIn_take_drop hδ i).1
    have htake' : corWalkIn (corFillEdges k N x s \ A) (δ.take i) := by
      intro d hd
      exact ⟨⟨(htake d hd).1, corTube_walkIn_of_support_subset (δ.take i) hbox d hd⟩,
        (htake d hd).2⟩
    have hmin : μ.val (point (v - u)) ≤ (walkCost ω (δ.take i) : ℝ) :=
      EReal.coe_le_coe_iff.mp ((htest.2 u hu (δ.getVert i) hi u hu v hv).trans
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω htake')))
    have h₁ : walkCost ω (δ.take i) ≤ walkCost ω δ := by
      rw [← walkCost_take_add_drop ω δ i]
      exact le_self_add
    have h₂ : walkCost ω δ ≤ walkCost ω γ := by
      have he := γ.take_spec hw
      rw [← he, walkCost_append]
      exact le_self_add
    exact (sub_le_self _ hh).trans (hmin.trans (NNReal.coe_le_coe.mpr (h₁.trans h₂)))

/-- Replace only the portion inside the first and last visits. The local
comparison bound may be applied to middle subwalks that leave the box. -/
theorem corActivate_replace_box {k N : ℤ} {B : Set (Vertex 1)} {A : Set (Edge 1)}
    {ω ξ : Config 1} {err : ℝ} (he : 0 ≤ err)
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges B, ω e = ξ e)
    (hmid : ∀ {u v : Vertex 1}, u ∈ B → v ∈ B → corInStrip k 0 N u →
      corInStrip k 0 N v → ∀ β : (latticeGraph 1).Walk u v,
        corWalkIn (corStripEdges k 0 N \ A) β →
        ∃ β' : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) β' ∧
          (walkCost ξ β' : ℝ) ≤ (walkCost ω β : ℝ) + err)
    {u v : Vertex 1} (hu : corInStrip k 0 N u)
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn (corStripEdges k 0 N \ A) γ) :
    ∃ γ' : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) γ' ∧
      (walkCost ξ γ' : ℝ) ≤ (walkCost ω γ : ℝ) + err := by
  have hstrip := hγ.mono (sdiff_subset : corStripEdges k 0 N \ A ⊆ _)
  by_cases hvis : ∃ w ∈ γ.support, w ∈ B
  · obtain ⟨a, ha, b, hb, α, β, δ, hγeq, hα, hδ⟩ :=
      corActivate_exists_between_visits B γ hvis
    have hp := (corActivate_walkIn_append_iff _ _).mp (hγeq ▸ hγ :
      corWalkIn (corStripEdges k 0 N \ A) ((α.append β).append δ))
    have hq := (corActivate_walkIn_append_iff _ _).mp hp.1
    have hsα := hq.1.mono (sdiff_subset : corStripEdges k 0 N \ A ⊆ _)
    have hsβ := hq.2.mono (sdiff_subset : corStripEdges k 0 N \ A ⊆ _)
    have hsδ := hp.2.mono (sdiff_subset : corStripEdges k 0 N \ A ⊆ _)
    have hsa := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
      (B := {z | corInStrip k 0 N z})
      (fun _ hz => hz.1) hsα hu α.end_mem_support
    have hsb := corActivate_support_of_walkIn (A := corStripEdges k 0 N)
      (B := {z | corInStrip k 0 N z})
      (fun _ hz => hz.1) hsβ hsa β.end_mem_support
    obtain ⟨β', hβ', hc⟩ := hmid ha hb hsa hsb β hq.2
    have hαc := corActivate_cost_congr hout (corActivate_walkIn_avoid hsα hα)
    have hδc := corActivate_cost_congr hout (corActivate_walkIn_avoid hsδ.reverse hδ)
    rw [walkCost_reverse, walkCost_reverse] at hδc
    refine ⟨(α.append β').append δ, (hsα.append hβ').append hsδ, ?_⟩
    rw [← hγeq]
    simp only [walkCost_append, NNReal.coe_add, ← hαc, ← hδc]
    linarith only [hc]
  · have heq := corActivate_cost_congr hout (corActivate_walkIn_avoid hstrip
      (fun d hd hm => hvis ⟨d.fst, γ.dart_fst_mem_support_of_mem_darts hd, hm⟩))
    exact ⟨γ, hstrip, heq ▸ le_add_of_nonneg_right he⟩

theorem corActivate_replace_avoiding {μ : PtNorm 1} {k N : ℤ} (hk : |k| ≤ 1)
    {x : Vertex 1} {r s : ℕ} (hrs : r ≤ s) {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u)
    {ω ξ : Config 1} {A : Set (Edge 1)}
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges (corBox k x r), ω e = ξ e)
    (hl : corFineLower μ k N x r s h A ξ) (hp : corFineUpper μ k N x r u ω)
    {v w : Vertex 1} (hvs : corInStrip k 0 N v) {γ : (latticeGraph 1).Walk v w}
    (hγ : corWalkIn (corStripEdges k 0 N \ A) γ) :
    ∃ γ' : (latticeGraph 1).Walk v w, corWalkIn (corStripEdges k 0 N) γ' ∧
      (walkCost ω γ' : ℝ) ≤ (walkCost ξ γ : ℝ) + (u + h) := by
  refine corActivate_replace_box (add_nonneg hu hh) (fun e he => (hout e he).symm)
    (fun ha hb has hbs β hβ => ?_) hvs hγ
  obtain ⟨β', _, hβ', hcost⟩ := hp _ ha _ hb has hbs
  have hlow := corActivate_fine_lower_walk hk hrs hh hl ha hb hβ
  exact ⟨β', hβ'.mono inter_subset_left, by linarith only [hcost, hlow]⟩

theorem corActivate_time_le_of_upper {μ : PtNorm 1} {k N : ℤ}
    {x : Vertex 1} {r : ℕ} {u err : ℝ} (he : 0 ≤ err) {ω ξ : Config 1}
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges (corBox k x r), ω e = ξ e)
    (hU : corFineUpper μ k N x r u ξ)
    (hB : ∀ v ∈ corBox k x r, ∀ w ∈ corBox k x r, μ.val (point (w - v)) + u ≤ err)
    {v w : Vertex 1} (hv : corInStrip k 0 N v) :
    corTime k 0 N ξ v w ≤ corTime k 0 N ω v w + ENNReal.ofReal err := by
  change _ ≤ (⨅ (γ : (latticeGraph 1).Walk v w) (_ : corWalkIn (corStripEdges k 0 N) γ),
    (walkCost ω γ : ℝ≥0∞)) + ENNReal.ofReal err
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun γ hγ => ?_
  have hγ₀ : corWalkIn (corStripEdges k 0 N \ ∅) γ := by rwa [sdiff_empty]
  have hm {a b : Vertex 1} (ha : a ∈ corBox k x r) (hb : b ∈ corBox k x r)
      (has : corInStrip k 0 N a) (hbs : corInStrip k 0 N b)
      (β : (latticeGraph 1).Walk a b) (_hβ : corWalkIn (corStripEdges k 0 N \ ∅) β) :
      ∃ β' : (latticeGraph 1).Walk a b, corWalkIn (corStripEdges k 0 N) β' ∧
        (walkCost ξ β' : ℝ) ≤ (walkCost ω β : ℝ) + err := by
    obtain ⟨β', _, hβ', hc⟩ := hU _ ha _ hb has hbs
    exact ⟨β', hβ'.mono inter_subset_left,
      (hc.trans (hB _ ha _ hb)).trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))⟩
  obtain ⟨γ', hγ', hc⟩ := corActivate_replace_box he hout hm hv hγ₀
  refine (corTimeIn_le_walkCost ξ hγ').trans ?_
  have H := ENNReal.ofReal_le_ofReal hc
  simpa only [ENNReal.ofReal_add (NNReal.coe_nonneg _) he, ENNReal.ofReal_coe_nnreal] using H

end FPPLattice

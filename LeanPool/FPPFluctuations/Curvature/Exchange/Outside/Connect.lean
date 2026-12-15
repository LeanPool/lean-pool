/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Comparison
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import Mathlib.Tactic.Linarith

/-! Comparing cut connectors against the portions of an original witness that they replace. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- After omitting the witness's short initial piece, match the remaining connector's left
endpoint to the rounded layer-end site. -/
theorem outside_connect_to_witness {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1) (W : FullWalk L pr.m) {a b c y : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ pr.m)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    {A E δ S S' : ℝ} (hδ : 0 < δ)
    (hshort : ∀ p : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a W.walk))
      (cutSite L b (walkCutHeight L b W.walk)), IsLayeredWalk L a b p →
        -A ≤ kernelCost μ t ω p)
    (hS : cutReduced μ t L ω b c (walkCutHeight L b W.walk) (walkCutHeight L c W.walk) = (S :
    EReal))
    (hS' : cutReduced μ t L ω b c y (walkCutHeight L c W.walk) = (S' : EReal))
    (hchange : |S' - S| ≤ E) :
    ∃ q : (latticeGraph 1).Walk (cutSite L b y) (cutSite L c (walkCutHeight L c W.walk)),
      IsLayeredWalk L b c q ∧
      kernelCost μ t ω q + witSuffix μ t L pr ω W c ≤ witSuffix μ t L pr ω W a + (A + E + δ) := by
  obtain ⟨p, q, v, hW, hp, hq, hv⟩ :=
    compact_two_cut_split hL (ha.trans hab) hbc hc W.walk W.layered
  obtain ⟨p₀, p₁, v₁, hW₁, hp₀, hp₁, hv₁⟩ :=
    compact_two_cut_split hL ha hab (hbc.trans hc) W.walk W.layered
  have hh : v₁ = q.append v := by
    have h₁ := sep_cutIndex_append (p₀.append p₁) v₁ (hp₀.append ha hab hp₁) hv₁
    have h₂ := sep_cutIndex_append p (q.append v) hp (hq.append hbc hc hv)
    rw [← hW₁] at h₁
    rw [Walk.append_assoc, ← hW] at h₂
    have hd := congrArg (fun w : (latticeGraph 1).Walk
      (cutSite L 0 W.y₀) (cutSite L pr.m W.y₁) => w.darts) (hW₁.symm.trans hW)
    simp only [Walk.darts_append] at hd
    apply Walk.darts_injective
    have hh₁ : (p₀.darts ++ p₁.darts).length = p.darts.length := by
      rw [← Walk.darts_append, Walk.length_darts, Walk.length_darts, ← h₁, h₂]
    rw [List.append_assoc] at hd
    have hl := List.drop_left (l₁ := p₀.darts ++ p₁.darts) (l₂ := v₁.darts)
    rw [hh₁, List.append_assoc] at hl
    have he := congrArg (List.drop p.darts.length) hd
    rw [hl, List.append_assoc, List.drop_left] at he
    simpa only [Walk.darts_append] using he
  have hs := sep_witSuffix_append μ t ω W (p.append q) v (hp.append (ha.trans hab) hbc hq) hv hW
  have hsa := sep_witSuffix_append μ t ω W p₀ (p₁.append v₁) hp₀ (hp₁.append hab (hbc.trans hc) hv₁)
    (by rw [Walk.append_assoc]; exact hW₁)
  rw [hh, sep_kernelCost_append, sep_kernelCost_append] at hsa
  obtain ⟨q', hq', hcost⟩ :=
    outside_walk_of_near_cut_minima μ t ω hδ hS hS' hchange q hq htangent
  exact ⟨q', hq', by linarith only [hs, hsa, hcost, hshort p₁ hp₁]⟩

/-- Match the right endpoint of the connector and omit the witness's short terminal piece. -/
theorem outside_connect_from_witness {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) {a b c y : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ pr.m)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    {A E δ S S' : ℝ} (hδ : 0 < δ)
    (hshort : ∀ p : (latticeGraph 1).Walk (cutSite L b (walkCutHeight L b W.walk))
      (cutSite L c (walkCutHeight L c W.walk)), IsLayeredWalk L b c p →
        -A ≤ kernelCost μ t ω p)
    (hS : cutReduced μ t L ω a b (walkCutHeight L a W.walk) (walkCutHeight L b W.walk) = (S :
    EReal))
    (hS' : cutReduced μ t L ω a b (walkCutHeight L a W.walk) y = (S' : EReal))
    (hchange : |S' - S| ≤ E) :
    ∃ q : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a W.walk)) (cutSite L b y),
      IsLayeredWalk L a b q ∧
      witPrefix μ t L pr J ω W a + kernelCost μ t ω q ≤ witPrefix μ t L pr J ω W c + (A + E + δ) :=
      by
  obtain ⟨p, q, v, hW, hp, hq, hv⟩ :=
    compact_two_cut_split hL ha hab (hbc.trans hc) W.walk W.layered
  obtain ⟨p₁, v₁, v₂, hW₁, hp₁, hv₁, hv₂⟩ :=
    compact_two_cut_split hL (ha.trans hab) hbc hc W.walk W.layered
  have hh : p₁ = p.append q := by
    have h₁ := sep_cutIndex_append p₁ (v₁.append v₂) hp₁ (hv₁.append hbc hc hv₂)
    have h₂ := sep_cutIndex_append (p.append q) v (hp.append ha hab hq) hv
    rw [Walk.append_assoc, ← hW₁] at h₁
    rw [← hW] at h₂
    have hd := congrArg (fun w : (latticeGraph 1).Walk
      (cutSite L 0 W.y₀) (cutSite L pr.m W.y₁) => w.darts) (hW₁.symm.trans hW)
    simp only [Walk.darts_append] at hd
    apply Walk.darts_injective
    have hh₁ : p₁.darts.length = (p.darts ++ q.darts).length := by
      rw [← Walk.darts_append, Walk.length_darts, Walk.length_darts, ← h₁, h₂]
    rw [List.append_assoc] at hd
    have hr := List.take_left (l₁ := p.darts ++ q.darts) (l₂ := v.darts)
    rw [← hh₁] at hr
    have he := congrArg (List.take p₁.darts.length) hd
    rw [List.take_left, hr] at he
    simpa only [Walk.darts_append] using he
  have hpa := outside_witPrefix_append μ t J ω W p (q.append v) hp (hq.append hab (hbc.trans hc) hv)
    (by rw [Walk.append_assoc]; exact hW)
  have hpc := outside_witPrefix_append μ t J ω W (p₁.append v₁) v₂
    (hp₁.append (ha.trans hab) hbc hv₁) hv₂ hW₁
  rw [hh, sep_kernelCost_append, sep_kernelCost_append] at hpc
  obtain ⟨q', hq', hcost⟩ :=
    outside_walk_of_near_cut_minima μ t ω hδ hS hS' hchange q hq htangent
  exact ⟨q', hq', by linarith only [hpa, hpc, hcost, hshort v₁ hv₁]⟩

end FPPCurvature

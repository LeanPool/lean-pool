/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-! Cost comparisons at successive transitions of a near-minimizing walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The transition sites are visits of the original walk. -/
theorem compact_walkCutHeight_mem_support {L : ℕ} (hL : 1 ≤ L) {i j k x y : ℤ}
    (hik : i ≤ k) (hkj : k ≤ j)
    (π : (latticeGraph 1).Walk (cutSite L i x) (cutSite L j y)) (hπ : IsLayeredWalk L i j π) :
    cutSite L k (walkCutHeight L k π) ∈ π.support := by
  obtain ⟨p, q, he, _, _⟩ := exists_append_walkCutHeight hL hik hkj π hπ
  rw [congrArg Walk.support he]
  exact Walk.support_subset_support_append_left p q p.end_mem_support

/-- Starting and ending at a cut fixes the transition height at that cut. -/
theorem compact_walkCutHeight_endpoints {L : ℕ} (hL : 1 ≤ L) {i j x y : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L i x) (cutSite L j y)) (hπ : IsLayeredWalk L i j π) :
    walkCutHeight L i π = x ∧ walkCutHeight L j π = y := by
  constructor
  · have hn : IsLayeredWalk L i i (.nil : (latticeGraph 1).Walk (cutSite L i x) (cutSite L i x)) :=
      by simp [IsLayeredWalk]
    simpa only [Walk.nil_append] using (walkCutHeight_eq_of_append hL .nil π hn hπ)
  · have hn : IsLayeredWalk L j j (.nil : (latticeGraph 1).Walk (cutSite L j y) (cutSite L j y)) :=
      by simp [IsLayeredWalk]
    simpa only [Walk.append_nil] using (walkCutHeight_eq_of_append hL π .nil hπ hn)

/-- Two consecutive cut costs sum to at most the longer cut cost plus the walk tolerance. -/
theorem compact_cut_costs_add_le {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {L : ℕ} {i j k l m x y : ℤ} (hL : 1 ≤ L) (hij : i ≤ j) (hjk : j ≤ k)
    (hkl : k ≤ l) (hlm : l ≤ m)
    (π : (latticeGraph 1).Walk (cutSite L i x) (cutSite L m y)) (hπ : IsLayeredWalk L i m π)
    {S A₁ A₂ A b : ℝ}
    (hS : cutReduced μ t L ω i m x y = (S : EReal))
    (h₁ : cutReduced μ t L ω j k (walkCutHeight L j π) (walkCutHeight L k π) = (A₁ : EReal))
    (h₂ : cutReduced μ t L ω k l (walkCutHeight L k π) (walkCutHeight L l π) = (A₂ : EReal))
    (hA : cutReduced μ t L ω j l (walkCutHeight L j π) (walkCutHeight L l π) = (A : EReal))
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ S + b) :
    A₁ + A₂ ≤ A + b := by
  obtain ⟨p, q, r, he, hp, hq, hr⟩ := compact_two_cut_split hL hij (hjk.trans hkl) hlm π hπ
  have hqcost := compact_cut_portion_upper hij (hjk.trans hkl) hlm p q r hp hr hS hA
    (by simpa only [← he] using hcost)
  obtain ⟨q₁, q₂, heq, hq₁, hq₂⟩ := exists_append_walkCutHeight hL hjk hkl q hq
  have hk : walkCutHeight L k π = walkCutHeight L k q := by
    conv_lhs => rw [he, heq]
    simpa only [← Walk.append_assoc] using
      (walkCutHeight_eq_of_append hL _ _ (hp.append hij hjk hq₁) (hq₂.append hkl hlm hr))
  rw [hk] at h₁ h₂
  have hl₁ := compact_cutReduced_le_walk μ t ω q₁ hq₁
  have hl₂ := compact_cutReduced_le_walk μ t ω q₂ hq₂
  rw [h₁, EReal.coe_le_coe_iff] at hl₁
  rw [h₂, EReal.coe_le_coe_iff] at hl₂
  conv at hqcost => lhs; rw [heq, reducedCost_append]
  linarith only [hqcost, hl₁, hl₂]

end FPPCurvature

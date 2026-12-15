/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import Mathlib.Tactic.Linarith

/-! A prescribed-site competitor in the original sample (pl:4878–4882). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Replace the pieces on either side of a cut in an approaching witness. Endpoint continuity of
the two cut minima bounds the cost of the new walk through the prescribed window height. -/
theorem splice_competitor_through_cut {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) {a c b : ℤ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ pr.m)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hy₀ : W.y₀ ∈ pr.grp J) (y : ℤ) {S₁ S₂ T₁ T₂ E δ : ℝ} (hδ : 0 < δ)
    (hS₁ : cutReduced μ t L ω a c (walkCutHeight L a W.walk)
      (walkCutHeight L c W.walk) = (S₁ : EReal))
    (hS₂ : cutReduced μ t L ω c b (walkCutHeight L c W.walk)
      (walkCutHeight L b W.walk) = (S₂ : EReal))
    (hT₁ : cutReduced μ t L ω a c (walkCutHeight L a W.walk) y = (T₁ : EReal))
    (hT₂ : cutReduced μ t L ω c b y (walkCutHeight L b W.walk) = (T₂ : EReal))
    (hE : T₁ - S₁ + (T₂ - S₂) ≤ E) :
    ∃ V : FullWalk L pr.m, walkCutHeight L c V.walk = y ∧
      fullValue μ t L pr J ω V ≤ fullValue μ t L pr J ω W + ((E + 2 * δ : ℝ) : EReal) := by
  obtain ⟨p, q, hW, hp, hq⟩ :=
    exists_append_walkCutHeight hL (ha.trans hac) (hcb.trans hb) W.walk W.layered
  obtain ⟨p₀, p₁, hpa, hp₀, hp₁⟩ := exists_append_walkCutHeight hL ha hac p hp
  obtain ⟨q₁, q₂, hqb, hq₁, hq₂⟩ := exists_append_walkCutHeight hL hcb hb q hq
  have he₁ : walkCutHeight L a p = walkCutHeight L a W.walk := by
    conv_rhs => rw [hW, hpa, ← Walk.append_assoc]
    exact (walkCutHeight_eq_of_append hL _ _ hp₀
      (hp₁.append hac (hcb.trans hb) hq)).symm
  have he₂ : walkCutHeight L b q = walkCutHeight L b W.walk := by
    conv_rhs => rw [hW, hqb, Walk.append_assoc]
    exact (walkCutHeight_eq_of_append hL _ _
      (hp.append (ha.trans hac) hcb hq₁) hq₂).symm
  rw [← he₁] at hS₁ hT₁
  rw [← he₂] at hS₂ hT₂
  have hm₁ := compact_cutReduced_le_walk μ t ω p₁ hp₁
  have hm₂ := compact_cutReduced_le_walk μ t ω q₁ hq₁
  rw [hS₁, EReal.coe_le_coe_iff, ← sep_kernelCost_eq_reducedCost μ t ω p₁ htangent] at hm₁
  rw [hS₂, EReal.coe_le_coe_iff, ← sep_kernelCost_eq_reducedCost μ t ω q₁ htangent] at hm₂
  obtain ⟨l, hl, hcl⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hT₁ hδ
  obtain ⟨r, hr, hcr⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hT₂ hδ
  rw [← sep_kernelCost_eq_reducedCost μ t ω l htangent] at hcl
  rw [← sep_kernelCost_eq_reducedCost μ t ω r htangent] at hcr
  have hpl := hp₀.append ha hac hl
  have hrq := hr.append hcb hb hq₂
  let V : FullWalk L pr.m := ⟨W.y₀, W.y₁, (p₀.append l).append (r.append q₂),
    hpl.append (ha.trans hac) (hcb.trans hb) hrq⟩
  refine ⟨V, walkCutHeight_eq_of_append hL _ _ hpl hrq, ?_⟩
  rw [sep_fullValue_coe μ t pr J ω V hy₀, sep_fullValue_coe μ t pr J ω W hy₀,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  dsimp only [V, sepRealValue]
  have hK : kernelCost μ t ω W.walk =
      kernelCost μ t ω p₀ + kernelCost μ t ω p₁ +
        (kernelCost μ t ω q₁ + kernelCost μ t ω q₂) := by
    calc
      _ = kernelCost μ t ω p + kernelCost μ t ω q := by
        rw [← sep_kernelCost_append, ← hW]
      _ = _ := by
        rw [congrArg (kernelCost μ t ω) hpa, congrArg (kernelCost μ t ω) hqb,
          sep_kernelCost_append, sep_kernelCost_append]
  rw [hK]
  simp only [sep_kernelCost_append]
  linarith only [hm₁, hm₂, hcl, hcr, hE]

end FPPCurvature

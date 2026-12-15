/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.CutControl
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Compact endpoint geometry in the original sample (pl:4878–4882). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- If the window width exceeds the witness's central offset and its motion over the hole, its
old and new window sites differ transversely by at most twice that width. The outer sites and the
window sites all lie in the compact square. -/
theorem splice_compact_window_inputs (μ : PtNorm 1) (t r D₁ B b h : ℝ) {L d : ℕ}
    (hL : 1 ≤ L) (pr : LayerProblem) (o : Site) (ho : o.1 ≤ pr.m)
    (ω : RSample) (π : Cls → FullWalk L pr.m) (J : Cls)
    (hcenter : CenterBound μ t L d pr o r D₁ ω)
    (hslack : fullValue μ t L pr J (primaryField ω) (π J) ≤
      levelMin μ t L pr J (primaryField ω) + (scaleR μ r t : EReal))
    {ρ : ℝ} (hρ : ρ ≤ 1) (hoff : |witY μ t L d pr o r π J o.1| ≤ ρ)
    (hε : ρ + D₁ * (h + (L : ℝ) / r) ^ (1 / 20 : ℝ) ≤ b)
    (hB : 2 ≤ B) (hD : D₁ ≤ B) (hb : b ≤ B) (hh : h ≤ 1)
    {a c e y : ℤ} (ha : 0 ≤ a) (hac : a ≤ c) (hce : c ≤ e) (he : e ≤ pr.m)
    (hUa : |(((a - o.1 : ℤ) : ℝ) * L) / r| ≤ 1)
    (hUc : |(((c - o.1 : ℤ) : ℝ) * L) / r| ≤ h)
    (hUe : |(((e - o.1 : ℤ) : ℝ) * L) / r| ≤ 1)
    (hy : |scaledY μ t (siteVertex L d o) r (cutSite L c y)| ≤ b) :
    let inside := fun x => |scaledU (siteVertex L d o) r x| ≤ B ∧
      |scaledY μ t (siteVertex L d o) r x| ≤ B
    inside (cutSite L a (walkCutHeight L a (π J).walk)) ∧
      inside (cutSite L c (walkCutHeight L c (π J).walk)) ∧
      inside (cutSite L e (walkCutHeight L e (π J).walk)) ∧
      inside (cutSite L c y) ∧
      |scaledY μ t (siteVertex L d o) r (cutSite L c y) -
        scaledY μ t (siteVertex L d o) r (cutSite L c (walkCutHeight L c (π J).walk))| ≤ 2 * b := by
  dsimp only
  have hw := upper_center_witness_cuts μ t r D₁ L d hL pr o ho ω π J hcenter hslack (hoff.trans hρ)
  have old (k : ℤ) (hk₁ : 0 ≤ k) (hk₂ : k ≤ pr.m)
      (hkU : |(((k - o.1 : ℤ) : ℝ) * L) / r| ≤ 1) :
      |scaledU (siteVertex L d o) r (cutSite L k (walkCutHeight L k (π J).walk))| ≤ B ∧
      |scaledY μ t (siteVertex L d o) r (cutSite L k (walkCutHeight L k (π J).walk))| ≤ B := by
    refine ⟨?_, ?_⟩
    · rw [sep_scaledU_cutSite]
      exact hkU.trans ((by norm_num : (1 : ℝ) ≤ 2).trans hB)
    · rw [← sep_cutPoint_eq hL _ hk₁ hk₂]
      exact (hw k hk₁ hk₂ (hkU.trans (by norm_num))).1.trans hD
  have hc₁ := ha.trans hac
  have hc₂ := hce.trans he
  refine ⟨old a ha (hac.trans hc₂) hUa, old c hc₁ hc₂ (hUc.trans hh),
    old e (hc₁.trans hce) he hUe, ⟨?_, hy.trans hb⟩, ?_⟩
  · rw [sep_scaledU_cutSite]
    exact hUc.trans (hh.trans ((by norm_num : (1 : ℝ) ≤ 2).trans hB))
  · have hm := (hw c hc₁ hc₂ ((hUc.trans hh).trans (by norm_num))).2 h hUc hh
    have hcY : |witY μ t L d pr o r π J c| ≤ b := by
      have hh' := abs_add_le (witY μ t L d pr o r π J c - witY μ t L d pr o r π J o.1)
        (witY μ t L d pr o r π J o.1)
      rw [sub_add_cancel] at hh'
      linarith only [hh', hm, hoff, hε]
    rw [witY, sep_cutPoint_eq hL _ hc₁ hc₂] at hcY
    have := (abs_sub _ _).trans (add_le_add hy hcY)
    exact this.trans_eq (by ring)

end FPPCurvature

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Applying the original center bound directly at ordered cuts of the witness. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At the central visit, the center hypothesis controls every cut in the tested time range,
including motion relative to the central transition. -/
theorem upper_center_witness_cuts (μ : PtNorm 1) (t r D₁ : ℝ) (L d : ℕ) (hL : 1 ≤ L)
    (pr : LayerProblem) (o : Site) (ho : o.1 ≤ pr.m) (ω : RSample)
    (π : Cls → FullWalk L pr.m) (J : Cls) (hC : CenterBound μ t L d pr o r D₁ ω)
    (hcost : fullValue μ t L pr J (primaryField ω) (π J) ≤
      levelMin μ t L pr J (primaryField ω) + (scaleR μ r t : EReal))
    (hcenter : |witY μ t L d pr o r π J o.1| ≤ 1) :
    let U := fun c : ℤ => (((c - o.1 : ℤ) : ℝ) * L) / r
    let Y := witY μ t L d pr o r π J
    ∀ c : ℤ, 0 ≤ c → c ≤ pr.m → |U c| ≤ 8 →
      |Y c| ≤ D₁ ∧
      (∀ h : ℝ, |U c| ≤ h → h ≤ 1 →
        |Y c - Y o.1| ≤ D₁ * (h + (L : ℝ) / r) ^ (1 / 20 : ℝ)) := by
  dsimp only
  let W := π J
  have ht (c : ℤ) (hc₀ : 0 ≤ c) (hcm : c ≤ pr.m) :
      scaledU (siteVertex L d o) r (cutPoint L c W.walk) =
      (((c - o.1 : ℤ) : ℝ) * L) / r := by
    rw [sep_cutPoint_eq hL W hc₀ hcm, sep_scaledU_cutSite]
  have h₀ : scaledU (siteVertex L d o) r (cutPoint L o.1 W.walk) = 0 := by
    rw [ht _ (Int.natCast_nonneg _) (by exact_mod_cast ho), sub_self]
    simp
  have hV : ∃ c : ℕ, |scaledU (siteVertex L d o) r (cutPoint L c W.walk)| ≤ 1 / 16 ∧
      |scaledY μ t (siteVertex L d o) r (cutPoint L c W.walk)| ≤ 1 :=
    ⟨o.1, by rw [h₀, abs_zero]; norm_num, hcenter⟩
  obtain ⟨hY, _, hmove⟩ := hC J W hcost hV
  intro c hc₀ hcm hc
  have htime := ht c hc₀ hcm
  have hc' : |scaledU (siteVertex L d o) r (cutPoint L c W.walk)| ≤ 8 := htime ▸ hc
  have h0' : |scaledU (siteVertex L d o) r (cutPoint L o.1 W.walk)| ≤ 8 := by
    rw [h₀, abs_zero]
    norm_num
  refine ⟨hY (cutIndex L c W.walk) (sep_cutIndex_le_length _ _) hc', ?_⟩
  intro h hh hh₁
  refine hmove (cutIndex L o.1 W.walk) (cutIndex L c W.walk)
    (sep_cutIndex_le_length _ _) (sep_cutIndex_le_length _ _) h0' hc' h hh₁ ?_
  change |scaledU (siteVertex L d o) r (cutPoint L c W.walk) -
    scaledU (siteVertex L d o) r (cutPoint L o.1 W.walk)| ≤ h
  rwa [htime, h₀, sub_zero]

end FPPCurvature

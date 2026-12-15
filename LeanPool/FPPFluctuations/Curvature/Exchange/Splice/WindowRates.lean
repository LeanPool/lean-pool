/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Estimates
import Mathlib.Tactic.Linarith

/-! Error thresholds for the original sample's two compact comparisons. -/

public section

namespace FPPCurvature

/-- Fix the window width for the endpoint error, then bound the hole size, layer ratio,
and witness offset to fit both the window and the sharing test. -/
theorem splice_original_window_thresholds {K D₁ ξ : ℝ} (hK : 0 < K) (hD₁ : 0 < D₁) (hξ : 0 < ξ) :
    ∃ bbar : ℝ, 0 < bbar ∧ ∀ b : ℝ, 0 < b → b ≤ bbar →
      ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 128 ∧
        ∀ h l : ℝ, 0 ≤ h → h ≤ u → 0 ≤ l → l ≤ u →
          u + D₁ * (h + l) ^ (1 / 20 : ℝ) ≤ b ∧
          3 * u + 2 * K * (2 * b + l) ^ (1 / 20 : ℝ) ≤ ξ := by
  obtain ⟨bbar, hbbar, _, hB⟩ := sep_small_power (show 0 < 2 * K by positivity)
    (show 0 < ξ / 2 by positivity)
  refine ⟨bbar, hbbar, ?_⟩
  intro b hb hbb
  obtain ⟨a, ha, ha', hA⟩ := sep_small_power hD₁ (show 0 < b / 2 by positivity)
  let u := min a (min (b / 2) (ξ / 6))
  have hua : u ≤ a := min_le_left ..
  have hub : u ≤ b / 2 := (min_le_right ..).trans (min_le_left ..)
  have hux : u ≤ ξ / 6 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨u, lt_min ha (lt_min (by positivity) (by positivity)), hua.trans ha', ?_⟩
  intro h l hh hhu hl hlu
  have hm : D₁ * (h + l) ^ (1 / 20 : ℝ) ≤ D₁ * (3 * a) ^ (1 / 20 : ℝ) := by
    gcongr
    linarith only [hhu, hlu, hua, ha]
  have hc : 2 * K * (2 * b + l) ^ (1 / 20 : ℝ) ≤ 2 * K * (3 * bbar) ^ (1 / 20 : ℝ) := by
    gcongr
    linarith only [hlu, hub, hbb, hb]
  exact ⟨by linarith only [hub, hm, hA], by linarith only [hux, hc, hB]⟩

end FPPCurvature

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
import Mathlib.Tactic.Linarith

/-! The two near-minimum competitors imply the three estimates in m:lag (pl:4273–4275). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Two charged competitors within `E` of the lag minimum are within `E` of their own class
minima, and the lag is within `E` of the level gap. -/
theorem strict_lag_bounds_of_competitors {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} {z : ℤ} {b E MA MB : ℝ}
    (hMA : levelMin μ t L pr .A ω = (MA : EReal))
    (hMB : levelMin μ t L pr .B ω = (MB : EReal))
    (hAlo : levelMin μ t L pr .A ω ≤ arrival μ t L pr .A ω i z + continuation μ t L pr ω i z)
    (hBlo : levelMin μ t L pr .B ω ≤
      arrival μ t L pr .B ω i (z + 1) + continuation μ t L pr ω i (z + 1))
    (hAhi : arrival μ t L pr .A ω i z + continuation μ t L pr ω i z ≤
      lagMin μ t L pr ω b + (E : EReal))
    (hBhi : arrival μ t L pr .B ω i (z + 1) + continuation μ t L pr ω i (z + 1) + (b : EReal) ≤
      lagMin μ t L pr ω b + (E : EReal)) :
    |b - levelGap μ t L pr ω| ≤ E ∧
      arrival μ t L pr .A ω i z + continuation μ t L pr ω i z ≤
        levelMin μ t L pr .A ω + (E : EReal) ∧
      arrival μ t L pr .B ω i (z + 1) + continuation μ t L pr ω i (z + 1) ≤
        levelMin μ t L pr .B ω + (E : EReal) := by
  have hva : lagMin μ t L pr ω b ≤ levelMin μ t L pr .A ω := min_le_left ..
  have hvb : lagMin μ t L pr ω b ≤ levelMin μ t L pr .B ω + (b : EReal) := min_le_right ..
  have hab := hAlo.trans (hAhi.trans (add_le_add hvb le_rfl))
  have hba := (add_le_add hBlo (le_refl (b : EReal))).trans
    (hBhi.trans (add_le_add hva le_rfl))
  rw [hMA, hMB, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hab
  rw [hMA, hMB, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hba
  refine ⟨?_, hAhi.trans (add_le_add hva le_rfl), ?_⟩
  · rw [levelGap, hMA, hMB, EReal.toReal_coe, EReal.toReal_coe]
    exact abs_le.mpr ⟨by linarith only [hab], by linarith only [hba]⟩
  · apply (EReal.addLECancellable_coe b).add_le_add_iff_right.mp
    simpa only [add_assoc, add_comm, add_left_comm] using hBhi.trans (add_le_add hvb (le_refl (E :
    EReal)))

end FPPCurvature

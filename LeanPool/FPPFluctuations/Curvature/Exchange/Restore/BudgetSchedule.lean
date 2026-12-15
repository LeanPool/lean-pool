/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Choose the two compactness budgets in the order used by restoration. -/

public section

namespace FPPCurvature

/-- Select the smaller test before fixing the larger square. The larger square can then
accommodate both the smaller test's price bound and the rounded crossing. -/
theorem restore_choose_compactness_budgets
    {Test : ℝ → ℝ → Prop} (htest : ∀ B : ℝ, 2 ≤ B → ∃ Cb : ℝ, 0 < Cb ∧ Test B Cb)
    {K C₂ Z Cr : ℝ} (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hCr : 0 ≤ Cr) :
    let B := max 20 (max (K + 2) (C₂ + 2))
    ∃ Cb : ℝ, Test B Cb ∧
      let A := Cb * (1 + Z) ^ Cb
      let Bbig := B + 10 + 2 * K + 2 * A + Cr
      0 ≤ A ∧ 2 ≤ B ∧ B ≤ Bbig ∧
      ∃ Cb' : ℝ, Test Bbig Cb' ∧ 0 ≤ Cb' * (1 + Z) ^ Cb' := by
  intro B
  have hB : 2 ≤ B := (by norm_num : (2 : ℝ) ≤ 20).trans (le_max_left ..)
  obtain ⟨Cb, hCb, hsmall⟩ := htest B hB
  have hA : 0 ≤ Cb * (1 + Z) ^ Cb := by positivity
  have hBB : B ≤ B + 10 + 2 * K + 2 * (Cb * (1 + Z) ^ Cb) + Cr :=
    by linarith only [hK, hA, hCr]
  obtain ⟨Cb', hCb', hlarge⟩ := htest _ (hB.trans hBB)
  exact ⟨Cb, hsmall, hA, hB, hBB, Cb', hlarge, by positivity⟩

/-- Read the two height bounds and the exterior threshold from the chosen common range. -/
theorem restore_common_height_bounds {Do C₂ A D₀ : ℝ}
    (hD₀ : max Do (max C₂ A + 2) ≤ D₀) : Do ≤ D₀ ∧ C₂ ≤ D₀ ∧ A ≤ D₀ := by
  have h := (le_max_right Do (max C₂ A + 2)).trans hD₀
  exact ⟨(le_max_left ..).trans hD₀, (le_max_left ..).trans (by linarith only [h]),
    (le_max_right ..).trans (by linarith only [h])⟩

end FPPCurvature

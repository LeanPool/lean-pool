/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.Many.Rise
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Change of reference length for trial scales

Referee item R2-1 resets the reference length in the proof of Lemma `arr`
(`paper/growth.tex` l.282), from `L` to `τL` with scale `τ^ρ A`.
-/

public section

open IsotropicVariance.Paper FPPFluctuations.Record

namespace FPPFluctuations.Arr

universe u

theorem trialQ_rescale {L A τ s : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hs : 0 ≤ s) :
    trialQ (τ * L) (τ ^ rhoExp * A) s = trialQ L A s := by
  have hfrac : s / (τ * L) * τ = s / L := by
    field_simp [hτ.ne', hL.ne']
  rw [trialQ, ← mul_assoc,
    ← Real.mul_rpow (div_nonneg hs (mul_nonneg hτ.le hL.le)) hτ.le, hfrac]
  rfl

theorem trialW_rescale {L A τ s : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hs : 0 ≤ s) :
    trialW (τ * L) (τ ^ rhoExp * A) s = trialW L A s := by
  simp only [trialW, trialQ_rescale hτ hL hs]

theorem trialScale_rescale (X : Setting.{u} 1) {L A τ : ℝ} (h : TrialScale X L A) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hτL : 1 ≤ τ * L) : TrialScale X (τ * L) (τ ^ rhoExp * A) := by
  have hL : 0 < L := zero_lt_one.trans_le h.1
  have hτL_le : τ * L ≤ L := mul_le_of_le_one_left hL.le hτ1
  refine ⟨hτL, ?_, fun s hs hst => ?_⟩
  · rw [Real.mul_rpow hτ.le hL.le]
    exact mul_le_mul_of_nonneg_left h.2.1 (Real.rpow_nonneg hτ.le _)
  · rw [trialQ_rescale hτ hL (zero_le_one.trans hs)]
    exact h.2.2 s hs (hst.trans hτL_le)

end FPPFluctuations.Arr

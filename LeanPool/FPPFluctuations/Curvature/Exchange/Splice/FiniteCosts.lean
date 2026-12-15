/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import Mathlib.Tactic.Linarith

/-! Conversion of y:top and y:key into finite excess and slack estimates (pl:4864–4876). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- An option bounded by a finite price has an available start and a finite price. -/
theorem splice_optionValue_coe_of_le {L d : ℕ} (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω aux : Config 1) {i : ℕ} {κ : OptionKind}
    (W : OptionWalk L d pr.m i κ) {B : ℝ}
    (h : optionValue μ t L d pr J ω aux W ≤ (B : EReal)) :
    ∃ v : ℝ, optionValue μ t L d pr J ω aux W = (v : EReal) ∧ v ≤ B := by
  by_cases hs : W.y₀ ∈ pr.grp J
  · have hv :
        optionValue μ t L d pr J ω aux W =
          ((pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * W.y₀ +
            kernelCost μ t ω W.pre + kernelCost μ t (κ.field L t d i ω aux) W.mid +
            kernelCost μ t ω W.post - (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) := by
      simp only [optionValue, arrival, ite_eq_left hs, ← EReal.coe_add, sub_eq_add_neg]
    rw [hv, EReal.coe_le_coe_iff] at h
    exact ⟨_, hv, h⟩
  · simp only [optionValue, arrival, ite_eq_right hs, EReal.top_add_coe] at h
    exact False.elim (EReal.coe_ne_top B (top_le_iff.mp h))

/-- The upper competitor controls the completed minimum and hence the excess of every short
option. -/
theorem splice_option_le_budget {L d : ℕ} (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω aux : Config 1)
    {i : ℕ} {κ : OptionKind} (W : OptionWalk L d pr.m i κ)
    {m gain err lag : ℝ}
    (hupper : ∃ U : FullWalk L pr.m, fullValue μ t L pr J ω U ≤ ((m - gain + err : ℝ) : EReal))
    (hshort : IsShortOption μ t L d pr lag J ω aux W) :
    optionValue μ t L d pr J ω aux W ≤ ((m - gain + (err + 4 * lag) : ℝ) : EReal) := by
  obtain ⟨v, M, hv, hM, hshort⟩ := hshort
  obtain ⟨U, hU⟩ := hupper
  have hMin : levelMin μ t L pr J ω ≤ fullValue μ t L pr J ω U := by
    have hMb : levelMin μ t L pr J ω ≠ ⊥ := hM ▸ EReal.coe_ne_bot M
    rw [equal_levelMin_eq_iInf_fullValue μ t L pr J ω hMb]
    exact iInf_le _ U
  have h := hMin.trans hU
  rw [hM, EReal.coe_le_coe_iff] at h
  rw [hv, EReal.coe_le_coe_iff]
  linarith only [h, hshort]

end FPPCurvature

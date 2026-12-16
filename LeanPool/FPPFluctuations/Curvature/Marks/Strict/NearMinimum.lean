/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Minimum

/-! Working with fixed exit heights and approximate minimizing option walks. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The guarded option representation furnishes a short walk at prescribed exit heights
whenever the option minimum at those heights lies strictly below the threshold. -/
theorem strict_exists_optionWalk_of_lt {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} (hi : i < pr.m) {κ : OptionKind} {y w : ℤ}
    (hH : continuation μ t L pr ω (i + 1) (w - boolShift d κ.dispNext) ≠ ⊥)
    {r : ℝ} (h : optionMin μ t L d pr J ω aux i κ y w < (r : EReal)) :
    ∃ W : OptionWalk L d pr.m i κ, W.y₁ = y ∧ W.y₂ = w ∧
      ∃ v : ℝ, optionValue μ t L d pr J ω aux W = (v : EReal) ∧ v < r := by
  rw [optionMin_eq_iInf_optionValue μ t L d pr J ω aux i hi κ y w hH] at h
  obtain ⟨W, hW⟩ := iInf_lt_iff.mp h
  obtain ⟨hheight, hvalue⟩ := iInf_lt_iff.mp hW
  have hva : arrival μ t L pr J ω 0 W.y₀ ≠ ⊥ := by
    classical
    simp only [arrival]
    split
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  have hbot : optionValue μ t L d pr J ω aux W ≠ ⊥ := by
    apply ne_of_gt
    unfold optionValue
    exact EReal.bot_lt_add_iff.mpr ⟨EReal.bot_lt_add_iff.mpr ⟨EReal.bot_lt_add_iff.mpr
      ⟨EReal.bot_lt_add_iff.mpr ⟨bot_lt_iff_ne_bot.mpr hva, EReal.bot_lt_coe _⟩,
        EReal.bot_lt_coe _⟩, EReal.bot_lt_coe _⟩, EReal.bot_lt_coe _⟩
  have htop : optionValue μ t L d pr J ω aux W ≠ ⊤ := ne_top_of_lt hvalue
  have hreal := EReal.coe_toReal htop hbot
  refine ⟨W, hheight.1, hheight.2, _, hreal.symm, EReal.coe_lt_coe_iff.mp ?_⟩
  simpa only [hreal] using hvalue

/-- Real lag charges can be moved through the strict threshold while selecting the option walk. -/
theorem strict_exists_charged_optionWalk_of_lt {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} (hi : i < pr.m) {κ : OptionKind} {y w : ℤ}
    (hH : continuation μ t L pr ω (i + 1) (w - boolShift d κ.dispNext) ≠ ⊥)
    {r charge : ℝ} (h : optionMin μ t L d pr J ω aux i κ y w + (charge : EReal) < (r : EReal)) :
    ∃ W : OptionWalk L d pr.m i κ, W.y₁ = y ∧ W.y₂ = w ∧
      ∃ v : ℝ, optionValue μ t L d pr J ω aux W = (v : EReal) ∧ v + charge < r := by
  have hh := (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot charge))
    (.inl (EReal.coe_ne_top charge))).mpr h
  rw [← EReal.coe_sub] at hh
  obtain ⟨W, hy, hw, v, hv, hlt⟩ := strict_exists_optionWalk_of_lt hi hH hh
  exact ⟨W, hy, hw, v, hv, lt_sub_iff_add_lt.mp hlt⟩

/-- The guarded option minimum is a lower bound for each of its represented walks. -/
theorem strict_optionMin_le_optionValue {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} (hi : i < pr.m) {κ : OptionKind}
    (W : OptionWalk L d pr.m i κ)
    (hH : continuation μ t L pr ω (i + 1) (W.y₂ - boolShift d κ.dispNext) ≠ ⊥) :
    optionMin μ t L d pr J ω aux i κ W.y₁ W.y₂ ≤ optionValue μ t L d pr J ω aux W := by
  rw [optionMin_eq_iInf_optionValue μ t L d pr J ω aux i hi κ W.y₁ W.y₂ hH]
  exact iInf₂_le W ⟨rfl, rfl⟩

end FPPCurvature

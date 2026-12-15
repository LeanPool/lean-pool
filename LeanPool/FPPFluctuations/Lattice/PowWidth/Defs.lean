/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Derivative windows and their weighted width envelopes

The windows and envelopes are those of `power.tex`, lines 574–586.
The order bounds here also apply without differentiability or strict convexity.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

/-- Slopes whose derivative differs from that at the center by at most `exp (-l)`. -/
@[expose] def powDerivativeWindow (μ : PtNorm 1) (t : Set.Icc (-1 : ℝ) 1) (l : ℝ) : Set ℝ :=
  {s ∈ Set.Icc (-2 : ℝ) 2 | |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ Real.exp (-l)}

/-- The difference between the extremal slopes in the derivative window. -/
@[expose] noncomputable def powWidth (μ : PtNorm 1) (t : Set.Icc (-1 : ℝ) 1) (l : ℝ) : ℝ :=
  sSup (powDerivativeWindow μ t l) - sInf (powDerivativeWindow μ t l)

/-- The exponentially weighted supremum of the widths at earlier scales. -/
@[expose] noncomputable def powWidthEnvelope (μ : PtNorm 1) (t : Set.Icc (-1 : ℝ) 1)
    (l₀ : ℝ) (l : Set.Ici l₀) : ℝ :=
  sSup ((fun j : ℝ => Real.exp (j - l) * powWidth μ t j) '' Set.Icc l₀ (l : ℝ))

/-- The scale in the denominator of the variable shrink factor. -/
@[expose] noncomputable def powShrinkFactor (σ l : ℝ) : ℝ :=
  l * Real.exp (-((Real.log l) ^ σ) / 2)

theorem pow_center_mem_derivativeWindow (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ) :
    (t : ℝ) ∈ powDerivativeWindow μ t l := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (by norm_num : (-2 : ℝ) ≤ -1).trans t.property.1
  · exact t.property.2.trans (by norm_num)
  · rw [sub_self, abs_zero]
    exact (Real.exp_pos _).le

theorem pow_derivativeWindow_nonempty (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ) :
    (powDerivativeWindow μ t l).Nonempty :=
  ⟨t, pow_center_mem_derivativeWindow μ t l⟩

theorem pow_derivativeWindow_bddBelow (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ) :
    BddBelow (powDerivativeWindow μ t l) :=
  ⟨-2, fun _ hs => hs.1.1⟩

theorem pow_derivativeWindow_bddAbove (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ) :
    BddAbove (powDerivativeWindow μ t l) :=
  ⟨2, fun _ hs => hs.1.2⟩

theorem pow_derivativeWindow_antitone (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) :
    Antitone (powDerivativeWindow μ t) :=
  fun _ _ h _ hs => ⟨hs.1, hs.2.trans (Real.exp_le_exp.mpr (neg_le_neg h))⟩

theorem pow_width_nonneg (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ) :
    0 ≤ powWidth μ t l := by
  have ht := pow_center_mem_derivativeWindow μ t l
  exact sub_nonneg.mpr ((csInf_le (pow_derivativeWindow_bddBelow μ t l) ht).trans
    (le_csSup (pow_derivativeWindow_bddAbove μ t l) ht))

theorem pow_width_le_four (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ) :
    powWidth μ t l ≤ 4 := by
  have hne := pow_derivativeWindow_nonempty μ t l
  have ha : -2 ≤ sInf (powDerivativeWindow μ t l) := le_csInf hne fun _ hs => hs.1.1
  have hb : sSup (powDerivativeWindow μ t l) ≤ 2 := csSup_le hne fun _ hs => hs.1.2
  unfold powWidth
  linarith only [ha, hb]

theorem pow_width_antitone (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) :
    Antitone (powWidth μ t) := by
  intro l m hlm
  have hsub := pow_derivativeWindow_antitone μ t hlm
  have hne := pow_derivativeWindow_nonempty μ t m
  exact sub_le_sub (csSup_le_csSup (pow_derivativeWindow_bddAbove μ t l) hne hsub)
    (csInf_le_csInf (pow_derivativeWindow_bddBelow μ t l) hne hsub)

end FPPLattice

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApCells.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.Data.EReal.Operations
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Aperture kernels and the endpoint deficit, as in aperture.tex lines 482–487 and 517–520. -/

@[expose] public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- The strip kernel in scaled units, extended to +infinity at an unreachable pair. -/
noncomputable def ApertureChart.stripKernel (c : ApertureChart) (μ : PtNorm 1)
    (N : ℤ) (ω : Config 1) (i j : ℤ) : EReal :=
  ((stripTime 0 N ω (vtx 0 i) (vtx N j) : EReal) -
    (c.linear μ (c.secant μ) (vtx 0 i) (vtx N j) : EReal)) * ((1 / c.Q : ℝ) : EReal)

/-- A finite real kernel for the free chord. -/
noncomputable def ApertureChart.freeKernel (c : ApertureChart) (μ : PtNorm 1)
    (N : ℤ) (ω : Config 1) (i j : ℤ) : ℝ :=
  c.reduced μ (c.secant μ) (vtx 0 i) (vtx N j) (passageTime ω (vtx 0 i) (vtx N j) : ℝ)

/-- Global lower kernel bound, in the form of a tight nonnegative lower-error variable. -/
noncomputable def ApertureChart.kernelDeficit (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (g : ℝ) (ω : Config 1) : EReal :=
  max 0 (⨆ i : ℤ, ⨆ j : ℤ,
    ((g * |(c.coords μ (vtx (N : ℤ) j)).2 - (c.coords μ (vtx 0 i)).2| -
      (|(c.coords μ (vtx 0 i)).2| + |(c.coords μ (vtx N j)).2|) / 4 : ℝ) : EReal) -
      c.stripKernel μ N ω i j)

theorem ApertureChart.stripKernel_eq_coe_reduced (c : ApertureChart) (μ : PtNorm 1)
    {N : ℤ} (hN : 2 ≤ N) (ω : Config 1) (i j : ℤ) :
    c.stripKernel μ N ω i j =
      (c.reduced μ (c.secant μ) (vtx 0 i) (vtx N j)
        (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal : EReal) := by
  have hx : InStrip 0 N (vtx 0 i) := ⟨le_rfl, by change 0 ≤ N; omega⟩
  have hy : InStrip 0 N (vtx N j) := ⟨by change 0 ≤ N; omega, le_rfl⟩
  have hf := stripTime_lt_top (by simpa only [zero_add] using hN) ω hx hy
  rw [ApertureChart.stripKernel, ← EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hf.ne)
    (EReal.bot_lt_zero.trans_le (EReal.coe_ennreal_nonneg _)).ne']
  rw [EReal.toReal_coe_ennreal, ← EReal.coe_sub, ← EReal.coe_mul,
    ApertureChart.reduced]
  simp only [div_eq_mul_inv, one_mul]

theorem ApertureChart.freeKernel_le_stripKernel (c : ApertureChart) (μ : PtNorm 1)
    {N : ℤ} (hN : 2 ≤ N) (ω : Config 1) (i j : ℤ) :
    (c.freeKernel μ N ω i j : EReal) ≤ c.stripKernel μ N ω i j := by
  have hx : InStrip 0 N (vtx 0 i) := ⟨le_rfl, by change 0 ≤ N; omega⟩
  have hy : InStrip 0 N (vtx N j) := ⟨by change 0 ≤ N; omega, le_rfl⟩
  have hf := stripTime_lt_top (by simpa only [zero_add] using hN) ω hx hy
  rw [c.stripKernel_eq_coe_reduced μ hN, EReal.coe_le_coe_iff,
    ApertureChart.freeKernel, ApertureChart.reduced, ApertureChart.reduced]
  apply div_le_div_of_nonneg_right _ c.Q_pos.le
  apply sub_le_sub_right
  exact ENNReal.toReal_mono hf.ne (passageTime_le_stripTime 0 N ω _ _)

theorem ApertureChart.stripTime_add_lt_of_freeKernel_add_lt (c : ApertureChart) (μ : PtNorm 1)
    {N : ℤ} (hN : 2 ≤ N) (ω : Config 1) (i j : ℤ) {ε e : ℝ} (he : 0 ≤ e)
    (heε : e ≤ ε * c.Q)
    (hlt : ((c.freeKernel μ N ω i j + ε : ℝ) : EReal) < c.stripKernel μ N ω i j) :
    (passageTime ω (vtx 0 i) (vtx N j) : ℝ≥0∞) + ENNReal.ofReal e <
      stripTime 0 N ω (vtx 0 i) (vtx N j) := by
  have hx : InStrip 0 N (vtx 0 i) := ⟨le_rfl, by change 0 ≤ N; omega⟩
  have hy : InStrip 0 N (vtx N j) := ⟨by change 0 ≤ N; omega, le_rfl⟩
  have hf := stripTime_lt_top (by simpa only [zero_add] using hN) ω hx hy
  rw [c.stripKernel_eq_coe_reduced μ hN, EReal.coe_lt_coe_iff, ApertureChart.freeKernel,
    ApertureChart.reduced, ApertureChart.reduced] at hlt
  have hadd (a : ℝ) : a / c.Q + ε = (a + ε * c.Q) / c.Q := by
    rw [add_div, mul_div_cancel_right₀ _ c.Q_pos.ne']
  rw [hadd, div_lt_div_iff_of_pos_right c.Q_pos] at hlt
  by_contra! h
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at hle
  change _ ≤ (passageTime ω (vtx 0 i) (vtx N j) : ℝ) + e at hle
  linarith only [hle, heε, hlt]

theorem ApertureChart.kernelDeficit_nonneg (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (g : ℝ) (ω : Config 1) : 0 ≤ c.kernelDeficit μ N g ω :=
  le_max_left _ _

end FPPLattice

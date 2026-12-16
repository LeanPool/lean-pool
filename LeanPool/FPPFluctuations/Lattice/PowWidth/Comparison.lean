/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Comparing slopes and endpoints of derivative windows

These estimates express membership and containment in terms of the extremal
slopes. They apply at every scale, including scales where the chart bounds
clip the window.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

theorem pow_derivativeWindow_isCompact (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ)
    (hg : Continuous (deriv (slopeCost μ))) :
    IsCompact (powDerivativeWindow μ t l) := by
  change IsCompact (Icc (-2 : ℝ) 2 ∩
    {s : ℝ | |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ Real.exp (-l)})
  exact isCompact_Icc.inter_right
    (isClosed_le (hg.sub continuous_const).abs continuous_const)

theorem pow_sInf_mem_derivativeWindow (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ)
    (hg : Continuous (deriv (slopeCost μ))) :
    sInf (powDerivativeWindow μ t l) ∈ powDerivativeWindow μ t l :=
  (pow_derivativeWindow_isCompact μ t l hg).sInf_mem (pow_derivativeWindow_nonempty μ t l)

theorem pow_sSup_mem_derivativeWindow (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ)
    (hg : Continuous (deriv (slopeCost μ))) :
    sSup (powDerivativeWindow μ t l) ∈ powDerivativeWindow μ t l :=
  (pow_derivativeWindow_isCompact μ t l hg).sSup_mem (pow_derivativeWindow_nonempty μ t l)

/-- Continuity and monotonicity identify the full window with its closed endpoint interval. -/
theorem pow_derivativeWindow_eq_Icc_extrema (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ)
    (hg : Continuous (deriv (slopeCost μ))) (hm : Monotone (deriv (slopeCost μ))) :
    powDerivativeWindow μ t l = Icc (sInf (powDerivativeWindow μ t l)) (sSup (powDerivativeWindow μ
      t l)) := by
  ext s
  constructor
  · intro hs
    exact ⟨csInf_le (pow_derivativeWindow_bddBelow μ t l) hs,
      le_csSup (pow_derivativeWindow_bddAbove μ t l) hs⟩
  · intro hs
    have ha := pow_sInf_mem_derivativeWindow μ t l hg
    have hb := pow_sSup_mem_derivativeWindow μ t l hg
    have hda := (abs_le.mp ha.2).1
    have hdb := (abs_le.mp hb.2).2
    exact ⟨⟨ha.1.1.trans hs.1, hs.2.trans hb.1.2⟩, abs_le.mpr
      ⟨hda.trans (sub_le_sub_right (hm hs.1) _), (sub_le_sub_right (hm hs.2) _).trans hdb⟩⟩

/-- At larger scales the left endpoint moves right and the right endpoint moves left. -/
theorem pow_derivativeWindow_extrema_mono (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) {l m : ℝ}
    (hlm : l ≤ m) :
    sInf (powDerivativeWindow μ t l) ≤ sInf (powDerivativeWindow μ t m) ∧
      sSup (powDerivativeWindow μ t m) ≤ sSup (powDerivativeWindow μ t l) := by
  have hsub := pow_derivativeWindow_antitone μ t hlm
  have hn := pow_derivativeWindow_nonempty μ t m
  exact ⟨csInf_le_csInf (pow_derivativeWindow_bddBelow μ t l) hn hsub,
    csSup_le_csSup (pow_derivativeWindow_bddAbove μ t l) hn hsub⟩

/-- At two nested scales either endpoint moves by at most the loss of width. -/
theorem pow_derivativeWindow_extrema_sub_le_width_sub (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1)
    {l m : ℝ} (hlm : l ≤ m) :
    sInf (powDerivativeWindow μ t m) - sInf (powDerivativeWindow μ t l) ≤
        powWidth μ t l - powWidth μ t m ∧
      sSup (powDerivativeWindow μ t l) - sSup (powDerivativeWindow μ t m) ≤
        powWidth μ t l - powWidth μ t m := by
  obtain ⟨ha, hb⟩ := pow_derivativeWindow_extrema_mono μ t hlm
  unfold powWidth
  exact ⟨by linarith only [hb], by linarith only [ha]⟩

/-- Every pair in a window is separated by at most the width. -/
theorem pow_abs_sub_le_width_of_mem_derivativeWindow (μ : PtNorm 1)
    (t : Icc (-1 : ℝ) 1) (l : ℝ) {a b : ℝ}
    (ha : a ∈ powDerivativeWindow μ t l) (hb : b ∈ powDerivativeWindow μ t l) :
    |a - b| ≤ powWidth μ t l := by
  have hlo := pow_derivativeWindow_bddBelow μ t l
  have hhi := pow_derivativeWindow_bddAbove μ t l
  exact abs_le.mpr
    ⟨by rw [powWidth, neg_sub]; exact sub_le_sub (csInf_le hlo ha) (le_csSup hhi hb),
      sub_le_sub (le_csSup hhi ha) (csInf_le hlo hb)⟩

/-- In particular, membership gives an upper bound on the displacement from the center. -/
theorem pow_abs_sub_center_le_width (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ)
    {s : ℝ} (hs : s ∈ powDerivativeWindow μ t l) : |s - t| ≤ powWidth μ t l :=
  pow_abs_sub_le_width_of_mem_derivativeWindow μ t l hs (pow_center_mem_derivativeWindow μ t l)

end FPPLattice

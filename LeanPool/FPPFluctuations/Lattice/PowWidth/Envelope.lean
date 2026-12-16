/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
import Mathlib.Tactic.Linarith

/-!
# Order estimates for the weighted envelope

Splitting the weighted supremum at an earlier endpoint proves monotonicity and
the one-step estimate in `power.tex`, lines 652–656.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem pow_weightedWidth_le_four (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) {j l : ℝ}
    (hj : j ≤ l) : Real.exp (j - l) * powWidth μ t j ≤ 4 :=
  (mul_le_of_le_one_left (pow_width_nonneg μ t j)
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hj))).trans (pow_width_le_four μ t j)

theorem pow_weightedWidth_le_envelope (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l₀ : ℝ)
    (l : Ici l₀) {j : ℝ} (hj : j ∈ Icc l₀ (l : ℝ)) :
    Real.exp (j - (l : ℝ)) * powWidth μ t j ≤ powWidthEnvelope μ t l₀ l := by
  apply le_csSup
  · exact ⟨4, by rintro _ ⟨k, hk, rfl⟩; exact pow_weightedWidth_le_four μ t hk.2⟩
  · exact ⟨j, hj, rfl⟩

theorem pow_width_le_envelope (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l₀ : ℝ) (l : Ici l₀) :
    powWidth μ t l ≤ powWidthEnvelope μ t l₀ l := by
  simpa only [sub_self, Real.exp_zero, one_mul] using
    pow_weightedWidth_le_envelope μ t l₀ l ⟨l.property, le_rfl⟩

theorem pow_widthEnvelope_nonneg (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l₀ : ℝ) (l : Ici l₀) :
    0 ≤ powWidthEnvelope μ t l₀ l :=
  (pow_width_nonneg μ t l).trans (pow_width_le_envelope μ t l₀ l)

theorem pow_widthEnvelope_le_four (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l₀ : ℝ) (l : Ici l₀) :
    powWidthEnvelope μ t l₀ l ≤ 4 := by
  apply csSup_le ((nonempty_Icc.mpr l.property).image _)
  rintro _ ⟨j, hj, rfl⟩
  exact pow_weightedWidth_le_four μ t hj.2

/-- At later times the old terms decay exponentially and the new terms are bounded by the
width at the splitting time. -/
theorem pow_widthEnvelope_le_max (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l₀ : ℝ)
    {l m : Ici l₀} (_hlm : l ≤ m) :
    powWidthEnvelope μ t l₀ m ≤
      max (Real.exp ((l : ℝ) - (m : ℝ)) * powWidthEnvelope μ t l₀ l) (powWidth μ t l) := by
  apply csSup_le ((nonempty_Icc.mpr m.property).image _)
  rintro _ ⟨j, hj, rfl⟩
  by_cases hjl : j ≤ (l : ℝ)
  · apply le_max_of_le_left
    change Real.exp (j - (m : ℝ)) * powWidth μ t j ≤ _
    rw [show j - (m : ℝ) = ((l : ℝ) - (m : ℝ)) + (j - (l : ℝ)) by ring,
      Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_weightedWidth_le_envelope μ t l₀ l ⟨hj.1, hjl⟩)
      (Real.exp_pos _).le
  · apply le_max_of_le_right
    exact (mul_le_of_le_one_left (pow_width_nonneg μ t j)
      (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hj.2))).trans
      (pow_width_antitone μ t (le_of_not_ge hjl))

theorem pow_widthEnvelope_antitone (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l₀ : ℝ) :
    Antitone (powWidthEnvelope μ t l₀) := by
  intro l m hlm
  exact (pow_widthEnvelope_le_max μ t l₀ hlm).trans (max_le
    (mul_le_of_le_one_left (pow_widthEnvelope_nonneg μ t l₀ l)
      (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hlm))) (pow_width_le_envelope μ t l₀ l))

/-- The window at time `l` controls the new contributions to the envelope at `l + 1`. -/
theorem pow_widthEnvelope_add_one_le (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l₀ : ℝ)
    (l : Ici l₀) (h : l₀ ≤ (l : ℝ) + 1) :
    powWidthEnvelope μ t l₀ ⟨(l : ℝ) + 1, h⟩ ≤
      max (Real.exp (-1) * powWidthEnvelope μ t l₀ l) (powWidth μ t l) := by
  have hl : (l : ℝ) ≤ (l : ℝ) + 1 := by linarith
  simpa only [sub_add_cancel_left] using
    pow_widthEnvelope_le_max μ t l₀ (l := l) (m := ⟨(l : ℝ) + 1, h⟩) hl

end FPPLattice

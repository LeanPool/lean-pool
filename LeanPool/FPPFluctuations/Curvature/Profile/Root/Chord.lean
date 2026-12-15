/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Minimizers
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two-chord Jensen gap, expressed in the reduced strip costs. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped NNReal ENNReal

theorem profileRoot_offset_origin (t : ℝ) : lineOffset t 0 (vtx 0 0) = 0 := by
  simp [lineOffset, vtx]

/-- Consecutive chord slopes separate when the later radial slope is smaller. -/
theorem profileRoot_chord_slopes {t l L w W r a : ℝ}
    (hl : 0 < l) (hL : 2 * l ≤ L) (hL' : L ≤ 4 * l)
    (ha : a ≤ 1) (hr : 0 ≤ r)
    (hw : r * l < |w|) (hw' : |w| ≤ 2 * r * l) (hW : |W| ≤ a * r * L) :
    (1 - a) * r ≤ |(t + w / l) - (t + (W - w) / (L - l))| ∧
      |(t + w / l) - t| ≤ 6 * r ∧ |(t + (W - w) / (L - l)) - t| ≤ 6 * r := by
  have hd : 0 < L - l := by linarith
  have hL₀ : 0 < L := by linarith
  have h1 : r < |w / l| := by rwa [abs_div, abs_of_pos hl, lt_div_iff₀ hl]
  have h2 : |W / L| ≤ a * r := by rwa [abs_div, abs_of_pos hL₀, div_le_iff₀ hL₀]
  have heq : w / l - (W - w) / (L - l) = L / (L - l) * (w / l - W / L) := by
    field_simp
    ring
  have hratio : 1 ≤ L / (L - l) := (le_div_iff₀ hd).2 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [show t + w / l - (t + (W - w) / (L - l)) = w / l - (W - w) / (L - l) by ring,
      heq, abs_mul, abs_of_nonneg (zero_le_one.trans hratio)]
    refine (show (1 - a) * r ≤ |w / l - W / L| by
      linarith only [h1, h2, abs_sub_abs_le_abs_sub (w / l) (W / L)]).trans
      (le_mul_of_one_le_left (abs_nonneg _) hratio)
  · rw [add_sub_cancel_left, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    linarith only [hw', mul_nonneg hr hl.le]
  · rw [add_sub_cancel_left, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr ha) hL₀.le
    have h₂ := mul_le_mul_of_nonneg_left hL' hr
    have h₃ := mul_le_mul_of_nonneg_left hL hr
    nlinarith only [abs_sub W w, hW, hw', h₁, h₂, h₃]

/-- The gap of the three reduced norms is the slope-cost Jensen gap. -/
theorem profileRoot_profileK_gap (μ : PtNorm 1) (t : ℝ) {l L : ℝ} (hl : 0 < l)
    (hL : l < L) (w W : ℝ) :
    profileK μ t l w + profileK μ t (L - l) (W - w) - profileK μ t L W =
      l * slopeCost μ (t + w / l) + (L - l) * slopeCost μ (t + (W - w) / (L - l)) -
        L * slopeCost μ ((l * (t + w / l) + (L - l) * (t + (W - w) / (L - l))) / L) := by
  have hd : L - l ≠ 0 := (sub_pos.mpr hL).ne'
  have hL₀ : 0 < L := hl.trans hL
  rw [profileK_eq μ t hl.ne', profileK_eq μ t hd, profileK_eq μ t hL₀.ne']
  have hmean : (l * (t + w / l) + (L - l) * (t + (W - w) / (L - l))) / L =
      t + W / L := by
    field_simp
    ring
  rw [hmean]
  ring

/-- An upper bound for a substitute prefix and lower bounds on both of its pieces
give an upper bound on the difference of the corresponding reduced norms. -/
theorem profileRoot_cost_gap_le (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    (z y : Vertex 1) (hwidth : 2 ≤ y.1) {K₁ K₂ K₃ ε E₁ E₂ E₃ : ℝ}
    (hmin : (passageTime ω (vtx 0 0) z : ℝ≥0∞) + (passageTime ω z y : ℝ≥0∞) ≤
      stripTime 0 y.1 ω (vtx 0 0) y)
    (h₁ : (1 - ε) * K₁ - E₁ ≤ (passageTime ω (vtx 0 0) z : ℝ) -
      tangentLine μ t (deriv (slopeCost μ) t) (z - vtx 0 0))
    (h₂ : (1 - ε) * K₂ - E₂ ≤ (passageTime ω z y : ℝ) -
      tangentLine μ t (deriv (slopeCost μ) t) (y - z))
    (h₃ : (stripTime 0 y.1 ω (vtx 0 0) y).toReal -
      tangentLine μ t (deriv (slopeCost μ) t) (y - vtx 0 0) ≤ (1 + ε) * K₃ + E₃) :
    K₁ + K₂ - K₃ ≤ ε * (K₁ + K₂ + K₃) + E₁ + E₂ + E₃ := by
  have hfin : stripTime 0 y.1 ω (vtx 0 0) y < ⊤ := stripTime_lt_top (by omega) ω
    ⟨le_rfl, by change 0 ≤ y.1; omega⟩ ⟨by omega, le_rfl⟩
  have hreal := ENNReal.toReal_mono hfin.ne hmin
  rw [← ENNReal.coe_add, ENNReal.coe_toReal, NNReal.coe_add] at hreal
  rw [profileRoot_tangent_add μ t (deriv (slopeCost μ) t) (vtx 0 0) z y] at h₃
  nlinarith only [hreal, h₁, h₂, h₃]

end FPPCurvature

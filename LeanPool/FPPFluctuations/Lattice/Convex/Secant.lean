/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent remainders and secant slopes

The remainders at opposite displacements sum to twice the second difference.
This controls the slopes of the secants used in `regularity.tex`, lines
524–531, and the symmetric secant in `intrinsic.tex`, equation `wbound`.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

/-- The tangent remainder `e_t(v)` relative to a subgradient: `0 ≤ e_t(v) ≤ 2 d_t(v)`. -/
theorem tangentRemainder_bounds (μ : PtNorm 1) {t b : ℝ}
    (hb : ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) (v : ℝ) :
    0 ≤ slopeCost μ (t + v) - slopeCost μ t - b * v ∧
      slopeCost μ (t + v) - slopeCost μ t - b * v ≤ 2 * secondDiff μ t v := by
  have hp := hb (t + v)
  have hm := hb (t - v)
  rw [add_sub_cancel_left] at hp
  rw [sub_sub_cancel_left, mul_neg] at hm
  constructor
  · linarith only [hp]
  · unfold secondDiff
    linarith only [hm]

private theorem convex_deriv_support (μ : PtNorm 1) {t : ℝ}
    (hd : DifferentiableAt ℝ (slopeCost μ) t) (s : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (s - t) ≤ slopeCost μ s := by
  have hc := slopeCost_convexOn μ
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hs := hc.slope_le_deriv (mem_univ _) (mem_univ _) hst hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hs
    linarith only [hs]
  · simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := hc.deriv_le_slope (mem_univ _) (mem_univ _) hts hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hs
    linarith only [hs]

/-- regularity.tex l.530, left end of the secant. -/
theorem secant_sub_deriv_bounds (μ : PtNorm 1) {t u : ℝ} (hu : 0 < u)
    (hd : DifferentiableAt ℝ (slopeCost μ) t) :
    0 ≤ (slopeCost μ (t + u) - slopeCost μ t) / u - deriv (slopeCost μ) t ∧
      (slopeCost μ (t + u) - slopeCost μ t) / u - deriv (slopeCost μ) t ≤
        2 * secondDiff μ t u / u := by
  obtain ⟨hl, hh⟩ := tangentRemainder_bounds μ (convex_deriv_support μ hd) u
  rw [← mul_div_cancel_right₀ (deriv (slopeCost μ) t) hu.ne', ← sub_div]
  exact ⟨div_nonneg hl hu.le, div_le_div_of_nonneg_right hh hu.le⟩

/-- regularity.tex l.530, right end of the secant. -/
theorem deriv_sub_secant_bounds (μ : PtNorm 1) {t u : ℝ} (hu : 0 < u)
    (hd : DifferentiableAt ℝ (slopeCost μ) (t + u)) :
    0 ≤ deriv (slopeCost μ) (t + u) - (slopeCost μ (t + u) - slopeCost μ t) / u ∧
      deriv (slopeCost μ) (t + u) - (slopeCost μ (t + u) - slopeCost μ t) / u ≤
        2 * secondDiff μ (t + u) u / u := by
  obtain ⟨hl, hh⟩ := tangentRemainder_bounds μ (convex_deriv_support μ hd) (-u)
  rw [← sub_eq_add_neg, add_sub_cancel_right, mul_neg] at hl hh
  rw [secondDiff_neg_right] at hh
  have hnum :
      deriv (slopeCost μ) (t + u) * u - (slopeCost μ (t + u) - slopeCost μ t) =
        slopeCost μ t - slopeCost μ (t + u) - -(deriv (slopeCost μ) (t + u) * u) := by ring
  rw [← mul_div_cancel_right₀ (deriv (slopeCost μ) (t + u)) hu.ne', ← sub_div, hnum]
  exact ⟨div_nonneg hl hu.le, div_le_div_of_nonneg_right hh hu.le⟩

theorem abs_deriv_sub_deriv_le (μ : PtNorm 1) {t u : ℝ} (hu : 0 < u)
    (hd : DifferentiableAt ℝ (slopeCost μ) t) (hd' : DifferentiableAt ℝ (slopeCost μ) (t + u)) :
    |deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t| ≤
      2 * (secondDiff μ t u + secondDiff μ (t + u) u) / u := by
  obtain ⟨hl, hh⟩ := secant_sub_deriv_bounds μ hu hd
  obtain ⟨hl', hh'⟩ := deriv_sub_secant_bounds μ hu hd'
  rw [abs_of_nonneg (by linarith only [hl, hl']), mul_add, add_div]
  linarith only [hh, hh']

/-- intrinsic.tex eq. `wbound`, second part: `|p − b| ≤ d_t(u)/u` for every subgradient `b`
(`= Q/w` in the coordinates of eq. `coords`). -/
theorem abs_symmSecant_sub_le (μ : PtNorm 1) {t u b : ℝ} (hu : 0 < u)
    (hb : ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) :
    |symmSecant μ t u - b| ≤ secondDiff μ t u / u := by
  have hp := (tangentRemainder_bounds μ hb u).1
  have hm := (tangentRemainder_bounds μ hb (-u)).1
  rw [← sub_eq_add_neg, mul_neg] at hm
  have hh : 0 < (2 : ℝ) * u := mul_pos (by norm_num) hu
  have hpalg : symmSecant μ t u - b =
      (slopeCost μ (t + u) - slopeCost μ (t - u) - b * (2 * u)) / (2 * u) := by
    rw [symmSecant, sub_div (slopeCost μ (t + u) - slopeCost μ (t - u)),
      mul_div_cancel_right₀ _ hh.ne']
  have hscale : secondDiff μ t u / u * (2 * u) = 2 * secondDiff μ t u := by
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hu.ne', mul_comm]
  rw [hpalg, abs_div, abs_of_pos hh, div_le_iff₀ hh, hscale, abs_le, secondDiff]
  constructor <;> linarith only [hp, hm]

end FPPLattice

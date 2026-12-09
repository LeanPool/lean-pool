/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestAffineContraction
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Chart Net Contraction. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem original_guest_chart_orbit_net
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (q : PGL(2, ℝ)) (w v : ℍ) :
    ∃ g : Λ, dist (originalGuestChartAction Λ q g v) w ≤ D := by
  obtain ⟨g, hg⟩ := orbit_net Λ hD (q • w) (q • v)
  refine ⟨g, ?_⟩
  calc
    dist (originalGuestChartAction Λ q g v) w =
        dist (q • originalGuestChartAction Λ q g v) (q • w) :=
      (subgroup_dist (⊤ : Subgroup PGL(2, ℝ)) ⟨q, trivial⟩ _ _).symm
    _ = dist (g • (q • v)) (q • w) := by
      rw [← original_guest_chart_action_back Λ q g v]
    _ ≤ D := by simpa only [dist_comm] using hg

theorem original_guest_chart_strict_contraction
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (q : PGL(2, ℝ))
    (hAffine : ∀ g : Λ, ∃ r b : ℝ, r ≠ 0 ∧ ∀ z : ℍ,
      (originalGuestChartAction Λ q g z).re = r * z.re + b ∧
      (originalGuestChartAction Λ q g z).im = |r| * z.im) :
    ∃ (a : Λ) (s t : ℝ), 0 < s ∧ s < 1 ∧ ∀ z : ℍ,
      (originalGuestChartAction Λ q a z).re = s * z.re + t ∧
      (originalGuestChartAction Λ q a z).im = s * z.im := by
  let i : ℍ := ⟨⟨0, 1⟩, by norm_num⟩
  let y : ℝ := (1 / 2) / Real.exp D
  have hy : 0 < y := div_pos (by norm_num) (Real.exp_pos D)
  let z : ℍ := ⟨⟨0, y⟩, hy⟩
  obtain ⟨g, hg⟩ := original_guest_chart_orbit_net Λ hD q z i
  obtain ⟨r, b, hr0, hr⟩ := hAffine g
  let w := originalGuestChartAction Λ q g i
  have hw : w.im = |r| := (hr i).2.trans (mul_one _)
  have hUpper : w.im ≤ 1 / 2 := by
    calc
      w.im ≤ z.im * Real.exp (dist w z) := UpperHalfPlane.im_le_im_mul_exp_dist w z
      _ ≤ z.im * Real.exp D :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hg) z.im_pos.le
      _ = (1 : ℝ) / 2 := div_mul_cancel₀ _ (Real.exp_pos D).ne'
  have hrlt : |r| < 1 := by
    rw [hw] at hUpper
    linarith
  refine ⟨g * g, r ^ 2, r * b + b, sq_pos_of_ne_zero hr0,
    (sq_lt_one_iff_abs_lt_one r).2 hrlt, ?_⟩
  intro x
  rw [original_guest_chart_action_mul]
  have hOuter := hr (originalGuestChartAction Λ q g x)
  have hInner := hr x
  constructor
  · rw [hOuter.1, hInner.1]
    ring
  · rw [hOuter.2, hInner.2, ← sq_abs r]
    ring

end
end C179Cover

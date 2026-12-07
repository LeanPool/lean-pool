/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestChartNetContraction
public import LeanPool.C179Clock.C179Cover.ActualGuestAffineCommutator
public import LeanPool.C179Clock.C179Cover.ActualGuestLorentzGeometry
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual Guest No Invariant Line. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem original_guest_chart_no_vertical_orbit
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (q : PGL(2, ℝ)) (v : ℍ) (x : ℝ)
    (hAxis : ∀ g : Λ, (originalGuestChartAction Λ q g v).re = x) : False := by
  let w : ℍ := ⟨⟨x + Real.sinh D + 1, 1⟩, by norm_num⟩
  obtain ⟨g, hg⟩ := original_guest_chart_orbit_net Λ hD q w v
  let z := originalGuestChartAction Λ q g v
  have hBall : dist (z : ℂ) (w.center D : ℂ) ≤ w.im * Real.sinh D :=
    UpperHalfPlane.dist_le_iff_dist_coe_center_le.1 hg
  have hRe : |z.re - w.re| ≤ dist (z : ℂ) (w.center D : ℂ) := by
    simpa only [Complex.sub_re, UpperHalfPlane.coe_re, UpperHalfPlane.center_re, dist_eq_norm] using
      Complex.abs_re_le_norm ((z : ℂ) - (w.center D : ℂ))
  have hZ : z.re = x := hAxis g
  have hWre : w.re = x + Real.sinh D + 1 := rfl
  have hWim : w.im = 1 := rfl
  have hUpper := hRe.trans hBall
  rw [hZ, hWre, hWim, one_mul] at hUpper
  have hImpossible := (neg_le_abs (x - (x + Real.sinh D + 1))).trans hUpper
  linarith

theorem original_guest_no_common_invariant_null_line
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (w : CoverVector) (hw : w ≠ 0)
    (hNull : lorentzPair w w = 0)
    (hLine : ∀ g : Λ, ∃ r : ℝ, (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w = r • w) :
    False := by
  obtain ⟨q, hQ⟩ := original_guest_null_line_affine_chart Λ w hw hNull hLine
  have hAffine : ∀ g : Λ, ∃ r b : ℝ, r ≠ 0 ∧ ∀ z : ℍ,
      (originalGuestChartAction Λ q g z).re = r * z.re + b ∧
      (originalGuestChartAction Λ q g z).im = |r| * z.im := hQ
  obtain ⟨a, s, t, hs₀, hs₁, ha⟩ := original_guest_chart_strict_contraction Λ hD q hAffine
  let x := t / (1 - s)
  let v : ℍ := ⟨⟨x, 1⟩, by norm_num⟩
  apply original_guest_chart_no_vertical_orbit Λ hD q v x
  intro g
  obtain ⟨r, b, _, hg⟩ := hAffine g
  have hv : v.re = x := rfl
  rw [(hg v).1, hv]
  exact original_guest_affine_contraction_pins_real_coordinate Λ q a g hs₀ hs₁ t r b ha hg

theorem original_guest_no_common_invariant_line
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (w : CoverVector) (hw : w ≠ 0)
    (hLine : ∀ g : Λ, ∃ r : ℝ, (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w = r • w) :
    False := by
  let i : ℍ := ⟨⟨0, 1⟩, by norm_num⟩
  obtain ⟨_, hdist⟩ := orbit_net Λ hD i i
  have h₀ : 0 ≤ D := dist_nonneg.trans hdist
  exact original_guest_no_common_invariant_null_line Λ hD w hw
    (actual_guest_invariant_line_is_null Λ hD h₀ i w hw hLine) hLine

end
end C179Cover

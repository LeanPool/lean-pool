/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestAffineContraction
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Affine Commutator. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem original_guest_affine_commutator_translation
    (Λ : Subgroup PGL(2, ℝ)) (q : PGL(2, ℝ)) (a g : Λ) (s t r b : ℝ)
    (ha : ∀ z : ℍ, (originalGuestChartAction Λ q a z).re = s * z.re + t ∧
      (originalGuestChartAction Λ q a z).im = s * z.im)
    (hg : ∀ z : ℍ, (originalGuestChartAction Λ q g z).re = r * z.re + b ∧
      (originalGuestChartAction Λ q g z).im = |r| * z.im) (z : ℍ) :
    (originalGuestChartAction Λ q (a * g * a⁻¹ * g⁻¹) z).re =
      z.re + ((s - 1) * b + (1 - r) * t) ∧
    (originalGuestChartAction Λ q (a * g * a⁻¹ * g⁻¹) z).im = z.im := by
  let c := a * g * a⁻¹ * g⁻¹
  let y := originalGuestChartAction Λ q a⁻¹ (originalGuestChartAction Λ q g⁻¹ z)
  have hw : (g * a) * a⁻¹ * g⁻¹ = 1 := by group
  have hGA : originalGuestChartAction Λ q (g * a) y = z := by
    change originalGuestChartAction Λ q (g * a)
      (originalGuestChartAction Λ q a⁻¹ (originalGuestChartAction Λ q g⁻¹ z)) = z
    rw [← original_guest_chart_action_mul, ← original_guest_chart_action_mul, hw,
      original_guest_chart_action_one]
  have hword : c * (g * a) = a * g := by
    dsimp only [c]
    group
  have hC : originalGuestChartAction Λ q c z =
      originalGuestChartAction Λ q a (originalGuestChartAction Λ q g y) := by
    calc
      _ = originalGuestChartAction Λ q c (originalGuestChartAction Λ q (g * a) y) :=
        congrArg (originalGuestChartAction Λ q c) hGA.symm
      _ = originalGuestChartAction Λ q (c * (g * a)) y :=
        (original_guest_chart_action_mul Λ q c (g * a) y).symm
      _ = originalGuestChartAction Λ q (a * g) y := by rw [hword]
      _ = _ := original_guest_chart_action_mul Λ q a g y
  have hz : originalGuestChartAction Λ q g (originalGuestChartAction Λ q a y) = z :=
    (original_guest_chart_action_mul Λ q g a y).symm.trans hGA
  have hga := hg (originalGuestChartAction Λ q a y)
  rw [hz] at hga
  have hag := ha (originalGuestChartAction Λ q g y)
  have hay := ha y
  have hgy := hg y
  change (originalGuestChartAction Λ q c z).re = z.re + ((s - 1) * b + (1 - r) * t) ∧
    (originalGuestChartAction Λ q c z).im = z.im
  rw [hC]
  constructor
  · rw [hag.1, hgy.1, hga.1, hay.1]
    ring
  · rw [hag.2, hgy.2, hga.2, hay.2]
    ring

theorem original_guest_affine_contraction_pins_real_coordinate
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (q : PGL(2, ℝ)) (a g : Λ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (t r b : ℝ)
    (ha : ∀ z : ℍ, (originalGuestChartAction Λ q a z).re = s * z.re + t ∧
      (originalGuestChartAction Λ q a z).im = s * z.im)
    (hg : ∀ z : ℍ, (originalGuestChartAction Λ q g z).re = r * z.re + b ∧
      (originalGuestChartAction Λ q g z).im = |r| * z.im) :
    r * (t / (1 - s)) + b = t / (1 - s) := by
  have he : (s - 1) * b + (1 - r) * t = 0 :=
    original_guest_chart_contraction_forbids_translation Λ q a (a * g * a⁻¹ * g⁻¹)
      hs₀ hs₁ t ((s - 1) * b + (1 - r) * t) ha
      (original_guest_affine_commutator_translation Λ q a g s t r b ha hg)
  let x := t / (1 - s)
  have hd : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs₁)
  have ht : t = (1 - s) * x := by
    calc
      t = x * (1 - s) := (div_mul_cancel₀ t hd).symm
      _ = (1 - s) * x := mul_comm _ _
  have hval : (s - 1) * (r * x + b - x) = 0 := by
    calc
      _ = (s - 1) * b + (1 - r) * t := by rw [ht]; ring
      _ = 0 := he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hval).resolve_left (sub_ne_zero.mpr hs₁.ne))

end
end C179Cover

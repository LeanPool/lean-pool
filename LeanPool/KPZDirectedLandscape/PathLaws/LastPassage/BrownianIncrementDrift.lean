/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Deterministic Brownian increment drift comparison

Brownian tail route, Step 5: compare the shape increment with the two
endpoint drifts. -/

@[expose] public section

namespace PathLaws.LastPassage

/-- Brownian tail route, Step 5: the shape increment factorizes and its slope
lies between the characteristic and one. -/
theorem brownian_increment_shape_slope {n h : ℝ} (hn : 0 < n) (hh : 0 < h) :
    let g := 2 * Real.sqrt (n * (n + h)) - 2 * n
    let α := Real.sqrt (n / (n + h))
    g / h = 2 * Real.sqrt n / (Real.sqrt (n + h) + Real.sqrt n) ∧
    α ≤ g / h ∧ g / h ≤ 1 ∧ 1 - α ≤ h / n := by
  dsimp only
  -- Express the shape and characteristic through the endpoint square roots.
  let a := Real.sqrt n
  let b := Real.sqrt (n + h)
  have ha : 0 < a := Real.sqrt_pos.2 hn
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = n := Real.sq_sqrt hn.le
  have hb2 : b ^ 2 = n + h := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := by nlinarith only [ha, hb, ha2, hb2, hh]
  have hs : Real.sqrt (n * (n + h)) = a * b := Real.sqrt_mul hn.le _
  have hα : Real.sqrt (n / (n + h)) = a / b := Real.sqrt_div hn.le _
  have hfac : (2 * Real.sqrt (n * (n + h)) - 2 * n) / h = 2 * a / (b + a) := by
    rw [hs]
    apply (div_eq_div_iff (ne_of_gt hh) (by positivity)).2
    have hdiff : h = (b - a) * (b + a) := by nlinarith only [ha2, hb2]
    rw [hdiff, ← ha2]
    ring
  have hlow : a / b ≤ 2 * a / (b + a) := by
    apply (div_le_div_iff₀ hb (by positivity)).2
    nlinarith only [ha, hab]
  have hup : 2 * a / (b + a) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hab]
  -- Bound the characteristic gap using the same factorization.
  have hdiff : 1 - a / b ≤ h / n := by
    have hhiden : h / n = (b - a) * (b + a) / a ^ 2 := by
      rw [← ha2]
      apply (div_eq_div_iff (ne_of_gt (by positivity : 0 < a ^ 2))
        (ne_of_gt (by positivity : 0 < a ^ 2))).2
      nlinarith only [ha2, hb2]
    rw [hhiden]
    have hleft : 1 - a / b = (b - a) / b := by field_simp
    rw [hleft]
    apply (div_le_div_iff₀ hb (by positivity)).2
    have hd : 0 ≤ b - a := sub_nonneg.mpr hab
    nlinarith only [mul_nonneg hd (show 0 ≤ b ^ 2 + a * b - a ^ 2 by nlinarith only [ha, hb, hab])]
  exact ⟨hfac, by rw [hα, hfac]; exact hlow, by rw [hfac]; exact hup,
    by rw [hα]; exact hdiff⟩

/-- Brownian tail route, Step 5: both normalized drift excesses are bounded
by the characteristic gap and the drift perturbation. -/
theorem brownian_increment_drift_excess {n h δ : ℝ} (hn : 0 < n) (hh : 0 < h)
    (hδ : 0 ≤ δ) :
    let g := 2 * Real.sqrt (n * (n + h)) - 2 * n
    let α := Real.sqrt (n / (n + h))
    0 ≤ ((1 + δ) * h - g) / Real.sqrt h ∧
    ((1 + δ) * h - g) / Real.sqrt h ≤ Real.sqrt h * (δ + h / n) ∧
    0 ≤ (g - (α - δ) * h) / Real.sqrt h ∧
    (g - (α - δ) * h) / Real.sqrt h ≤ Real.sqrt h * (δ + h / n) := by
  dsimp only
  obtain ⟨_, hl, hu, hd⟩ := brownian_increment_shape_slope hn hh
  -- Multiply the slope inequalities by the positive interval length.
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hs2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hl' := (le_div_iff₀ hh).1 hl
  have hu' := (div_le_iff₀ hh).1 hu
  have hd' := mul_le_mul_of_nonneg_right hd hh.le
  have heq : Real.sqrt h * (δ + h / n) * Real.sqrt h = h * (δ + h / n) := by
    calc
      Real.sqrt h * (δ + h / n) * Real.sqrt h = Real.sqrt h ^ 2 * (δ + h / n) := by ring
      _ = h * (δ + h / n) := by rw [hs2]
  refine ⟨(div_nonneg (by nlinarith only [hu', hδ, hh]) hs.le), ?_,
    (div_nonneg (by nlinarith only [hl', hδ, hh]) hs.le), ?_⟩
  · apply (div_le_iff₀ hs).2
    rw [heq]
    nlinarith only [hl', hd', hδ, hh]
  · apply (div_le_iff₀ hs).2
    rw [heq]
    nlinarith only [hu', hd', hδ, hh]

/-- Brownian tail route, Step 5: on the moderate-deviation scale the two
normalized drift excesses have the stated common bound. -/
theorem brownian_increment_drift_scale {n h A k m : ℝ}
    (hn : 1 ≤ n) (hh : 0 < h) (hA : 0 < A) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hscale : h ≤ A * n ^ ((2 : ℝ) / 3)) :
    let δ := k * m ^ ((2 : ℝ) / 3) * n ^ (-(1 : ℝ) / 3)
    let g := 2 * Real.sqrt (n * (n + h)) - 2 * n
    let α := Real.sqrt (n / (n + h))
    0 ≤ ((1 + δ) * h - g) / Real.sqrt h ∧
    ((1 + δ) * h - g) / Real.sqrt h ≤
      A ^ ((3 : ℝ) / 2) + k * Real.sqrt A * m ^ ((2 : ℝ) / 3) ∧
    0 ≤ (g - (α - δ) * h) / Real.sqrt h ∧
    (g - (α - δ) * h) / Real.sqrt h ≤
      A ^ ((3 : ℝ) / 2) + k * Real.sqrt A * m ^ ((2 : ℝ) / 3) := by
  dsimp only
  have hn0 : 0 < n := by linarith
  let c := n ^ ((1 : ℝ) / 3)
  let s := Real.sqrt A
  let q := m ^ ((2 : ℝ) / 3)
  have hc : 0 < c := Real.rpow_pos_of_pos hn0 _
  have hs : 0 < s := Real.sqrt_pos.2 hA
  have hq : 0 ≤ q := Real.rpow_nonneg hm _
  -- Express the scale in terms of the positive cube root of n.
  have hc3 : c ^ 3 = n := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have hc2 : n ^ ((2 : ℝ) / 3) = c ^ 2 := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have hcn : n ^ (-(1 : ℝ) / 3) = c⁻¹ := by
    convert Real.rpow_neg hn0.le ((1 : ℝ) / 3) using 1
    norm_num [c]
  have hs2 : s ^ 2 = A := Real.sq_sqrt hA.le
  have hs3 : s ^ 3 = A ^ ((3 : ℝ) / 2) := by
    dsimp [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hA.le]
    norm_num
  rw [hc2] at hscale
  -- Bound the square root and the relative interval length separately.
  have hroot : Real.sqrt h ≤ s * c := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [hscale, hs2, sq_nonneg c]
  have hdiv : h / n ≤ A / c := by
    apply (div_le_div_iff₀ hn0 hc).2
    rw [← hc3]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hc.le]
  have hδ : 0 ≤ k * q * c⁻¹ := by positivity
  have hbound : Real.sqrt h * (k * q * c⁻¹ + h / n) ≤ s ^ 3 + k * s * q := by
    calc
      _ ≤ (s * c) * (k * q * c⁻¹ + A / c) :=
        mul_le_mul hroot (by linarith only [hdiv]) (by positivity) (by positivity)
      _ = s ^ 3 + k * s * q := by
        rw [← hs2]
        field_simp
        ring
  obtain ⟨h₁, h₂, h₃, h₄⟩ := brownian_increment_drift_excess hn0 hh hδ
  rw [hcn]
  exact ⟨h₁, le_trans h₂ (by simpa only [hs3] using hbound), h₃,
    le_trans h₄ (by simpa only [hs3] using hbound)⟩

end PathLaws.LastPassage

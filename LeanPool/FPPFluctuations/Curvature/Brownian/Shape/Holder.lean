/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A Hölder estimate obtained by balancing approximation and Lipschitz bounds. -/

public section

open Set
open scoped NNReal ENNReal

namespace FPPCurvature

/-- Approximants with error of order `l ^ b` and Lipschitz constant of order `l⁻²`
give a Hölder estimate with exponent `b / (2 + b)` (pl:3316–3318). -/
theorem shape_holder_of_power_approx {s : Set ℝ} {a : ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    {b C L δ : ℝ} (hb : 0 < b) (hC : 0 < C) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hbound : ∀ x ∈ s, |a x| ≤ C)
    (herr : ∀ l : ℝ, 0 < l → l ≤ δ → ∀ x ∈ s, |A l x - a x| ≤ C * l ^ b)
    (hlip : ∀ l : ℝ, 0 < l → l ≤ δ → ∀ x ∈ s, ∀ y ∈ s,
      |A l x - A l y| ≤ L * |x - y| / l ^ 2) :
    ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ a s := by
  let r : ℝ := 1 / (2 + b)
  have hr : 0 < r := by dsimp [r]; positivity
  let γ : ℝ≥0 := ⟨b / (2 + b), by positivity⟩
  have hγ : 0 < γ := by change 0 < b / (2 + b); positivity
  have hrb : r * b = (γ : ℝ) := by change 1 / (2 + b) * b = b / (2 + b); ring
  have hrs : 1 - r * 2 = (γ : ℝ) := by
    change 1 - (1 / (2 + b)) * 2 = b / (2 + b)
    field_simp
    ring
  let K : ℝ≥0 := ⟨2 * C + 2 * C * δ ^ b + L / δ ^ 2, by positivity⟩
  refine ⟨γ, K, hγ, fun x hx y hy => ?_⟩
  rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow,
    ← dist_nnDist, ← dist_nnDist, Real.dist_eq, Real.dist_eq]
  let d := |x - y|
  change |a x - a y| ≤ (2 * C + 2 * C * δ ^ b + L / δ ^ 2) * d ^ (γ : ℝ)
  have hn : 0 ≤ 2 * C * δ ^ b + L / δ ^ 2 := by positivity
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, abs_zero]
    positivity
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy)
  by_cases hd1 : d ≤ 1
  · let l : ℝ := δ * d ^ r
    have hl : 0 < l := by dsimp [l]; positivity
    have hlδ : l ≤ δ := by
      have hh := Real.rpow_le_rpow hd.le hd1 hr.le
      rw [Real.one_rpow] at hh
      simpa only [l, mul_one] using mul_le_mul_of_nonneg_left hh hδ.le
    have hlb : l ^ b = δ ^ b * d ^ (γ : ℝ) := by
      rw [show l = δ * d ^ r from rfl, Real.mul_rpow hδ.le (Real.rpow_nonneg hd.le _),
        ← Real.rpow_mul hd.le, hrb]
    have hld : d / l ^ 2 = d ^ (γ : ℝ) / δ ^ 2 := by
      rw [show l = δ * d ^ r from rfl, mul_pow, ← Real.rpow_natCast (d ^ r) 2,
        ← Real.rpow_mul hd.le]
      change d / (δ ^ 2 * d ^ (r * 2)) = d ^ (γ : ℝ) / δ ^ 2
      rw [← hrs, Real.rpow_sub hd, Real.rpow_one, div_div, mul_comm (d ^ (r * 2))]
    have h₁ := herr l hl hlδ x hx
    have h₂ := herr l hl hlδ y hy
    have h₃ := hlip l hl hlδ x hx y hy
    have htr := dist_triangle4 (a x) (A l x) (A l y) (a y)
    simp only [Real.dist_eq] at htr
    rw [abs_sub_comm (a x) (A l x)] at htr
    rw [hlb] at h₁ h₂
    change |A l x - A l y| ≤ L * d / l ^ 2 at h₃
    rw [mul_div_assoc, hld] at h₃
    calc
      _ ≤ C * (δ ^ b * d ^ (γ : ℝ)) + L * (d ^ (γ : ℝ) / δ ^ 2) +
          C * (δ ^ b * d ^ (γ : ℝ)) := htr.trans (add_le_add (add_le_add h₁ h₃) h₂)
      _ = (2 * C * δ ^ b + L / δ ^ 2) * d ^ (γ : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd.le _)
  · have hpow := Real.rpow_le_rpow zero_le_one (le_of_not_ge hd1) γ.coe_nonneg
    rw [Real.one_rpow] at hpow
    calc
      _ ≤ |a x| + |a y| := abs_sub (a x) (a y)
      _ ≤ 2 * C := by linarith [hbound x hx, hbound y hy]
      _ ≤ (2 * C) * d ^ (γ : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * C by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd.le _)

end FPPCurvature

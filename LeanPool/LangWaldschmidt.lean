/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, Shenhao Xu
-/
module

public import LeanPool.LangWaldschmidt.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A counterexample to the product form of the Lang–Waldschmidt conjecture

Source: url:https://hexagonmath.org/2612.01271v1
Authors: Quanyu Tang, Lei Wu, Shenhao Xu
Status: verified
Main declarations: `LangWaldschmidt.admissible_and_normalized_asymptotic`,
  `LangWaldschmidt.eventually_violates_product_bound`
Tags: linear forms in logarithms, asymptotics, Diophantine approximation
MSC: 11J86
-/

/-!
Lean Pool adapted the upstream entry point by updating the imports and exposing the
asymptotic and strict counterexample statements as the project’s public entry points.
-/

public noncomputable section

open Filter Topology

namespace LangWaldschmidt

/-- The eight-pair family is eventually admissible, and the ratio of the normalized
expression to `k * n ^ (-2 + 15 * ε)` tends to 1 for a positive `k` depending only on `ε`. -/
theorem admissible_and_normalized_asymptotic :
    (∀ᶠ n : ℕ in atTop, Admissible n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧
        Tendsto (fun n : ℕ ↦ normalized ε n / (k * (n : ℝ) ^ (-2 + 15 * ε))) atTop (𝓝 1) := by
  refine ⟨eventually_admissible, fun ε _ ↦ ⟨asymptoticConstant ε, asymptoticConstant_pos ε, ?_⟩⟩
  have hk := (asymptoticConstant_pos ε).ne'
  have h := (normalized_limit ε).div_const (asymptoticConstant ε)
  simpa only [div_self hk, div_div, mul_comm (asymptoticConstant ε)] using h

/-- The admissible eight-pair family eventually violates the product bound for
every proposed positive constant and every `0 < ε < 2 / 15`. -/
theorem eventually_violates_product_bound {ε C : ℝ} (hε : 0 < ε) (hε' : ε < 2 / 15)
    (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, Admissible n ∧
      (gap n : ℝ) < C ^ 8 * (maxExponent n : ℝ) / (height n : ℝ) ^ (1 + ε) := by
  obtain ⟨hadm, hmain⟩ := admissible_and_normalized_asymptotic
  obtain ⟨k, hk, hratio⟩ := hmain ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-2 + 15 * ε)) atTop (𝓝 0) := by
    rw [show -2 + 15 * ε = -(2 - 15 * ε) by ring]
    exact (tendsto_rpow_neg_atTop (show 0 < 2 - 15 * ε by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hzero : Tendsto (normalized ε) atTop (𝓝 0) := by
    have h := hratio.mul (hpow.const_mul k)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (mul_ne_zero hk.ne' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')
  filter_upwards [hadm, eventually_large, hzero.eventually_lt_const (pow_pos hC 8)] with n ha hn h
  have hB : 0 < (maxExponent n : ℝ) := by exact_mod_cast maxExponent_pos n
  have hT : 0 < (height n : ℝ) := by exact_mod_cast height_pos hn
  exact ⟨ha, (lt_div_iff₀ (Real.rpow_pos_of_pos hT _)).2 ((div_lt_iff₀ hB).1 h)⟩

end LangWaldschmidt

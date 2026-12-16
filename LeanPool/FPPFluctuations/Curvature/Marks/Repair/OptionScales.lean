/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The length and height budgets for the translated walks. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem repair_duration_le {k m : ℕ} (hk : 1 ≤ k) {ζ : ℝ} (hζ₀ : 0 ≤ ζ)
    (hζ : ζ ≤ 1 / 4) (hm : m < 2 * respLayers ζ k) :
    (m : ℝ) * (k : ℝ) ^ 19 ≤ 4 * ((k : ℝ) ^ 20) ^ (5 / 4 : ℝ) := by
  let n := (k : ℝ) ^ 20
  let L := (k : ℝ) ^ 19
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < L := by dsimp [L]; positivity
  have hn : 1 ≤ n := one_le_pow₀ hkR
  have hLn : L ≤ n := pow_le_pow_right₀ hkR (by decide)
  have hnζ : n ≤ n ^ (1 + ζ) := by
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hm' : (m : ℝ) ≤ 2 * (respLayers ζ k : ℝ) := by exact_mod_cast hm.le
  have hc : (respLayers ζ k : ℝ) ≤ n ^ (1 + ζ) / L + 1 := by
    unfold respLayers
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ n ^ (1 + ζ) / L)).le
  have hLζ : L ≤ n ^ (1 + ζ) := hLn.trans hnζ
  have hlen : (m : ℝ) * L ≤ 4 * n ^ (1 + ζ) := calc
    _ ≤ (2 * (n ^ (1 + ζ) / L + 1)) * L :=
      mul_le_mul_of_nonneg_right (hm'.trans (mul_le_mul_of_nonneg_left hc (by norm_num))) hL.le
    _ = 2 * n ^ (1 + ζ) + 2 * L := by
      rw [mul_assoc, add_mul, div_mul_cancel₀ _ hL.ne', one_mul]
      ring
    _ ≤ _ := by linarith only [hLζ]
  exact hlen.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    (by norm_num))

theorem repair_height_budget {Cg K B : ℝ} (hCg : 0 < Cg) (hK : 0 < K) (hB : 0 < B) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let n := (k : ℝ) ^ 20
      (Cg * Real.log n ^ B * (K * (4 * n ^ (5 / 4 : ℝ)))) +
        K * n ^ (5 / 4 : ℝ) + (5 / 4 : ℝ) * (4 * n ^ (5 / 4 : ℝ)) + K * n ≤ n ^ 2 := by
  let C := 4 * Cg * K + 2 * K + 5
  have hC : 0 < C := by dsimp only [C]; positivity
  have he := repair_eventually_log_rpow_le B (show (0 : ℝ) < 3 / 4 by norm_num) (inv_pos.mpr hC)
  have hl := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  obtain ⟨k₀, hk₀⟩ := repair_eventually_pow_nat (p := 20) (by decide) (he.and hl)
  refine ⟨max 1 k₀, fun k hk => ?_⟩
  let n := (k : ℝ) ^ 20
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hn' : 0 < n := zero_lt_one.trans_le hn
  obtain ⟨hlog, hℓ⟩ := hk₀ k (by omega)
  change 1 ≤ Real.log n at hℓ
  change Real.log n ^ B ≤ C⁻¹ * n ^ (3 / 4 : ℝ) at hlog
  have hℓ' := Real.one_le_rpow hℓ hB.le
  have hpow : n ≤ n ^ (5 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  change Cg * Real.log n ^ B * (K * (4 * n ^ (5 / 4 : ℝ))) +
    K * n ^ (5 / 4 : ℝ) + 5 / 4 * (4 * n ^ (5 / 4 : ℝ)) + K * n ≤ n ^ 2
  calc
    _ ≤ C * Real.log n ^ B * n ^ (5 / 4 : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hpow hK.le
      have hg := mul_le_mul_of_nonneg_right hℓ'
        (show 0 ≤ (2 * K + 5) * n ^ (5 / 4 : ℝ) by positivity)
      dsimp only [C]
      linarith only [hh, hg]
    _ ≤ C * (C⁻¹ * n ^ (3 / 4 : ℝ)) * n ^ (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le) (by positivity)
    _ = _ := by
      rw [← mul_assoc C, mul_inv_cancel₀ hC.ne', one_mul, ← Real.rpow_add hn']
      norm_num [Real.rpow_two]

end FPPCurvature

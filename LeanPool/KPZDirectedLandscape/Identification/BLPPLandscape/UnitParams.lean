/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.UnitField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The unit-slab reparametrization tends to the identity

The four parameters of `unitScaleParams k` (scale `k` against `N = k + 1` rows) tend to
`(1, 1, 0, 0)`. -/

public section

open Filter
open scoped Topology

namespace KPZIdentification.BLPPLandscape

/-- `√(K+1) - √K` lies in `[0, 1/√K]`. -/
theorem sqrt_succ_sub_sqrt_bounds (K : ℝ) (hK : 0 < K) :
    0 ≤ Real.sqrt (K + 1) - Real.sqrt K ∧
      Real.sqrt (K + 1) - Real.sqrt K ≤ 1 / Real.sqrt K := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hs1 : Real.sqrt K ≤ Real.sqrt (K + 1) := Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt (K + 1) ^ 2 - Real.sqrt K ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hK.le]; ring
  refine ⟨sub_nonneg.mpr hs1, ?_⟩
  rw [le_div_iff₀ hs]
  nlinarith

/-- The height factor tends to one. -/
theorem unitScaleParams_fst_tendsto :
    Tendsto (fun k : ℕ => (unitScaleParams k).1) atTop (𝓝 1) := by
  have hr : Tendsto (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
    have h := tendsto_natCast_div_add_atTop (1 : ℝ)
    have hc := (Real.continuousAt_rpow_const 1 ((1 : ℝ) / 6) (Or.inl one_ne_zero)).tendsto
    simpa only [Real.one_rpow, Function.comp_def] using hc.comp h
  apply hr.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  change _ = (k : ℝ) ^ ((1 : ℝ) / 6) * ((k : ℝ) + 1) ^ (-(1 / 6 : ℝ))
  rw [Real.div_rpow hK.le hN.le, Real.rpow_neg hN.le, div_eq_mul_inv]

/-- The spatial factor tends to one. -/
theorem unitScaleParams_snd_tendsto :
    Tendsto (fun k : ℕ => (unitScaleParams k).2.1) atTop (𝓝 1) := by
  have hq : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  have hr : Tendsto (fun k : ℕ => (((k : ℝ) + 1) / (k : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 1) := by
    have hc := (Real.continuousAt_rpow_const 1 ((1 : ℝ) / 3) (Or.inl one_ne_zero)).tendsto
    simpa only [Real.one_rpow, Function.comp_def] using hc.comp hq
  apply hr.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  change _ = ((k : ℝ) + 1) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 3)
  rw [Real.div_rpow hN.le hK.le, neg_div, Real.rpow_neg hK.le, div_eq_mul_inv]

/-- `K^{-1/3} → 0` along the integers. -/
theorem natCast_rpow_neg_third_tendsto :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, neg_div] using h

/-- The constant correction `K^{1/6}(2√(K+1) - 2√K)` tends to zero. -/
theorem unitScaleParams_third_tendsto :
    Tendsto (fun k : ℕ => (unitScaleParams k).2.2.1) atTop (𝓝 0) := by
  have hb : Tendsto (fun k : ℕ => 2 * (k : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [mul_zero] using natCast_rpow_neg_third_tendsto.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨h0, -⟩ := sqrt_succ_sub_sqrt_bounds k hK
    change 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 6) * (2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt k)
    exact mul_nonneg (Real.rpow_nonneg hK.le _) (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨-, h1⟩ := sqrt_succ_sub_sqrt_bounds k hK
    change (k : ℝ) ^ ((1 : ℝ) / 6) * (2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt k) ≤ _
    have hs : Real.sqrt (k : ℝ) = (k : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    have hp : (k : ℝ) ^ ((1 : ℝ) / 6) / Real.sqrt k = (k : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [hs, ← Real.rpow_sub hK]; norm_num
    have hpos : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hK.le _
    calc
      _ = 2 * ((k : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k)) := by ring
      _ ≤ 2 * ((k : ℝ) ^ ((1 : ℝ) / 6) * (1 / Real.sqrt k)) := by gcongr
      _ = _ := by rw [mul_one_div, hp]

/-- The slope correction `2 K^{-1/6}(√(K+1) - √K)` tends to zero. -/
theorem unitScaleParams_fourth_tendsto :
    Tendsto (fun k : ℕ => (unitScaleParams k).2.2.2) atTop (𝓝 0) := by
  have hm : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ) / 6)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_div] using h
  have hb : Tendsto (fun k : ℕ => 2 * (k : ℝ) ^ (-(1 : ℝ) / 6)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hm.const_mul 2
  -- Rewrite the slope correction as `2 K^{-1/6}(√(K+1) - √K)`.
  have hform : ∀ᶠ k : ℕ in atTop, (unitScaleParams k).2.2.2 =
      2 * (k : ℝ) ^ (-(1 : ℝ) / 6) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    have hN : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    change 2 * (((k : ℝ) + 1) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 3)) *
        ((k : ℝ) + 1) ^ (1 / 6 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 6) -
      2 * (k : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt k * (k : ℝ) ^ (-(1 : ℝ) / 3) = _
    have hNs : ((k : ℝ) + 1) ^ (1 / 3 : ℝ) * ((k : ℝ) + 1) ^ (1 / 6 : ℝ) =
        Real.sqrt ((k : ℝ) + 1) := by
      rw [← Real.rpow_add hN, Real.sqrt_eq_rpow]; norm_num
    have hKs : (k : ℝ) ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 6) =
        (k : ℝ) ^ (-(1 : ℝ) / 6) := by
      rw [← Real.rpow_add hK]; norm_num
    calc
      _ = 2 * ((k : ℝ) ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 6)) *
          (((k : ℝ) + 1) ^ (1 / 3 : ℝ) * ((k : ℝ) + 1) ^ (1 / 6 : ℝ) - Real.sqrt k) := by ring
      _ = _ := by rw [hNs, hKs]
  apply Tendsto.congr' (EventuallyEq.symm hform)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨h0, -⟩ := sqrt_succ_sub_sqrt_bounds k hK
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hK.le _)) h0
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨h0, h1⟩ := sqrt_succ_sub_sqrt_bounds k hK
    have hle : Real.sqrt ((k : ℝ) + 1) - Real.sqrt k ≤ 1 := by
      have : 1 ≤ Real.sqrt (k : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
      exact h1.trans (by rw [div_le_one (by linarith)]; exact this)
    have hpos : 0 ≤ 2 * (k : ℝ) ^ (-(1 : ℝ) / 6) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hK.le _)
    calc
      _ ≤ 2 * (k : ℝ) ^ (-(1 : ℝ) / 6) * 1 := by gcongr
      _ = _ := mul_one _

/-- All four parameters tend to the identity parameter `(1, 1, 0, 0)`. -/
theorem unitScaleParams_tendsto :
    Tendsto unitScaleParams atTop (𝓝 ((1, 1, 0, 0) : ℝ × ℝ × ℝ × ℝ)) :=
  unitScaleParams_fst_tendsto.prodMk_nhds (unitScaleParams_snd_tendsto.prodMk_nhds
    (unitScaleParams_third_tendsto.prodMk_nhds unitScaleParams_fourth_tendsto))

end KPZIdentification.BLPPLandscape

end

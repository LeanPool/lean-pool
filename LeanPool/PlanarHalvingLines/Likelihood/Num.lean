/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Numerical bounds on likelihood ratios -/

@[expose] public section

namespace Halving.Likelihood

/-- The ratio bound given by `(2:ℝ) ^ (-u) * (1 + (B:ℝ) * Real.log 2)`. -/
noncomputable def ratioBound (B : ℕ) (u : ℝ) : ℝ :=
  (2:ℝ) ^ (-u) * (1 + (B:ℝ) * Real.log 2)

theorem ratioBound_nonneg (B : ℕ) (u : ℝ) : 0 ≤ ratioBound B u := by
  unfold ratioBound
  have h1 : (0:ℝ) ≤ (2:ℝ) ^ (-u) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  exact mul_nonneg h1 (by have := Nat.cast_nonneg (α := ℝ) B; nlinarith)

theorem entropy_term_le (m M N : ℝ) (hm : 0 ≤ m) (hmM : m ≤ M) (hN : 0 < N) :
    m * (1 + Real.log (M / m)) ≤ m * Real.log N + M / N := by
  rcases hm.eq_or_lt with h0 | hpos
  · have hM : 0 ≤ M := hm.trans hmM
    rw [← h0]
    simp only [zero_mul, zero_add]
    exact div_nonneg hM hN.le
  · have hM : 0 < M := hpos.trans_le hmM
    have hx : 0 < M / (m * N) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    have h2 : Real.log (M / m) = Real.log (M / (m * N)) + Real.log N := by
      rw [← Real.log_mul hx.ne' hN.ne']
      congr 1
      field_simp
    have h3 : m * (M / (m * N)) = M / N := by field_simp
    have h4 : m * Real.log (M / (m * N)) ≤ m * (M / (m * N) - 1) :=
      mul_le_mul_of_nonneg_left h1 hpos.le
    rw [h2]
    nlinarith [h3, h4]

theorem entropy_sum_le {κ : Type*} (T : Finset κ) (m : κ → ℝ) (M : ℝ) (B : ℕ)
    (hm : ∀ v ∈ T, 0 ≤ m v) (hmM : ∀ v ∈ T, m v ≤ M) (hsum : ∑ v ∈ T, m v ≤ M)
    (hT : T.card ≤ 2 ^ B) :
    ∑ v ∈ T, m v * (1 + Real.log (M / m v)) ≤ M * (1 + (B:ℝ) * Real.log 2) := by
  have hN : (0:ℝ) < (2:ℝ) ^ B := by positivity
  have hlog : Real.log ((2:ℝ) ^ B) = (B:ℝ) * Real.log 2 := by simp [Real.log_pow]
  have hM : 0 ≤ M := (Finset.sum_nonneg hm).trans hsum
  have h1 : ∀ v ∈ T, m v * (1 + Real.log (M / m v)) ≤
      m v * ((B:ℝ) * Real.log 2) + M / (2:ℝ) ^ B := by
    intro v hv
    have := entropy_term_le (m v) M ((2:ℝ) ^ B) (hm v hv) (hmM v hv) hN
    rwa [hlog] at this
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h2
  have hc : (T.card:ℝ) ≤ (2:ℝ) ^ B := by exact_mod_cast hT
  have h3 : (T.card:ℝ) * (M / (2:ℝ) ^ B) ≤ M := by
    calc (T.card:ℝ) * (M / (2:ℝ) ^ B) ≤ (2:ℝ) ^ B * (M / (2:ℝ) ^ B) :=
          mul_le_mul_of_nonneg_right hc (div_nonneg hM hN.le)
      _ = M := by field_simp
  have hB : 0 ≤ (B:ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg B) (Real.log_pos (by norm_num)).le
  have h4 : (∑ v ∈ T, m v) * ((B:ℝ) * Real.log 2) ≤ M * ((B:ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_right hsum hB
  nlinarith [h2, h3, h4]

theorem ratioBound_tenLog_le (B : ℕ) (hB : 1 ≤ B) :
    ratioBound B (10 * Real.logb 2 B) ≤ 27 / (B:ℝ) ^ 9 := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0:ℝ) < B := by linarith
  have hB0 : (B:ℝ) ≠ 0 := hBpos.ne'
  have hpow : (2:ℝ) ^ (-(10 * Real.logb 2 B)) = 1 / (B:ℝ) ^ 10 := by
    have h : (2:ℝ) ^ (10 * Real.logb 2 B) = (B:ℝ) ^ 10 := by
      rw [show 10 * Real.logb 2 B = Real.logb 2 B * 10 from mul_comm _ _,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hBpos]
      exact_mod_cast Real.rpow_natCast (B:ℝ) 10
    rw [Real.rpow_neg (by norm_num), h, one_div]
  unfold ratioBound
  rw [hpow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hnum : 1 + (B:ℝ) * Real.log 2 ≤ 27 * B := by nlinarith
  have e : 27 / (B:ℝ) ^ 9 = (27 * B) / (B:ℝ) ^ 10 := by
    field_simp
  rw [e, one_div, inv_mul_eq_div]
  gcongr

theorem ratio_segment_count (Cl K : ℝ) (hCl : 0 ≤ Cl) (hK : 0 ≤ K) (B : ℕ) (hB : 1 ≤ B) :
    (Cl * K * B) * ratioBound B (10 * Real.logb 2 B) ≤ 27 * Cl * K / (B:ℝ) ^ 7 := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0:ℝ) < B := by linarith
  have hr := ratioBound_tenLog_le B hB
  have hnn : 0 ≤ Cl * K * B := by positivity
  have h7 : (0:ℝ) < (B:ℝ) ^ 7 := by positivity
  calc (Cl * K * B) * ratioBound B (10 * Real.logb 2 B)
      ≤ (Cl * K * B) * (27 / (B:ℝ) ^ 9) := mul_le_mul_of_nonneg_left hr hnn
    _ = 27 * Cl * K / (B:ℝ) ^ 8 := by field_simp
    _ ≤ 27 * Cl * K / (B:ℝ) ^ 7 := by
        apply div_le_div_of_nonneg_left (by positivity) h7
        exact pow_le_pow_right₀ hB1 (by norm_num)

theorem tenLog_nonneg (B : ℕ) (hB : 1 ≤ B) : 0 ≤ 10 * Real.logb 2 B := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have := Real.logb_nonneg (b := 2) (by norm_num) hB1
  positivity

end Halving.Likelihood

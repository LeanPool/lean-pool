/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Charges
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Large subdivision thresholds for the short gaps and the cost of long gaps. -/

public section

namespace FPPCurvature

open Filter

private theorem runs_log_rpow_decay {A ρ C η : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A * C * x ^ (-ρ) ≤ η := by
  have he := (isLittleO_log_rpow_rpow_atTop A hρ).bound (div_pos hη hC)
  filter_upwards [he, Real.tendsto_log_atTop.eventually_ge_atTop (0 : ℝ), eventually_gt_atTop (0 :
    ℝ)]
    with x hx hlog hpos
  have hpow : 0 < x ^ ρ := Real.rpow_pos_of_pos hpos ρ
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _), abs_of_pos hpow] at hx
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
  apply (div_le_iff₀ hpow).2
  calc
    _ ≤ (η / C * x ^ ρ) * C := mul_le_mul_of_nonneg_right hx hC.le
    _ = _ := by field_simp

theorem runs_numeric_threshold {A A₂ ρ C C' D η M : ℝ} (hρ : 0 < ρ)
    (hC : 0 < C) (hC' : 0 < C') (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, 16 ≤ K ∧
      8 * Real.log K ^ A₂ * (C * (K : ℝ) ^ (-ρ)) ≤ η ∧
      Real.log K ^ A * (C' * (K : ℝ) ^ (-(1 / 40 : ℝ))) ≤ η ∧
      D * (K : ℝ) ^ (-(1 / 4 : ℝ)) ≤ η ∧ M < (K : ℝ) ^ (1 / 4 : ℝ) / 2 := by
  have h₁ := runs_log_rpow_decay (A := A₂) hρ (by positivity : 0 < 8 * C) hη
  have h₂ := runs_log_rpow_decay (A := A) (by norm_num : (0 : ℝ) < 1 / 40) hC' hη
  have h₃ : Tendsto (fun x : ℝ => D * x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 :
      ℝ) < 1 / 4))
  have h₄ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_gt_atTop (2 * M)
  have he : ∀ᶠ x : ℝ in atTop, 16 ≤ x ∧
      8 * Real.log x ^ A₂ * (C * x ^ (-ρ)) ≤ η ∧
      Real.log x ^ A * (C' * x ^ (-(1 / 40 : ℝ))) ≤ η ∧
      D * x ^ (-(1 / 4 : ℝ)) ≤ η ∧ M < x ^ (1 / 4 : ℝ) / 2 := by
    filter_upwards [eventually_ge_atTop (16 : ℝ), h₁, h₂, h₃.eventually (eventually_lt_nhds hη), h₄]
      with x hx hxl hxl' hxd hxm
    exact ⟨hx, by linarith only [hxl], by linarith only [hxl'], hxd.le, by linarith only [hxm]⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually he)
  exact ⟨K₀, fun K hK => ⟨by exact_mod_cast (hK₀ K hK).1, (hK₀ K hK).2⟩⟩

namespace TubeSetup

variable (T : TubeSetup)

theorem runs_scales_of_ratios {η M : ℝ}
    (hK : 16 ≤ T.K) (hα : 1 / 2 ≤ T.α)
    (hQ : 0 < T.channelQ) (hs : 0 < T.shortRatio)
    (hqpos : ∀ n : ℕ, 1 ≤ n → n ≤ T.K → 0 < T.Qm n)
    (hqsqrt : ∀ n : ℕ, 1 ≤ n → n ≤ T.K → T.gapScale n ≤ Real.sqrt n * T.shortRatio)
    (hqshort : ∀ n : ℕ, 1 ≤ n → n ≤ T.K → T.shortSpan n → T.PK * T.gapScale n ≤ η)
    (hqlower : Real.sqrt (T.α * T.K) ≤ T.K * T.shortRatio)
    (hP : 1 ≤ T.PK) (hPB : T.PK ≤ T.B₁) (hB : 20 * T.B₁ ≤ T.B₂)
    (hloss : 8 * T.B₂ * T.shortRatio ≤ η)
    (htime : T.D * (T.K : ℝ) ^ (-(1 / 4 : ℝ)) ≤ η)
    (hD : 0 ≤ T.D) (hM : M < (T.K : ℝ) ^ (1 / 4 : ℝ) / 2) :
    T.RunScales η M := by
  let k : ℝ := T.K
  have hk : 16 ≤ k := by dsimp only [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith only [hk]
  have hk1 : 1 ≤ k := by linarith only [hk]
  have hB1 : 1 ≤ T.B₁ := hP.trans hPB
  have hsqrt : k ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt (T.α * k) := by
    rw [← Real.sqrt_eq_rpow]
    have h₁ := Real.sq_sqrt hk0.le
    have h₂ := Real.sq_sqrt (mul_nonneg (show 0 ≤ T.α by linarith only [hα]) hk0.le)
    have h₃ : k ≤ 4 * (T.α * k) := by nlinarith only [mul_le_mul_of_nonneg_right hα hk0.le, hk0]
    nlinarith only [h₁, h₂, h₃, Real.sqrt_nonneg k, Real.sqrt_nonneg (T.α * k)]
  have hsR : k ^ (-(1 / 2 : ℝ)) / 2 ≤ T.shortRatio := by
    apply le_of_mul_le_mul_right _ hk0
    have he : (k ^ (-(1 / 2 : ℝ)) / 2) * k = k ^ (1 / 2 : ℝ) / 2 := by
      conv_lhs => rhs; rw [← Real.rpow_one k]
      rw [div_mul_eq_mul_div, ← Real.rpow_add hk0]
      norm_num
    rw [he]
    exact hsqrt.trans (by simpa only [mul_comm T.shortRatio k] using (show √(T.α * k) ≤
      k * T.shortRatio from hqlower))
  have hlong {n : ℕ} (hn : ¬ T.shortSpan n) :
      k ^ (1 / 4 : ℝ) / 2 ≤ (n : ℝ) * T.shortRatio := by
    have h' : k ^ (3 / 4 : ℝ) ≤ n := le_of_not_gt hn
    calc
      _ = k ^ (3 / 4 : ℝ) * (k ^ (-(1 / 2 : ℝ)) / 2) := by
        rw [← mul_div_assoc, ← Real.rpow_add hk0]; norm_num
      _ ≤ n * T.shortRatio := mul_le_mul h' hsR (by positivity) (Nat.cast_nonneg _)
  have hstep : T.missedCharge ≤ η := by
    have hh := mul_le_mul_of_nonneg_right hB hs.le
    have hnon := mul_nonneg (zero_le_one.trans hB1) hs.le
    unfold missedCharge
    linarith only [hh, hnon, hloss]
  refine ⟨hQ, hs, hqpos, hqsqrt, hP, hPB, hloss, hstep, hqshort, ?_, ?_, ?_⟩
  · intro n hn
    have hx : (n : ℝ) / k ≤ k ^ (-(1 / 4 : ℝ)) := by
      apply (div_le_iff₀ hk0).2
      conv_rhs => rhs; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk0]
      norm_num
      exact le_of_lt hn
    exact (mul_le_mul_of_nonneg_left hx hD).trans htime
  · intro n hn hnK hspan
    have hnr : (4 : ℝ) ≤ n := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hk
        (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have h₁ : (4 : ℝ) ≤ (16 : ℝ) ^ (3 / 4 : ℝ) := by
        have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
          (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
        rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          at h₂
        norm_num at h₂ ⊢
      exact h₁.trans (h.trans (le_of_not_gt hspan))
    have hsn : Real.sqrt n ≤ n := by
      conv_rhs => rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
      exact Real.sqrt_le_sqrt (by
        rw [pow_two]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hnr]))
    have hsmall : T.PK * T.gapScale n ≤ T.B₁ * ((n : ℝ) * T.shortRatio) :=
      (mul_le_mul_of_nonneg_left (hqsqrt n hn hnK) (zero_le_one.trans hP)).trans
        (mul_le_mul hPB (mul_le_mul_of_nonneg_right hsn hs.le) (mul_nonneg (Real.sqrt_nonneg _)
          hs.le)
          (zero_le_one.trans hB1))
    have hkey := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ 4 * (n - 2) - n by linarith only [hnr])
      (mul_nonneg (zero_le_one.trans hB1) hs.le)
    have hb := mul_le_mul_of_nonneg_right hB1 (mul_nonneg (Nat.cast_nonneg n) hs.le)
    unfold missedCharge
    linarith only [hM, hlong hspan, hkey, hsmall, hb]
  · have hnot : ¬ T.shortSpan T.K := not_lt_of_ge (by
      change k ^ (3 / 4 : ℝ) ≤ k
      conv_rhs => rw [← Real.rpow_one k]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num))
    have hsk : Real.sqrt k ≤ k := by
      conv_rhs => rw [← Real.sqrt_sq hk0.le]
      exact Real.sqrt_le_sqrt (by rw [pow_two]; exact le_mul_of_one_le_right hk0.le hk1)
    have hsmall : T.PK * T.gapScale T.K ≤ T.B₁ * (k * T.shortRatio) :=
      (mul_le_mul_of_nonneg_left (hqsqrt _ (by omega) le_rfl) (zero_le_one.trans hP)).trans
        (mul_le_mul hPB (mul_le_mul_of_nonneg_right hsk hs.le) (mul_nonneg (Real.sqrt_nonneg _)
          hs.le)
          (zero_le_one.trans hB1))
    have hb := mul_le_mul_of_nonneg_right hB1 (mul_nonneg hk0.le hs.le)
    have hc : 0 ≤ T.B₁ * (k * T.shortRatio) := mul_nonneg (zero_le_one.trans hB1) (mul_nonneg
      hk0.le hs.le)
    change M < T.missedCharge * k - 2 * T.PK * T.gapScale T.K
    unfold missedCharge
    nlinarith only [hM, hlong hnot, hsmall, hb, hc]

end TubeSetup
end FPPCurvature

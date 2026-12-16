/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scale inequalities for choosing the large channel subdivision parameter. -/

public section

namespace FPPCurvature

open Filter

theorem tubes_scale_threshold {C ρ D D₁ δ A : ℝ} (_hC : 0 < C) (hρ : 0 < ρ)
    (hD : 0 ≤ D) (hD₁ : 0 ≤ D₁) (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, 0 < K ∧ 1 ≤ Real.log K ^ A ∧ D ≤ Real.sqrt ((K : ℝ) / 2) ∧
      (max (Real.log K ^ A) D₁ + D + 1 / 2) * (C * (K : ℝ) ^ (-ρ)) ^ 2 ≤ δ / 10 := by
  let M := 2 + D + D₁
  have hlim : Tendsto (fun x : ℝ => M * C ^ 2 * x ^ (-ρ)) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hρ)
  have he₁ := hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < δ / 10 by positivity))
  have he₂ := (isLittleO_log_rpow_rpow_atTop A hρ).bound (show (0 : ℝ) < 1 by norm_num)
  have he₃ := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have he : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 1 ≤ Real.log x ^ A ∧ D ≤ Real.sqrt (x / 2) ∧
      (max (Real.log x ^ A) D₁ + D + 1 / 2) * (C * x ^ (-ρ)) ^ 2 ≤ δ / 10 := by
    filter_upwards [he₁, he₂, he₃, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * D ^ 2)]
      with x hx hlog hlog' hxx hxD
    have xpos : 0 < x := zero_lt_one.trans_le hxx
    have hp : 1 ≤ x ^ ρ := Real.one_le_rpow hxx hρ.le
    have hloglo : 1 ≤ Real.log x ^ A := Real.one_le_rpow hlog' (zero_le_one.trans hA)
    have hloghi : Real.log x ^ A ≤ x ^ ρ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg xpos.le ρ),
        abs_of_nonneg (zero_le_one.trans hloglo), one_mul] using hlog
    refine ⟨xpos, hloglo, ?_, ?_⟩
    · rw [← Real.sqrt_sq hD]
      exact Real.sqrt_le_sqrt (by linarith only [hxD])
    have hm : max (Real.log x ^ A) D₁ + D + 1 / 2 ≤ M * x ^ ρ := by
      have ha : max (Real.log x ^ A) D₁ ≤ x ^ ρ + D₁ :=
        max_le (hloghi.trans (le_add_of_nonneg_right hD₁)) (le_add_of_nonneg_left
          (zero_le_one.trans hp))
      have hb := mul_le_mul_of_nonneg_left hp (show 0 ≤ D + D₁ + 1 by linarith only [hD, hD₁])
      dsimp only [M]
      nlinarith only [ha, hb, hp]
    refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans ?_
    have hpow : x ^ ρ ≠ 0 := (Real.rpow_pos_of_pos xpos ρ).ne'
    rw [Real.rpow_neg xpos.le]
    have heq : M * x ^ ρ * (C * (x ^ ρ)⁻¹) ^ 2 = M * C ^ 2 * (x ^ ρ)⁻¹ := by
      field_simp
    rw [heq]
    change M * C ^ 2 * x ^ (-ρ) < δ / 10 at hx
    rw [Real.rpow_neg xpos.le] at hx
    exact hx.le
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually he)
  exact ⟨K₀, fun K hK => ⟨Nat.cast_pos.mp (hK₀ K hK).1, (hK₀ K hK).2⟩⟩

theorem tubes_width_bounds {K α Q Qs C ρ D D₁ δ PK : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hQ : 0 < Q) (hQs : 0 < Qs)
    (hR : Qs / Q ≤ C * K ^ (-ρ)) (hR' : Real.sqrt (α * K) ≤ K * Qs / Q)
    (hD : 0 ≤ D) (hδ : δ ≤ 1) (hPK : 1 ≤ PK)
    (hsmall : (max PK D₁ + D + 1 / 2) * (C * K ^ (-ρ)) ^ 2 ≤ δ / 10) :
    α * Q ^ 2 / K ≤ Qs ^ 2 ∧ Qs ^ 2 ≤ Q ^ 2 ∧
      (D₁ + D + 1 / 2) * Qs ^ 2 ≤ δ / 10 * Q ^ 2 ∧
      (PK + D + 1 / 2) * Qs ^ 2 ≤ δ / 10 * Q ^ 2 := by
  have hm : 1 ≤ max PK D₁ + D + 1 / 2 := by linarith only [hPK, hD, le_max_left PK D₁]
  have hw : Qs ^ 2 / Q ^ 2 ≤ (C * K ^ (-ρ)) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg hQs.le hQ.le) hR _
  have hQ₂ : 0 < Q ^ 2 := by positivity
  have h := (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hm)).trans hsmall
  rw [← mul_div_assoc, div_le_iff₀ hQ₂] at h
  have h₁ := mul_le_mul_of_nonneg_right hm (sq_nonneg Qs)
  have h₂ := mul_le_mul_of_nonneg_right (show δ / 10 ≤ 1 by linarith only [hδ]) hQ₂.le
  have hD₁' := mul_le_mul_of_nonneg_right (le_max_right PK D₁) (sq_nonneg Qs)
  have hPK' := mul_le_mul_of_nonneg_right (le_max_left PK D₁) (sq_nonneg Qs)
  refine ⟨?_, by linarith only [h, h₁, h₂], by nlinarith only [h, hD₁'], by nlinarith only [h,
    hPK']⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (α * K)) hR' 2
  rw [Real.sq_sqrt (mul_nonneg hα.le hK.le), div_pow, mul_pow, le_div_iff₀ hQ₂] at hsq
  apply (div_le_iff₀ hK).2
  apply le_of_mul_le_mul_right _ hK
  convert hsq using 1 <;> ring

end FPPCurvature

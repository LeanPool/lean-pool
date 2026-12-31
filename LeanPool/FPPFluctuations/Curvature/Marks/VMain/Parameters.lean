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

/-! The two strengths, the charges and their probability budgets (pl:4493–4501, AUD-P4e P2). -/

@[expose] public section

namespace FPPCurvature

open Filter

/-- The box charge for strength `H`, including the margin for the failure probability. -/
noncomputable def vmainCharge (C₂ c₃ C z H : ℝ) : ℝ :=
  H + (C₂ * H ^ 2 + 20 * z + max 0 (Real.log C)) / c₃ + 1

theorem vmain_charge_ge {C₂ c₃ C z H : ℝ} (h₂ : 0 ≤ C₂) (h₃ : 0 < c₃) (hz : 0 ≤ z) :
    H ≤ vmainCharge C₂ c₃ C z H := by
  have hh : 0 ≤ (C₂ * H ^ 2 + 20 * z + max 0 (Real.log C)) / c₃ :=
    div_nonneg (add_nonneg (add_nonneg (mul_nonneg h₂ (sq_nonneg _)) (by positivity))
      (le_max_left _ _)) h₃.le
  unfold vmainCharge
  linarith only [hh]

theorem vmain_charge_price {C₂ c₃ C H x : ℝ} (h₃ : 0 < c₃) (hC : 0 < C) (hH : 0 ≤ H)
    (hx : 0 < x) :
    Real.exp (C₂ * H ^ 2) * (C * Real.exp (-(c₃ * vmainCharge C₂ c₃ C (Real.log x) H))) ≤
      (x ^ (20 : ℕ))⁻¹ := by
  have hb : Real.log C + C₂ * H ^ 2 - c₃ * vmainCharge C₂ c₃ C (Real.log x) H ≤
      -(20 * Real.log x) := by
    unfold vmainCharge
    rw [mul_add, mul_add, mul_div_cancel₀ _ h₃.ne']
    linarith only [le_max_right 0 (Real.log C), mul_nonneg h₃.le hH, h₃.le]
  calc
    _ = Real.exp (Real.log C + C₂ * H ^ 2 - c₃ * vmainCharge C₂ c₃ C (Real.log x) H) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hC]
      ring
    _ ≤ Real.exp (-(20 * Real.log x)) := Real.exp_le_exp.mpr hb
    _ = _ := by
      rw [Real.exp_neg, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hx]

private theorem charge_le_mul_pow {C₂ c₃ C z H U a : ℝ} (h₂ : 0 ≤ C₂) (h₃ : 0 < c₃)
    (hz : 1 ≤ z) (ha : 1 ≤ a) (hU : 0 ≤ U) (hH : 0 ≤ H) (hHU : H ≤ U * z ^ a) :
    vmainCharge C₂ c₃ C z H ≤
      (U + (C₂ * U ^ 2 + 20 + max 0 (Real.log C)) / c₃ + 1) * z ^ (2 * a) := by
  let X := z ^ (2 * a)
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hax : a ≤ 2 * a := by linarith only [ha]
  have hX1 : 1 ≤ X := Real.one_le_rpow hz (by linarith only [ha])
  have hzX : z ≤ X := by
    rw [← Real.rpow_one z]
    exact Real.rpow_le_rpow_of_exponent_le hz (by linarith only [ha])
  have hUX : H ≤ U * X :=
    hHU.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz hax) hU)
  have hsq := pow_le_pow_left₀ hH hHU 2
  rw [mul_pow, ← Real.rpow_natCast (z ^ a) 2, ← Real.rpow_mul hz₀, mul_comm a] at hsq
  change H ^ 2 ≤ U ^ 2 * X at hsq
  have hnum : C₂ * H ^ 2 + 20 * z + max 0 (Real.log C) ≤
      (C₂ * U ^ 2 + 20 + max 0 (Real.log C)) * X := by
    rw [add_mul, add_mul, mul_assoc]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsq h₂)
      (mul_le_mul_of_nonneg_left hzX (by norm_num)))
      (le_mul_of_one_le_right (le_max_left _ _) hX1)
  unfold vmainCharge
  rw [add_mul, add_mul, one_mul, div_mul_eq_mul_div]
  exact add_le_add (add_le_add hUX (div_le_div_of_nonneg_right hnum h₃.le)) hX1

/-- The second charge grows as at most the fourth power of the logarithmic scale. -/
theorem vmain_charge_threshold {C₂ c₃ C Cs A : ℝ} (h₂ : 0 < C₂) (h₃ : 0 < c₃)
    (hCs : 1 ≤ Cs) (hA : 1 ≤ A) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      let z := Real.log K
      let H₁ := Cs * z ^ A
      let B₁ := vmainCharge C₂ c₃ C z H₁
      let B₂ := vmainCharge C₂ c₃ C z (20 * B₁)
      1 ≤ z ∧ 1 ≤ H₁ ∧ H₁ ≤ B₁ ∧ 20 * B₁ ≤ B₂ ∧ B₂ ≤ z ^ (4 * A + 2) := by
  let U := Cs + (C₂ * Cs ^ 2 + 20 + max 0 (Real.log C)) / c₃ + 1
  let V := 20 * U + (C₂ * (20 * U) ^ 2 + 20 + max 0 (Real.log C)) / c₃ + 1
  have hCs₀ : 0 ≤ Cs := zero_le_one.trans hCs
  have hU₀ : 0 ≤ U := by dsimp only [U]; positivity
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 V))
  refine ⟨K₀, ?_⟩
  intro K hK
  let z := Real.log K
  let H₁ := Cs * z ^ A
  let B₁ := vmainCharge C₂ c₃ C z H₁
  let B₂ := vmainCharge C₂ c₃ C z (20 * B₁)
  have hh := hK₀ K hK
  change max 1 V ≤ z at hh
  have hz : 1 ≤ z := (le_max_left _ _).trans hh
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hH₁ : 1 ≤ H₁ := one_le_mul_of_one_le_of_one_le hCs
    (Real.one_le_rpow hz (zero_le_one.trans hA))
  have hb₁ : H₁ ≤ B₁ := vmain_charge_ge h₂.le h₃ hz₀
  have hb₁₀ := zero_le_one.trans (hH₁.trans hb₁)
  have hb₂ : 20 * B₁ ≤ B₂ := vmain_charge_ge h₂.le h₃ hz₀
  have hUB : B₁ ≤ U * z ^ (2 * A) :=
    charge_le_mul_pow h₂.le h₃ hz hA hCs₀ (zero_le_one.trans hH₁) le_rfl
  have hVB : B₂ ≤ V * z ^ (2 * (2 * A)) :=
    charge_le_mul_pow h₂.le h₃ hz (by linarith only [hA]) (by positivity)
      (mul_nonneg (by norm_num) hb₁₀) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUB (by
        norm_num))
  refine ⟨hz, hH₁, hb₁, hb₂, hVB.trans ?_⟩
  rw [show 2 * (2 * A) = 4 * A by ring, Real.rpow_add (zero_lt_one.trans_le hz)]
  rw [mul_comm (z ^ (4 * A))]
  exact mul_le_mul_of_nonneg_right
    (((le_max_right 1 V).trans hh).trans (by
      rw [Real.rpow_two]
      nlinarith only [hz, mul_nonneg hz₀ (sub_nonneg.mpr hz)]))
    (Real.rpow_nonneg hz₀ _)

/-- The polynomial candidate count is absorbed by the fixed inverse-power price. -/
theorem vmain_budget_threshold {m J : ℕ} {η : ℝ} (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → 1 ≤ K →
      2 * (m : ℝ) * (2 * K * (2 * J * K + 1)) * ((K : ℝ) ^ (20 : ℕ))⁻¹ ≤ η / 2 := by
  let c : ℝ := 2 * m * (4 * J + 2)
  have ht : Tendsto (fun x : ℝ => c * x ^ (-(18 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 :
      ℝ) < 18))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (ht.eventually (eventually_lt_nhds (show 0 < η / 2 by positivity))))
  refine ⟨N, fun K hK hK1 => ?_⟩
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hge : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hcard : (2 * K * (2 * J * K + 1) : ℝ) ≤ (4 * J + 2) * (K : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr hge)]
  calc
    _ ≤ (2 * (m : ℝ) * ((4 * J + 2) * (K : ℝ) ^ 2)) * ((K : ℝ) ^ (20 : ℕ))⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
    _ = c * (K : ℝ) ^ (-(18 : ℝ)) := by
      rw [Real.rpow_neg hpos.le, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [c]
      field_simp [hpos.ne']
    _ ≤ η / 2 := (hN K hK).le

end FPPCurvature

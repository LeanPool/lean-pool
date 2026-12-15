/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Recurrence

/-! Choice of the last tested cut and backward iteration with a bound on the parent displacement. -/

public section

open Filter

namespace FPPCurvature

/-- Starting at a spacing `l` no greater than the target `s`, the first doubled spacing
above `s` is at most `2s`. -/
theorem center_exists_dyadic_terminal {l s : ℝ} (hl : 0 < l) (hls : l ≤ s) :
    ∃ M : ℕ, s ≤ l * 2 ^ M ∧ l * 2 ^ M ≤ 2 * s := by
  have hex : ∃ m : ℕ, s ≤ l * 2 ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (s / l) (by norm_num : (1 : ℝ) < 2)
    exact ⟨m, (div_le_iff₀ hl).mp hm.le |>.trans_eq (mul_comm ..)⟩
  let M := Nat.find hex
  refine ⟨M, Nat.find_spec hex, ?_⟩
  cases hM : M with
  | zero =>
    rw [pow_zero, mul_one]
    linarith only [hls, hl]
  | succ m =>
    have h := lt_of_not_ge (Nat.find_min hex (show m < Nat.find hex by
      change m < M
      omega))
    rw [pow_succ]
    linarith only [h]

/-- If the terminal scale is at least `r n^υ`, then the terminal polylogarithm times
the geometric contraction is bounded by one for sufficiently large `n`. -/
theorem center_dyadic_terminal_decay {ρ υ a : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hυ : 0 < υ) (ha : 0 < a) (A : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ M : ℕ, n ^ υ ≤ a * (2 : ℝ) ^ M →
      ρ ^ M * Real.log n ^ A ≤ 1 := by
  let δ := -Real.log ρ / Real.log 2
  have hδ : 0 < δ := div_pos (neg_pos.mpr (Real.log_neg hρ hρ')) (Real.log_pos (by norm_num))
  have hbase : (2 : ℝ) ^ (-δ) = ρ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log 2 * -δ = Real.log ρ := by
      dsimp [δ]
      field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num : (2 : ℝ) ≠ 1)]
    rw [he, Real.exp_log hρ]
  have hsmall := (isLittleO_log_rpow_rpow_atTop A (mul_pos hυ hδ)).bound
    (inv_pos.mpr (Real.rpow_pos_of_pos ha δ))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with n hn hn₁ M hM
  have hn₀ := zero_lt_one.trans_le hn₁
  have hlog := Real.log_nonneg hn₁
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] at hn
  have hρM : ρ ^ M = ((2 : ℝ) ^ M) ^ (-δ) := by
    rw [← hbase, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hbound := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < n ^ υ / a)
    ((div_le_iff₀ ha).mpr (hM.trans_eq (mul_comm ..))) (neg_nonpos.mpr hδ.le)
  rw [Real.div_rpow (by positivity : 0 ≤ n ^ υ) ha.le,
    ← Real.rpow_mul hn₀.le, mul_neg, Real.rpow_neg hn₀.le, Real.rpow_neg ha.le] at hbound
  calc
    _ ≤ ((n ^ (υ * δ))⁻¹ / (a ^ δ)⁻¹) * ((a ^ δ)⁻¹ * n ^ (υ * δ)) :=
      mul_le_mul (hρM ▸ hbound) hn (Real.rpow_nonneg hlog _) (by positivity)
    _ = _ := by
      field_simp [(Real.rpow_pos_of_pos ha δ).ne', (Real.rpow_pos_of_pos hn₀ (υ * δ)).ne']

/-- Descend from the terminal scale, using a local comparison that requires only a controlled
parent displacement. The same geometric estimate supplies that control at each step. -/
theorem center_iterate_controlled (A p ρ₂ ρ₃ b : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hρ₂ : 0 ≤ ρ₂) (hρ : ρ₂ < ρ₃) (hb : 1 ≤ b) (hcontract : ρ₃ * b ^ 2 < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ → ℝ) (M : ℕ) (a T : ℝ), 1 ≤ a → 0 ≤ T →
      (∀ j ≤ M, 0 ≤ X j) → X M ≤ T →
      (∀ j < M, X (j + 1) ≤ T + C * (a * b ^ M) ^ 2 →
        X j ≤ ρ₂ * X (j + 1) + A * (a * b ^ j) *
          (1 + Real.log (2 + X j + X (j + 1))) ^ p) →
      ∀ j ≤ M, X j ≤ ρ₃ ^ (M - j) * X M + C * (a * b ^ j) ^ 2 := by
  have hρ₃ : 0 < ρ₃ := hρ₂.trans_lt hρ
  have hρ₃' : ρ₃ ≤ 1 := ((le_mul_of_one_le_right hρ₃.le (one_le_pow₀ hb)).trans_lt hcontract).le
  let δ := (ρ₃ - ρ₂) / (2 * (1 + ρ₃))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hρ) (by positivity)
  have he : δ * (1 + ρ₃) = (ρ₃ - ρ₂) / 2 := by dsimp [δ]; field_simp
  have he' : δ + δ * ρ₃ = (ρ₃ - ρ₂) / 2 := by simpa only [mul_add, mul_one] using he
  have hδ₁ : 0 < 1 - δ := by linarith only [he', hρ₂, hρ₃', mul_nonneg hδ.le hρ₃.le]
  have hρδ : ρ₂ + δ ≤ (1 - δ) * ρ₃ := by linarith only [he', hρ]
  obtain ⟨E, hE, hlog⟩ := center_absorb_log_error A p δ hA hp hδ
  let C := (E / (1 - δ)) / (1 - ρ₃ * b ^ 2)
  have hC : 0 < C := div_pos (div_pos hE hδ₁) (sub_pos.mpr hcontract)
  have hCE : C * (1 - ρ₃ * b ^ 2) = E / (1 - δ) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hcontract.ne')
  refine ⟨C, hC, ?_⟩
  intro X M a T ha _hT hX hXM hstep j hj
  let d := M - j
  have hd : j + d = M := Nat.add_sub_of_le hj
  clear_value d
  clear hj
  induction d generalizing j with
  | zero =>
    have h : j = M := by omega
    subst j
    rw [Nat.sub_self, pow_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ d ih =>
    have hj : j < M := by omega
    have hj' : j + 1 ≤ M := by omega
    have hnext := ih (j + 1) (by omega)
    have hbox : X (j + 1) ≤ T + C * (a * b ^ M) ^ 2 := by
      apply hnext.trans
      exact add_le_add
        ((mul_le_of_le_one_left (hX M le_rfl) (pow_le_one₀ hρ₃.le hρ₃')).trans hXM)
        (by gcongr)
    have hab : 1 ≤ a * b ^ j := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hb)
    have hstep' := (hstep j hj hbox).trans (add_le_add_right
      (hlog (a * b ^ j) (X j) (X (j + 1)) hab (hX j hj.le) (hX (j + 1) hj')) _)
    have hlocal : X j ≤ ρ₃ * X (j + 1) + (E / (1 - δ)) * (a * b ^ j) ^ 2 := by
      apply le_of_mul_le_mul_right _ hδ₁
      rw [add_mul, mul_right_comm (E / (1 - δ)), div_mul_cancel₀ _ hδ₁.ne']
      linarith only [hstep', mul_le_mul_of_nonneg_right hρδ (hX (j + 1) hj')]
    apply hlocal.trans
    have hpows : M - j = (M - (j + 1)) + 1 := by omega
    rw [hpows, pow_succ ρ₃]
    refine (add_le_add (mul_le_mul_of_nonneg_left hnext hρ₃.le) le_rfl).trans_eq ?_
    rw [pow_succ b, ← hCE]
    ring

end FPPCurvature

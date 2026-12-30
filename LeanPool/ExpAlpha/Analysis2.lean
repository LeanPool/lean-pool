/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Analysis1

/-!
# Exponentially bounded functions of H, and the factorial lower bound.
-/

@[expose] public section

namespace ExpAlpha

/-- `F` is nonnegative and bounded by `C^H` for `H ≥ 1` -/
def EB (F : ℕ → ℝ) : Prop :=
  (∀ H, 0 ≤ F H) ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ H, 1 ≤ H → F H ≤ C ^ H

theorem le_pow_self' (a : ℝ) (ha : 1 ≤ a) (H : ℕ) (hH : 1 ≤ H) : a ≤ a ^ H := by
  have h := pow_le_pow_right₀ ha hH
  rwa [pow_one] at h

theorem rpow_nat_comm (x : ℝ) (hx : 0 ≤ x) (κ : ℝ) (H : ℕ) : (x ^ H) ^ κ = (x ^ κ) ^ H := by
  rw [← Real.rpow_natCast x H, ← Real.rpow_mul hx, ← Real.rpow_natCast (x ^ κ) H,
    ← Real.rpow_mul hx, mul_comm]

theorem EB.const (c : ℝ) (hc : 0 ≤ c) : EB (fun _ => c) :=
  ⟨fun _ => hc, max 1 c, le_max_left _ _, fun H hH =>
    (le_max_right 1 c).trans (le_pow_self' _ (le_max_left _ _) H hH)⟩

theorem EB.mul {F G : ℕ → ℝ} (hF : EB F) (hG : EB G) : EB (fun H => F H * G H) := by
  obtain ⟨C1, h1, hb1⟩ := hF.2
  obtain ⟨C2, h2, hb2⟩ := hG.2
  refine ⟨fun H => mul_nonneg (hF.1 H) (hG.1 H), C1 * C2,
    one_le_mul_of_one_le_of_one_le h1 h2, ?_⟩
  intro H hH
  rw [mul_pow]
  exact mul_le_mul (hb1 H hH) (hb2 H hH) (hG.1 H) (pow_nonneg (by linarith) H)

theorem EB.mono {F G : ℕ → ℝ} (hG : EB G) (h0 : ∀ H, 0 ≤ F H)
    (h : ∀ H, 1 ≤ H → F H ≤ G H) : EB F := by
  obtain ⟨C, hC, hb⟩ := hG.2
  exact ⟨h0, C, hC, fun H hH => (h H hH).trans (hb H hH)⟩

theorem EB.succ : EB (fun H => (H : ℝ) + 1) :=
  ⟨fun H => by positivity, 2, by norm_num, fun H _ => succ_le_two_pow H⟩

theorem EB.natCast_mul_succ (d : ℕ) : EB (fun H => ((d * (H + 1) : ℕ) : ℝ)) :=
  EB.mono (EB.mul (EB.const (d : ℝ) (Nat.cast_nonneg d)) EB.succ) (fun H => Nat.cast_nonneg _)
    (fun H _ => le_of_eq (by push_cast; ring))

theorem EB.pow_self (X : ℝ) (hX : 1 ≤ X) : EB (fun H => X ^ H) :=
  ⟨fun H => pow_nonneg (by linarith) _, X, hX, fun H _ => le_refl _⟩

theorem EB.pow_T (X : ℝ) (hX : 1 ≤ X) (t : ℝ) (T : ℕ → ℕ)
    (hT : ∀ H, 1 ≤ H → (T H : ℝ) ≤ t * H) : EB (fun H => X ^ (T H)) :=
  ⟨fun H => pow_nonneg (by linarith) _, max 1 (X ^ t), le_max_left _ _, fun H hH =>
    (pow_le_const_pow X hX t (T H) H (hT H hH)).trans
      (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) (le_max_right _ _) H)⟩

theorem EB.exp_T (T : ℕ → ℕ) (t : ℝ) (hT : ∀ H, 1 ≤ H → (T H : ℝ) ≤ t * H) :
    EB (fun H => Real.exp (T H)) := by
  have h := EB.pow_T (Real.exp 1) (by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith) t T hT
  refine EB.mono h (fun H => (Real.exp_pos _).le) (fun H _ => le_of_eq ?_)
  rw [← Real.exp_natCast_mul, mul_one]

theorem EB.rpow {F : ℕ → ℝ} (hF : EB F) (hF1 : ∀ H, 1 ≤ H → 1 ≤ F H) (κ : ℝ) (hκ : 0 ≤ κ)
    (k : ℕ → ℝ) (hk : ∀ H, 1 ≤ H → k H ≤ κ) : EB (fun H => (F H) ^ (k H)) := by
  obtain ⟨C, hC, hb⟩ := hF.2
  refine ⟨fun H => Real.rpow_nonneg (hF.1 H) _, C ^ κ, Real.one_le_rpow hC hκ, ?_⟩
  intro H hH
  have h1 : (F H) ^ (k H) ≤ (F H) ^ κ :=
    Real.rpow_le_rpow_of_exponent_le (hF1 H hH) (hk H hH)
  have h2 : (F H) ^ κ ≤ (C ^ H) ^ κ := Real.rpow_le_rpow (hF.1 H) (hb H hH) hκ
  rw [rpow_nat_comm C (by linarith) κ H] at h2
  exact h1.trans h2

/-- `1/J! ≤ e^J (H^H)^(-ν)` when `J ≥ ν H`, `ν ≥ 1`, `H ≥ 1` -/
theorem inv_factorial_le (J : ℕ) (ν : ℝ) (H : ℕ) (hν : 1 ≤ ν) (hH : 1 ≤ H)
    (hJ : ν * (H : ℝ) ≤ (J : ℝ)) :
    1 / (J.factorial : ℝ) ≤ Real.exp J * (((H : ℝ) ^ H) ^ ν)⁻¹ := by
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := by linarith
  have hνH : (H : ℝ) ≤ ν * (H : ℝ) := le_mul_of_one_le_left hH0 hν
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by linarith
  have hexp0 : 0 ≤ ν * (H : ℝ) := mul_nonneg (by linarith) hH0
  have e1 : ((H : ℝ) ^ H) ^ ν = (H : ℝ) ^ (ν * (H : ℝ)) := by
    rw [← Real.rpow_natCast (H : ℝ) H, ← Real.rpow_mul hH0, mul_comm]
  have s1 : (H : ℝ) ^ (ν * (H : ℝ)) ≤ (J : ℝ) ^ (ν * (H : ℝ)) :=
    Real.rpow_le_rpow hH0 (hνH.trans hJ) hexp0
  have s2 : (J : ℝ) ^ (ν * (H : ℝ)) ≤ (J : ℝ) ^ ((J : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hJ1 hJ
  rw [Real.rpow_natCast] at s2
  have key : ((H : ℝ) ^ H) ^ ν ≤ Real.exp J * (J.factorial : ℝ) := by
    rw [e1]
    exact (s1.trans s2).trans (pow_self_le_exp_mul_factorial J)
  have hL : 0 < ((H : ℝ) ^ H) ^ ν := Real.rpow_pos_of_pos (pow_pos (by linarith) H) _
  have hf : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
  have hf0 : (J.factorial : ℝ) ≠ 0 := hf.ne'
  have h3 : (((H : ℝ) ^ H) ^ ν * (((H : ℝ) ^ H) ^ ν)⁻¹) / (J.factorial : ℝ)
      ≤ (Real.exp J * (J.factorial : ℝ) * (((H : ℝ) ^ H) ^ ν)⁻¹) / (J.factorial : ℝ) :=
    div_le_div₀ (mul_nonneg (mul_nonneg (Real.exp_pos _).le hf.le) (inv_nonneg.mpr hL.le))
      (mul_le_mul_of_nonneg_right key (inv_nonneg.mpr hL.le)) hf le_rfl
  rw [mul_inv_cancel₀ hL.ne'] at h3
  have e2 : Real.exp J * (J.factorial : ℝ) * (((H : ℝ) ^ H) ^ ν)⁻¹ / (J.factorial : ℝ)
      = Real.exp J * (((H : ℝ) ^ H) ^ ν)⁻¹ := by
    rw [mul_assoc, mul_comm (J.factorial : ℝ), ← mul_assoc, mul_div_assoc, div_self hf0, mul_one]
  rw [e2] at h3
  exact h3

end ExpAlpha

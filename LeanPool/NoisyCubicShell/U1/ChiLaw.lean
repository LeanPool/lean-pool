/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ChiWords

/-! # Chi Law -/

@[expose] public section
namespace U1.Chi
open Finset
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
noncomputable section
/-- Mass of a shell word at fixed heat, averaged over the ground character. -/
def shell (d : ℝ) (L : I → AddChar G ℝ) (h : I → Bool) :=
  amp d L h (0 : AddChar G ℝ)
/-- Atom order: detector word, then physical target bit (false has sign +1). -/
def target (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (h : I → Bool) (z : Bool)
    (v : (I → Bool) × Bool) : ℝ :=
  (shell d L h v.1 + sign v.2 * sign z * amp d L h c v.1) / 2

omit [Fintype G] in
theorem char_sign_sq (c : AddChar G ℝ) (hc : c + c = 0) (g : G) : c g ^ 2 = 1 := by
  simpa [sq, AddChar.add_apply] using congrArg (fun k : AddChar G ℝ => k g) hc

theorem sign_sq (b : Bool) : (sign b) ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem amp_total (d : ℝ) (L : I → AddChar G ℝ) (h : I → Bool) (f : G → ℝ) :
    ∑ y, amp d L h f y = (∑ g, f g) / (Fintype.card G : ℝ) :=
  by
  unfold amp
  simp only [div_eq_mul_inv, ← sum_mul]
  congr 1
  rw [sum_comm]
  simp_rw [← mul_sum, kernel_sum, mul_one]

theorem shell_total (d : ℝ) (L : I → AddChar G ℝ) (h : I → Bool) : ∑ y, shell d L h y = 1 :=
  by
  unfold shell
  simp [amp_total, Fintype.card_ne_zero]

omit [DecidableEq I] in
theorem target_split (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (h : I → Bool) (z : Bool)
    (y : I → Bool) :
    target d L c h z (y, false) + target d L c h z (y, true) = shell d L h y := by
  cases z <;> simp [target, sign] <;> ring

theorem target_total (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (h : I → Bool)
    (z : Bool) : ∑ v, target d L c h z v = 1 :=
  by
  rw [Fintype.sum_prod_type]
  simpa only [Fintype.sum_bool, add_comm (target _ _ _ _ _ (_, true)), target_split] using
    shell_total d L h

omit [DecidableEq I] in
theorem target_is_haar_kernel (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (h : I → Bool)
    (z : Bool) (v : (I → Bool) × Bool) :
    target d L c h z v = amp d L h (fun g => (1 + sign v.2 * (sign z * c g)) / 2) v.1 :=
  by
  unfold target shell amp
  simp [div_eq_mul_inv, mul_sum, add_mul, mul_add, sum_add_distrib, mul_assoc, mul_left_comm,
    mul_comm]

omit [Fintype G] in
theorem target_conditional_indicator (b z : Bool) (c : AddChar G ℝ) (hc : c + c = 0) (g : G) :
    (1 + sign b * (sign z * c g)) / 2 = if sign b = sign z * c g then 1 else 0 :=
  by
  have cg := char_sign_sq c hc g
  have ca : c g = 1 ∨ c g = -1 :=
    by
    have : (c g - 1) * (c g + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with x | x <;> [left; right] <;> linarith
  rcases ca with a | a <;> cases z <;> cases b <;> norm_num [sign, a]

omit [DecidableEq I] in
theorem target_nonneg (d : ℝ) (hd : |d| ≤ 1) (L : I → AddChar G ℝ) (hL : ∀ i, L i + L i = 0)
    (c : AddChar G ℝ) (hc : c + c = 0) (h : I → Bool) (z : Bool) (v : (I → Bool) × Bool) :
    0 ≤ target d L c h z v := by
  rw [target_is_haar_kernel]; unfold amp
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg; intro g _
  apply mul_nonneg
  · dsimp only; rw [target_conditional_indicator _ _ _ hc]; split <;> norm_num
  · apply kernel_nonneg _ hd; intro i
    rw [mul_pow, sign_sq, char_sign_sq _ (hL i), one_mul]

omit [DecidableEq I] in
theorem shell_nonneg (d : ℝ) (hd : |d| ≤ 1) (L : I → AddChar G ℝ) (hL : ∀ i, L i + L i = 0)
    (h : I → Bool) (y : I → Bool) : 0 ≤ shell d L h y :=
  by
  rw [← target_split d L 0 h false y]
  exact
    add_nonneg (target_nonneg d hd L hL 0 (by simp) h false _)
      (target_nonneg d hd L hL 0 (by simp) h false _)

theorem target_fair (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (hc : c ≠ 0)
    (h : I → Bool) (z b : Bool) : ∑ y, target d L c h z (y, b) = 1 / 2 :=
  by
  simp only [target, div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum, shell_total,
    amp_total]
  rw [AddChar.sum_eq_ite]; simp [hc]
end
end U1.Chi

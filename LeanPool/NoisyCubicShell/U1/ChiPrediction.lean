/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ChiPearson
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

/-! # Chi Prediction -/

@[expose] public section
namespace U1.Chi
open Finset
variable {I G H Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
  [Fintype H] [Fintype Y]
noncomputable section

theorem conditional_signed_bound (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ)
    (hc : c + c = 0) (cn : c ≠ 0) (h : I → Bool) :
    ∑ y, |amp d L h c y| ≤ Real.sqrt (W L c (d ^ 2)) :=
  by
  apply Real.le_sqrt_of_sq_le
  have cs :=
    sq_sum_div_le_sum_sq_div univ (fun y => |amp d L h c y|) (g := fun _ => fair I)
      (fun _ _ => fair_pos)
  rw [fair_sum, div_one] at cs
  simp only [sq_abs] at cs
  have ev := character_energy d L h c hc
  rw [full_eq_W] at ev
  simp only [cn, ite_false, zero_add] at ev
  exact cs.trans_eq ev

/-- Hide heat rather than supplying it to the guessing rule. -/
def averaged (μ : H → ℝ) (p : H → Y → ℝ) (y : Y) :=
  ∑ τ, μ τ * p τ y

theorem average_signed_bound (μ : H → ℝ) (hm : Valid μ) (p n : H → Y → ℝ) (b : ℝ)
    (hb : ∀ τ, ∑ y, |p τ y - n τ y| ≤ b) :
    ∑ y, |averaged μ p y - averaged μ n y| ≤ b := by
  have pt (y : Y) : |averaged μ p y - averaged μ n y| ≤ ∑ τ, μ τ * |p τ y - n τ y| := by
    unfold averaged
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    simpa only [abs_mul, abs_of_nonneg (hm.1 _)] using
      abs_sum_le_sum_abs (fun τ => μ τ*(p τ y - n τ y)) univ
  calc
    _ ≤ ∑ y, ∑ τ, μ τ * |p τ y - n τ y| := sum_le_sum fun y _ => pt y
    _ = ∑ τ, μ τ * ∑ y, |p τ y - n τ y| := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ τ, μ τ*b := sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hb τ) (hm.1 τ)
    _ = b := by rw [← sum_mul,hm.2,one_mul]

omit [DecidableEq I] in
theorem target_signed_abs (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (h : I → Bool)
    (z : Bool) (y : I → Bool) :
    |target d L c h z (y, false) - target d L c h z (y, true)| = |amp d L h c y| :=
  by
  have e :
    target d L c h z (y, false) - target d L c h z (y, true) = sign z * amp d L h c y := by
    cases z <;> simp [target, sign] <;> ring
  rw [e, abs_mul]; cases z <;> simp [sign]

/-- MAP success of a rule using Y alone, not a rule that first observes the thermal pattern.
-/
theorem physical_bayes (μ : H → ℝ) (hm : Valid μ) (d : ℝ) (L : I → AddChar G ℝ)
    (c : AddChar G ℝ) (hc : c + c = 0) (cn : c ≠ 0) (h : H → I → Bool) (z : H → Bool) :
    let p := averaged μ (fun τ y => target d L c (h τ) (z τ) (y, false))
    let n := averaged μ (fun τ y => target d L c (h τ) (z τ) (y, true))
    success p n (mapRule p n) - 1 / 2 ≤ Real.sqrt (W L c (d ^ 2)) / 2 :=
  by
  dsimp only
  rw [signed_mass_advantage]
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply average_signed_bound _ hm
    intro τ
    simpa only [target_signed_abs] using conditional_signed_bound d L c hc cn (h τ)
  · simp only [averaged, ← sum_add_distrib, ← mul_add, target_split]
    rw [sum_comm]; simp only [← mul_sum, shell_total, mul_one, hm.2]
end
end U1.Chi

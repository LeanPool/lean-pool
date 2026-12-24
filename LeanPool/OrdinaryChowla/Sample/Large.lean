/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Ranges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two elementary asymptotic comparisons for all stages -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

/-- A fixed collection of inequalities from which all later uniform estimates
will follow. The scales may be chosen without using a rate of convergence for
the initial predictor. -/
structure Large (Q : ℕ) : Prop where
  hQ : 20000 ≤ Q
  hu : 100 ≤ u Q
  hw : 100 ≤ log (u Q)
  small : 1000000 * log (u Q) ^ 12 ≤ u Q
  tiny : 1000000 * u Q ^ 20 ≤ exp (u Q / 4)

theorem large : ∀ᶠ Q : ℕ in atTop, Large Q := by
  have he : Tendsto (fun Q => exp (u Q / 4)) atTop atTop :=
    tendsto_exp_atTop.comp (u_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [eventually_ge_atTop 20000, u_atTop.eventually_ge_atTop 100,
    log_u_atTop.eventually_ge_atTop 100,
    u_atTop.eventually ((Real.isLittleO_pow_log_id_atTop (n := 12)).bound
      (show (0 : ℝ) < 1 / 1000000 by norm_num)),
    he.eventually ((Real.isLittleO_pow_log_id_atTop (n := 20)).bound
      (show (0 : ℝ) < 1 / (1000000 * 4 ^ 20) by norm_num))] with Q hQ hu hw hs ht
  have hp : 0 < u Q := by linarith only [hu]
  refine ⟨hQ, hu, hw, ?_, ?_⟩
  · rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hp] at hs
    linarith only [hs, le_abs_self (log (u Q) ^ 12)]
  · rw [Real.norm_eq_abs, log_exp, id, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at ht
    linarith only [ht, le_abs_self ((u Q / 4) ^ 20)]

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem uq : 0 < u Q := by linarith only [a.hu]
theorem wq : 0 < log (u Q) := by linarith only [a.hw]
theorem u1 : 1 ≤ u Q := by linarith only [a.hu]
theorem w1 : 1 ≤ log (u Q) := by linarith only [a.hw]
theorem q2 : 2 ≤ Q := by have := a.hQ; omega
theorem q1 : 1 < (Q : ℝ) := by exact_mod_cast a.q2
theorem logQ : 0 < log Q := Real.log_pos a.q1
theorem exp_u : exp (u Q) = log Q := exp_log a.logQ
theorem exp_w : exp (log (u Q)) = u Q := exp_log a.uq

theorem small_pow {i : ℕ} (hi : i ≤ 12) :
    1000000 * log (u Q) ^ i ≤ u Q :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.w1 hi) (by norm_num)).trans a.small

theorem small₁ : 1000000 * log (u Q) ≤ u Q := by
  simpa only [pow_one] using a.small_pow (show 1 ≤ 12 by decide)

theorem tiny_pow {i : ℕ} (hi : i ≤ 20) :
    1000000 * u Q ^ i ≤ exp (u Q / 4) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.u1 hi) (by norm_num)).trans a.tiny

theorem tiny_log {i : ℕ} (hi : i ≤ 20) : 1000000 * u Q ^ i ≤ log Q := by
  rw [← a.exp_u]
  exact (a.tiny_pow hi).trans (exp_le_exp.mpr (by linarith only [a.hu]))

omit a in theorem mlo (Q : ℕ) : 100 * u Q ≤ m Q := Nat.le_ceil _
omit a in theorem hlo (Q : ℕ) : 100 * log (u Q) ≤ h Q := Nat.le_ceil _
omit a in theorem klo (Q : ℕ) : 5 * log (u Q) ≤ k Q := Nat.le_ceil _
theorem mhi : (m Q : ℝ) ≤ 101 * u Q := by
  unfold m
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) a.uq.le), a.hu]
theorem hhi : (h Q : ℝ) ≤ 101 * log (u Q) := by
  unfold h
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) a.wq.le), a.hw]
theorem khi : (k Q : ℝ) ≤ 6 * log (u Q) := by
  unfold k
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) a.wq.le), a.hw]

theorem m_pos : 1 ≤ m Q := by
  have t : (1 : ℝ) ≤ m Q := by linarith only [mlo Q, a.hu]
  exact_mod_cast t
theorem k_pos : 1 ≤ k Q := by
  have t : (1 : ℝ) ≤ k Q := by linarith only [klo Q, a.hw]
  exact_mod_cast t
theorem hm : h Q ≤ m Q := by
  have t : (h Q : ℝ) ≤ m Q := by linarith only [a.hhi, a.small₁, a.hw, mlo Q]
  exact_mod_cast t
theorem nlo : u Q ≤ (n Q : ℝ) := by
  rw [n, Nat.cast_mul]
  have hk : (1 : ℝ) ≤ k Q := by exact_mod_cast a.k_pos
  exact (show u Q ≤ (m Q : ℝ) by linarith only [mlo Q, a.hu]).trans
    (le_mul_of_one_le_right (by positivity) hk)
theorem nhi : (n Q : ℝ) ≤ u Q ^ 2 := by
  rw [n, Nat.cast_mul]
  have hu := a.uq
  have t : 606 * log (u Q) ≤ u Q := by linarith only [a.small₁, a.hw]
  apply (mul_le_mul a.mhi a.khi (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left t hu.le]
theorem n2 : 2 ≤ n Q := by
  have t : (2 : ℝ) ≤ n Q := by linarith only [a.nlo, a.hu]
  exact_mod_cast t
theorem n1 : 1 ≤ (n Q : ℝ) := a.u1.trans a.nlo
theorem nq : 0 < (n Q : ℝ) := a.uq.trans_le a.nlo
theorem n_le : 8 * (n Q : ℝ) ≤ Q := by
  linarith only [a.tiny_log (show 2 ≤ 20 by decide), a.nhi,
    Real.log_le_sub_one_of_pos (show 0 < (Q : ℝ) by linarith only [a.q1]), a.nq]
theorem k_le : (k Q : ℝ) ≤ n Q := by
  linarith only [a.khi, a.small₁, a.hw, a.nlo]
theorem v_lo (i : ℕ) : 1 ≤ v Q i := by
  unfold v
  split
  · exact one_le_pow₀ a.w1
  · exact one_le_pow₀ a.n1
theorem v_hi (i : ℕ) : v Q i ≤ (n Q : ℝ) ^ 6 := by
  unfold v
  split
  · have t : log (u Q) ^ 10 ≤ u Q := by
      linarith only [a.small_pow (show 10 ≤ 12 by decide), a.hu]
    exact (t.trans a.nlo).trans (le_self_pow₀ a.n1 (by decide))
  · exact le_rfl

end Large
end Chowla.Sample.Schedule

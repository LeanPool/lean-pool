/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Normalization for the finite walk of §A.18

At depth J the ratio indexed by j is the ratio from level j to j+1.
The proof uses real scores. The correlation entering a score is the real
part of the harmonic pairing.
-/

@[expose] public section
noncomputable section

namespace Chowla.Levels

/-- Finite parameter data. The bounds required of them are separated out
so that the walk may be applied with an alternative choice of step count. -/
structure Params where
  /-- Maximum depth in the system of levels. -/
  J : ℕ
  /-- Number of moves budgeted for the walk. -/
  N : ℕ
  /-- Initial correlation threshold. -/
  δ : ℝ
  /-- Radius increment parameter. -/
  ξ : ℝ
  /-- Tolerance for the comparison inequalities. -/
  ε : ℝ
  /-- Upper bound on accumulated cost. -/
  K : ℝ

namespace Params

/-- Initial ratio of consecutive score divisors. -/
def q (p : Params) : ℝ := p.δ ^ 2
/-- Fractional adjustment determined by the maximum depth. -/
def θ (p : Params) : ℝ := 1 / (4 * (p.J : ℝ))
/-- Guaranteed relative gain in the target score at each move. -/
def g (p : Params) : ℝ := p.θ ^ 2 * p.q ^ 2 / 100
/-- Multiplicative cost of one move. -/
def factor (p : Params) : ℝ := 20 / p.q
/-- Ratio of the score divisor at level `j + 1` to that at level `j`. -/
def ratio (p : Params) (j : ℕ) : ℝ := p.q * (1 - 2 * p.θ) ^ j

/-- The score divisor at level j. -/
def D (p : Params) : ℕ → ℝ
  | 0 => 1
  | j + 1 => p.ratio j * p.D j

@[simp] theorem D_zero (p : Params) : p.D 0 = 1 := rfl

theorem D_succ (p : Params) (j : ℕ) :
    p.D (j + 1) = p.ratio j * p.D j := by rw [D]

@[simp] theorem D_one (p : Params) : p.D 1 = p.q := by
  rw [D_succ, D_zero, ratio, pow_zero, mul_one, mul_one]

theorem ratio_succ (p : Params) (j : ℕ) :
    p.ratio (j + 1) = (1 - 2 * p.θ) * p.ratio j := by
  rw [ratio, pow_succ, ratio]
  ring

/-- Support radius allowed after `n` moves. -/
def radius (p : Params) (n : ℕ) : ℝ := 2 + 3 * (n : ℝ) * p.ξ
/-- Accumulated test cost after `n` moves. -/
def cost (p : Params) (n : ℕ) : ℝ := p.factor ^ n
/-- Minimum normalized score required after `n` moves. -/
def target (p : Params) (n : ℕ) : ℝ :=
  (1 + p.g) ^ n * (p.δ / (8 * p.q))

@[simp] theorem radius_zero (p : Params) : p.radius 0 = 2 := by simp [radius]
@[simp] theorem cost_zero (p : Params) : p.cost 0 = 1 := by simp [cost]
@[simp] theorem target_zero (p : Params) : p.target 0 = p.δ / (8 * p.q) := by simp [target]

theorem radius_succ (p : Params) (n : ℕ) :
    p.radius (n + 1) = p.radius n + 3 * p.ξ := by
  simp only [radius, Nat.cast_add, Nat.cast_one]
  ring

theorem cost_succ (p : Params) (n : ℕ) :
    p.cost (n + 1) = p.factor * p.cost n := pow_succ' _ _

theorem target_succ (p : Params) (n : ℕ) :
    p.target (n + 1) = (1 + p.g) * p.target n := by
  rw [target, pow_succ', target, mul_assoc]

end Params

/-- Numerical room for N moves, followed by up to J unnormalized lowerings.
The standard schedule below supplies all of these inequalities. -/
structure Regular (p : Params) : Prop where
  depth : 2 ≤ p.J
  delta_pos : 0 < p.δ
  delta_small : p.δ ≤ 1 / 200
  eps_nonneg : 0 ≤ p.ε
  eps_small : p.ε ≤ p.θ * p.q / 100
  xi_nonneg : 0 ≤ p.ξ
  walk_width : 3 * (p.N : ℝ) * p.ξ ≤ 1 / 2
  descent_width : (p.J : ℝ) * p.ξ ≤ 1 / 2
  total_cost : p.cost p.N * (3 : ℝ) ^ p.J ≤ p.K
  amplification : 20 * (2 / p.q) ^ p.J < (1 + p.g) ^ p.N

namespace Regular

variable {p : Params} (h : Regular p)
include h

theorem depth_real : 2 ≤ (p.J : ℝ) := by exact_mod_cast h.depth

theorem theta_pos : 0 < p.θ := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  positivity

theorem theta_le : p.θ ≤ 1 / 8 := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  rw [div_le_iff₀ (by positivity)]
  linarith [h.depth_real]

theorem theta_depth : p.θ * (p.J : ℝ) = 1 / 4 := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  field_simp

theorem q_pos : 0 < p.q := pow_pos h.delta_pos _

theorem q_le : p.q ≤ 1 := by
  unfold Params.q
  exact pow_le_one₀ h.delta_pos.le (by linarith [h.delta_small])

theorem g_pos : 0 < p.g := by
  have := h.theta_pos
  have := h.q_pos
  unfold Params.g
  positivity

theorem g_small : p.g ≤ p.θ / 100 := by
  unfold Params.g
  have ht : p.θ ^ 2 ≤ p.θ := by
    nlinarith [h.theta_pos, h.theta_le]
  have hq : p.q ^ 2 ≤ 1 := pow_le_one₀ h.q_pos.le h.q_le
  linarith [mul_le_mul ht hq (sq_nonneg p.q) h.theta_pos.le]

theorem g_le : p.g ≤ 1 / 2 := by linarith [h.g_small, h.theta_le]

theorem eps_le : p.ε ≤ 1 / 800 := by
  linarith [h.eps_small, mul_le_mul_of_nonneg_left h.q_le h.theta_pos.le, h.theta_le]

theorem eps_depth : (p.J : ℝ) * (2 * p.ε) ≤ 1 := by
  have hJ : 0 ≤ (p.J : ℝ) := by positivity
  calc
    _ ≤ (p.J : ℝ) * (2 * (p.θ * p.q / 100)) := by gcongr; exact h.eps_small
    _ = (p.θ * (p.J : ℝ)) * p.q / 50 := by ring
    _ ≤ 1 := by rw [h.theta_depth]; linarith [h.q_le]

theorem factor_ge : 20 ≤ p.factor := by
  rw [Params.factor, le_div_iff₀ h.q_pos]
  linarith [h.q_le]

theorem ratio_upper (j : ℕ) : p.ratio j ≤ p.q := by
  have h₁ : 0 ≤ 1 - 2 * p.θ := by linarith [h.theta_le]
  have h₂ : 1 - 2 * p.θ ≤ 1 := by linarith [h.theta_pos]
  simpa [Params.ratio] using mul_le_mul_of_nonneg_left (pow_le_one₀ h₁ h₂ (n := j)) h.q_pos.le

theorem ratio_lower {j : ℕ} (hj : j ≤ p.J) : p.q / 2 ≤ p.ratio j := by
  have hj' : (j : ℝ) ≤ (p.J : ℝ) := by exact_mod_cast hj
  have hbern := one_add_mul_le_pow (show -2 ≤ -(2 * p.θ) by linarith [h.theta_le]) j
  rw [← sub_eq_add_neg] at hbern
  have ha : 1 / 2 ≤ (1 - 2 * p.θ) ^ j := by
    linarith [mul_le_mul_of_nonneg_left hj' h.theta_pos.le, h.theta_depth]
  unfold Params.ratio
  linarith [mul_le_mul_of_nonneg_left ha h.q_pos.le]

theorem ratio_pos {j : ℕ} (hj : j ≤ p.J) : 0 < p.ratio j :=
  lt_of_lt_of_le (half_pos h.q_pos) (h.ratio_lower hj)

theorem D_lower {j : ℕ} (hj : j ≤ p.J) : (p.q / 2) ^ j ≤ p.D j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ p.J := Nat.le_of_succ_le hj
    rw [Params.D_succ, pow_succ']
    exact mul_le_mul (h.ratio_lower hj') (ih hj')
      (pow_nonneg (half_pos h.q_pos).le _) (h.ratio_pos hj').le

theorem D_pos {j : ℕ} (hj : j ≤ p.J) : 0 < p.D j :=
  lt_of_lt_of_le (pow_pos (half_pos h.q_pos) _) (h.D_lower hj)

theorem D_global {j : ℕ} (hj : j ≤ p.J) : (p.q / 2) ^ p.J ≤ p.D j := by
  exact (pow_le_pow_of_le_one (half_pos h.q_pos).le (by linarith [h.q_le]) hj).trans
    (h.D_lower hj)

theorem radius_ge (n : ℕ) : 1 ≤ p.radius n := by
  unfold Params.radius
  have := h.xi_nonneg
  linarith [show 0 ≤ 3 * (n : ℝ) * p.ξ by positivity]

theorem radius_le {n : ℕ} (hn : n ≤ p.N) : p.radius n ≤ 5 / 2 := by
  have h' : 3 * (n : ℝ) * p.ξ ≤ 3 * (p.N : ℝ) * p.ξ := by
    have := h.xi_nonneg
    gcongr
  unfold Params.radius
  linarith [h.walk_width]

theorem cost_ge (n : ℕ) : 1 ≤ p.cost n :=
  one_le_pow₀ (by linarith [h.factor_ge] : 1 ≤ p.factor)

theorem cost_descent {n : ℕ} (hn : n ≤ p.N) {j : ℕ} (hj : j ≤ p.J) :
    p.cost n * (3 : ℝ) ^ j ≤ p.K := by
  apply le_trans _ h.total_cost
  have hf : 1 ≤ p.factor := by linarith [h.factor_ge]
  exact mul_le_mul (pow_le_pow_right₀ hf hn)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj)
    (by positivity) (le_trans zero_le_one (h.cost_ge _))

theorem cost_le {n : ℕ} (hn : n ≤ p.N) : p.cost n ≤ p.K := by
  simpa using h.cost_descent hn (Nat.zero_le p.J)

theorem target_ge (n : ℕ) : 25 ≤ p.target n := by
  have h₁ : 25 ≤ p.δ / (8 * p.q) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) h.q_pos), Params.q]
    nlinarith only [mul_le_mul_of_nonneg_left h.delta_small h.delta_pos.le]
  unfold Params.target
  exact le_trans h₁ (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by linarith [h.g_pos])))

theorem target_pos (n : ℕ) : 0 < p.target n := by linarith [h.target_ge n]

theorem final_target {j : ℕ} (hj : j ≤ p.J) : 20 < p.target p.N * p.D j := by
  have hq := h.q_pos
  have hmul : (2 / p.q) ^ p.J * (p.q / 2) ^ p.J = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hq.ne', div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have htarget : (1 + p.g) ^ p.N ≤ p.target p.N := by
    have hinit := h.target_ge 0
    rw [Params.target_zero] at hinit
    exact le_mul_of_one_le_right (pow_nonneg (by linarith [h.g_pos]) _) (by linarith)
  calc
    20 = 20 * (2 / p.q) ^ p.J * (p.q / 2) ^ p.J := by rw [mul_assoc, hmul, mul_one]
    _ < p.target p.N * (p.q / 2) ^ p.J :=
      mul_lt_mul_of_pos_right (h.amplification.trans_le htarget) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.D_global hj) (h.target_pos _).le

end Regular
end Chowla.Levels

/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniformly vanishing error over every intermediate dictionary -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem sum_slack_aux (j : ℕ) :
    ∑ t ∈ range j, slack Q t ≤ (min j (h Q) : ℕ) * early Q + (j : ℝ) * late Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, Nat.cast_succ, slack]
    by_cases hj : j < h Q
    · rw [ite_eq_left hj, min_eq_left (Nat.succ_le_of_lt hj), Nat.cast_succ]
      rw [min_eq_left hj.le] at ih
      linarith only [ih, a.late_pos]
    · rw [ite_eq_right hj, min_eq_right (le_trans (le_of_not_gt hj) (Nat.le_succ _))]
      rw [min_eq_right (le_of_not_gt hj)] at ih
      linarith only [ih]

theorem sum_slack {j : ℕ} (hj : j ≤ m Q) :
    ∑ t ∈ range j, slack Q t ≤ 202 / log (u Q) := by
  have hw := a.wq
  have hu := a.uq
  have h₁ : (min j (h Q) : ℕ) * early Q ≤ 101 / log (u Q) := by
    have hh : ((min j (h Q) : ℕ) : ℝ) ≤ h Q := by exact_mod_cast min_le_right j (h Q)
    apply (mul_le_mul_of_nonneg_right (hh.trans a.hhi)
      (a.late_pos.le.trans a.late_early)).trans
    rw [early]
    field_simp
    exact le_rfl
  have h₂ : (j : ℝ) * late Q ≤ 101 / log (u Q) := by
    have hm : (j : ℝ) ≤ m Q := by exact_mod_cast hj
    apply (mul_le_mul_of_nonneg_right (hm.trans a.mhi) a.late_pos.le).trans
    rw [late]
    field_simp
    exact le_rfl
  apply (a.sum_slack_aux j).trans
  apply (add_le_add h₁ h₂).trans
  rw [← add_div]
  norm_num

theorem e_sum (ε : ℝ) (j : ℕ) :
    e Q ε j ≤ L Q ^ j * (√(ε / 128) + 7 * ∑ t ∈ range j, slack Q t) := by
  have hL : 0 < L Q := zero_lt_one.trans_le (L_ge_one _)
  induction j with
  | zero => simp [e]
  | succ j ih =>
    apply (a.recurrence ε j).trans
    rw [sum_range_succ, pow_succ']
    have hs := mul_le_mul_of_nonneg_right (one_le_pow₀ (L_ge_one Q) (n := j + 1))
      (a.slack_pos j).le
    rw [pow_succ'] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left ih hL.le]

theorem e_bound (ε : ℝ) {j : ℕ} (hj : j ≤ m Q) :
    e Q ε j ≤ 2 * (√(ε / 128) + 1414 / log (u Q)) := by
  have hL : L Q ^ j ≤ 2 :=
    (pow_le_pow_right₀ (L_ge_one Q) hj).trans (by linarith only [a.L_m])
  have h₁ : 0 ≤ ∑ t ∈ range j, slack Q t :=
    sum_nonneg fun i _ => (a.slack_pos i).le
  apply (a.e_sum ε j).trans
  apply (mul_le_mul_of_nonneg_right hL (by positivity)).trans
  rw [show (1414 : ℝ) = 7 * 202 by norm_num, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (a.sum_slack hj) (by norm_num)) _) (by norm_num)

end Large

theorem e_nonneg (Q : ℕ) (ε : ℝ) (j : ℕ) : 0 ≤ e Q ε j := by
  have hL : 0 < L Q := zero_lt_one.trans_le (L_ge_one _)
  induction j with
  | zero => exact sqrt_nonneg _
  | succ j ih =>
    rw [e]
    positivity

open scoped Topology

theorem e_tendsto {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : ∀ᶠ Q in atTop, j Q ≤ m Q) :
    Tendsto (fun Q => e Q (ε Q) (j Q)) atTop (𝓝 0) := by
  have hw : Tendsto (fun Q => 1414 / log (u Q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_u_atTop
  have hh : Tendsto (fun Q => 2 * (√(ε Q / 128) + 1414 / log (u Q))) atTop (𝓝 0) := by
    simpa using (((hε.div_const 128).sqrt.add hw).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun Q => e_nonneg ..) ?_
  filter_upwards [large, hj] with Q a hi
  exact a.e_bound (ε Q) hi

theorem e_prefix {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun Q => e Q (ε Q) (h Q)) atTop (𝓝 0) :=
  e_tendsto hε (large.mono fun _ a => a.hm)

theorem e_end {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun Q => e Q (ε Q) (m Q)) atTop (𝓝 0) :=
  e_tendsto hε (Eventually.of_forall fun _ => le_rfl)

end Chowla.Sample.Schedule

/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCharge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Integer peak estimates with room starting at binary rank fifteen. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

theorem polynomial_room (r : ℕ) (hr : 15 ≤ r) :
    3 * r ^ 4 < 5 * 2 ^ r ∧ 9 * r ^ 6 < 3200 * 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have e : (r + 1) ^ 4 ≤ 2 * r ^ 4 ∧ (r + 1) ^ 6 ≤ 2 * r ^ 6 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
      constructor <;> nlinarith only [Nat.zero_le a, Nat.zero_le (a ^ 2), Nat.zero_le (a ^ 3),
        Nat.zero_le (a ^ 4), Nat.zero_le (a ^ 5), Nat.zero_le (a ^ 6)]
    have p := e.1
    have q := e.2
    rw [pow_succ 2]
    omega

theorem sharpen (N r k M : ℤ) (hk : 1 ≤ k) (hk' : k ≤ r) (hr : 15 ≤ r)
    (room : 3 * r ^ 4 < 5 * N) (hm : N - k + k ^ 2 ≤ k * M) (cap : M ≤ N)
    (cube : M * (3 * N * (N - k + k ^ 2) - N ^ 2 - 2 * M ^ 2) ≤ N ^ 2 * (k ^ 3 - k)) :
    10 * (N - M) < 3 * r ^ 3 := by
  have rp : 0 < r := by omega
  have kp : 0 < k := by omega
  have np : 0 < N := by
    have : 0 ≤ r ^ 4 := by positivity
    omega
  have diag : N ≤ N - k + k ^ 2 := by nlinarith only [hk]
  have km : N ≤ k * M := diag.trans hm
  have mp : 0 < M := by
    by_contra! z
    have := mul_nonpos_of_nonneg_of_nonpos kp.le z
    omega
  have rm : N ≤ r * M := km.trans (mul_le_mul_of_nonneg_right hk' mp.le)
  have low : 2 * M * (N + M) * (N - M) < N ^ 2 * r ^ 3 := by
    have t := mul_le_mul_of_nonneg_left diag (show 0 ≤ 3 * M * N by positivity)
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kp.le hk' 3) (sq_nonneg N)
    have w : 0 < N ^ 2 * k := by positivity
    linarith only [t, u, w, cube]
  have third : N < 3 * M := by
    by_contra! z
    have t : 5 * N ^ 2 ≤ 6 * (N + M) * (N - M) := by
      nlinarith only [mul_self_le_mul_self (by positivity) z, sq_nonneg M]
    have u := mul_le_mul rm t (by positivity) (by positivity)
    have v := mul_lt_mul_of_pos_left low rp
    have w := mul_lt_mul_of_pos_left room (show 0 < N ^ 2 by positivity)
    linarith only [u, v, w]
  have nine : 9 * N < 10 * M := by
    by_contra! z
    have t : 19 * N ^ 2 ≤ 100 * (N + M) * (N - M) := by
      nlinarith only [mul_self_le_mul_self (by positivity) z]
    have u := mul_le_mul third.le t (by positivity) (by positivity)
    have p := mul_le_mul_of_nonneg_left hr (show 0 ≤ 3 * r ^ 3 by positivity)
    have v : 9 * r ^ 3 < N := by linarith only [p, room]
    have w := mul_lt_mul_of_pos_left v (show 0 < N ^ 2 by positivity)
    have h : 0 < N ^ 3 := by positivity
    linarith only [u, low, w, h]
  have s : 10 * N ^ 2 ≤ 6 * M * (N + M) := by
    have w : 19 * N ≤ 10 * (N + M) := by omega
    nlinarith only [mul_le_mul nine.le w (by positivity) (by positivity), sq_nonneg N]
  have p := mul_le_mul_of_nonneg_right s (sub_nonneg.mpr cap)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg N)
  linarith only [p, low]

theorem defect_budget {r f : ℕ} (hr : 15 ≤ r)
    (small : 20 * f < 3 * r ^ 3) :
    f ^ 2 < 8 * 2 ^ r := by
  have sq := Nat.mul_self_lt_mul_self small
  nlinarith only [sq, (polynomial_room r hr).2]

end
end ThreeWeight.General.IntegralWalsh.Fifteen

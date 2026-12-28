/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PeriodCost
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# A uniform arithmetic growth estimate

The threshold depends on the fixed positive exponent alone. The numerical
hypotheses bound the transient and the weight of the period.
-/

@[expose] public section

namespace NP13

/-- A bound for the combined contribution from the small prime powers. -/
def overhead (m : ℕ) := cutoff m * (cutoff m * m)

theorem onset_cubic {n : ℕ} (hn : 0 < n) :
    max 1 (n - 2) * n.choose 2 ≤ n ^ 3 := by
  rw [Nat.pow_succ, Nat.mul_comm (n ^ 2)]
  exact Nat.mul_le_mul (by omega) (Nat.choose_le_pow n _)

/-- For fixed m the bound is uniform in N. The cutoff does not depend
on the substitution length or the alphabet. -/
theorem subexponential (m : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s N : ℕ, 0 < N →
      s ≤ max 1 (n - 2) * n.choose 2 → weight N ≤ n - 1 → (s + N) ^ m < 2 ^ n := by
  let r := 2 * m
  refine ⟨cutoff (3 * r) + overhead r + r + 1, ?_⟩
  intro n big s N hN hs hw
  have hr : 0 < r := by unfold r; omega
  have first : (n ^ 3) ^ r ≤ 2 ^ (n + overhead r) := by
    rw [← Nat.pow_mul]
    exact (slow_pow (m := 3 * r) (by omega) (show cutoff (3 * r) ≤ n by omega)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have second : N ^ r ≤ 2 ^ (n + overhead r) :=
    (total_power hN hr).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (by omega) _))
  have both : (max (n ^ 3) N) ^ r ≤ 2 ^ (n + overhead r) := by
    rcases Nat.le_total (n ^ 3) N with a | a
    · rwa [max_eq_right a]
    · rwa [max_eq_left a]
  have sum : s + N ≤ 2 * max (n ^ 3) N := by
    have := hs.trans (onset_cubic (by omega))
    omega
  have strong : (s + N) ^ r < (2 ^ n) ^ 2 := by
    calc
      _ ≤ (2 * max (n ^ 3) N) ^ r := Nat.pow_le_pow_left sum _
      _ = 2 ^ r * (max (n ^ 3) N) ^ r := Nat.mul_pow ..
      _ ≤ 2 ^ r * 2 ^ (n + overhead r) := Nat.mul_le_mul_left _ both
      _ < _ := by
        rw [← Nat.pow_add, ← Nat.pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [show r = m * 2 from Nat.mul_comm .., Nat.pow_mul] at strong
  exact Nat.lt_of_not_ge fun b => (Nat.not_le.mpr strong) (Nat.pow_le_pow_left b 2)

end NP13

/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Deterministic slot ranges -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

/-- Bounds on the scheduled scales and their separation from adjacent ranges. -/
structure Ranges (Q : ℕ) : Prop where
  hQ : 2 ≤ Q
  hn : 2 ≤ n Q
  hk : 1 ≤ k Q
  hv : ∀ i, 1 ≤ v Q i
  base : (2 * (Q : ℝ)) ^ 2 ≤ X Q 0
  large : (200 : ℝ) ^ 4 ≤ X Q 0
  wide : 4096 * (n Q : ℝ) ^ 4 ≤ X Q 0
  next : ∀ i, X Q i * ((X Q i) ^ 4) ^ (Real.exp (34 * v Q i)) ≤ X Q (i + 1)
  cap : ∀ j < m Q, 256 * (n Q : ℝ) ^ 2 * Real.log (X Q ((j + 1) * k Q)) ≤ cmp Q j

theorem X_next {Q i : ℕ} (hv : 1 ≤ v Q i) :
    X Q i * ((X Q i) ^ 4) ^ (exp (34 * v Q i)) ≤ X Q (i + 1) := by
  have he : 0 < X Q i := X_pos ..
  have h₁ : 1 ≤ exp (34 * v Q i) := Real.one_le_exp (by linarith)
  have h₂ : 5 ≤ exp (6 * v Q i) := by linarith only [hv, add_one_le_exp (6 * v Q i)]
  rw [← Real.log_le_log_iff (by positivity) (X_pos ..),
    Real.log_mul he.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_pow, Nat.cast_ofNat, log_X, log_X, E_succ, Real.exp_add,
    show 40 * v Q i = 34 * v Q i + 6 * v Q i by ring, Real.exp_add]
  have hs : 1 + 4 * exp (34 * v Q i) ≤ exp (34 * v Q i) * exp (6 * v Q i) := by
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (34 * v Q i)).le]
  linarith only [mul_le_mul_of_nonneg_left hs (Real.exp_pos (E Q i)).le]

end Chowla.Sample.Schedule

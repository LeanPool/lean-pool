/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Basic
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Blocks -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

/-- A wide geometric prime block. Chebyshev's bounds suffice throughout. -/
def block (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x / 16⌋₊

lemma mem_block {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ block x ↔ p.Prime ∧ x / 16 < p ∧ (p : ℝ) ≤ x := by
  simp only [block, mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hx,
    Nat.le_floor_iff (show 0 ≤ x / 16 by positivity), lt_iff_not_ge]
  tauto

private lemma log_sqrt_le {x : ℝ} (hx : 100000000 ≤ x) : log x ≤ √x / 25 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 10000 ≤ √x := by
    nlinarith only [sq_sqrt hx0.le, sqrt_nonneg x, hx]
  have hsq := sq_sqrt (sqrt_nonneg x)
  have hx2 : 100 ≤ √(√x) := by nlinarith only [hsq, hx1, sqrt_nonneg (√x)]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos (sqrt_pos_of_pos hx0))
  rw [log_sqrt (sqrt_nonneg x), log_sqrt hx0.le] at hlog
  nlinarith only [hlog, hsq, mul_le_mul_of_nonneg_right hx2 (sqrt_nonneg (√x))]

private lemma theta_gap {x : ℝ} (hx : 100000000 ≤ x) :
    x / 8 ≤ Chebyshev.theta x - Chebyshev.theta (x / 16) := by
  have hx0 : 0 < x := by linarith
  have h1 := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [log_inv] at h1
  have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have h3 := log_le_log (show 0 < x + 2 by positivity)
    (show x + 2 ≤ x ^ 2 by nlinarith)
  rw [log_pow] at h3
  norm_num at h3
  have h4 := log_sqrt_le hx
  have hs := sq_sqrt hx0.le
  have h5 : √x ≤ x := by nlinarith only [hs, hx]
  have h6 := mul_le_mul_of_nonneg_left h4 (sqrt_nonneg x)
  have h7 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ log 2 by linarith)
    (show 0 ≤ x - 1 by linarith)
  have h8 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ x / 16 by positivity)
  linarith only [h3, h4, h5, h6, h7, h8, hs, hx, Chebyshev.theta_ge' (x:=x) (by linarith),
    Chebyshev.theta_le_log4_mul_x (x:=x / 16) (by positivity)]

theorem card_block_lower {x : ℝ} (hx : 100000000 ≤ x) :
    x / (8 * log x) ≤ ((block x).card : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog := log_pos (show 1 < x by linarith)
  have hsub : Nat.primesLE ⌊x / 16⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hp, hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp.trans (Nat.floor_mono (by linarith)), hp'⟩
  have he : ∑ p ∈ block x, log p = Chebyshev.theta x - Chebyshev.theta (x / 16) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    exact eq_sub_of_add_eq (sum_sdiff hsub)
  have hupper : ∑ p ∈ block x, log p ≤ ((block x).card : ℝ) * log x := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp', -, hpx⟩ := (mem_block hx0.le).mp hp
    exact log_le_log (Nat.cast_pos.mpr hp'.pos) hpx
  rw [div_le_iff₀ (by positivity)]
  linarith only [hupper, he, theta_gap hx]

theorem mass_block_lower {x : ℝ} (hx : 100000000 ≤ x) :
    (8 * log x)⁻¹ ≤ mass (block x) := by
  have hx0 : 0 < x := by linarith
  calc
    _ = (x / (8 * log x)) * x⁻¹ := by
      rw [div_eq_mul_inv, mul_comm x, mul_assoc, mul_inv_cancel₀ hx0.ne', mul_one]
    _ ≤ ((block x).card : ℝ) * x⁻¹ :=
      mul_le_mul_of_nonneg_right (card_block_lower hx) (by positivity)
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp', -, hpx⟩ := (mem_block hx0.le).mp hp
      exact inv_anti₀ (Nat.cast_pos.mpr hp'.pos) hpx

end Chowla.Divisors

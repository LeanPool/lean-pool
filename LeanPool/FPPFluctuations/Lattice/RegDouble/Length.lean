/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer trial length and the two comparisons between its transverse scale and the remainder.
-/

public section

namespace FPPLattice

theorem regDouble_trial_length {δ e u : ℝ} (hδ : 0 < δ) (he : 0 < e)
    (hu : 0 < u) (hu₁ : u ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : e ≤ δ / N * u) :
    ∃ n : ℕ, N ≤ n ∧ 0 < (n : ℝ) ∧
      ∃ H : ℝ, 0 < H ∧ H ^ 2 = n * u ∧ n * e ≤ 2 * δ * H ∧ H / n ≤ e / δ := by
  let x := δ ^ 2 * u / e ^ 2
  let n : ℕ := ⌈x⌉₊
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans_le hN₁
  have hsmall' : e * N ≤ δ * u := (le_div_iff₀ hN₀).mp (by rwa [div_mul_eq_mul_div] at hsmall)
  have heδ : e ≤ δ :=
    (le_mul_of_one_le_right he.le hN₁).trans (hsmall'.trans (mul_le_of_le_one_right hδ.le hu₁))
  have hx : (N : ℝ) ≤ x := by
    apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
    calc
      (N : ℝ) * e ^ 2 = e * (e * N) := by ring
      _ ≤ δ * (δ * u) := mul_le_mul heδ hsmall' (by positivity) hδ.le
      _ = _ := by ring
  have hnx : x ≤ (n : ℝ) := Nat.le_ceil x
  have hn : N ≤ n := by exact_mod_cast hx.trans hnx
  have hn₀ : 0 < (n : ℝ) := hN₀.trans_le (hx.trans hnx)
  have hx₀ : 0 ≤ x := by positivity
  have hn₂ : (n : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one hx₀).le
    change (n : ℝ) ≤ x + 1 at this
    linarith only [this, hN₁.trans hx]
  have hlo : δ ^ 2 * u ≤ (n : ℝ) * e ^ 2 := (div_le_iff₀ (sq_pos_of_pos he)).mp hnx
  have hup : (n : ℝ) * e ^ 2 ≤ 2 * δ ^ 2 * u := by
    have h := mul_le_mul_of_nonneg_right hn₂ (sq_nonneg e)
    rw [mul_assoc, show x * e ^ 2 = δ ^ 2 * u by dsimp [x]; field_simp] at h
    linarith only [h]
  let H := Real.sqrt ((n : ℝ) * u)
  have hH₀ : 0 < H := Real.sqrt_pos.mpr (mul_pos hn₀ hu)
  have hH : H ^ 2 = (n : ℝ) * u := Real.sq_sqrt (mul_nonneg hn₀.le hu.le)
  refine ⟨n, hn, hn₀, H, hH₀, hH, ?_, ?_⟩
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have h := mul_le_mul_of_nonneg_left hup hn₀.le
    have hz : 0 ≤ δ ^ 2 * ((n : ℝ) * u) := by positivity
    rw [mul_pow, mul_pow, hH]
    nlinarith only [h, hz]
  · have h : H * δ ≤ (n : ℝ) * e := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, hH]
      nlinarith only [mul_le_mul_of_nonneg_left hlo hn₀.le]
    apply (div_le_div_iff₀ hn₀ hδ).mpr
    simpa only [mul_comm e] using h

end FPPLattice

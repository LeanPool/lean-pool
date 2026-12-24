/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Logarithmic size of the initial dictionary -/

@[expose] public section
open Filter Real Finset Chowla.Divisors
noncomputable section
namespace Chowla.Sample

variable {Q N s r : ℕ} {t l τ c : ℝ}

private theorem log_coords (hQ : 10 ≤ Q) :
    log (9 * (Q : ℝ) ^ 2 + 1) ≤ 3 * log Q := by
  have hq : 10 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have h : 0 < (Q : ℝ) := by linarith
  calc
    _ ≤ log ((Q : ℝ) ^ 3) := by
      apply log_le_log (by positivity)
      nlinarith only [show 1 ≤ (Q : ℝ) ^ 2 by
        nlinarith, mul_le_mul_of_nonneg_right hq (sq_nonneg (Q : ℝ))]
    _ = _ := by rw [Real.log_pow]; norm_num

private theorem log_count (hQ : 10 ≤ Q) (hN : 0 < N)
    (hb : N ≤ (Q ^ 2 + 1) ^ ((r + 1) * (2 * Q)) * (9 * Q ^ 2 + 1) ^ s) :
    log (2 * (N : ℝ)) ≤ 9 * ((r : ℝ) + 1) * Q * log Q + (s : ℝ) * 3 * log Q := by
  have h : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hL := Real.log_nonneg hq
  have hi : 2 * N ≤ (9 * Q ^ 2 + 1) ^ (1 + (r + 1) * (2 * Q) + s) := by
    rw [pow_add, pow_add, pow_one, mul_assoc]
    exact Nat.mul_le_mul (by nlinarith)
      (hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
  have he : (2 * (N : ℝ)) ≤ (9 * (Q : ℝ) ^ 2 + 1) ^ (1 + (r + 1) * (2 * Q) +
    s) := by exact_mod_cast hi
  apply (Real.log_le_log (by positivity) he).trans
  rw [log_pow]
  apply (mul_le_mul_of_nonneg_left (log_coords hQ) (Nat.cast_nonneg _)).trans
  push_cast
  have hc : 1 ≤ ((r : ℝ) + 1) * Q := (le_mul_of_one_le_left h.le (by simp)).trans' hq
  linarith only [mul_le_mul_of_nonneg_right hc hL]

private theorem table_half (Q r : ℕ) {B : ℝ} (hB : 0 < B)
    (hc : 18 * ((r : ℝ) + 1) * log Q * B * growth c Q ≤ Q) :
    9 * ((r : ℝ) + 1) * Q * log Q ≤ (Q : ℝ) ^ 2 / B * growth (-c) Q / 2 := by
  have hG := growth_pos c Q
  rw [growth_neg]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg Q)]

private theorem mask_half (Q D : ℕ) (A : Finset ℕ) (hm : 0 < mass A) (hL : 0 ≤ log Q)
    (hc : 12 * (3 * (D : ℝ) + 1) * log Q ≤ growth (τ + l - t - c) Q) :
    (slots A D (Q ^ 2) (growth l Q) (growth (-τ) Q) : ℝ) * 3 * log Q ≤
      (Q : ℝ) ^ 2 / (growth t Q / mass A) * growth (-c) Q / 2 := by
  have ht := growth_pos t Q
  have hl := growth_pos l Q
  have hτ := growth_pos τ Q
  have hτ' := growth_pos (-τ) Q
  have hG := growth_pos c Q
  unfold slots
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity)) (by norm_num : (0 : ℝ) ≤ 3)) hL).trans
  rw [show τ + l - t - c = τ + l + (-t) + (-c) by ring, growth_add, growth_add, growth_add,
    growth_neg, growth_neg] at hc
  rw [growth_neg, growth_neg, Nat.cast_pow]
  field_simp at hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (Q : ℝ))]

theorem budget_eventually (r D : ℕ) (hc : 0 < c)
    (hgap : 0 < τ + l - t - c) :
    ∀ᶠ Q : ℕ in atTop, ∀ (A : Finset ℕ) (N : ℕ),
      0 < mass A → log (growth t Q / mass A) ≤ 2 * allowance Q → 0 < N →
      N ≤ (Q ^ 2 + 1) ^ ((r + 1) * (2 * Q)) *
        (9 * Q ^ 2 + 1) ^ slots A D (Q ^ 2) (growth l Q) (growth (-τ) Q) →
      log (2 * (N : ℝ)) ≤ (Q : ℝ) ^ 2 / (growth t Q / mass A) * growth (-c) Q := by
  filter_upwards [eventually_ge_atTop 10, log_atTop.eventually_ge_atTop 0,
    public_eventually hc (show (0 : ℝ) < 18 * ((r : ℝ) + 1) by positivity),
    log_le_growth hgap (show (0 : ℝ) < 12 * (3 * (D : ℝ) + 1) by positivity)] with Q hQ hL hp hs
  intro A N hm hB hN hn
  apply (log_count hQ hN hn).trans
  have e := table_half Q r (div_pos (growth_pos t Q) hm) (hp _ (div_pos (growth_pos t Q) hm) hB)
  linarith only [e, mask_half Q D A hm hL hs]

theorem accuracy_eventually (k b : ℕ) {ε : ℝ} (hε : 0 < ε) (hgap : 0 < l - k * τ) :
    ∀ᶠ Q : ℕ in atTop, 8 * b * ((k : ℝ) ^ 2 / (growth l Q * growth (-τ) Q ^ k)) ≤ ε := by
  filter_upwards [growth_eventually hgap (8 * b * (k : ℝ) ^ 2 / ε)] with Q hQ
  rw [← growth_mul, ← growth_add, mul_neg, ← sub_eq_add_neg, ← mul_div_assoc,
    div_le_iff₀ (growth_pos ..), mul_comm ε]
  exact (div_le_iff₀ hε).mp hQ

end Chowla.Sample

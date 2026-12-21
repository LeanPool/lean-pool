/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Prefix
public import LeanPool.OrdinaryChowla.Ladder.Norm
public import LeanPool.OrdinaryChowla.Gram.Product
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling the weighted pairing by the unweighted energy -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder

variable {H : ℕ} {S : Finset ℕ} {a : Word}

theorem primes_prime (p : ℕ) (hp : p ∈ primes H) : p.Prime := (mem_primes.mp hp).2

theorem divisor_mass (hs : Window S 256) (H : ℕ) :
    ∑ n ∈ S, markMean H 0 n / (n : ℝ) ≤ 9 := by
  simp only [markMean, expect_eq_sum_div_card]
  by_cases h : (primes H).Nonempty
  · have hc : 0 < ((primes H).card : ℝ) := by exact_mod_cast h.card_pos
    simp_rw [div_right_comm _ ((primes H).card : ℝ), ← sum_div]
    rw [div_le_iff₀ hc]
    simp_rw [sum_div]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => (9 : ℝ)) fun p hp => ?_).trans (by simp [mul_comm])
    have h₀ := (primes_prime _ hp).pos
    have hp' : 0 < (p : ℝ) := by exact_mod_cast h₀
    have h₁ := mul_le_mul_of_nonneg_left (window_multiples (j:=8) hs h₀) hp'.le
    rw [mul_div_cancel₀ _ hp'.ne', mul_sum] at h₁
    norm_num at h₁
    simpa [Erase.mark, ← mul_div_assoc, mul_ite] using h₁
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem mark_mean_le (h : (primes H).Nonempty) (n : ℕ) :
    markMean H 0 n ≤ 2 * mark (primes H) n := by
  have hc : 0 < ((primes H).card : ℝ) := by exact_mod_cast h.card_pos
  have hm := mass_pos primes_prime h
  have h₀ : (H : ℝ) * mass (primes H) ≤ (primes H).card := by
    rw [mass, mul_sum]
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun p hp => ?_).trans (by simp)
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (primes_prime _ hp).pos
    rw [← mul_div_assoc, mul_one, div_le_one hp']
    exact_mod_cast (mem_primes.mp hp).1.1
  rw [markMean, expect_eq_sum_div_card, mark, div_le_iff₀ hc,
    ← mul_assoc, mul_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  by_cases hd : p ∣ n
  · rw [Erase.mark, ite_eq_left hd, ite_eq_left hd, mul_one]
    have hu : (p : ℝ) ≤ 2 * H := by exact_mod_cast (mem_primes.mp hp).1.2.le
    refine hu.trans ?_
    field_simp
    linarith
  simp [Erase.mark, hd]

/-- The nonnegative weight has uniformly bounded first moment. -/
theorem weighted_cs (hs : Window S 256) (ha : ∀ n, n ∉ S → a n = 0) (H : ℕ) :
    ‖ip (weighted H) a‖^2 ≤
      9 * ∑ n ∈ S, markMean H 0 n * ‖a n‖^2 / (n : ℝ) := by
  have he : ip (weighted H) a = ∑ n ∈ S, (weighted H) n * conj (a n) / (n : ℂ) :=
    tsum_eq_sum fun n hn => by simp [ha n hn]
  rw [he]
  have hn (n) : 0 ≤ markMean H 0 n := markMean_nonneg _ _ _
  have hp n : 0 ≤ markMean H 0 n * ‖a n‖^2 / (n : ℝ) :=
    div_nonneg (mul_nonneg (hn n) (sq_nonneg _)) (Nat.cast_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n _ => div_nonneg (hn n) (Nat.cast_nonneg n))
    (fun n _ => hp n) ?_).trans
    (mul_le_mul_of_nonneg_right (divisor_mass hs H) (sum_nonneg (fun n _ => hp n)))
  intro n _
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_conj, weighted,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn n)]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_L n) (hn n)) (norm_nonneg (a n))
  refine (pow_le_pow_left₀ (by have := hn n; positivity)
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)) 2).trans (le_of_eq ?_)
  ring

/-- Centered prime gap viewed as a complex sequence. -/
def primeError (H : ℕ) : Word := fun n => (Gram.gap (primes H) n : ℂ)

theorem energy_change (ha : ∀ n, n ∉ S → a n = 0) (H : ℕ) :
    ∑ n ∈ S, mark (primes H) n * ‖a n‖^2 / (n : ℝ) =
      size a ^ 2 + (ip (primeError H) (Gram.product a a)).re := by
  rw [size_eq_sum ha, ip, tsum_eq_sum (s := S) (fun n hn => by
    simp [Gram.product, ha n hn]), Complex.re_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Gram.product,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.conj_ofReal, primeError,
    ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  unfold Gram.gap
  ring

theorem weighted_norm {δ : ℝ} (hd : 0 < δ)
    (hs : Supported a 256) (hp : (primes H).Nonempty)
    (hsmall : ‖ip (primeError H) (Gram.product a a)‖ ≤ (δ / 200) ^ 2) :
    (ip (weighted H) a).re ≤ 10 * size a + δ / 24 := by
  obtain ⟨s, h, ha⟩ := hs
  have hn := weighted_cs h ha H
  have hu : (∑ n ∈ s, markMean H 0 n * ‖a n‖^2 / (n : ℝ)) ≤
      2 * (∑ n ∈ s, mark (primes H) n * ‖a n‖^2 / (n : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mark_mean_le hp n) (sq_nonneg _)) (Nat.cast_nonneg _)
  rw [energy_change ha] at hu
  have h₁ := (Complex.re_le_norm _).trans hsmall
  refine (Complex.re_le_norm _).trans ?_
  have h₂ := size_nonneg a
  nlinarith only [hn, hu, h₁, h₂, hd, mul_nonneg hd.le h₂, sq_nonneg (size a)]

end Chowla.Wave

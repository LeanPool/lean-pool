/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Exposure
public import LeanPool.OrdinaryChowla.Swap.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of clipping the tests

At each position the scores use earlier prime marks. Their negative tails
are dominated by the square of one plus the full prime mark mean.
-/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P p q d : ℕ} {B K : ℝ}

theorem I_mark (u : Cut) (b : ℕ) (hd : 0 < d) :
    I u b (fun _ n => mark d n) = b := by
  have he (n : ℕ) : mark d n = (d : ℝ) * (if d ∣ n then 1 else 0) := by simp [mark]
  simp only [he]
  rw [I_const_mul u b _ (Swap.bdd_dvd d), Swap.I_dvd u b hd, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), mul_one]

private theorem I_mark_pair (u : Cut) (b : ℕ) (hp : p ∈ primes P) (hq : q ∈ primes P) :
    I u b (fun _ n => mark p n * mark q n) ≤
      b * (1 + if p = q then 2 * (P : ℝ) else 0) := by
  obtain ⟨⟨_, hmax⟩, hp'⟩ := mem_primes.mp hp
  have hq' := (mem_primes.mp hq).2
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : mark p n * mark p n = (p : ℝ) * mark p n := by
      unfold mark
      split <;> simp
    have hb : Bdd (fun _ n => mark p n) := bdd_mark p 0
    simp only [he, ↓reduceIte]
    rw [I_const_mul u b _ hb, I_mark u b hp'.pos, mul_comm (p : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((show (p : ℝ) ≤ 2 * P by exact_mod_cast hmax.le).trans
        (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _)
  · have hc := (Nat.coprime_primes hp' hq').mpr h
    have he (n : ℕ) : mark p n * mark q n = mark (p * q) n := by
      have he' : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases h₁ : p ∣ n <;> by_cases h₂ : q ∣ n <;> simp [mark, he', h₁, h₂]
    simp only [he, I_mark u b (Nat.mul_pos hp'.pos hq'.pos), ite_eq_right h, add_zero, mul_one]
    exact le_rfl

/-- The full mean has only the diagonal contribution beyond the square
of its mean. -/
theorem I_markMean_sq (u : Cut) (b : ℕ) (hs : (primes P).Nonempty) :
    I u b (fun X n => (markMean P X n) ^ 2) ≤
      b * (1 + 2 * (P : ℝ) / (primes P).card) := by
  let F (p q : ℕ) : Obs := fun _ n => mark p n * mark q n
  have hF (p q : ℕ) : Bdd (F p q) := (bdd_mark p 0).mul (bdd_mark q 0)
  simp only [markMean, sq]
  simp only [expect_mul]
  simp only [mul_expect]
  rw [I_expect u b (primes P) (fun p X n => 𝔼 q ∈ primes P, F p q X n)
    (fun p _ => bdd_expect _ _ (fun q _ => hF p q))]
  apply expect_le hs
  intro p hp
  rw [I_expect u b (primes P) (F p) (fun q _ => hF p q)]
  calc
    _ ≤ 𝔼 q ∈ primes P, b * (1 + if p = q then 2 * (P : ℝ) else 0) :=
      expect_le_expect fun q hq => I_mark_pair u b hp hq
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, expect_const hs, expect_eq_sum_div_card,
        sum_ite_eq, ite_eq_left hp]

/-- Pointwise tail allowance in terms of the mean prime mark. -/
def tail (P : ℕ) (B K : ℝ) (z : ℕ) : ℝ :=
  (64 * B ^ 2 / K) * (1 + markMean P 0 z) ^ 2

/-- Averaged tail allowance in terms of the number of primes. -/
def tailCost (P : ℕ) (B K : ℝ) : ℝ :=
  (64 * B ^ 2 / K) * (4 + 4 * P / (primes P).card)

theorem bdd_tail (P : ℕ) (B K : ℝ) : Bdd (fun _ n => tail P B K n) :=
  (bdd_const _).mul ((bdd_const 1).add (reads_markMean P).bdd).sq

theorem I_tail (u : Cut) (b : ℕ) (B : ℝ) (hK : 0 < K) (hs : (primes P).Nonempty) :
    I u b (fun _ n => tail P B K n) ≤ b * tailCost P B K := by
  have hM := (reads_markMean P).bdd
  have h := I_mono u b ((bdd_const 1).add hM).sq
    ((bdd_const 2).add ((bdd_const 2).mul hM.sq)) (fun X n => by
      linarith only [sq_nonneg (1 - markMean P X n)])
  rw [I_add _ _ (bdd_const 2) ((bdd_const 2).mul hM.sq), I_const, I_const_mul _ _ _ hM.sq] at h
  change I u b (fun X n => (64 * B ^ 2 / K) * (1 + markMean P X n) ^ 2) ≤ _
  unfold tailCost
  rw [I_const_mul u b _ ((bdd_const 1).add hM).sq, mul_left_comm (b : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h' := I_markMean_sq u b hs
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h, h']

end Chowla.Combine

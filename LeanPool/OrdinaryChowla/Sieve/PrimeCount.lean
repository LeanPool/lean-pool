/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Band
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An elementary dyadic prime lower bound

We retain the top band in the Erdős argument for Bertrand's postulate, as
formalized in Mathlib.NumberTheory.Bertrand. The logarithmic cost of the
primes below the square root is at most n/12 once n ≥ 200^4. -/

@[expose] public section
open Finset Filter
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

private lemma binom_upper {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (primes n).card := by
  let S := (range (2 * n / 3 + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have h2n : 0 < 2 * n := by omega
  have hd : Disjoint S (primes n) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_primes.mp hq).1.1
    omega
  have factor : n.centralBinom = (∏ p ∈ S, f p) * (∏ p ∈ primes n, f p) := by
    rw [← prod_union hd]
    symm
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    refine prod_subset ?_ ?_
    · intro p hp
      rw [mem_range]
      rcases mem_union.mp hp with hp | hp
      · have := mem_range.mp (mem_filter.mp hp).1
        omega
      · have := (mem_primes.mp hp).1.2
        omega
    intro p hp hx
    unfold f
    by_cases hprime : p.Prime
    · have hlt : p < 2 * n := by
        have := mem_range.mp hp
        have hne : p ≠ 2 * n := by
          rintro rfl
          exact Nat.not_prime_mul (by decide) (by omega) hprime
        omega
      have hlo : 2 * n < 3 * p := by
        by_contra! h
        exact hx (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩))
      have hhi : p ≤ n := by
        by_contra! h
        exact hx (mem_union_right _ (mem_primes.mpr ⟨⟨h.le, hlt⟩, hprime⟩))
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hhi hlo, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  have hf (p : ℕ) : f p ≤ 2 * n := Nat.pow_factorization_choose_le h2n
  rw [factor]
  apply mul_le_mul'
  · calc
      _ ≤ ∏ p ∈ S, (if p ≤ Nat.sqrt (2 * n) then 2 * n else 1) * p := by
        refine prod_le_prod fun p hp => ?_
        have hp' := (mem_filter.mp hp).2
        split
        · exact (hf p).trans (Nat.le_mul_of_pos_right _ hp'.pos)
        · next h =>
          rw [one_mul]
          exact (pow_right_mono₀ hp'.one_lt.le
            (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge h)))).trans
              (pow_one p).le
      _ = (2 * n) ^ (S.filter (· ≤ Nat.sqrt (2 * n))).card * primorial (2 * n / 3) := by
        rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
        rfl
      _ ≤ _ := by
        refine mul_le_mul' (pow_right_mono₀ h2n ?_) (primorial_le_four_pow _)
        have hsub : S.filter (· ≤ Nat.sqrt (2 * n)) ⊆ Icc 1 (Nat.sqrt (2 * n)) := by
          intro p hp
          obtain ⟨hp, ht⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos, ht⟩
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  · simpa only [prod_const] using
      (prod_le_prod (s := primes n) (fun p _ => hf p))

private lemma log_four : 1 ≤ Real.log 4 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma sqrt_cost {x : ℝ} (hx : 200 ^ 4 ≤ x) :
    Real.log x + Real.sqrt (2 * x) * Real.log (2 * x) ≤ x / 12 := by
  have hx' : 0 < x := by linarith
  let y := Real.sqrt (Real.sqrt (2 * x))
  have hy : 200 ≤ y := by
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    linarith
  have hy' : 0 ≤ y := by linarith
  have hy2 : y ^ 2 = Real.sqrt (2 * x) := Real.sq_sqrt (by positivity)
  have hy4 : y ^ 4 = 2 * x := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hy2, Real.sq_sqrt (by positivity)]
  have h1 : Real.log (2 * x) ≤ 4 * y := by
    have h := Real.log_le_self hy'
    unfold y at h
    rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)] at h
    unfold y
    linarith
  calc
    _ ≤ 4 * y + y ^ 2 * (4 * y) := by
      rw [hy2]
      exact add_le_add ((Real.log_le_log hx' (by linarith : x ≤ 2 * x)).trans h1)
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ ≤ x / 12 := by
      have h2 : 1 ≤ y ^ 2 := by nlinarith only [hy]
      have h3 : 192 ≤ y := by linarith
      nlinarith only [hy4, mul_le_mul_of_nonneg_right h2 hy',
        mul_le_mul_of_nonneg_right h3 (show 0 ≤ y ^ 3 by positivity)]

/-- The fixed constant 8 is shared with the dyadic erasure budget. -/
theorem prime_count {P : ℕ} (hP : 200 ^ 4 ≤ P) :
    (P : ℝ) ≤ 8 * Real.log P * (primes P).card := by
  have h2 : 2 < P := by omega
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hp' : (2 : ℝ) ≤ P := by exact_mod_cast h2.le
  have hbin := (Nat.four_pow_lt_mul_centralBinom P (by omega)).le.trans
    (Nat.mul_le_mul_left P (binom_upper h2))
  have hreal : (4 : ℝ) ^ P ≤ (P : ℝ) * ((2 * (P : ℝ)) ^ Nat.sqrt (2 * P) *
      4 ^ (2 * P / 3) * (2 * (P : ℝ)) ^ (primes P).card) := by exact_mod_cast hbin
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hs : (Nat.sqrt (2 * P) : ℝ) ≤ Real.sqrt (2 * P) := by
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have ht : ((2 * P / 3 : ℕ) : ℝ) ≤ 2 * P / 3 := by
    exact Nat.cast_div_le.trans (by norm_cast)
  have hlog2 : Real.log (2 * P) ≤ 2 * Real.log P := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp']
  have hcost := sqrt_cost (show (200 : ℝ) ^ 4 ≤ P by exact_mod_cast hP)
  linarith only [hlog, hcost, mul_le_mul_of_nonneg_left log_four hp.le,
    mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * P)),
    mul_le_mul_of_nonneg_right ht (zero_le_one.trans log_four),
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (primes P).card)]

theorem eventually_prime_count :
    ∀ᶠ P : ℕ in atTop, (P : ℝ) ≤ 8 * Real.log P * (primes P).card :=
  (eventually_ge_atTop (200 ^ 4)).mono fun _ hP => prime_count hP

end Chowla.Sieve

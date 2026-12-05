/-
Copyright (c) 2026 The Colton Refactorable Pairs Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
# Elementary $\omega$-Bound and Squarefree Divisor-Count Formulas

This module establishes two elementary arithmetic ingredients:

1. `omega_bound`: For any $1 \le N < 2^{6 \cdot 2^B}$, the number $\omega(N)$ of distinct prime
   factors of $N$ satisfies $\omega(N) \le 2^{30} + \lfloor 2^B / 5 \rfloor$.
2. Exact divisor-count formulas for squarefree integers, their squares, and the two structured
   products $3^{2e} L_0^2$ and $2^k L_1 L_2$ appearing in the consecutive refactorable pair
   construction.
-/

@[expose] public section

namespace RefactorablePairs

/-- Elementary $\omega$-bound: if $1 \le N < 2^{6 \cdot 2^B}$, then the number of distinct prime
factors of $N$ satisfies $\omega(N) \le 2^{30} + \lfloor 2^B / 5 \rfloor$. -/
theorem omega_bound {N B : ℕ} (hN1 : 1 ≤ N) (hN2 : N < 2 ^ (6 * 2 ^ B)) :
    N.primeFactors.card ≤ 2 ^ 30 + 2 ^ B / 5 := by
  let S_small : Finset ℕ := N.primeFactors.filter (fun p => p ≤ 2 ^ 30)
  let S_large : Finset ℕ := N.primeFactors.filter (fun p => ¬ p ≤ 2 ^ 30)
  have hsplit : S_small.card + S_large.card = N.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p => p ≤ 2 ^ 30)
  have hsmall_le : S_small.card ≤ 2 ^ 30 := by
    have hsub : S_small ⊆ Finset.Icc 1 (2 ^ 30) := by
      intro p hp
      simp only [S_small, Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, hp.2⟩
    calc
      S_small.card ≤ (Finset.Icc 1 (2 ^ 30)).card := Finset.card_le_card hsub
      _ = 2 ^ 30 := by simp
  have hlarge_le : S_large.card ≤ 2 ^ B / 5 := by
    have hpow_le : (2 ^ 30) ^ S_large.card ≤ N := by
      calc
        (2 ^ 30) ^ S_large.card = ∏ _p ∈ S_large, 2 ^ 30 := (Finset.prod_const (2 ^ 30)).symm
        _ ≤ ∏ p ∈ S_large, p := by
          refine Finset.prod_le_prod fun p hp => ?_
          simp only [S_large, Finset.mem_filter] at hp
          omega
        _ ≤ ∏ p ∈ N.primeFactors, p := by
          refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
          intro p hp _
          exact (Nat.prime_of_mem_primeFactors hp).one_le
        _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
    have hpow_lt : 2 ^ (30 * S_large.card) < 2 ^ (6 * 2 ^ B) := by
      rw [pow_mul]
      exact lt_of_le_of_lt hpow_le hN2
    have hexp_lt : 30 * S_large.card < 6 * 2 ^ B :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
    omega
  omega

/-- Every prime factor of a squarefree natural number has multiplicity $1$. -/
lemma factorization_eq_one_of_squarefree {m p : ℕ} (hm : Squarefree m)
    (hp : p ∈ m.primeFactors) : m.factorization p = 1 := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hm0 : m ≠ 0 := hm.ne_zero
  have hge1 : 1 ≤ m.factorization p := Nat.Prime.factorization_pos_of_dvd hprime hm0 hdvd
  have hle1 : m.factorization p ≤ 1 := by
    by_contra hgt
    have h2le : 2 ≤ m.factorization p := by omega
    have hpow : p ^ 2 ∣ m :=
      dvd_trans (Nat.pow_dvd_pow p h2le) (Nat.ordProj_dvd m p)
    have hmul : p * p ∣ m := by simpa [sq] using hpow
    exact Nat.squarefree_iff_prime_squarefree.mp hm p hprime hmul
  omega

/-- A squarefree natural number $m$ has exactly $2^{\omega(m)}$ divisors. -/
theorem card_divisors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  rw [Nat.card_divisors hm.ne_zero]
  calc
    ∏ p ∈ m.primeFactors, (m.factorization p + 1) = ∏ _p ∈ m.primeFactors, 2 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [factorization_eq_one_of_squarefree hm hp]
    _ = 2 ^ m.primeFactors.card := Finset.prod_const 2

/-- The square $m^2$ of a squarefree natural number $m$ has exactly $3^{\omega(m)}$ divisors. -/
theorem card_divisors_sq_of_squarefree {m : ℕ} (hm : Squarefree m) :
    (m ^ 2).divisors.card = 3 ^ m.primeFactors.card := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hm20 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  rw [Nat.card_divisors hm20, Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
  calc
    ∏ p ∈ m.primeFactors, ((m ^ 2).factorization p + 1) = ∏ _p ∈ m.primeFactors, 3 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        factorization_eq_one_of_squarefree hm hp]
    _ = 3 ^ m.primeFactors.card := Finset.prod_const 3

/-- Exact divisor count of $3^{2e} L_0^2$ when $L_0$ is squarefree and coprime to $3$. -/
theorem card_divisors_three_pow_mul_sq {e L₀ : ℕ}
    (hsq : Squarefree L₀) (h3 : Nat.Coprime 3 L₀) :
    (3 ^ (2 * e) * L₀ ^ 2).divisors.card = (2 * e + 1) * 3 ^ L₀.primeFactors.card := by
  have hcop : (3 ^ (2 * e)).Coprime (L₀ ^ 2) := (h3.pow_left (2 * e)).pow_right 2
  rw [hcop.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_three, Finset.card_map,
    Finset.card_range, card_divisors_sq_of_squarefree hsq]

/-- Exact divisor count of $2^k L_1 L_2$ when $L_1, L_2$ are odd,
squarefree, and coprime. -/
theorem card_divisors_two_pow_mul_mul {k L₁ L₂ : ℕ}
    (hsq₁ : Squarefree L₁) (hsq₂ : Squarefree L₂)
    (h2₁ : Nat.Coprime 2 L₁) (h2₂ : Nat.Coprime 2 L₂) (h12 : L₁.Coprime L₂) :
    (2 ^ k * L₁ * L₂).divisors.card =
      (k + 1) * 2 ^ (L₁.primeFactors.card + L₂.primeFactors.card) := by
  have hcop1 : (2 ^ k).Coprime (L₁ * L₂) := (h2₁.mul_right h2₂).pow_left k
  rw [mul_assoc, hcop1.card_divisors_mul, h12.card_divisors_mul,
    Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range,
    card_divisors_of_squarefree hsq₁, card_divisors_of_squarefree hsq₂, ← pow_add]

end RefactorablePairs

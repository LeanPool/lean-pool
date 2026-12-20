/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Bound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Zero-axiom CRT prime-range theorem (`Primes.lean`)

We prove elementarily (using only Kummer's bound `p ^ v_p(C(2m, m)) ≤ 2m`, with no Prime Number
Theorem or Chebyshev theorem) that for every `n : ℕ`, the primes in `(n, 2 * n^3 + 3]` have
product strictly exceeding `2 ^ (n ^ 2)`.

Import DAG note: this file imports only `Mathlib`, so both `Modular.lean` and `Runtime.lean`
can import `GraphProof.Primes` without circular dependencies.
-/

@[expose] public section

open Finset
open scoped Nat

namespace GraphProof

/-- Explicit finite set of CRT prime moduli in `(n, 2 * n^3 + 3]`.
Adding `+ 3` handles `n = 0, 1` uniformly while keeping all moduli `≤ 2 * n^3 + 3`. -/
def crtPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (2 * n ^ 3 + 3)).filter Nat.Prime

theorem mem_crtPrimes {n p : ℕ} :
    p ∈ crtPrimes n ↔ n < p ∧ p ≤ 2 * n ^ 3 + 3 ∧ p.Prime := by
  simp [crtPrimes, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

theorem card_crtPrimes_le (n : ℕ) : (crtPrimes n).card ≤ 2 * n ^ 3 + 3 := by
  calc (crtPrimes n).card
      ≤ (Finset.Ioc n (2 * n ^ 3 + 3)).card := Finset.card_filter_le _ _
    _ = 2 * n ^ 3 + 3 - n := Nat.card_Ioc _ _
    _ ≤ 2 * n ^ 3 + 3 := Nat.sub_le _ _

/-! ### Elementary `Nat` inequalities for `n ≥ 4` (zero `Real` / `log`) -/

/-- `2 * n^3 + 1 ≤ 2 ^ (3 * n)` for all `n ≥ 1`.
Hint: induction on `n`; for the step use `2 * (n + 1)^3 + 1 ≤ 8 * (2 * n^3 + 1)` by `nlinarith`. -/
theorem two_mul_cube_add_one_le_pow {n : ℕ} (hn : 1 ≤ n) :
    2 * n ^ 3 + 1 ≤ 2 ^ (3 * n) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 2 * (k + 1) ^ 3 + 1 ≤ 8 * (2 * k ^ 3 + 1) := by
      have h2 : k ≤ k ^ 2 := by nlinarith
      have h3 : k ^ 2 ≤ k ^ 3 := by nlinarith
      nlinarith
    calc 2 * (k + 1) ^ 3 + 1
        ≤ 8 * (2 * k ^ 3 + 1) := hstep
      _ ≤ 8 * 2 ^ (3 * k) := Nat.mul_le_mul_left 8 ih
      _ = 2 ^ (3 * (k + 1)) := by ring

/-- Key exponent gap: `6 * n^2 + 3 * n < 2 * n^3` for all `n ≥ 4`. -/
theorem six_sq_add_three_lt_two_cube {n : ℕ} (hn : 4 ≤ n) :
    6 * n ^ 2 + 3 * n < 2 * n ^ 3 := by
  nlinarith

/-- For `n ≥ 4` and `m = n^3`, `(2*m + 1) * (2*m)^n * 2^(3*n^2) < 4^m`. -/
theorem central_binom_margin {n : ℕ} (hn : 4 ≤ n) :
    (2 * n ^ 3 + 1) * (2 * n ^ 3) ^ n * 2 ^ (3 * n ^ 2) < 4 ^ (n ^ 3) := by
  have h1 : 2 * n ^ 3 + 1 ≤ 2 ^ (3 * n) := two_mul_cube_add_one_le_pow (by omega)
  have h2 : (2 * n ^ 3) ^ n ≤ (2 ^ (3 * n)) ^ n := Nat.pow_le_pow_left (by omega) n
  have h3 : (2 * n ^ 3 + 1) * (2 * n ^ 3) ^ n ≤ 2 ^ (3 * n + 3 * n * n) := by
    calc (2 * n ^ 3 + 1) * (2 * n ^ 3) ^ n
        ≤ 2 ^ (3 * n) * (2 ^ (3 * n)) ^ n := Nat.mul_le_mul h1 h2
      _ = 2 ^ (3 * n + 3 * n * n) := by rw [← pow_mul, ← pow_add]
  have hexp : 3 * n + 3 * n * n + 3 * n ^ 2 < 2 * n ^ 3 := by
    have := six_sq_add_three_lt_two_cube hn
    nlinarith
  calc (2 * n ^ 3 + 1) * (2 * n ^ 3) ^ n * 2 ^ (3 * n ^ 2)
      ≤ 2 ^ (3 * n + 3 * n * n) * 2 ^ (3 * n ^ 2) := Nat.mul_le_mul_right _ h3
    _ = 2 ^ (3 * n + 3 * n * n + 3 * n ^ 2) := by rw [← pow_add]
    _ < 2 ^ (2 * n ^ 3) := Nat.pow_lt_pow_right (by decide) hexp
    _ = 4 ^ (n ^ 3) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]

/-! ### Central binomial lower bound and prime-power upper bound -/

/-- `4^m ≤ (2*m + 1) * (2*m).choose m`.
Hint: `4^m = 2^(2*m) = ∑ k ∈ range (2*m + 1), (2*m).choose k` (`Nat.sum_range_choose`),
and every term is `≤ (2*m).choose m` by `Nat.choose_le_middle` (since `(2*m)/2 = m`). -/
theorem four_pow_le_central_choose (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rwa [Nat.centralBinom_eq_two_mul_choose] at h
  -- SKELETON:
  -- rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← Nat.sum_range_choose]
  -- calc ∑ k ∈ range (2 * m + 1), (2 * m).choose k
  --     ≤ ∑ _k ∈ range (2 * m + 1), (2 * m).choose m :=
  --         Finset.sum_le_sum fun k _ => by
  --           simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using Nat.choose_le_middle k (2 * m)
  --   _ = (2 * m + 1) * (2 * m).choose m := by simp

/-- Kummer bound on prime-power divisors of `C(2m, m)`:
`p ^ (Nat.choose (2*m) m).factorization p ≤ 2 * m` for every prime `p` and `m ≥ 1`.
Check exact Mathlib lemma via `mathlib-scout` in `Mathlib/Data/Nat/Choose/Factorization.lean`
(e.g. `Nat.pow_factorization_choose_le` or `Nat.factorization_choose_le`). -/
theorem pow_factorization_central_choose_le {m p : ℕ} (hm : 1 ≤ m) :
    p ^ ((2 * m).choose m).factorization p ≤ 2 * m :=
  Nat.pow_factorization_choose_le (by omega)
  -- SKELETON:
  -- Apply Mathlib's `Nat.pow_factorization_choose_le` (with `2 * m ≠ 0`, `m ≤ 2 * m`).

/-- If `n ≥ 4`, `m = n^3`, and `p > n`, then `v_p(C(2m, m)) ≤ 3`,
because `p^4 ≥ (n+1)^4 > 2*n^3 = 2*m ≥ p ^ v_p(C(2m, m))`. -/
theorem factorization_central_choose_le_three {n p : ℕ} (hn : 4 ≤ n) (hp : n < p) :
    ((2 * n ^ 3).choose (n ^ 3)).factorization p ≤ 3 := by
  by_contra h
  replace h := not_le.mp h
  have hpow := pow_factorization_central_choose_le (m := n ^ 3) (p := p)
    (Nat.one_le_pow _ _ (by omega))
  have h1 : p ^ 4 ≤ p ^ ((2 * n ^ 3).choose (n ^ 3)).factorization p :=
    Nat.pow_le_pow_right (by omega) h
  have h2 : 2 * n ^ 3 < p ^ 4 := by
    have h3 : n ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h4 : 2 * n ^ 3 < n ^ 4 := by nlinarith [Nat.one_le_pow 3 n (by omega)]
    omega
  omega
  -- SKELETON:
  -- by_contra h; push_neg at h  (so 4 ≤ v)
  -- have hpow := pow_factorization_central_choose_le (m := n^3) (p := p) (by nlinarith)
  -- have h1 : p ^ 4 ≤ p ^ ((2 * n ^ 3).choose (n ^ 3)).factorization p :=
  --   Nat.pow_le_pow_right (by omega) h
  -- have h2 : 2 * n ^ 3 < p ^ 4 := by nlinarith  (since n + 1 ≤ p and 4 ≤ n)
  -- omega

/-- Main prime-product bound for `n ≥ 4`:
factor `C(2m, m) = ∏_{p ∈ primeFactors} p^{v_p}` into `p ≤ n` (at most `n` primes, each
contributing `≤ 2m`) and `p > n` (all lie in `crtPrimes n` since `p ≤ 2m`, each with `v_p ≤ 3`). -/
theorem prod_crtPrimes_gt_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    2 ^ (n ^ 2) < ∏ p ∈ crtPrimes n, p := by
  set m := n ^ 3 with hm
  set N := (2 * m).choose m with hN
  have hNpos : 0 < N := Nat.choose_pos (by omega)
  have hfac : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
    have := Nat.prod_factorization_pow_eq_self hNpos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  have hlo : ∏ p ∈ N.primeFactors.filter (· ≤ n), p ^ N.factorization p ≤ (2 * m) ^ n := by
    calc ∏ p ∈ N.primeFactors.filter (· ≤ n), p ^ N.factorization p
        ≤ ∏ _p ∈ N.primeFactors.filter (· ≤ n), (2 * m) := by
          apply Finset.prod_le_prod
          intro p hp
          exact pow_factorization_central_choose_le hm1
      _ = (2 * m) ^ (N.primeFactors.filter (· ≤ n)).card := by simp
      _ ≤ (2 * m) ^ n := by
          apply Nat.pow_le_pow_right (by omega)
          have hsub : N.primeFactors.filter (· ≤ n) ⊆ Finset.Icc 1 n := by
            intro p hp
            rw [Finset.mem_filter] at hp
            have := (Nat.prime_of_mem_primeFactors hp.1).one_lt
            rw [Finset.mem_Icc]; omega
          simpa using Finset.card_le_card hsub
  have hhi : ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ≤ n), p ^ N.factorization p
      ≤ (∏ p ∈ crtPrimes n, p) ^ 3 := by
    calc ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ≤ n), p ^ N.factorization p
        ≤ ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ≤ n), p ^ 3 := by
          apply Finset.prod_le_prod
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp.1).pos
            (factorization_central_choose_le_three hn (by omega))
      _ ≤ ∏ p ∈ crtPrimes n, p ^ 3 := by
          apply Finset.prod_le_prod_of_subset_of_one_le
          · intro p hp
            rw [Finset.mem_filter] at hp
            have hpr := Nat.prime_of_mem_primeFactors hp.1
            have hpos : 1 ≤ N.factorization p :=
              (hpr.factorization_pos_of_dvd hNpos.ne' (Nat.dvd_of_mem_primeFactors hp.1))
            have h1 : p ^ 1 ≤ p ^ N.factorization p := Nat.pow_le_pow_right hpr.pos hpos
            have h2 : p ^ N.factorization p ≤ 2 * m :=
              pow_factorization_central_choose_le hm1
            rw [pow_one] at h1
            rw [mem_crtPrimes]
            refine ⟨by omega, ?_, hpr⟩
            omega
          · intro p hp _
            exact Nat.one_le_pow _ _ (by have := (mem_crtPrimes.1 hp).1; omega)
      _ = (∏ p ∈ crtPrimes n, p) ^ 3 := Finset.prod_pow _ _ _
  have hNle : N ≤ (2 * m) ^ n * (∏ p ∈ crtPrimes n, p) ^ 3 := by
    calc N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := hfac.symm
      _ = (∏ p ∈ N.primeFactors.filter (· ≤ n), p ^ N.factorization p) *
          ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ≤ n), p ^ N.factorization p :=
          (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul hlo hhi
  by_contra hcon
  replace hcon := not_lt.mp hcon
  have hcube : (∏ p ∈ crtPrimes n, p) ^ 3 ≤ 2 ^ (3 * n ^ 2) := by
    calc (∏ p ∈ crtPrimes n, p) ^ 3 ≤ (2 ^ (n ^ 2)) ^ 3 := Nat.pow_le_pow_left hcon 3
      _ = 2 ^ (3 * n ^ 2) := by rw [← pow_mul]; ring_nf
  have hmar := central_binom_margin hn
  have h4 := four_pow_le_central_choose m
  have : (2 * m + 1) * N ≤ (2 * n ^ 3 + 1) * (2 * n ^ 3) ^ n * 2 ^ (3 * n ^ 2) := by
    calc (2 * m + 1) * N ≤ (2 * m + 1) * ((2 * m) ^ n * (∏ p ∈ crtPrimes n, p) ^ 3) :=
          Nat.mul_le_mul_left _ hNle
      _ ≤ (2 * m + 1) * ((2 * m) ^ n * 2 ^ (3 * n ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcube)
      _ = _ := by rw [hm]; ring
  exact lt_irrefl _ (lt_of_lt_of_le hmar (h4.trans this))
  -- SKELETON:
  -- set m := n ^ 3
  -- set N := (2 * m).choose m
  -- 1. hNpos : 0 < N := Nat.choose_pos (by omega)
  -- 2. Factor N = ∏ p ∈ N.primeFactors, p ^ N.factorization p
  --    (via `Nat.factorization_prod_pow_eq_self hNpos.ne'`)
  -- 3. Split `N.primeFactors` into `S_lo := N.primeFactors.filter (· ≤ n)`
  --    and `S_hi := N.primeFactors.filter (fun p => ¬ p ≤ n)`
  --    using `Finset.prod_filter_mul_prod_filter_not`.
  -- 4. Bound `∏ p ∈ S_lo, p ^ N.factorization p ≤ (2 * m) ^ n`:
  --    - each factor `≤ 2 * m` (`pow_factorization_central_choose_le`)
  --    - `S_lo ⊆ Finset.Icc 1 n` (since every `p ∈ N.primeFactors` has `1 ≤ p`), so `S_lo.card ≤ n`
  --    - `(2 * m) ^ S_lo.card ≤ (2 * m) ^ n` (since `1 ≤ 2 * m`).
  -- 5. Bound `∏ p ∈ S_hi, p ^ N.factorization p ≤ (∏ p ∈ crtPrimes n, p) ^ 3`:
  --    - each `p ∈ S_hi` has `N.factorization p ≤ 3` (`factorization_central_choose_le_three`)
  --      so `p ^ N.factorization p ≤ p ^ 3`.
  --    - `S_hi ⊆ crtPrimes n`: for `p ∈ S_hi`, `n < p`, `p.Prime`, and `p ≤ 2 * m ≤ 2 * m + 3`
  --      (since `p ^ 1 ≤ p ^ v_p(N) ≤ 2 * m`).
  --    - `∏ p ∈ S_hi, p ^ 3 ≤ ∏ p ∈ crtPrimes n, p ^ 3 = (∏ p ∈ crtPrimes n, p) ^ 3`
  --      (via `Finset.prod_le_prod_of_subset_of_one_le` and `Finset.prod_pow`).
  -- 6. Combine with `four_pow_le_central_choose m` and `central_binom_margin hn`:
  --    (2 * m + 1) * (2 * m) ^ n * 2 ^ (3 * n ^ 2)
  --      < 4 ^ m ≤ (2 * m + 1) * N
  --      ≤ (2 * m + 1) * ((2 * m) ^ n * (∏ p ∈ crtPrimes n, p) ^ 3).
  --    Cancel `(2 * m + 1) * (2 * m) ^ n > 0` to get
  --    `(2 ^ (n ^ 2)) ^ 3 < (∏ p ∈ crtPrimes n, p) ^ 3`.
  --    Take cube root (contradiction via `Nat.pow_le_pow_left` if `∏ ≤ 2 ^ (n^2)`).

theorem prod_crtPrimes_gt_of_subset {n : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p ∈ crtPrimes n)
    (h : 2 ^ (n ^ 2) < ∏ p ∈ S, p) : 2 ^ (n ^ 2) < ∏ p ∈ crtPrimes n, p :=
  lt_of_lt_of_le h (Finset.prod_le_prod_of_subset_of_one_le (fun _ hp => hS _ hp)
    (fun _ hp _ => (mem_crtPrimes.1 hp).2.2.one_lt.le))

/-- Universal CRT prime-product bound for ALL `n : ℕ` (cases `n = 0, 1, 2, 3` by `decide`). -/
theorem prod_crtPrimes_gt (n : ℕ) : 2 ^ (n ^ 2) < ∏ p ∈ crtPrimes n, p := by
  by_cases hn : 4 ≤ n
  · exact prod_crtPrimes_gt_of_four_le hn
  · have hn' : n ≤ 3 := by omega
    interval_cases n
    · refine prod_crtPrimes_gt_of_subset (S := {2, 3}) ?_ (by norm_num)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> rw [mem_crtPrimes] <;> norm_num
    · refine prod_crtPrimes_gt_of_subset (S := {2, 3, 5}) ?_ (by norm_num)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> rw [mem_crtPrimes] <;> norm_num
    · refine prod_crtPrimes_gt_of_subset (S := {3, 5, 7, 11}) ?_ (by norm_num)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rw [mem_crtPrimes] <;> norm_num
    · refine prod_crtPrimes_gt_of_subset (S := {5, 7, 11, 13}) ?_ (by norm_num)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rw [mem_crtPrimes] <;> norm_num

end GraphProof

/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# A totient weight for positive integers

Charge each maximal prime power its totient, except when that power equals two.
The estimates separate bounded prime powers from the larger ones.
-/

@[expose] public section

namespace NP13

/-- The prime power two contributes zero. Higher powers of two still contribute. -/
def charge (q : ℕ) := if 2 < q then q.totient else 0

/-- Sum the charges of the maximal prime powers in the integer. -/
def weight (N : ℕ) := ∑ p ∈ N.primeFactors, charge (p ^ N.factorization p)

theorem square_two (t : ℕ) (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  induction ht with
  | refl => decide
  | @step i hi ih =>
    have low := Nat.mul_le_mul_left i hi
    have pos := Nat.one_le_pow i 2 (by decide)
    rw [Nat.succ_mul, Nat.mul_succ, Nat.pow_succ]
    omega

/-- Once q is large, each block of 2m units pays for a factor of two. -/
theorem slow_pow {m q : ℕ} (hm : 0 < m)
    (hq : (4 * m) * (2 * m) ≤ q) : q ^ m ≤ 2 ^ (q / 2) := by
  let t := q / (2 * m)
  have p : 0 < 2 * m := by omega
  have low : 4 * m ≤ t := (Nat.le_div_iff_mul_le p).mpr hq
  have lt : q < 2 * m * (t + 1) := Nat.lt_mul_div_succ q p
  have enough : 2 * m * (t + 1) ≤ t * t := by
    calc
      _ ≤ 2 * m * (2 * t) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * m * t := by rw [← Nat.mul_assoc, Nat.mul_right_comm 2 m 2]
      _ ≤ t * t := Nat.mul_le_mul_right _ low
  have paid : t * m ≤ q / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    rw [Nat.mul_assoc, Nat.mul_comm m 2]
    exact Nat.div_mul_le_self _ _
  calc
    _ ≤ (2 ^ t) ^ m := Nat.pow_le_pow_left (lt.le.trans (enough.trans (square_two _ (by omega)))) _
    _ = _ := (Nat.pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) paid

theorem prime_half {p a : ℕ} (hp : Nat.Prime p) (ha : 0 < a) :
    p ^ a ≤ 2 * Nat.totient (p ^ a) := by
  cases a with
  | zero => omega
  | succ b =>
    rw [Nat.totient_prime_pow_succ hp, Nat.pow_succ, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)

/-- The small prime bases can be paid for by a constant depending only on m. -/
def cutoff (m : ℕ) := 4 * m * (2 * m)

theorem one_power {p a m : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hm : 0 < m) :
    (p ^ a) ^ m ≤
      2 ^ (charge (p ^ a) + if p ∈ Finset.range (cutoff m) then cutoff m * m else 0) := by
  by_cases big : cutoff m ≤ p ^ a
  · have gt : 2 < p ^ a := by
      have := Nat.mul_le_mul (show 4 ≤ 4 * m by omega) (show 2 ≤ 2 * m by omega)
      unfold cutoff at big
      omega
    refine (slow_pow hm big).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [charge, ite_eq_left gt]
    have := prime_half hp ha
    omega
  · have low := Nat.le_self_pow ha.ne' p
    rw [ite_eq_left (Finset.mem_range.mpr (show p < cutoff m by omega))]
    have aux := Nat.lt_two_pow_self (n := cutoff m)
    have le : p ^ a ≤ 2 ^ cutoff m := by omega
    exact (Nat.pow_le_pow_left le m).trans (by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))

theorem total_power {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    N ^ m ≤ 2 ^ (weight N + cutoff m * (cutoff m * m)) := by
  let u := N.primeFactors
  let v := Finset.range (cutoff m)
  let f : ℕ → ℕ := fun p => charge (p ^ N.factorization p)
  let g : ℕ → ℕ := fun p => if p ∈ v then cutoff m * m else 0
  have prime (p : ℕ) (mem : p ∈ u) := Nat.prime_of_mem_primeFactors mem
  have bound (p : ℕ) (mem : p ∈ u) : (p ^ N.factorization p) ^ m ≤ 2 ^ (f p + g p) :=
    one_power (prime p mem) ((prime p mem).factorization_pos_of_dvd hN.ne'
      (Nat.dvd_of_mem_primeFactors mem)) hm
  have expenses : ∑ p ∈ u, g p ≤ cutoff m * (cutoff m * m) := by
    unfold g
    rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    simpa [v] using (Finset.card_le_card (Finset.inter_subset_right (s₁ := u) (s₂ := v)))
  calc
    N ^ m = ∏ p ∈ u, (p ^ N.factorization p) ^ m := by
      rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hN.ne']
    _ ≤ ∏ p ∈ u, 2 ^ (f p + g p) := Finset.prod_le_prod bound
    _ = 2 ^ ((∑ p ∈ u, f p) + ∑ p ∈ u, g p) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left expenses _)

end NP13

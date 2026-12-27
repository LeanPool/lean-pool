/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.CostRules

/-!
# Multiplication and the weight floored at one

The step from two to four changes an uncharged prime power into a charged one.
The lower floor also handles products with zero total charge.
-/

namespace NP13

/-- Every nonzero summand costs at least two. -/
private theorem weight_ne_one (n : ℕ) : weight n ≠ 1 := by
  intro h
  suffices weight n = 0 by omega
  apply Finset.sum_eq_zero
  intro p hp
  have le : summand n p ≤ weight n :=
    Finset.single_le_sum (f := summand n) (fun _ _ => Nat.zero_le _) hp
  rw [h] at le
  unfold summand at le
  rcases charge_bound (Nat.pow_pos (Nat.pos_of_mem_primeFactors hp) (n := n.factorization p))
      with h0 | ⟨h2, _⟩
  · exact h0
  · omega

/-- Raise the exponent of p, keeping the cost r of all other primes fixed. -/
private theorem raise_exponent {p e r : ℕ} (hp : Nat.Prime p)
    (gap : charge (p ^ e) + r ≠ 1) :
    max 1 (charge (p ^ (e + 1)) + r) ≤ p * max 1 (charge (p ^ e) + r) := by
  have low := hp.two_le
  apply max_le
  · exact (le_max_left 1 _).trans (Nat.le_mul_of_pos_left _ hp.pos)
  cases e with
  | zero =>
    rw [Nat.pow_one, Nat.pow_zero, show charge 1 = 0 by decide, Nat.zero_add]
    have loss : charge p ≤ p - 1 := by
      unfold charge
      split
      · exact (Nat.totient_prime hp).le
      · exact Nat.zero_le _
    calc
      charge p + r ≤ (p - 1) * max 1 r + max 1 r :=
        Nat.add_le_add (loss.trans (Nat.le_mul_of_pos_right _ (by omega))) (le_max_right _ _)
      _ = _ := by rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
  | succ k =>
    by_cases old : 2 < p ^ (k + 1)
    · have new := old.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_succ (k + 1)))
      have paid : charge (p ^ (k + 1 + 1)) = p * charge (p ^ (k + 1)) := by
        rw [charge, ite_eq_left new, charge, ite_eq_left old, Nat.totient_prime_pow_succ hp,
          Nat.totient_prime_pow_succ hp, Nat.pow_succ', Nat.mul_assoc]
      rw [paid]
      refine Nat.le_trans ?_ (Nat.mul_le_mul_left p (le_max_right 1 _))
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left r hp.pos) _
    · -- The only free positive prime power is 2. Its successor costs 2.
      have self : p ≤ p ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) p
      have two : p = 2 := by omega
      have free : charge (p ^ (k + 1)) = 0 := by rw [charge, ite_eq_right old]
      have next : charge (p ^ (k + 1 + 1)) = 2 := by
        rw [Nat.pow_succ, show p ^ (k + 1) = 2 by omega, two]
        decide
      rw [free] at gap
      rw [next, free, two]
      omega

private theorem dilate_prime {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    max 1 (weight (p * n)) ≤ p * max 1 (weight n) := by
  let s := (p * n).primeFactors
  have pos := Nat.mul_pos hp.pos hn
  have mem : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_mul_right p n, pos.ne'⟩
  have sub : n.primeFactors ⊆ s := Nat.primeFactors_mono (Nat.dvd_mul_left n p) pos.ne'
  have rest : ∑ q ∈ s.erase p, summand (p * n) q = ∑ q ∈ s.erase p, summand n q := by
    apply Finset.sum_congr rfl
    intro q hq
    unfold summand
    rw [Nat.factorization_mul hp.ne_zero hn.ne', Finsupp.add_apply, hp.factorization,
      Finsupp.single_eq_of_ne (Finset.mem_erase.mp hq).1, Nat.zero_add]
  have first : summand (p * n) p = charge (p ^ (n.factorization p + 1)) := by
    unfold summand
    rw [Nat.factorization_mul hp.ne_zero hn.ne', Finsupp.add_apply, hp.factorization_self,
      Nat.add_comm 1]
  have old : weight n = charge (p ^ n.factorization p) + ∑ q ∈ s.erase p, summand n q := by
    rw [weight_over n sub, ← Finset.add_sum_erase s _ mem]
    rfl
  rw [show weight (p * n) = ∑ q ∈ s, summand (p * n) q from rfl,
    ← Finset.add_sum_erase s _ mem, first, rest, old]
  exact raise_exponent hp (by rw [← old]; exact weight_ne_one n)

/-- Multiplying a positive integer by a scales its cost, floored at one, by at most a. -/
public theorem weight_dilate {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    max 1 (weight (a * n)) ≤ a * max 1 (weight n) := by
  induction a using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a hp ih =>
    have pos := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left a p) ha
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact (dilate_prime hp (Nat.mul_pos pos hn)).trans (Nat.mul_le_mul_left _ (ih pos))

end NP13

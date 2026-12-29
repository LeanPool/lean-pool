/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.CostRules
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A totient bound for the weight

Each positive charge is at least two. This lets the product of the totients
bound the sum of the charges, including for an empty set of primes.
-/

@[expose] public section

namespace NP13

theorem sum_charges {s : Finset ℕ} (q : ℕ → ℕ) (pos : ∀ p ∈ s, 0 < q p) :
    (∑ p ∈ s, charge (q p)) ≤ ∏ p ∈ s, (q p).totient ∧
    ((∑ p ∈ s, charge (q p)) = 0 ∨ 2 ≤ ∑ p ∈ s, charge (q p)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have pa := pos a (Finset.mem_insert_self ..)
    have ps (p) (hp : p ∈ s) := pos p (Finset.mem_insert_of_mem hp)
    have h := Nat.totient_pos.mpr pa
    obtain ⟨le, gap⟩ := ih ps
    have h' : 0 < ∏ p ∈ s, (q p).totient :=
      Finset.prod_pos fun p hp => Nat.totient_pos.mpr (ps p hp)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rcases charge_bound pa with z | ⟨ge, eq⟩
    · have := Nat.mul_le_mul_right (∏ p ∈ s, (q p).totient) (show 1 ≤ (q a).totient from h)
      omega
    · refine ⟨?_, Or.inr (ge.trans (Nat.le_add_right ..))⟩
      rw [eq] at ge ⊢
      rcases gap with z | big
      · have := Nat.mul_le_mul_left (q a).totient h'
        omega
      · have aux := Nat.mul_le_mul_left (q a).totient (big.trans le)
        have aux' := Nat.mul_le_mul_right (∏ p ∈ s, (q p).totient) ge
        omega

theorem weight_phi {n : ℕ} (hn : 0 < n) :
    max 1 (weight n) ≤ n.totient := by
  refine max_le (Nat.totient_pos.mpr hn) ?_
  let q := fun p => p ^ n.factorization p
  have aux := (sum_charges (s := n.primeFactors) q
    (fun _ h => Nat.pow_pos (Nat.pos_of_mem_primeFactors h))).1
  refine aux.trans ?_
  rw [Nat.totient_eq_prod_factorization hn.ne', Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_le_prod
  intro p mem
  have hp := Nat.prime_of_mem_primeFactors mem
  have e := hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mem)
  unfold q
  rw [Nat.totient_prime_pow hp e]

end NP13

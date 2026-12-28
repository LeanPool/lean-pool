/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PeriodCost
public import Mathlib.Data.Nat.Factorization.LCM

/-!
# Weight under divisibility and least common multiples

Writing two sums over a common set of primes lets us compare their terms.
-/

@[expose] public section

namespace NP13

/-- The contribution of a given prime, zero when the prime is absent. -/
def summand (n p : ℕ) : ℕ := charge (p ^ n.factorization p)

theorem weight_over (n : ℕ) {s : Finset ℕ} (sub : n.primeFactors ⊆ s) :
    weight n = ∑ p ∈ s, summand n p := by
  apply Finset.sum_subset sub
  intro p _ hp
  have z : n.factorization p = 0 := by
    rw [← Nat.support_factorization] at hp
    exact Finsupp.notMem_support_iff.mp hp
  rw [show n.factorization p = 0 from z, Nat.pow_zero]
  decide

theorem weight_dvd {n m : ℕ} (hm : 0 < m) (dvd : n ∣ m) : weight n ≤ weight m := by
  rw [weight_over n (Nat.primeFactors_mono dvd hm.ne')]
  have hn := Nat.pos_of_dvd_of_pos dvd hm
  apply Finset.sum_le_sum
  intro p mem
  have le := (Nat.factorization_le_iff_dvd hn.ne' hm.ne').mpr dvd p
  have hp := Nat.pos_of_mem_primeFactors mem
  unfold summand charge
  split
  next gt =>
    rw [ite_eq_left (gt.trans_le (Nat.pow_le_pow_right hp le))]
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pow_pos hp))
      (Nat.totient_dvd_of_dvd (pow_dvd_pow p le))
  next => exact Nat.zero_le _

theorem weight_lcm {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    weight (n.lcm m) ≤ weight n + weight m := by
  have pos := Nat.lcm_pos hn hm
  rw [weight_over n (Nat.primeFactors_mono (Nat.dvd_lcm_left n m) pos.ne'),
      weight_over m (Nat.primeFactors_mono (Nat.dvd_lcm_right n m) pos.ne'),
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  unfold summand
  rw [Nat.factorization_lcm hn.ne' hm.ne', Finsupp.sup_apply]
  rcases Nat.le_total (n.factorization p) (m.factorization p) with a | a
  · rw [max_eq_right a]
    exact Nat.le_add_left ..
  · rw [max_eq_left a]
    exact Nat.le_add_right ..

theorem charge_bound {q : ℕ} (pos : 0 < q) :
    charge q = 0 ∨ (2 ≤ charge q ∧ charge q = q.totient) := by
  unfold charge
  split
  next h =>
    right
    refine ⟨?_, rfl⟩
    by_contra! small
    have dvd := Nat.dvd_two_of_totient_le_one pos (by omega)
    exact Nat.not_le_of_lt h (Nat.le_of_dvd (by decide) dvd)
  next => exact Or.inl rfl

end NP13

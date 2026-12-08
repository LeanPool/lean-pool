/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Ring

/-!
# The ratio `σ(n)/n` increases strictly along proper multiples

For `0 < d` and `2 ≤ k`, the divisors `e k` (`e ∣ d`) and `1` are distinct divisors of `d k`, so
`k σ(d) < σ(d k)`. Consequently, if `σ(b)/b = m/n` with `n` coprime to `m` and `σ(n) = m`, then
`b = n`: a number whose abundancy index is in lowest terms with numerator `σ(n)` is the only
number with that index (it is *solitary*), and if `m < σ(n)` no `b` has index `m/n`.

## Main statements

* `ArithmeticFunction.le_sigma_one`: `n ≤ σ(n)`.
* `ArithmeticFunction.mul_sigma_one_lt_sigma_one_mul`: `k σ(d) < σ(d k)` for `0 < d`, `2 ≤ k`.
* `ArithmeticFunction.mul_sigma_one_le_sigma_one_mul`: `k σ(d) ≤ σ(d k)` for all `d` and `k`.
* `ArithmeticFunction.eq_of_mul_sigma_one_eq`: if `n σ(b) = m b`, `n` is coprime to `m` and
  `σ(n) = m`, then `b = n`.
* `ArithmeticFunction.mul_sigma_one_ne_of_lt`: if `n` is coprime to `m` and `m < σ(n)`, then
  `n σ(b) ≠ m b` for every `b > 0`.
-/

public section

open Finset
open scoped ArithmeticFunction.sigma

namespace ArithmeticFunction

theorem le_sigma_one (b : ℕ) : b ≤ σ 1 b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [sigma_one_apply]
    exact single_le_sum (f := fun i ↦ i) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self b hb.ne')

theorem mul_sigma_one_lt_sigma_one_mul {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k) :
    k * σ 1 d < σ 1 (d * k) := by
  have hk0 : 0 < k := by omega
  have hinj : Set.InjOn (· * k) (d.divisors : Set ℕ) := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_right hk0 h
  have h1 : (1 : ℕ) ∉ d.divisors.image (· * k) := by
    intro h
    obtain ⟨e, _, he⟩ := mem_image.mp h
    have hdvd : k ∣ 1 := Dvd.intro_left e he
    have := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hsub : insert 1 (d.divisors.image (· * k)) ⊆ (d * k).divisors := by
    intro f hf
    rw [mem_insert] at hf
    rw [Nat.mem_divisors]
    refine ⟨?_, (Nat.mul_pos hd hk0).ne'⟩
    rcases hf with rfl | hf
    · exact one_dvd _
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hf
      exact mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) k
  calc k * σ 1 d = ∑ f ∈ d.divisors.image (· * k), f := by
        rw [sigma_one_apply, mul_sum, sum_image hinj]
        exact sum_congr rfl fun e _ ↦ Nat.mul_comm k e
    _ < 1 + ∑ f ∈ d.divisors.image (· * k), f := by omega
    _ = ∑ f ∈ insert 1 (d.divisors.image (· * k)), f := (sum_insert (f := fun i ↦ i) h1).symm
    _ ≤ σ 1 (d * k) := by
        rw [sigma_one_apply]
        exact sum_le_sum_of_subset hsub

theorem mul_sigma_one_le_sigma_one_mul {d k : ℕ} : k * σ 1 d ≤ σ 1 (d * k) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp
    · simp
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (mul_sigma_one_lt_sigma_one_mul hd hk).le

theorem exists_eq_mul_of_mul_sigma_one_eq {n m b : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n m)
    (h : n * σ 1 b = m * b) : ∃ k, b = n * k ∧ σ 1 (n * k) = m * k := by
  obtain ⟨k, rfl⟩ : n ∣ b := hcop.dvd_of_dvd_mul_left ⟨σ 1 b, h.symm⟩
  refine ⟨k, rfl, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [h]
  ring

theorem eq_of_mul_sigma_one_eq {n m b : ℕ} (hn : 0 < n) (hb : 0 < b) (hcop : Nat.Coprime n m)
    (hσ : σ 1 n = m) (h : n * σ 1 b = m * b) : b = n := by
  obtain ⟨k, rfl, hk⟩ := exists_eq_mul_of_mul_sigma_one_eq hn hcop h
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp at hb
    · simp
  · have hlt := mul_sigma_one_lt_sigma_one_mul hn hk2
    rw [hk, hσ, Nat.mul_comm k m] at hlt
    exact absurd hlt (lt_irrefl _)

theorem mul_sigma_one_ne_of_lt {n m b : ℕ} (hn : 0 < n) (hb : 0 < b) (hcop : Nat.Coprime n m)
    (hlt : m < σ 1 n) : n * σ 1 b ≠ m * b := by
  intro h
  obtain ⟨k, rfl, hk⟩ := exists_eq_mul_of_mul_sigma_one_eq hn hcop h
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hzero ↦ by simp [hzero] at hb
  have hle : k * σ 1 n ≤ σ 1 (n * k) := mul_sigma_one_le_sigma_one_mul
  rw [hk, Nat.mul_comm m k] at hle
  exact (not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_left hlt hk_pos)

end ArithmeticFunction

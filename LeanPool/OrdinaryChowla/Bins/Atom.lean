/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bins.Basic
public import LeanPool.OrdinaryChowla.Entropy.Slot
public import LeanPool.OrdinaryChowla.Sieve.PrimeCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conditional atom of the final prime

Keep all earlier choices fixed. If a prime belongs to the top band,
the last bin endpoint is confined to an interval of multiplicative
width four. This works for dyadic rounding and for integer rounding.
-/

@[expose] public section
noncomputable section

open Finset Chowla.Entropy Chowla.Law
open scoped BigOperators
namespace Chowla.Bins

private theorem one_band {P p : ℕ} {x : ℝ} (hP : 200 ^ 4 ≤ P)
    (hPx : (P : ℝ) ≤ x ^ 2) (hp : p ∈ primes P) :
    (𝔼 q ∈ primes P, if q = p then (1 : ℝ) else 0) * p ≤ 32 * Real.log x := by
  have hP0 : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hc : 0 < ((primes P).card : ℝ) :=
    by exact_mod_cast (card_pos.mpr ⟨p, hp⟩)
  have hlog := Real.log_le_log hP0 hPx
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hp' : (p : ℝ) < 2 * P := by exact_mod_cast (mem_primes.mp hp).1.2
  rw [expect_eq_sum_div_card, sum_ite_eq', ite_eq_left hp, div_mul_eq_mul_div,
    one_mul, div_le_iff₀ hc]
  linarith only [hp', Sieve.prime_count hP, mul_le_mul_of_nonneg_right hlog hc.le]

/-- The unconditional atom after choosing the last bin and then a uniform
prime in the resulting top band is at most 512 divided by p times V. -/
theorem top_prime_atom (s : Slot) (P : s.Label → ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hx : ∀ i, (200 : ℝ) ^ 4 * 2 ≤ (s.bin i).x ∧ X ≤ (s.bin i).x)
    (hP : ∀ i, (P i : ℝ) ≤ X * (s.bin i).x ∧ X * (s.bin i).x < 2 * (P i : ℝ))
    (p : ℕ) :
    (∑ i, s.prior i * (𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0)) * p ≤
      512 / s.V := by
  have hV := s.V_pos
  by_cases h0 : p = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    positivity
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let I := univ.filter (fun i => p ∈ primes (P i))
  have hmass : ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x ≤ 16 := by
    refine mass_log_le s I (y := (p : ℝ) / (2 * X)) (by positivity) fun i hi => ?_
    obtain ⟨hlo, hhi⟩ := (mem_primes.mp (mem_filter.mp hi).2).1
    have hlo' : (P i : ℝ) ≤ p := by exact_mod_cast hlo
    have hhi' : (p : ℝ) < 2 * P i := by exact_mod_cast hhi
    constructor
    · rw [div_le_iff₀ (by positivity : 0 < 2 * X)]
      linarith only [hhi', (hP i).1]
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * X)]
      linarith only [hlo', (hP i).2]
  let f (i : s.Label) := 𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0
  have hz (i : s.Label) (hi : i ∉ I) : f i = 0 := by
    have h : p ∉ primes (P i) := fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩)
    simp [f, expect_eq_sum_div_card, h]
  change (∑ i, s.prior i * f i) * p ≤ 512 / s.V
  rw [← sum_subset (subset_univ I) (fun i _ hi => by rw [hz i hi, mul_zero])]
  rw [le_div_iff₀ hV, sum_mul, sum_mul]
  calc
    _ ≤ ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x * 32 := by
      refine sum_le_sum fun i hi => ?_
      have hx0 := (s.bin i).x_pos
      have hsize : 200 ^ 4 ≤ P i := by
        have h : (200 : ℝ) ^ 4 ≤ P i := by
          linarith only [(hx i).1, (hP i).2, mul_le_mul_of_nonneg_right hX hx0.le]
        exact_mod_cast h
      have hsq : (P i : ℝ) ≤ (s.bin i).x ^ 2 :=
        (hP i).1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (hx i).2 hx0.le)
      have hb := one_band hsize hsq (mem_filter.mp hi).2
      calc
        _ = (s.bin i).mass * (f i * p) := by
          rw [Slot.prior]
          field_simp
        _ ≤ (s.bin i).mass * (32 * Real.log (s.bin i).x) :=
          mul_le_mul_of_nonneg_left hb (s.bin i).mass_pos.le
        _ = _ := by ring
    _ ≤ _ := by rw [← sum_mul]; linarith only [hmass]

end Chowla.Bins

/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic

/-! # Counting divisibility slices of positive prefixes -/

@[expose] public section

open Finset
namespace Chowla.Swap

/-- Sum on a divisibility slice after division by the divisor. -/
lemma sum_dvd_div (N d : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range N, if d ∣ i + 1 then f ((i + 1) / d) else 0) =
      ∑ i ∈ range (N / d), f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hd : d ∣ N + 1
    · rw [ite_eq_left hd, Nat.succ_div_of_dvd hd, sum_range_succ]
    · rw [ite_eq_right hd, Nat.succ_div_of_not_dvd hd, add_zero]

/-- The exact count on a prefix, with the natural quotient on the right. -/
lemma sum_dvd (N d : ℕ) :
    (∑ i ∈ range N, if d ∣ i + 1 then (1 : ℝ) else 0) = ((N / d : ℕ) : ℝ) := by
  simpa using sum_dvd_div N d (fun _ => 1)

/-- A pair of distinct prime labels singles out multiples of their product. -/
lemma sum_dvd_pair (N : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (∑ i ∈ range N, (if p ∣ i + 1 then (1 : ℝ) else 0) *
      (if q ∣ i + 1 then (1 : ℝ) else 0)) = ((N / (p * q) : ℕ) : ℝ) := by
  rw [← sum_dvd]
  refine sum_congr rfl fun i _ => ?_
  have hd : p * q ∣ i + 1 ↔ p ∣ i + 1 ∧ q ∣ i + 1 :=
    ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
      fun h => ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hpi : p ∣ i + 1 <;> by_cases hqi : q ∣ i + 1 <;> simp [hd, hpi, hqi]

end Chowla.Swap

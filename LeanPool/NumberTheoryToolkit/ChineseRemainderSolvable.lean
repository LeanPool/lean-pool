/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Solvability of two simultaneous congruences

Over the integers, the system `z ≡ p (mod a)`, `z ≡ q (mod b)` has a solution exactly when
`gcd a b` divides `p − q`; the moduli need not be coprime. A solution is `p − a·u·t`, where
`p − q = gcd(a, b)·t` and `u` is the Bézout coefficient of `a`. Also, the same remainder modulo
every element of a finite set of integers is the same remainder modulo their least common
multiple.

## Main statements

* `Int.exists_modEq_and_modEq_iff_gcd_dvd`: `(∃ z, z ≡ p [ZMOD a] ∧ z ≡ q [ZMOD b]) ↔
  gcd a b ∣ p − q`.
* `Int.forall_modEq_iff_modEq_finset_lcm`: `(∀ d ∈ s, z ≡ p [ZMOD d]) ↔ z ≡ p [ZMOD s.lcm id]`.
-/

public section

namespace Int

theorem exists_modEq_and_modEq_iff_gcd_dvd (a b p q : ℤ) :
    (∃ z, z ≡ p [ZMOD a] ∧ z ≡ q [ZMOD b]) ↔ (Int.gcd a b : ℤ) ∣ p - q := by
  constructor
  · rintro ⟨z, h1, h2⟩
    have e : p - q = (z - q) - (z - p) := by ring
    rw [e]
    exact Int.dvd_sub ((Int.gcd_dvd_right a b).trans (Int.modEq_iff_dvd.1 h2.symm))
      ((Int.gcd_dvd_left a b).trans (Int.modEq_iff_dvd.1 h1.symm))
  · rintro ⟨t, ht⟩
    have hg := Int.gcd_eq_gcd_ab a b
    refine ⟨p - a * Int.gcdA a b * t, Int.modEq_iff_dvd.2 ⟨Int.gcdA a b * t, by ring⟩,
      Int.modEq_iff_dvd.2 ⟨-(Int.gcdB a b * t), ?_⟩⟩
    rw [hg] at ht
    linear_combination -ht

theorem forall_modEq_iff_modEq_finset_lcm (s : Finset ℤ) (p z : ℤ) :
    (∀ d ∈ s, z ≡ p [ZMOD d]) ↔ z ≡ p [ZMOD s.lcm id] := by
  simp only [Int.modEq_iff_dvd]
  exact Finset.lcm_dvd_iff.symm

end Int

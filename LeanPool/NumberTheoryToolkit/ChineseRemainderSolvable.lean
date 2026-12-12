/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.ModEq
import TauCeti.Data.Int.ChineseRemainder

/-!
# Solvability of two simultaneous congruences

Tau Ceti's `Int.exists_modEq_and_modEq_iff_modEq_gcd` gives the compatibility criterion for
arbitrary integer moduli. We express that criterion as a divisibility statement and use
Mathlib's `Finset.lcm_dvd_iff` to combine a finite family of congruences with a fixed residue.

## Main statements

* `Int.exists_modEq_and_modEq_iff_gcd_dvd`: `(∃ z, z ≡ p [ZMOD a] ∧ z ≡ q [ZMOD b]) ↔
  gcd a b ∣ p − q`.
* `Int.forall_modEq_iff_modEq_finset_lcm`: `(∀ d ∈ s, z ≡ p [ZMOD d]) ↔ z ≡ p [ZMOD s.lcm id]`.
-/

public section

namespace Int

theorem exists_modEq_and_modEq_iff_gcd_dvd (a b p q : ℤ) :
    (∃ z, z ≡ p [ZMOD a] ∧ z ≡ q [ZMOD b]) ↔ (Int.gcd a b : ℤ) ∣ p - q := by
  rw [Int.exists_modEq_and_modEq_iff_modEq_gcd, Int.modEq_comm, Int.modEq_iff_dvd]

theorem forall_modEq_iff_modEq_finset_lcm (s : Finset ℤ) (p z : ℤ) :
    (∀ d ∈ s, z ≡ p [ZMOD d]) ↔ z ≡ p [ZMOD s.lcm id] := by
  simp only [Int.modEq_iff_dvd]
  exact Finset.lcm_dvd_iff.symm

end Int

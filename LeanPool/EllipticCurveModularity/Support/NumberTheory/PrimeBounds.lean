/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.Cofinite

/-! # Cofinite prime bounds and residue arithmetic -/

public section

namespace OAI.NumberTheory.RankCircuits

open Filter

/-- All but finitely many primes are strictly greater than any fixed natural number. -/
theorem eventually_prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h := (Subtype.val_injective (p := Nat.Prime)).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h
  exact h.eventually (eventually_gt_atTop n)

/-- Two is nonzero in the residue ring of a modulus greater than two. -/
theorem two_ne_zero_zmod {modulus : ℕ} (h : 3 ≤ modulus) : (2 : ZMod modulus) ≠ 0 := by
  simpa using mt (ZMod.natCast_eq_zero_iff 2 modulus).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) h)

end OAI.NumberTheory.RankCircuits

/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for Lean Pool.

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Parity

/-! # Finite binary Goldbach -/

@[expose] public section

namespace TernaryGoldbach

/-- The natural number `n` is a sum of two primes. -/
def IsSumOfTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- Binary Goldbach for even `n` with `4 ≤ n ≤ N`. -/
def BinaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n ≤ N → IsSumOfTwoPrimes n

end TernaryGoldbach

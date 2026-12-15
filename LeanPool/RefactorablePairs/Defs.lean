/-
Copyright (c) 2026 The Formal Conjectures Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
The definition Nat.IsRefactorable and its basic API are adapted from
FormalConjecturesForMathlib/NumberTheory/Refactorable.lean.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0.

-/

module

public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Refactorable numbers

A positive integer $n \ge 1$ is *refactorable* (or a *$\tau$-number*, OEIS A033950) when its
divisor count `n.divisors.card` divides $n$.

*References:*
- [Wikipedia, Refactorable number](https://en.wikipedia.org/wiki/Refactorable_number)
- [OEIS A033950](https://oeis.org/A033950)
-/

@[expose] public section

namespace Nat

/-- A positive integer $n \ge 1$ is refactorable when `n.divisors.card` divides $n$. The bound
`1 ≤ n` excludes `n = 0`, where Mathlib sets `(0 : ℕ).divisors = ∅` and `0 ∣ 0` holds. -/
def IsRefactorable (n : ℕ) : Prop :=
  1 ≤ n ∧ n.divisors.card ∣ n

instance instDecidablePredIsRefactorable : DecidablePred IsRefactorable :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

@[simp]
theorem not_isRefactorable_zero : ¬ IsRefactorable 0 := by
  decide

@[simp]
theorem isRefactorable_one : IsRefactorable 1 := by
  decide

@[simp]
theorem isRefactorable_two : IsRefactorable 2 := by
  decide

theorem IsRefactorable.pos {n : ℕ} (h : n.IsRefactorable) : 0 < n :=
  h.1

/-- For every prime $p$, $p^{p - 1}$ is refactorable, since $\tau(p^{p - 1}) = p \mid p^{p - 1}$. -/
theorem isRefactorable_prime_pow_pred {p : ℕ} (hp : p.Prime) :
    (p ^ (p - 1)).IsRefactorable := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨Nat.one_le_pow _ _ hp.pos, ?_⟩
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.sub_add_cancel (by omega)]
  exact dvd_pow_self p (by omega)

/-- The product of two coprime refactorable integers is refactorable, by multiplicativity of the
divisor count function. -/
theorem IsRefactorable.mul_of_coprime {a b : ℕ} (ha : a.IsRefactorable) (hb : b.IsRefactorable)
    (hcop : a.Coprime b) : (a * b).IsRefactorable := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  rw [hcop.card_divisors_mul]
  exact mul_dvd_mul ha.2 hb.2

end Nat

/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RowlandPrimes.Basic
public import LeanPool.RowlandPrimes.Sequence
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_rowland_diff_eq_one_or_prime :
    ∀ {n : ℕ},
      2 ≤ n → RowlandPrimes.rowlandDiff n = 1 ∨ Nat.Prime (RowlandPrimes.rowlandDiff n) :=
  _root_.RowlandPrimes.rowland_diff_eq_one_or_prime

public theorem problem_increment_eq_one_or_minFac :
    ∀ {a : ℕ → ℕ} {n₀ N : ℕ},
      RowlandPrimes.SatisfiesRecurrence a n₀ →
        n₀ ≤ N →
          RowlandPrimes.IsCheckpoint a N →
            ∀ {n : ℕ},
              N ≤ n →
                a (n + 1) = a n + 1 ∨
                  ∃ (M : ℕ),
                    n₀ ≤ M ∧
                      RowlandPrimes.IsCheckpoint a M ∧
                        n + 1 = RowlandPrimes.next M ∧ a (n + 1) = a n + (2 * M - 1).minFac :=
  _root_.RowlandPrimes.increment_eq_one_or_minFac

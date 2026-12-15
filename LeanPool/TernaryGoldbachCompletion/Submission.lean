/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.TernaryGoldbachCompletion.CompletedGoldbach
meta import LeanPoolLinters.Challenge

/-! # Ternary Goldbach and the finite binary Goldbach bound -/

challenge_pair

public theorem problem_ternary_goldbach :
    ∀ n : ℕ, Odd n → 5 < n → TernaryGoldbach.IsSumOfThreePrimes n :=
  CompletedGoldbach.ternary_goldbach

public theorem problem_binary_goldbach_up_to :
    ∀ n : ℕ, Even n → 4 ≤ n → n ≤ 564386325504 → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n :=
  SmallGoldbach.ProductPrefix564386325504.binaryGoldbachUpTo

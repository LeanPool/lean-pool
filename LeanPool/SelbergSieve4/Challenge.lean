/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SelbergSieve4.MainResults
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fundamental_theorem_simple :
    ∀ (s : SelbergSieve),
      s.siftedSum ≤
        s.totalMass / s.selbergBoundingSum +
          ∑ d ∈ s.prodPrimes.divisors,
            if (↑d : ℝ) ≤ s.level then
              HPow.hPow (β := ℕ) (3 : ℝ)
                  ((ArithmeticFunction.cardDistinctFactors : ℕ → ℕ) d : ℕ) *
                |s.rem d|
            else 0 :=
  sorry

public theorem problem_primeCounting_isBigO_atTop :
    Asymptotics.IsBigO (E := ℝ) (F := ℝ) Filter.atTop (fun (N : ℕ) ↦ (↑N.primeCounting : ℝ))
      fun (N : ℕ) ↦ (↑N : ℝ) / Real.log (↑N : ℝ) :=
  sorry

public theorem problem_primesBetween_le :
    ∀ (x y z : ℝ),
      0 < x →
        0 < y →
          1 < z →
            (↑(Set.ncard (α := ℕ) {p : ℕ | x ≤ (↑p : ℝ) ∧ (↑p : ℝ) ≤ x + y ∧ Nat.Prime p}) :
                ℝ) ≤
              2 * y / Real.log z + 6 * z * (1 + Real.log z) ^ 3 :=
  sorry

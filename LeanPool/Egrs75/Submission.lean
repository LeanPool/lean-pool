/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Egrs75.BadPrefixRoute
public import LeanPool.Egrs75.MuFinish
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_egrs_two_prime_mu :
    ∀ {p q : ℕ},
      Nat.Prime p →
        Nat.Prime q →
          Odd p →
            Odd q → p ≠ q → Set.Infinite (α := ℕ) {n | ¬p ∣ n.centralBinom ∧ ¬q ∣ n.centralBinom} :=
  _root_.Egrs75.MuFinish.egrs_two_prime_mu

public theorem problem_egrs_two_prime_finish :
    ∀ {p q : ℕ},
      Nat.Prime p →
        Nat.Prime q →
          Odd p →
            Odd q → p ≠ q → Set.Infinite (α := ℕ) {n | ¬p ∣ n.centralBinom ∧ ¬q ∣ n.centralBinom} :=
  _root_.Egrs75.Finish.egrs_two_prime_finish

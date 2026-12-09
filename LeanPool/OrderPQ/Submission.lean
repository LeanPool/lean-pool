/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OrderPQ.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_card_eq_prime_mul_prime_and_not_isCyclic_iff :
    ∀ {p q : ℕ} [_hp : Fact (Nat.Prime p)] [_hq : Fact (Nat.Prime q)],
      (∃ (G : Type) (_x : Group G), Nat.card G = p * q ∧ ¬IsCyclic G) ↔
        p = q ∨ p ∣ q - 1 ∨ q ∣ p - 1 :=
  _root_.OrderPQ.exists_card_eq_prime_mul_prime_and_not_isCyclic_iff

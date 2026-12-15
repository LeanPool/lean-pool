/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BealConjecture.FermatLastTheorem
meta import LeanPoolLinters.Challenge

/-! # Challenges for Beal’s conjecture and Fermat’s Last Theorem -/

challenge_pair

public theorem problem_beal_conjecture :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z → a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c :=
  OAI.NumberTheory.Beal.conjecture

public theorem problem_beal_conjecture_gcd :
    ∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
      A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id :=
  BealConjecture.beal_conjecture

public theorem problem_fermat_last_theorem : ∀ n ≥ 3, FermatLastTheoremFor n :=
  OAI.NumberTheory.Beal.fermatLastTheorem

/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SingularModuli.QuadraticOrder.Prime.Inert
public import LeanPool.SingularModuli.QuadraticOrder.Prime.Split
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_prime_inert_iff :
    ∀ {d : ℤ} {p : ℕ} [Fact (Nat.Prime p)],
      p ≠ 2 →
        d % 4 = 0 ∨ d % 4 = 1 →
          (Ideal.IsMaximal (α := QuadraticOrder d) (Ideal.span {(↑p : QuadraticOrder d)}) ↔
            legendreSym p d = -1) :=
  _root_.QuadraticOrder.prime_inert_iff

public theorem problem_prime_split_iff :
    ∀ {d : ℤ} {p : ℕ} [Fact (Nat.Prime p)],
      p ≠ 2 →
        d % 4 = 0 ∨ d % 4 = 1 →
          (Ideal.IsRadical (R := QuadraticOrder d) (Ideal.span {(↑p : QuadraticOrder d)}) ∧
              ¬Ideal.IsMaximal (α := QuadraticOrder d)
                  (Ideal.span {(↑p : QuadraticOrder d)}) ↔
            legendreSym p d = 1) :=
  _root_.QuadraticOrder.prime_split_iff

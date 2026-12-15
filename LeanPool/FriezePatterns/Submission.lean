/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FriezePatterns.Chapter1
public import LeanPool.FriezePatterns.Chapter2
public import LeanPool.FriezePatterns.Chapter3
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main3 :
    ∀ (n : ℕ),
      n ≠ 0 →
        ∃ (g : ℕ × ℕ → ℚ) (_ : arith_fp g n) (b : ℕ × ℕ),
          (∀ (f : ℕ × ℕ → ℚ), arith_fp f n → ∀ (a : ℕ × ℕ), f a ≥ g b → f a = g b) ∧
            g b = (↑(Nat.fib n) : ℚ) :=
  _root_.main3

public theorem problem_FluteBounded :
    ∀ n > 0, ∀ (f : flute n), ∀ i ≤ n - 1, f.a i ≤ Nat.fib n :=
  _root_.FluteBounded

public theorem problem_glideSymm.{u_1} :
    ∀ (F : Type u_1) [Field F] (f : ℕ × ℕ → F) (n : ℕ) [nzPattern_n F f n],
      ∀ i ≤ n + 1, ∀ (m : ℕ), f (n + 1 - i, m + i) = f (i, m) :=
  _root_.glideSymm

public theorem problem_translationInvariance.{u_1} :
    ∀ (F : Type u_1) [Field F] (f : ℕ × ℕ → F) (n : ℕ) [nzPattern_n F f n],
      ∀ i ≤ n + 1, ∀ (m : ℕ), f (i, m) = f (i, m + n + 1) :=
  _root_.translationInvariance

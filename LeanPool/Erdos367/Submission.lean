/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos367.K3AbcUpperBound
public import LeanPool.Erdos367.PellLimsup
public import LeanPool.Erdos367.RFullLowerBound
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_erdos_367_k3 :
    Erdos367.ABCConjecture →
      ∀ (ε : ℝ),
        0 < ε →
          ∃ C',
            0 < C' ∧
              ∀ (n : ℕ),
                0 < n →
                  (↑(Erdos367.Nat.powerfulPart n * Erdos367.Nat.powerfulPart (n + 1) *
                          Erdos367.Nat.powerfulPart (n + 2)) :
                      ℝ) ≤
                    C' * HPow.hPow (α := ℝ) (↑n : ℝ) (2 + ε) :=
  _root_.Erdos367.erdos_367_k3

public theorem problem_erdos367_iv :
    ∀ {r q : ℕ},
      Odd r →
        0 < r →
          2 ≤ q →
            ((q ^ r - 1) ^ r) ^ (r + 1) <
              (RFullOdd.rFullPart r ((q ^ r - 1) ^ r) *
                  RFullOdd.rFullPart r ((q ^ r - 1) ^ r + 1)) ^
                r :=
  _root_.RFullOdd.erdos367_iv

public theorem problem_erdos367 :
    ∀ (M : ℝ) (N : ℕ),
      ∃ n,
        N ≤ n ∧
          HMul.hMul (α := ℝ) (↑(Erdos367.powerfulPart n) : ℝ)
                (↑(Erdos367.powerfulPart (n + 1)) : ℝ) *
              (↑(Erdos367.powerfulPart (n + 2)) : ℝ) >
            M * HPow.hPow (α := ℝ) (↑n : ℝ) 2 * Real.log (↑n : ℝ) :=
  _root_.Erdos367.erdos367

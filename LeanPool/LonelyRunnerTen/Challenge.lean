/-
Copyright (c) 2026 David H. Silver and the Formal Conjectures Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver, The Formal Conjectures Authors
-/
module

public import LeanPool.LonelyRunnerTen
meta import LeanPoolLinters.Challenge

/-! # Main theorems for the lonely runner conjecture up to ten runners -/

challenge_pair

public theorem problem_lrc_five :
    LonelyRunner.LRC 5 :=
  sorry

public theorem problem_lrc_six :
    LonelyRunner.LRC 6 :=
  sorry

public theorem problem_lrc_seven :
    LonelyRunner.LRC 7 :=
  sorry

public theorem problem_lrc_eight :
    LonelyRunner.LRC 8 :=
  sorry

public theorem problem_lrc_nine :
    LonelyRunner.LRC 9 :=
  sorry

public theorem problem_hypH_ten :
    LonelyRunner.HypH 10 :=
  sorry

public theorem problem_up_to_five_runners :
    ∀ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 4),
      LonelyRunnerConjecture.deltaGap n ≥ 1 / ((n : ℝ) + 1) :=
  sorry

public theorem problem_up_to_ten_runners :
    ∀ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 9),
      LonelyRunnerConjecture.deltaGap n ≥ 1 / ((n : ℝ) + 1) :=
  sorry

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
  LonelyRunner.lrc_five

public theorem problem_lrc_six :
    LonelyRunner.LRC 6 :=
  LonelyRunner.lrc_six

public theorem problem_lrc_seven :
    LonelyRunner.LRC 7 :=
  LonelyRunner.lrc_seven

public theorem problem_lrc_eight :
    LonelyRunner.LRC 8 :=
  LonelyRunner.lrc_eight

public theorem problem_lrc_nine :
    LonelyRunner.LRC 9 :=
  LonelyRunner.lrc_nine

public theorem problem_hypH_ten :
    LonelyRunner.HypH 10 :=
  LonelyRunner.hypH_ten

public theorem problem_up_to_five_runners :
    ∀ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 4),
      LonelyRunnerConjecture.deltaGap n ≥ 1 / ((n : ℝ) + 1) :=
  LonelyRunnerConjecture.lonely_runner_conjecture.variants.up_to_five_runners

public theorem problem_up_to_ten_runners :
    ∀ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 9),
      LonelyRunnerConjecture.deltaGap n ≥ 1 / ((n : ℝ) + 1) :=
  LonelyRunnerConjecture.lonely_runner_conjecture.variants.up_to_ten_runners

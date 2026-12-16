/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_chenciner_montgomery :
    ∃ (x : ℝ → ℂ) (T : ℝ), Figure8.IsFigureEight 3 x T :=
  _root_.Figure8.chenciner_montgomery

public theorem problem_figure_eight_convex_lobes :
    ∃ (x : ℝ → ℂ) (T : ℝ), Figure8.IsFigureEight 3 x T ∧
      ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧ frontier K = x '' Set.Icc 0 (T / 2) :=
  _root_.Figure8.figure_eight_convex_lobes

public theorem problem_figure_eight_near_demo :
    ∃ (x : ℝ → ℂ) (T : ℝ), Figure8.IsFigureEight 3 x T ∧
      ∀ t : ℝ, ‖x t - Figure8.demoCurve (2 * Real.pi * t / T)‖ ≤ 1 / 100 :=
  _root_.Figure8.figure_eight_near_demo

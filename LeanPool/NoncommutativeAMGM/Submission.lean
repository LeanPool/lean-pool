/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NoncommutativeAMGM.CubicBound
public import LeanPool.NoncommutativeAMGM.QuadraticBound
public import LeanPool.NoncommutativeAMGM.RoundedLowerBound
public import LeanPool.NoncommutativeAMGM.SineBound
public import LeanPool.NoncommutativeAMGM.StrengthenedLowerBound
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_withoutReplacementMean_quadratic_bounds :
    ∀ {n m dim : ℕ},
      1 ≤ m →
        m ≤ n →
          2 * ((m + 1) / 2) ^ 2 ≤ n →
            ∀ (A : Fin n → Matrix (Fin dim) (Fin dim) ℝ),
              NoncommutativeAMGM.Admissible A →
                NoncommutativeAMGM.LoewnerLE (-1)
                    (NoncommutativeAMGM.withoutReplacementMean n m A) ∧
                  NoncommutativeAMGM.LoewnerLE
                    (NoncommutativeAMGM.withoutReplacementMean n m A) 1 :=
  _root_.NoncommutativeAMGM.withoutReplacementMean_quadratic_bounds

public theorem problem_withoutReplacementMean_rounded_lower :
    ∀ {n m dim : ℕ},
      1 ≤ m →
        m ≤ n →
          4 * m ^ 2 ≤ n →
            ∀ (A : Fin n → Matrix (Fin dim) (Fin dim) ℝ),
              NoncommutativeAMGM.Admissible A →
                NoncommutativeAMGM.LoewnerLE (-(1 - 1 / (2 * (↑m : ℝ))) • 1)
                  (NoncommutativeAMGM.withoutReplacementMean n m A) :=
  _root_.NoncommutativeAMGM.withoutReplacementMean_rounded_lower

public theorem problem_withoutReplacementMean_endpoint_lower :
    ∀ {n m dim : ℕ},
      1 ≤ m →
        m ≤ n →
          2 * ((m + 1) / 2) ^ 2 ≤ n →
            ∀ (A : Fin n → Matrix (Fin dim) (Fin dim) ℝ),
              NoncommutativeAMGM.Admissible A →
                NoncommutativeAMGM.LoewnerLE (-(1 - 1 / (↑m : ℝ)) • 1)
                  (NoncommutativeAMGM.withoutReplacementMean n m A) :=
  _root_.NoncommutativeAMGM.withoutReplacementMean_endpoint_lower

public theorem problem_withoutReplacementMean_sine_bounds :
    ∀ {n m dim : ℕ},
      1 ≤ m →
        2 * ((m + 1) / 2) ≤ n →
          (↑((m + 1) / 2) : ℝ) - 1 ≤ (↑n : ℝ) * Real.sin (Real.pi / (2 * (↑m : ℝ))) ^ 2 →
            ∀ (A : Fin n → Matrix (Fin dim) (Fin dim) ℝ),
              NoncommutativeAMGM.Admissible A →
                NoncommutativeAMGM.LoewnerLE (-1)
                    (NoncommutativeAMGM.withoutReplacementMean n m A) ∧
                  NoncommutativeAMGM.LoewnerLE
                    (NoncommutativeAMGM.withoutReplacementMean n m A) 1 :=
  _root_.NoncommutativeAMGM.withoutReplacementMean_sine_bounds

public theorem problem_withoutReplacementMean_cubic_bounds :
    ∀ {n m dim : ℕ},
      1 ≤ m →
        m ≤ n →
          m ^ 3 ≤ 2 * n →
            ∀ (A : Fin n → Matrix (Fin dim) (Fin dim) ℝ),
              NoncommutativeAMGM.Admissible A →
                NoncommutativeAMGM.LoewnerLE (-1)
                    (NoncommutativeAMGM.withoutReplacementMean n m A) ∧
                  NoncommutativeAMGM.LoewnerLE
                    (NoncommutativeAMGM.withoutReplacementMean n m A) 1 :=
  _root_.NoncommutativeAMGM.withoutReplacementMean_cubic_bounds

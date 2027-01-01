/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.SevenCosines
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_affine_cosines :
    ∀ (a b : ℝ) (_ : a * b ≠ 0),
      let S := {x : ℝ | (∃ r : ℚ, x = Real.cos (2 * Real.pi * r)) ∧
        ∃ r : ℚ, a + b * x = Real.cos (2 * Real.pi * r)}
      let φ := (1 + Real.sqrt 5) / 2
      S.encard ≤ 7 ∧
        (S.encard = 7 ↔ ({2 * |a|, 2 * |a / b|} : Set ℝ) = {1, φ} ∨
          ({2 * |a|, 2 * |a / b|} : Set ℝ) = {1, φ⁻¹}) :=
  Sept.affine_cosines

public theorem problem_extremal_lines :
    {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ (Sept.solutions p.1 p.2).encard = 7}.encard = 16 :=
  Sept.extremal_lines

public theorem problem_roots_of_unity :
    ∀ (a b : ℝ) (_ : a * b ≠ 0),
      let P := {p : ℂ × ℂ | (∃ n : ℕ, 0 < n ∧ p.1^n = 1) ∧
        (∃ n : ℕ, 0 < n ∧ p.2^n = 1) ∧
        p.2 + p.2⁻¹ = 2 * (a : ℂ) + (b : ℂ) * (p.1 + p.1⁻¹)}
      let φ := (1 + Real.sqrt 5) / 2
      P.encard ≤ 26 ∧
        (P.encard = 26 ↔ ({2 * |a|, 2 * |a / b|} : Set ℝ) = {1, φ} ∨
          ({2 * |a|, 2 * |a / b|} : Set ℝ) = {1, φ⁻¹}) :=
  Sept.roots_of_unity

public theorem problem_other_pairs :
    ∀ {a b : ℝ} (_ : a * b ≠ 0) (_ : ¬Sept.Special a b),
      (Sept.pairs a b).encard ≤ 24 :=
  Sept.other_pairs

public theorem problem_extremal_parametrization :
    ∀ (a b : ℝ) (_ : a * b ≠ 0),
      (Sept.solutions a b).encard = 7 ↔ (a, b) ∈ Set.range Sept.line :=
  Sept.extremal_parametrization

public theorem problem_extremal_root_lines :
    {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ (Sept.pairs p.1 p.2).encard = 26}.encard = 16 :=
  Sept.extremal_root_lines

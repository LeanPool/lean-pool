/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CGMS.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ramseyNumber_le_four_sub_pow :
    ∀ᶠ (k : ℕ) in Filter.atTop, (↑(SimpleGraph.ramseyNumber ![k, k]) : ℝ) ≤ (4 - 1 / 2000) ^ k :=
  _root_.SimpleGraph.ramseyNumber_le_four_sub_pow

public theorem problem_ramseyNumber_le_four_sub_pow_paulson :
    ∀ᶠ (k : ℕ) in Filter.atTop, (↑(SimpleGraph.ramseyNumber ![k, k]) : ℝ) ≤ (4 - 134e-5) ^ k :=
  _root_.SimpleGraph.ramseyNumber_le_four_sub_pow_paulson

public theorem problem_ramseyNumber_le_four_sub_pow_sharp :
    ∀ᶠ (k : ℕ) in Filter.atTop, (↑(SimpleGraph.ramseyNumber ![k, k]) : ℝ) ≤ (4 - 1 / 519) ^ k :=
  _root_.SimpleGraph.ramseyNumber_le_four_sub_pow_sharp

public theorem problem_ramseyNumber_le_exp_mul_choose_of_le_tenth :
    ∀ {γ₀ : ℝ},
      0 < γ₀ →
        ∀ᶠ (l : ℕ) in Filter.atTop,
          ∀ (k : ℕ),
            γ₀ ≤ (↑l : ℝ) / HAdd.hAdd (α := ℝ) (↑k : ℝ) (↑l : ℝ) →
              (↑l : ℝ) / HAdd.hAdd (α := ℝ) (↑k : ℝ) (↑l : ℝ) ≤ 1 / 10 →
                (↑(SimpleGraph.ramseyNumber ![k, l]) : ℝ) ≤
                  Real.exp
                      (-((↑l : ℝ) / HAdd.hAdd (α := ℝ) (↑k : ℝ) (↑l : ℝ) / 20) * (↑k : ℝ) + 1) *
                    (↑((k + l).choose l) : ℝ) :=
  _root_.SimpleGraph.ramseyNumber_le_exp_mul_choose_of_le_tenth

public theorem problem_ramseyNumber_le_exp_mul_choose_of_le_fifth :
    ∀ {γ₀ : ℝ},
      0 < γ₀ →
        ∀ᶠ (l : ℕ) in Filter.atTop,
          ∀ (k : ℕ),
            γ₀ ≤ (↑l : ℝ) / HAdd.hAdd (α := ℝ) (↑k : ℝ) (↑l : ℝ) →
              (↑l : ℝ) / HAdd.hAdd (α := ℝ) (↑k : ℝ) (↑l : ℝ) ≤ 1 / 5 →
                (↑(SimpleGraph.ramseyNumber ![k, l]) : ℝ) ≤
                  Real.exp
                      (-((↑l : ℝ) / HAdd.hAdd (α := ℝ) (↑k : ℝ) (↑l : ℝ) / 40) * (↑k : ℝ) + 3) *
                    (↑((k + l).choose l) : ℝ) :=
  _root_.SimpleGraph.ramseyNumber_le_exp_mul_choose_of_le_fifth

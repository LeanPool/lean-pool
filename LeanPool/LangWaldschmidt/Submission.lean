/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, Shenhao Xu
-/
module

public import LeanPool.LangWaldschmidt
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Filter Topology LangWaldschmidt

public theorem problem_asymptotic :
    (∀ᶠ n : ℕ in atTop, Admissible n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧
        Tendsto (fun n : ℕ ↦ normalized ε n / (k * (n : ℝ) ^ (-2 + 15 * ε))) atTop (𝓝 1) :=
  LangWaldschmidt.admissible_and_normalized_asymptotic

public theorem problem_product_bound :
    ∀ {ε C : ℝ}, 0 < ε → ε < 2 / 15 → 0 < C →
      ∀ᶠ n : ℕ in atTop, Admissible n ∧
        (gap n : ℝ) < C ^ 8 * (maxExponent n : ℝ) / (height n : ℝ) ^ (1 + ε) :=
  LangWaldschmidt.eventually_violates_product_bound

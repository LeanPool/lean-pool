/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ChowlaCosine
public import LeanPool.ChowlaCosine.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_theorem :
    ∀ (ε : ℝ),
      0 < ε →
        ∀ (N : ℕ), ∃ A, N ≤ A.card ∧ ∀ (t : ℝ), -ε * √(↑A.card : ℝ) < ChowlaOpus.cosineSum A t :=
  _root_.ChowlaOpus.main_theorem

public theorem problem_erdos_510 :
    ¬∃ c,
        ∃ (_ : 0 < c),
          ∀ᶠ (N : ℕ) in Filter.atTop,
            ∀ (A : Finset ℕ),
              0 ∉ A → A.card = N → ∃ θ, ∑ n ∈ A, Real.cos ((↑n : ℝ) * θ) < -c * √(↑N : ℝ) :=
  _root_.Erdos510.erdos_510

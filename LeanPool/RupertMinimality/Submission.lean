/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RupertMinimality.Minimality
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isRupert_of_card_le_six :
    ∀ (V : Finset ℝ³), V.card ≤ 6 → ¬Coplanar ℝ (↑V : Set ℝ³) → RupertMinimality.IsRupert V :=
  _root_.RupertMinimality.isRupert_of_card_le_six

public theorem problem_seven_le_card_of_isNopert :
    ∀ (V : Finset ℝ³), RupertMinimality.IsNopert V → 7 ≤ V.card :=
  _root_.RupertMinimality.seven_le_card_of_isNopert

public theorem problem_isRupert_iff_of_card_le_six :
    ∀ (V : Finset ℝ³),
      V.card ≤ 6 → (RupertMinimality.IsRupert V ↔ V = ∅ ∨ ¬Collinear ℝ (↑V : Set ℝ³)) :=
  _root_.RupertMinimality.isRupert_iff_of_card_le_six

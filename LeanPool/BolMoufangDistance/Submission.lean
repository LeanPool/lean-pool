/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BolMoufangDistance.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_leftBol_not_quadratic :
    ¬BolDistance.Quadratic @BolDistance.IsLeftBol ∧
      ¬BolDistance.Quadratic fun {A : Type} (f : A → A → A) ↦
          BolDistance.IsLeftBol f ∧ ¬BolDistance.AssociativeOp f :=
  _root_.BolDistance.leftBol_not_quadratic

public theorem problem_rightBol_not_quadratic :
    ¬BolDistance.Quadratic @BolDistance.IsRightBol ∧
      ¬BolDistance.Quadratic fun {A : Type} (f : A → A → A) ↦
          BolDistance.IsRightBol f ∧ ¬BolDistance.AssociativeOp f :=
  _root_.BolDistance.rightBol_not_quadratic

public theorem problem_leftBol_distance_lower_bound :
    ∀ {A : Type} [DecidableEq A] (xs : List A) (f g : A → A → A),
      BolDistance.IsEnumeration xs →
        BolDistance.IsLeftBol f →
          BolDistance.IsLeftBol g → f ≠ g → xs.length ≤ BolDistance.tableDistance xs f g :=
  _root_.BolDistance.leftBol_distance_lower_bound

public theorem problem_rightBol_distance_lower_bound :
    ∀ {A : Type} [DecidableEq A] (xs : List A) (f g : A → A → A),
      BolDistance.IsEnumeration xs →
        BolDistance.IsRightBol f →
          BolDistance.IsRightBol g → f ≠ g → xs.length ≤ BolDistance.tableDistance xs f g :=
  _root_.BolDistance.rightBol_distance_lower_bound

public theorem problem_inflexible_leftBol_exact_distance :
    ∀ (m : ℕ),
      3 ≤ m →
        BolDistance.ExactPair
          (fun {A : Type} (f : A → A → A) ↦
            BolDistance.IsLeftBol f ∧ ¬BolDistance.FlexibleOp f ∧ ¬MoufangDistance.IsMoufang f)
          (2 ^ (m + 1)) :=
  _root_.BolDistance.inflexible_leftBol_exact_distance

public theorem problem_inflexible_rightBol_exact_distance :
    ∀ (m : ℕ),
      3 ≤ m →
        BolDistance.ExactPair
          (fun {A : Type} (f : A → A → A) ↦
            BolDistance.IsRightBol f ∧ ¬BolDistance.FlexibleOp f ∧ ¬MoufangDistance.IsMoufang f)
          (2 ^ (m + 1)) :=
  _root_.BolDistance.inflexible_rightBol_exact_distance

public theorem problem_moufang_isomorphic_of_close_tables :
    ∀ {A : Type} [Fintype A] [DecidableEq A] (f g : A → A → A),
      MoufangDistance.IsMoufang f →
        MoufangDistance.IsMoufang g →
          28 * MoufangDistance.tableDistance f g < Fintype.card A ^ 2 →
            ∃ (φ : A ≃ A), ∀ (x y : A), (φ : A → A) (f x y) = g ((φ : A → A) x) ((φ : A → A) y) :=
  _root_.MoufangDistance.moufang_isomorphic_of_close_tables

public theorem problem_moufang_quadratic :
    BolDistance.Quadratic @MoufangDistance.IsMoufang :=
  _root_.MoufangDistance.moufang_quadratic

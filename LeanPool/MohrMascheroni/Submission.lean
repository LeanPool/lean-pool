/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MohrMascheroni.Napoleon
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Complex MohrMascheroni

public theorem problem_compassConstructible_iff :
    ∀ {S : Set ℂ} {z : ℂ}, CompassConstructible S z ↔ RulerCompassConstructible S z :=
  _root_.MohrMascheroni.compassConstructible_iff

public theorem problem_compassConstructible_zero_one_iff :
    ∀ {z : ℂ}, CompassConstructible {0, 1} z ↔
      ∀ F : Subfield ℂ, IsEuclideanSubfield F → z ∈ F :=
  _root_.MohrMascheroni.compassConstructible_zero_one_iff

public theorem problem_napoleon_eq_center :
    ∀ {O A B B' C D D' P : ℂ}, NapoleonConstruction O A B B' C D D' P → P = O :=
  _root_.MohrMascheroni.NapoleonConstruction.eq_center

public theorem problem_exists_napoleon :
    ∀ {O A : ℂ} {R : ℝ}, dist O A < 2 * R → R < 2 * dist O A →
      ∃ B B' C D D' P : ℂ, dist B A = R ∧ NapoleonConstruction O A B B' C D D' P :=
  _root_.MohrMascheroni.exists_napoleon

public theorem problem_napoleon_square :
    ∀ {O A B C D E F : ℂ}, A ≠ O → dist B O = dist A O → dist B A = dist O A →
      dist C O = dist A O → dist C B = dist O B → C ≠ A → dist D O = dist A O →
      dist D C = dist O C → D ≠ B → dist E A = dist C A → dist E D = dist B D →
      dist F O = dist A O → dist F A = dist E O →
      D - O = -(A - O) ∧ (F - O = I * (A - O) ∨ F - O = -(I * (A - O))) :=
  _root_.MohrMascheroni.napoleon_square

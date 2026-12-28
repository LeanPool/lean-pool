/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MohrMascheroni.Lattice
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

public theorem problem_isLeast_double :
    ∀ {a b : ℂ}, a ≠ b →
      IsLeast {n | ConstructibleIn {a, b} [] n (a + (b - a) * 2)} 3 :=
  _root_.MohrMascheroni.isLeast_double

public theorem problem_isLeast_midpoint :
    ∀ {a b : ℂ}, a ≠ b →
      IsLeast {n | ConstructibleIn {a, b} [] n (midpoint ℝ a b)} 6 :=
  _root_.MohrMascheroni.isLeast_midpoint

public theorem problem_isLeast_center :
    IsLeast {n | ∀ O A B : ℂ, dist B O = dist A O →
      dist O A < 2 * dist B A → dist B A < 2 * dist O A →
        ConstructibleIn {A, B} [⟨O, dist A O⟩] n O} 6 :=
  _root_.MohrMascheroni.isLeast_center

public theorem problem_isLeast_square :
    ∀ {O A : ℂ}, A ≠ O → IsLeast {n | SquareIn O A n} 5 :=
  _root_.MohrMascheroni.isLeast_square

public theorem problem_six_le_of_constructibleIn_part :
    ∀ {a b : ℂ}, a ≠ b → ∀ {n : ℕ}, 2 ≤ n → ∀ {m : ℕ},
      ConstructibleIn {a, b} [] m (a + (b - a) / n) → 6 ≤ m :=
  _root_.MohrMascheroni.six_le_of_constructibleIn_part

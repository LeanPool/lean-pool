/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EulerOfficers.Officers
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open EulerOfficers

public theorem problem_exists_isOfficerSquare_iff :
    ∀ n : ℕ, (∃ rank regiment : Fin n → Fin n → Fin n, IsOfficerSquare rank regiment) ↔
      n ≠ 2 ∧ n ≠ 6 :=
  _root_.EulerOfficers.exists_isOfficerSquare_iff

public theorem problem_not_exists_isOfficerSquare_six :
    ¬ ∃ rank regiment : Fin 6 → Fin 6 → Fin 6, IsOfficerSquare rank regiment :=
  _root_.EulerOfficers.not_exists_isOfficerSquare_six

public theorem problem_exists_isOfficerSquare_four_mul_add_two :
    ∀ {k : ℕ}, 2 ≤ k → ∃ rank regiment : Fin (4 * k + 2) → Fin (4 * k + 2) → Fin (4 * k + 2),
      IsOfficerSquare rank regiment :=
  _root_.EulerOfficers.exists_isOfficerSquare_four_mul_add_two

public theorem problem_exists_orthogonal_iff :
    ∀ {α : Type*} [Fintype α], (∃ L₁ L₂ : LatinSquare α, L₁.Orthogonal L₂) ↔
      Fintype.card α ≠ 2 ∧ Fintype.card α ≠ 6 :=
  _root_.EulerOfficers.LatinSquare.exists_orthogonal_iff

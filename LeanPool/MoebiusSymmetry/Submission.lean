/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MoebiusSymmetry.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MoebiusSymmetry.Main MvPolynomial

public theorem problem_sharp_four_n_bound :
    (∀ (n : ℕ) (P : MvPolynomial (Fin 2) ℂ), IsRealCurve n P →
      ∀ F : Subgroup (Equiv.Perm (OnePoint ℂ)), Finite F → (∀ f ∈ F, IsSymmetry n P f) →
        (IsCyclic (holomorphicPart F) ∨
          ∃ k : ℕ, Nonempty (holomorphicPart F ≃* DihedralGroup k)) →
        Nat.card F ≤ 4 * n ∧
        ∀ N : ℕ, IsGreatest {m | ∃ h ∈ holomorphicPart F, orderOf h = m} N →
          (N ≤ n → Nat.card F ≤ 4 * N) ∧
          (n < N → Even N ∧ N + 2 ≤ 2 * n ∧ Nat.card F ≤ 2 * N)) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ P : MvPolynomial (Fin 2) ℂ, IsRealCurve n P ∧ (realPoints P).Infinite ∧
        ∃ F : Subgroup (Equiv.Perm (OnePoint ℂ)), Finite F ∧ (∀ f ∈ F, IsSymmetry n P f) ∧
          Nonempty (holomorphicPart F ≃* DihedralGroup n) ∧ Nat.card F = 4 * n) :=
  MoebiusSymmetry.Main.sharp_four_n_bound

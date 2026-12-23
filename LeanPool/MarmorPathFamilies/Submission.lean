/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MarmorPathFamilies.Theorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open scoped BigOperators

public theorem problem_no_exceptional_family : ¬ MarmorQ51.ExceptionalFamilyExists :=
  MarmorQ51.no_exceptional_family

public theorem problem_sum_incidenceSum_sq.{u} :
    ∀ {R : Type u} [CommRing R] {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)},
      MarmorQ51.IsExtremalFamily n k l₁ l₂ A → ∀ w : Fin n → R,
      ∑ x : Fin n, MarmorQ51.incidenceSum A w x ^ 2 =
        MarmorQ51.pathQuad ((k : R) - (l₂ : R)) ((l₁ : R) - (l₂ : R)) w +
          (l₂ : R) * MarmorQ51.weightSum w ^ 2 :=
  MarmorQ51.sum_incidenceSum_sq

public theorem problem_pathQuad_pos_of_ne_zero :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {a d : ℚ}, d ≠ 0 → 2 * |d| ≤ a → ∀ {w : Fin n → ℚ},
      w ≠ 0 → 0 < MarmorQ51.pathQuad a d w :=
  MarmorQ51.pathQuad_pos_of_ne_zero

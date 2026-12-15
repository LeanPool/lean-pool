/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Fineqs.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem_1.{u_1, u_2} :
    ∀ {F : Type u_1} [Field F] [Fintype F] {X : Type u_2} [Finite X] (n : ℕ)
      (S : Set (X → F)),
      S.Finite →
        S.ncard > n →
          Nat.card X ≤ (Fintype.card F ^ (n + 1) - Fintype.card F) / (Fintype.card F - 1) →
            ∃ T ⊆ (↑(Submodule.span F S) : Set (X → F)),
              T.Finite ∧ T.ncard ≤ n ∧ LeanPool.Fineqs.ZeroSet T = LeanPool.Fineqs.ZeroSet S :=
  _root_.LeanPool.Fineqs.theorem_1

public theorem problem_prop_1.{u_1} :
    ∀ {F : Type u_1} [Field F] [Fintype F],
      ∀ n > 0,
        ∃ (X : Set (Fin (n + 1) → F)) (f : Fin (n + 1) → (↑X : Type u_1) → F),
          X.ncard = (Fintype.card F ^ (n + 1) - Fintype.card F) / (Fintype.card F - 1) + 1 ∧
            (∀ (x : (↑X : Type u_1)), ∃ (i : Fin (n + 1)), f i x ≠ 0) ∧
              ∀ (g : Fin n → (↑X : Type u_1) → F),
                (∀ (j : Fin n),
                    Membership.mem (γ := Submodule F ((↑X : Type u_1) → F))
                      (Submodule.span F (Set.range f)) (g j)) →
                  ∃ (x : (↑X : Type u_1)), ∀ (j : Fin n), g j x = 0 :=
  _root_.LeanPool.Fineqs.prop_1

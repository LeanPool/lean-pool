/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PFR.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_pfr_conjecture.{u_1} :
    ∀ {G : Type u_1} [AddCommGroup G],
      (∀ (x : G), 2 • x = 0) →
        ∀ {A : Set G},
          A.Finite →
            A.Nonempty →
              ∀ {K : ℝ},
                (↑(Nat.card.{u_1}
                          (↑(HAdd.hAdd (self := @instHAdd _ Set.add) A A) : Type u_1)) :
                      ℝ) ≤
                    K * (↑(Nat.card.{u_1} (↑A : Type u_1)) : ℝ) →
                  ∃ (H : AddSubgroup G) (c : Set G),
                    c.Finite ∧
                      (↑H : Set G).Finite ∧
                        (↑(Nat.card.{u_1} (↑c : Type u_1)) : ℝ) < 2 * K ^ 12 ∧
                          Nat.card.{u_1} ↥H ≤ Nat.card.{u_1} (↑A : Type u_1) ∧
                            A ⊆ HAdd.hAdd (self := @instHAdd _ Set.add) c (↑H : Set G) :=
  _root_.Marton.pfr_conjecture

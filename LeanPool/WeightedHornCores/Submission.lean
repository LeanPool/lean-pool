/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.WeightedHornCores.RealBound
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_positive_core.{u_1} :
    ∀ {α : Type u_1} (F : Finset (WeightedHornCores.Clause α))
      (w : WeightedHornCores.Clause α → ℝ) (τ : ℝ) (a : ℕ),
      0 < τ →
        (∀ c ∈ F, 0 ≤ w c) →
          (∀ c ∈ F, c.head.isSome = Bool.true → c.body.card ≤ 2) →
            (∀ c ∈ F, c.head = Option.none → c.body.card ≤ a) →
              (∀ (s : Set α), τ ≤ WeightedHornCores.violationWeight F w s) →
                ∃ K ⊆ WeightedHornCores.positiveSupport F w,
                  (↑K.card : ℝ) ≤
                      1 +
                        (↑a : ℝ) *
                          ((1 + (∑ c ∈ F, w c) / τ / Real.log 2) *
                            2 ^ (1 + WeightedHornCores.branchingWeight F w / τ)) ∧
                    ¬∃ (s : Set α), WeightedHornCores.Models K s :=
  _root_.WeightedHornCores.exists_positive_core

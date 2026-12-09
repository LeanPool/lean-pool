/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KahnKalai
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_covering_theorem.{u_1} :
    ∀ {α : Type u_1} [DecidableEq α] [Fintype α] (H : Finset (Finset α))
      (ℓ : ℕ) (p : ℝ),
      ℓ ≤ Fintype.card α →
        0 ≤ p →
          p ≤ 1 →
            KahnKalai.IsBounded H ℓ →
              1 / 2 - 1 / 2 ^ (ℓ + 2) ≤ KahnKalai.coverCost p H →
                (2 / 3 + 1 / 2 ^ (ℓ + 2)) *
                    (↑((Fintype.card α).choose
                          (KahnKalai.coveringLevel p (Fintype.card α) ℓ)) :
                      ℝ) ≤
                  (↑{S ∈ KahnKalai.generate H |
                          S.card = KahnKalai.coveringLevel p (Fintype.card α) ℓ}.card :
                    ℝ) :=
  _root_.KahnKalai.covering_theorem

public theorem problem_park_pham :
    ∃ (K : ℝ),
      0 < K ∧
        ∀ {α : Type} [DecidableEq α] [Fintype α] (F : Finset (Finset α))
          (ℓ : ℕ),
          2 ≤ ℓ →
            KahnKalai.IsBounded F ℓ →
              KahnKalai.threshold F ≤
                K * KahnKalai.expectationThreshold F * Real.logb 2 (↑ℓ : ℝ) :=
  _root_.KahnKalai.park_pham

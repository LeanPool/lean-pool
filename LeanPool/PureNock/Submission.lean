/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PureNock.NPR
public import LeanPool.PureNock.PureComplete
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_runProgram_adequate_complete :
    ∀ (s f r : Nock.Noun),
      (∃ (fuel : ℕ), Nock.Verb.runProgram fuel s f = Option.some r) ↔
        ∃ (fuel : ℕ), Nock.evalPaper fuel s f = Option.some r :=
  _root_.Nock.Verb.runProgram_adequate_complete

public theorem problem_collision_prob_le.{u_1} :
    ∀ {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (Λ : ℕ)
      (n₁ n₂ : Nock.Noun),
      n₁.leaves ≤ Λ →
        n₂.leaves ≤ Λ →
          Ne.{u_1 + 1} (α := List K × List K) (Nock.NPR.leafF n₁, Nock.NPR.dyckBits n₁)
              (Nock.NPR.leafF n₂, Nock.NPR.dyckBits n₂) →
            HDiv.hDiv (α := ℚ)
                (↑(Finset.card.{u_1} (α := K)
                      {r : K | Nock.NPR.fn n₁ r = Nock.NPR.fn n₂ r}) :
                  ℚ)
                (↑(Fintype.card K) : ℚ) ≤
              HDiv.hDiv (α := ℚ) (↑(2 * (2 * Λ - 1)) : ℚ) (↑(Fintype.card K) : ℚ) :=
  _root_.Nock.NPR.collision_prob_le

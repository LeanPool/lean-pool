/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Lean Pool contributors
-/

-- Adapted by Lean Pool for the challenge and submission interface.

module

public import LeanPool.EllipticCurveRiemannHypothesis
meta import LeanPoolLinters.Challenge

/-! # Challenges for the Riemann hypothesis for elliptic curves over the rational numbers

Both statements unfold the upstream predicates `HW.IsCompletion` and `HW.IsLFunction`. The Euler
factor `HW.localFactor E s p` is the inverse of Mathlib's local polynomial of `E` over `ℚ_[p]`,
evaluated at `p ^ (-s)`, and `HW.pointRank E` is the rank of `E(ℚ)` as an abelian group.
-/

challenge_pair

open OAI.NumberTheory.RankCircuits

public theorem problem_elliptic_riemann_hypothesis :
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ L Λ : ℂ → ℂ,
        ((Differentiable ℂ L ∧
            ∀ s : ℂ, 3 / 2 < s.re → HasProd (HW.localFactor E s) (L s)) ∧
          Differentiable ℂ Λ ∧
          (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
            Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
          (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)) ∧
        ∀ s : ℂ, Λ s = 0 → s.re = 1 :=
  OAI.NumberTheory.EllipticRank.riemann_hypothesis

public theorem problem_rank_le_order_of_vanishing :
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ L : ℂ → ℂ,
        (Differentiable ℂ L ∧
          ∀ s : ℂ, 3 / 2 < s.re → HasProd (HW.localFactor E s) (L s)) ∧
        ∃ a : ℕ, analyticOrderAt L 1 = a ∧ HW.pointRank E ≤ a :=
  OAI.NumberTheory.EllipticRank.pointRank_le_analyticOrder

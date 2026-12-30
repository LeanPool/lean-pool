/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Lean Pool contributors
-/

-- Adapted by Lean Pool for the challenge and submission interface.

module

public import LeanPool.EllipticCurveModularity
meta import LeanPoolLinters.Challenge

/-! # Challenges for the modularity of elliptic curves over the rational numbers

The first statement unfolds the upstream proposition `XL.Modularity`. The second unfolds
`CompletionExistence`, the continuation and functional equation that modularity implies.
-/

challenge_pair

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL.Classic

public theorem problem_modularity :
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ A : Atlas, A.Strong ∧ ∀ q : Nat.Primes,
        (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q :=
  OAI.NumberTheory.RankCircuits.LT.modularity

public theorem problem_completed_l_function :
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ L Λ : ℂ → ℂ,
        (Differentiable ℂ L ∧
          ∀ s : ℂ, 3 / 2 < s.re → HasProd (HW.localFactor E s) (L s)) ∧
        Differentiable ℂ Λ ∧
        (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
          Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
        (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s) :=
  OAI.NumberTheory.RankCircuits.completion_exists

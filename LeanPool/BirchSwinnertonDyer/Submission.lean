/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Lean Pool contributors
-/

-- Adapted by Lean Pool for the challenge and submission interface.
-- The statement is adapted from Formal Conjectures, Copyright 2026 The Formal Conjectures Authors.

module

public import LeanPool.BirchSwinnertonDyer
meta import LeanPoolLinters.Challenge

/-! # Challenges for the Birch and Swinnerton-Dyer rank conjecture over the rational numbers

The first statement uses only Mathlib definitions. `WeierstrassCurve.LSeries` is the Hasse–Weil
L-series of `E`, and `E.toAffine.Point` is the group of rational points. The second statement
unfolds the upstream predicate `EllipticRank.IsLFunction`. Its Euler factor
`EllipticRank.localFactor E s p` is the inverse of Mathlib's local polynomial of `E` over `ℚ_[p]`,
evaluated at `p ^ (-s)`.
-/

challenge_pair

public theorem problem_birch_swinnerton_dyer_rank :
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ L : ℂ → ℂ,
        (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point :=
  WeierstrassCurve.Affine.Rat.weakBSD

public theorem problem_unique_l_function_and_rank :
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      (∃! L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
        HasProd (OAI.NumberTheory.EllipticRank.localFactor E s) (L s)) ∧
      ∀ L : ℂ → ℂ, (Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          HasProd (OAI.NumberTheory.EllipticRank.localFactor E s) (L s)) →
        ∃ a : ℕ, analyticOrderAt L 1 = a ∧ Module.rank ℤ E.toAffine.Point = a :=
  OAI.NumberTheory.BSD.RADCOM.main

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface

/-! # Actual auxiliary endpoints for the full equivalence-domain input band

The operation's carrier still has bound n/2+46. Intermediate representatives
of its defining equivalence have bound n/2+77, so their prepared endpoints
must be constructed before iterating the one-input comparison.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- All inputs and the endpoint are parameters. The history is the same
actual prepared seam followed by high refinement; it has no invented common
intermediate band. Endpoint existence and compatibility are proof obligations. -/
structure RankAuxiliaryPreparedEndpointHypotheses (m n s : ℕ)
    (A B D : FreeGroup (Fin m)) : Prop where
  left : A ∈ canonicalWords n (s - 1)
  right : B ∈ canonicalWords n (s - 1)
  left_bounded : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) A
  right_bounded : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) B
  canonical : D ∈ canonicalWords n (s - 1)
  bounded : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) D
  history : ∃ p₀ q₀ X C L Q R U V : FreeGroup (Fin m),
    RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
      A B p₀ q₀ X C L Q R U V ∧
    Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C D

end BurnsideX.Proof

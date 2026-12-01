/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions

/-! # Literal transport of a large fractional-power witness -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A large witness in an actual word infix is also a large witness in the
containing word, with its same explicit period and length ratio. -/
theorem HasLargeRankPower.of_toWord_infix {m n s : ℕ} {κ : ℚ}
    {A B : FreeGroup (Fin m)} (h : HasLargeRankPower n s κ A)
    (hsub : A.toWord <:+: B.toWord) : HasLargeRankPower n s κ B := by
  obtain ⟨a, ha, hcyc, hrel, K, u, hperiod, hu, hmeasure⟩ :=
    (hasLargeRankPower_iff n s κ A).mp h
  exact (hasLargeRankPower_iff n s κ B).mpr
    ⟨a, ha, hcyc, hrel, K, u, hperiod, hu.trans hsub, hmeasure⟩

end BurnsideX.Proof

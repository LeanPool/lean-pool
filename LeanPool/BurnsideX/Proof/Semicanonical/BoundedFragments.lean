/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions

/-! # Literal fractional-power bounds inside a bounded word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Boundedness controls every literal fractional fragment, with its actual
period retained. No maximality or representation choice is required. -/
theorem rank_fractional_infix_length_le_of_bounded {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (κ : ℚ) (A a : FreeGroup (Fin m))
    (hA : ¬HasLargeRankPower n r κ A) (ha : a ^ n ∈ relators n r)
    (K : ℕ) (u : List (Fin m × Bool))
    (hu : u <:+: A.toWord) (hperiod : u <:+: (List.replicate K a.toWord).flatten) :
    (u.length : ℚ) ≤ κ * a.toWord.length := by
  apply le_of_not_gt
  intro hlarge
  obtain ⟨hprim, hcyc⟩ := root_properties_of_pow_mem_relators n r hn hr a ha
  exact hA ((hasLargeRankPower_iff n r κ A).mpr
    ⟨a, hprim, hcyc, ha, K, u, hperiod, hu, hlarge⟩)

/-- Passing to a literal subword preserves a fractional-power bound. -/
theorem not_hasLargeRankPower_of_infix {m : ℕ} {n r : ℕ} {κ : ℚ}
    {A B : FreeGroup (Fin m)} (hA : ¬HasLargeRankPower n r κ A)
    (hBA : B.toWord <:+: A.toWord) : ¬HasLargeRankPower n r κ B := by
  intro hB
  obtain ⟨a, hprim, hcyc, ha, K, u, hperiod, hu, hlarge⟩ :=
    (hasLargeRankPower_iff n r κ B).mp hB
  exact hA ((hasLargeRankPower_iff n r κ A).mpr
    ⟨a, hprim, hcyc, ha, K, u, hperiod, hu.trans hBA, hlarge⟩)

end BurnsideX.Proof

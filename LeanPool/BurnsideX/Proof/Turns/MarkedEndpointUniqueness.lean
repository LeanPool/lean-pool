/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.EndpointUniqueness

/-! # Mark and period uniqueness from either retained outside context -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- In the same ambient word, either common outside context fixes a maximal
mark. A long fractional period then fixes its aligned root. The two marks may
come from different protected cores or different constructed families. -/
theorem maximal_rank_occurrence_data_eq_of_common_context {m : ℕ} (n r : ℕ)
    (hn : 16 ≤ n) (hr : 0 < r) (B : FreeGroup (Fin m))
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a b : FreeGroup (Fin m)) (K J : ℕ)
    (hx : IsMaximalRankOccurrence n r B x.1 x.2.1 x.2.2)
    (hy : IsMaximalRankOccurrence n r B y.1 y.2.1 y.2.2)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hperiodA : x.2.1 <+: (List.replicate K a.toWord).flatten)
    (hperiodB : y.2.1 <+: (List.replicate J b.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ x.2.1.length)
    (hcontext : x.1 = y.1 ∨ x.2.2 = y.2.2) :
    x = y ∧ a = b := by
  have hxy : x = y := by
    rcases hcontext with hleft | hright
    · exact maximalRankOccurrence_start_injOn n r B hx hy (congrArg List.length hleft)
    · exact maximalRankOccurrence_suffixLength_injOn n r B hx hy (congrArg List.length hright)
  refine ⟨hxy, ?_⟩
  exact eq_of_aligned_rank_periods_long n r hn hr a b ha hb x.2.1 K J
    hperiodA (by simpa only [hxy] using hperiodB) hlong

end BurnsideX.Proof

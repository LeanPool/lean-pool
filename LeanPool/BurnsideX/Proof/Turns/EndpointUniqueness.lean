/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences

/-! # A maximal occurrence is determined by either endpoint -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Maximal intervals ending at the same position coincide, just as those
starting at the same position do. This uses only non-nesting. -/
theorem maximalRankOccurrence_end_injOn {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m)) :
    Set.InjOn
      (fun t : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) => t.1.length +
          t.2.1.length)
      {t | IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2} := by
  intro x hx y hy hend
  by_cases hstart : x.1.length ≤ y.1.length
  · obtain ⟨hL, hu, hR⟩ := hx.eq_of_interval_containment A x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 hy
      hstart hend.ge
    exact Prod.ext hL (Prod.ext hu hR)
  · obtain ⟨hL, hu, hR⟩ := hy.eq_of_interval_containment A y.1 y.2.1 y.2.2 x.1 x.2.1 x.2.2 hx
      (by omega) hend.le
    exact (Prod.ext hL (Prod.ext hu hR)).symm

/-- Equality of the right-context lengths gives equality of ending positions
in a fixed word, hence equality of maximal occurrence data. -/
theorem maximalRankOccurrence_suffixLength_injOn {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m)) :
    Set.InjOn
      (fun t : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) => t.2.2.length)
      {t | IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2} := by
  intro x hx y hy hright
  have htotalX := congrArg List.length (((isMaximalRankOccurrence_iff n r A x.1 x.2.1 x.2.2).mp
      hx).2.1)
  have htotalY := congrArg List.length (((isMaximalRankOccurrence_iff n r A y.1 y.2.1 y.2.2).mp
      hy).2.1)
  simp only [List.length_append] at htotalX htotalY
  apply maximalRankOccurrence_end_injOn n r A hx hy
  change x.1.length + x.2.1.length = y.1.length + y.2.1.length
  change x.2.2.length = y.2.2.length at hright
  omega

end BurnsideX.Proof

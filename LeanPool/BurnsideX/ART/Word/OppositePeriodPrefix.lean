/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.FreePrefixOverlap
public import LeanPool.BurnsideX.ART.Word.CyclicContexts

/-! # Long opposite periodic bodies cannot be hidden by free prefix corrections -/

@[expose] public section

namespace ART

/-- The literal corrected prefixes cannot coincide when their long bodies
have opposite orientation. The phase of the second body is explicit through
its inverse trace in powers of the ORIGINAL period. No equality of aligned
roots is inferred merely from equality of their lengths. -/
theorem not_equal_of_opposite_periodic_bodies_and_free_prefixes
    {α : Type*} [DecidableEq α] (a : FreeGroup α)
    (b D u R E v S : List (α × Bool)) (K J M : ℕ)
    (ha : a ≠ 1)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b).flatten)
    (hperiod : b.length = a.toWord.length)
    (hlongu : 16 * a.toWord.length ≤ u.length)
    (hlongv : 16 * a.toWord.length ≤ v.length)
    (hE : ¬(List.replicate 15 a.toWord).flatten <:+: E)
    (hD : ¬(List.replicate 15 b).flatten <:+: D)
    (hinverse : FreeGroup.invRev v <:+: (List.replicate M a.toWord).flatten) :
    D ++ u ++ R ≠ E ++ v ++ S := by
  intro hword
  obtain ⟨z, hzu, hzv, hlong⟩ := exists_period_length_shared_factor_of_free_prefixes
    a.toWord b D u R E v S K J hword hu hv hperiod hlongu hlongv hE hD
  exact ha (eq_one_of_inverse_period_overlap a z K M (hzu.trans hu.isInfix)
    ((invRev_isInfix hzv).trans hinverse) hlong)

end ART

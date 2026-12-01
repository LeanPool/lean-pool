/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments
public import LeanPool.BurnsideX.Proof.Turns.UniqueMaximal
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # Maximal occurrences starting before a bounded passed prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Non-nesting confines every maximal occurrence starting before a fixed
maximal occurrence to the prefix through its end. A bound on that prefix
therefore controls its actual fractional measure. -/
theorem maximal_rank_occurrence_le_of_start_le_bounded_prefix {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (κ : ℚ) (A H a : FreeGroup (Fin m))
    (O w U L u R : List (Fin m × Bool))
    (hbarrier : IsMaximalRankOccurrence n r A O w U)
    (hmax : IsMaximalRankOccurrence n r A L u R) (hstart : L.length ≤ O.length)
    (hH : H.toWord = O ++ w) (hbounded : ¬HasLargeRankPower n r κ H)
    (ha : a ^ n ∈ relators n r) (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten) :
    (u.length : ℚ) ≤ κ * a.toWord.length := by
  have hend : L.length + u.length ≤ O.length + w.length := by
    by_contra hnot
    obtain ⟨hL, hu, _⟩ := hmax.eq_of_interval_containment A L u R O w U hbarrier hstart (by omega)
    have hLlen := congrArg List.length hL
    have hulen := congrArg List.length hu
    omega
  have hframe : A.toWord = [] ++ H.toWord ++ U := by
    simpa only [hH, List.nil_append] using ((isMaximalRankOccurrence_iff n r A O w U).mp
        hbarrier).2.1
  have hsub := isInfix_of_literal_interval_containment A.toWord L u R [] H.toWord U
    ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1 hframe
    (by simp only [List.length_nil]; omega) (by
      simp only [List.length_nil, hH, List.length_append]
      omega)
  exact rank_fractional_infix_length_le_of_bounded n r hn hr κ H a hbounded ha K u hsub hu.isInfix

end BurnsideX.Proof

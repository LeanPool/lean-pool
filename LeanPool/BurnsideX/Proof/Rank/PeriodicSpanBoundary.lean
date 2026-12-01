/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicOverlap
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # Actual rank occurrences stop before a long foreign periodic span -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If an actual rank occurrence begins before a retained foreign periodic
span of at least two periods, it must end strictly before the span ends.
Otherwise literal interval containment puts that entire forbidden span in
the occurrence. The length is measured in the foreign period. -/
theorem rank_fractional_occurrence_ends_before_foreign_periodic_span (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (hb : b ^ n ∈ relators n s)
    (N K : ℕ) (B : FreeGroup (Fin m))
    (spanPrefix span tail L u R : List (Fin m × Bool))
    (hWord : B.toWord = spanPrefix ++ span ++ tail)
    (hOccurrence : B.toWord = L ++ u ++ R)
    (hSpan : span <:+: (List.replicate N a.toWord).flatten)
    (hLong : 2 * a.toWord.length ≤ span.length)
    (hu : u <+: (List.replicate K b.toWord).flatten)
    (hStart : L.length ≤ spanPrefix.length) :
    L.length + u.length < spanPrefix.length + span.length := by
  by_contra hEnd
  obtain ⟨left, right, _hLeft, _hRight, hBody⟩ := exists_pieces_of_literal_interval_containment
    B.toWord spanPrefix span tail L u R hWord hOccurrence hStart (by omega)
  have hInfix : span <:+: u := ⟨left, right, hBody.symm⟩
  have hshort := new_relator_overlap_lt_two_periods m n hm hn hbound s hs hprev a b
    ha hcan hnot hb N K span hSpan (hInfix.trans hu.isInfix)
  omega

/-- The other endpoint of the same interval argument. An actual occurrence
ending beyond a foreign span cannot start at or before its beginning. -/
theorem rank_fractional_occurrence_starts_after_foreign_periodic_span (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (hb : b ^ n ∈ relators n s)
    (N K : ℕ) (B : FreeGroup (Fin m))
    (spanPrefix span tail L u R : List (Fin m × Bool))
    (hWord : B.toWord = spanPrefix ++ span ++ tail)
    (hOccurrence : B.toWord = L ++ u ++ R)
    (hSpan : span <:+: (List.replicate N a.toWord).flatten)
    (hLong : 2 * a.toWord.length ≤ span.length)
    (hu : u <+: (List.replicate K b.toWord).flatten)
    (hEnd : spanPrefix.length + span.length ≤ L.length + u.length) :
    spanPrefix.length < L.length := by
  by_contra hStart
  have hBefore : L.length ≤ spanPrefix.length := by omega
  have hShort := rank_fractional_occurrence_ends_before_foreign_periodic_span m n hm hn hbound s hs
    hprev a b ha hcan hnot hb N K B spanPrefix span tail L u R hWord hOccurrence
    hSpan hLong hu hBefore
  omega

end BurnsideX.Proof

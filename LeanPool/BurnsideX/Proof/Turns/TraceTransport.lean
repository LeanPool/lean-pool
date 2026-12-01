/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.UniqueMaximal
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-!
# Extending a long trace without changing its measure denominator

These are the witnesses needed to credit an unchanged outside trace to an
old maximal occurrence. Injectivity of the complete credit assignment still
requires the turn geometry.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A supplied long fractional trace has a maximal extension with the same
period length. Its actual interval contains the trace, so its numerator can
only increase. No canonicality or greedy progress is assumed. -/
theorem exists_maximalRankOccurrence_containing_same_period_length (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (hword : A.toWord = L ++ u ++ R) (a : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ u.length) :
    ∃ L' v R' : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r A L' v R' ∧ b ^ n ∈ relators n r ∧
      v <+: (List.replicate J b.toWord).flatten ∧ b.toWord.length = a.toWord.length ∧
      L'.length ≤ L.length ∧ L.length + u.length ≤ L'.length + v.length ∧ u <:+: v := by
  obtain ⟨L', v, R', hmax, hstart, hend⟩ := exists_maximalRankOccurrence_containing
    n r hr A L u R hword ⟨a, K, ha, hu⟩
  have hword' := ((isMaximalRankOccurrence_iff n r A L' v R').mp hmax).2.1
  have hsub := isInfix_of_literal_interval_containment A.toWord L u R L' v R'
    hword hword' hstart hend
  obtain ⟨b, J, hb, hv, hlen⟩ := hmax.exists_period_length_eq_of_long_infix
    m n hm hn hbound r hprev A L' v R' a ha u K hu hlong hsub
  exact ⟨L', v, R', b, J, hmax, hb, hv, hlen, hstart, hend, hsub⟩

end BurnsideX.Proof

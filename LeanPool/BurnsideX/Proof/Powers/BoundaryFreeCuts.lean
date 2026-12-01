/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.BoundaryMarks

/-! # Boundary bounds from the actual free caps of a periodic word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual periodic-power cuts imply the boundary-sensitive source bound.
The universal free hypotheses include the phases of the literal intersections. -/
theorem rankPowerBoundaryBounds_of_free_cuts {m n r interior : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    (hprev : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (D mid E : List (Fin m × Bool))
    (hA : A.toWord = D ++ mid ++ E)
    (hD : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n r →
      ¬(List.replicate 15 a.toWord).flatten <:+: D)
    (hmid : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n r →
      ¬(List.replicate 165 a.toWord).flatten <:+: mid)
    (hE : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n r →
      ¬(List.replicate 15 a.toWord).flatten <:+: E)
    (hinterior : 165 ≤ interior) (hglobal : ¬HasLargeRankPower n r 180 A) :
    RankPowerBoundaryBounds n r interior A := by
  refine ⟨hglobal, ?_⟩
  rintro ⟨L, u, R⟩ a ⟨hmax, ha, K, hu, _⟩
    ⟨⟨P, v, T⟩, b, ⟨hprevMax, hb, J, hv, hlongv⟩, hprevStart⟩
    ⟨⟨Q, w, U⟩, c, ⟨hnextMax, hc, H, hw, hlongw⟩, hnextStart⟩
  have hfloor : 31 ≤ 78 := Nat.le_add_right 31 47
  have hfrom : D.length ≤ L.length := free_prefix_length_le_start_of_earlier_rank_mark
    hm hn hbound hr hprev A D (mid ++ E) P v T L u R
    (by simpa only [List.append_assoc] using hA) hD hprevMax hmax hprevStart b a hb ha J K hv hu
    ((Nat.mul_le_mul_right _ hfloor).trans hlongv)
  have hto : L.length + u.length ≤ D.length + mid.length := by
    simpa only [List.length_append] using
      (end_le_free_suffix_start_of_later_rank_mark hm hn hbound hr hprev A (D ++ mid) E
        L u R Q w U hA hE hmax hnextMax hnextStart a c ha hc K H hu hw
        ((Nat.mul_le_mul_right _ hfloor).trans hlongw))
  exact (rank_mark_middle_length_lt hm hn hbound hr hprev A D mid E L u R hA hmid
    hmax hfrom hto a ha K hu).le.trans (Nat.mul_le_mul_right _ hinterior)

end BurnsideX.Proof

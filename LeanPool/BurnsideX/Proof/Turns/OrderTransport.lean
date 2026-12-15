/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import LeanPool.BurnsideX.Proof.Turns.IsolationInterface

/-! # Ordering two transported marks from their unchanged outside contexts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two ordered marked occurrences remain ordered if starts are retained
on the left, ends on the right, and a turn between them supplies isolation.
Neither mark requires an upper length bound or active-family membership. -/
theorem maximal_occurrence_order_of_outer_contexts {ι : Type*} [LinearOrder ι]
    {m n r : ℕ} (hn : 0 < n) (i j k : ι) (hji : j ≠ i) (hki : k ≠ i) (hjk : j < k)
    (A B : FreeGroup (Fin m))
    (x y x' y' : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hx : IsMaximalRankOccurrence n r A x.1 x.2.1 x.2.2)
    (hy : IsMaximalRankOccurrence n r A y.1 y.2.1 y.2.2)
    (hx' : IsMaximalRankOccurrence n r B x'.1 x'.2.1 x'.2.2)
    (hy' : IsMaximalRankOccurrence n r B y'.1 y'.2.1 y'.2.2)
    (horder : x.1.length < y.1.length)
    (hxLeft : j < i → x'.1 = x.1) (hyLeft : k < i → y'.1 = y.1)
    (hxRight : i < j → x'.2.2 = x.2.2) (hyRight : i < k → y'.2.2 = y.2.2)
    (hbetween : j < i → i < k → IsRankIsolatedToRight n r B x' y') :
    x'.1.length < y'.1.length := by
  rcases lt_trichotomy i j with hij | hij | hjiOrder
  · have hik := lt_trans hij hjk
    have hOldEnd := hx.end_lt_of_start_lt A x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 hy horder
    have hOldX := congrArg List.length ((isMaximalRankOccurrence_iff n r A x.1 x.2.1 x.2.2).mp
        hx).2.1
    have hOldY := congrArg List.length ((isMaximalRankOccurrence_iff n r A y.1 y.2.1 y.2.2).mp
        hy).2.1
    have hNewX := congrArg List.length ((isMaximalRankOccurrence_iff n r B x'.1 x'.2.1 x'.2.2).mp
        hx').2.1
    have hNewY := congrArg List.length ((isMaximalRankOccurrence_iff n r B y'.1 y'.2.1 y'.2.2).mp
        hy').2.1
    simp only [List.length_append] at hOldX hOldY hNewX hNewY
    rw [hxRight hij] at hNewX
    rw [hyRight hik] at hNewY
    exact hx'.start_lt_of_end_lt B x'.1 x'.2.1 x'.2.2 y'.1 y'.2.1 y'.2.2 hy' (by omega)
  · exact False.elim (hji hij.symm)
  · rcases lt_trichotomy i k with hik | hik | hkiOrder
    · exact (hbetween hjiOrder hik).start_lt hn
    · exact False.elim (hki hik.symm)
    · simpa only [hxLeft hjiOrder, hyLeft hkiOrder] using horder

end BurnsideX.Proof

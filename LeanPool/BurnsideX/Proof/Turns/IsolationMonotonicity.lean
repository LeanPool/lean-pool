/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.IsolationInterface
public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport

/-! # Extending an isolating gap and retaining it in an unchanged context -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If the start context of the right occurrence is retained, the left
occurrence and the entire isolating gap survive unchanged in that prefix. -/
theorem IsRankIsolatedToRight.exists_in_retained_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (u R : List (Fin m × Bool)) (h : IsRankIsolatedToRight n r A x y)
    (hy : IsMaximalRankOccurrence n r B y.1 u R) :
    ∃ R' : List (Fin m × Bool), IsRankIsolatedToRight n r B (x.1, x.2.1, R') (y.1, u, R) := by
  have hsep := h.end_lt_start (by omega : 0 < n)
  obtain ⟨hx, _, M, d, hd, hL, hR, hgap⟩ := (isRankIsolatedToRight_iff n r A x y).mp h
  have hMne : M ≠ [] := by
    intro hzero
    have hlen := congrArg List.length hL
    simp only [hzero, List.length_append, List.length_nil, Nat.add_zero] at hlen
    omega
  have hwA := ((isMaximalRankOccurrence_iff n r A x.1 x.2.1 x.2.2).mp hx).2.1
  have hwB := ((isMaximalRankOccurrence_iff n r B y.1 u R).mp hy).2.1
  have hxB : IsMaximalRankOccurrence n r B x.1 x.2.1 (M ++ (u ++ R)) := by
    apply (maximalRankOccurrence_prefix_interior_iff m n hm hn hbound r hprev
      A B x.1 x.2.1 M (y.2.1 ++ y.2.2) (u ++ R) hMne ?_ ?_).mp
    · simpa only [hR, List.append_assoc] using hx
    · simpa only [hR, List.append_assoc] using hwA
    · simpa only [hL, List.append_assoc] using hwB
  refine ⟨M ++ (u ++ R), (isRankIsolatedToRight_iff n r B _ _).mpr ?_⟩
  exact ⟨hxB, hy, M, d, hd, hL, by simp only [List.append_assoc], hgap⟩

/-- Retaining the end context of the left occurrence gives the symmetric
transport in that suffix, including the original right occurrence word. -/
theorem IsRankIsolatedToRight.exists_in_retained_suffix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (L u : List (Fin m × Bool)) (h : IsRankIsolatedToRight n r A x y)
    (hx : IsMaximalRankOccurrence n r B L u x.2.2) :
    ∃ L' : List (Fin m × Bool), IsRankIsolatedToRight n r B (L, u, x.2.2) (L', y.2.1, y.2.2) := by
  have hsep := h.end_lt_start (by omega : 0 < n)
  obtain ⟨_, hy, M, d, hd, hleft, hright, hgap⟩ := (isRankIsolatedToRight_iff n r A x y).mp h
  have hMne : M ≠ [] := by
    intro hzero
    have hlen := congrArg List.length hleft
    simp only [hzero, List.length_append, List.length_nil, Nat.add_zero] at hlen
    omega
  have hwA := ((isMaximalRankOccurrence_iff n r A y.1 y.2.1 y.2.2).mp hy).2.1
  have hwB := ((isMaximalRankOccurrence_iff n r B L u x.2.2).mp hx).2.1
  have hyB : IsMaximalRankOccurrence n r B ((L ++ u) ++ M) y.2.1 y.2.2 := by
    apply (maximalRankOccurrence_suffix_interior_iff m n hm hn hbound r hprev A B
      (x.1 ++ x.2.1) (L ++ u) M y.2.1 y.2.2 hMne ?_ ?_).mp
    · simpa only [hleft, List.append_assoc] using hy
    · simpa only [hleft, List.append_assoc] using hwA
    · simpa only [hright, List.append_assoc] using hwB
  refine ⟨(L ++ u) ++ M, (isRankIsolatedToRight_iff n r B _ _).mpr ?_⟩
  exact ⟨hx, hyB, M, d, hd, rfl, hright, hgap⟩

end BurnsideX.Proof

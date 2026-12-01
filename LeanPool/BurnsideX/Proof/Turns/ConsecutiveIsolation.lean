/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Turns.CoverGraph
public import LeanPool.BurnsideX.Proof.Turns.IsolationFamilies

/-! # Nonconsecutive labels are separated by an actual long occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Enumerating the entire family by a linear order permits connecting all
consecutive labels, even if some are already isolated. Every missing edge
has an actual intermediate label whose long period proves isolation. -/
theorem rank_family_cover_graph_separated {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : ι → FreeGroup (Fin m))
    (hdata : ∀ j, IsMaximalRankOccurrence n r A (occ j).1 (occ j).2.1 (occ j).2.2 ∧
      roots j ^ n ∈ relators n r ∧ ∃ K : ℕ,
        (occ j).2.1 <+: (List.replicate K (roots j).toWord).flatten ∧
          47 * (roots j).toWord.length ≤ (occ j).2.1.length)
    (hordered : StrictMono (fun j => (occ j).1.length))
    (E : ι → ι → Prop) (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (i j : ι) (hij : i < j) (hnot : ¬E i j) :
    IsRankIsolatedToRight n r A (occ i) (occ j) := by
  have hnotCover : ¬i ⋖ j := fun h => hnot ((hE i j).mpr (Or.inl h))
  obtain ⟨k, hik, hkj⟩ := (not_covBy_iff hij).mp hnotCover
  obtain ⟨K, hperiod, hlong⟩ := (hdata k).2.2
  exact isRankIsolatedToRight_of_long_middle m n hm hn hbound r hr hprev A
    (occ i) (occ k) (occ j) (hdata i).1 (hdata k).1 (hdata j).1 (roots k) K
    (hdata k).2.1 hperiod hlong (hordered hik) (hordered hkj)

end BurnsideX.Proof

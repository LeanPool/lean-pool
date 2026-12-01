/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicDeletionCuts
public import LeanPool.BurnsideX.Proof.Rank.PowerMatchedCutAccounting

/-! # The direct paired-cut cost of one protected periodic contraction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: match actual cyclic cuts before and after deleting n periods
from one protected block. Account for truncated, merged and newly counted
threshold-47 marks together. This is a literal contraction estimate; it
does not assert an unrestricted rotation allowance or select an opaque
cyclic minimum. Both periods and all contexts remain parameters. -/
theorem exists_paired_cut_decrease_of_long_periodic_contraction (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
    (a D E : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n (r + 1))
    (hD : IsCyclicallyCanonical n r D) (hE : IsCyclicallyCanonical n r E)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ j ≤ r + 1, relators n j))
    (P Q : List (Fin m × Bool)) (k : ℕ) (hk : n + 15 ≤ k)
    (hDword : D.toWord = P ++ (List.replicate k a.toWord).flatten ++ Q)
    (hEword : E.toWord = P ++ (List.replicate (k - n) a.toWord).flatten ++ Q) :
    ∀ cut : ℕ, ∃ sourceCut : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (E.toWord.rotate cut)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 490) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate sourceCut)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  intro cut
  obtain ⟨sourceCut, L, R, htarget, hsource⟩ :=
    exists_matched_periodic_contraction_cut P a.toWord Q k n cut (by omega)
  have hEcut : E.toWord.rotate cut = L ++ R := by
    rw [hEword]
    exact htarget
  have hDcut : D.toWord.rotate sourceCut =
      L ++ (List.replicate n a.toWord).flatten ++ R := by
    rw [hDword]
    exact hsource
  exact ⟨sourceCut, rank_periodic_contraction_matched_cut_cost m n hm hn hbound r hr
    hprev a D E ha hD hE hDnon P Q k hk hDword hEword cut sourceCut L R hEcut hDcut⟩

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunIngredients

/-! # The existing winner bound on a canonical source -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every canonical source is an actual chosen output, so its tracked
integer reserve and occurrence coverage give the natural-half bound. -/
theorem canonical_source_previous_rank_and_natural_half_bound
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n s) :
    A ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) A := by
  obtain ⟨B, _, _, hOutput⟩ :=
    (canonicalWords_succ_iff_winner_output n s hs A).mp hA
  exact rank_winner_output_natural_half_bound m n hm hn hbound s hs triangles hprev B A hOutput

/-- Read the canonical set's image definition and apply the already proved
finite-run output bound. This uses no current-rank representative or geometry
realization, and supplies the domain for an actual run on a canonical end word. -/
theorem canonical_source_previous_rank_and_winner_bound
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n s) :
    A ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A := by
  obtain ⟨hOld, hBound⟩ := canonical_source_previous_rank_and_natural_half_bound
    m n hm hn hbound s hs triangles hprev A hA
  exact ⟨hOld, fun hlarge => hBound (hlarge.mono_threshold
    (add_le_add (natural_half_le_rational_half n) le_rfl))⟩

/-- A canonical source is in the same explicit mu-domain used by the existing
run constructor. The strict end-window proof can therefore construct its run
before attempting any local scan or admissibility correspondence. -/
theorem canonical_source_in_winner_run_domain
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n s) :
    A ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) - 123) A := by
  obtain ⟨hOld, hBound⟩ := canonical_source_previous_rank_and_winner_bound
    m n hm hn hbound s hs triangles hprev A hA
  refine ⟨hOld, fun h => hBound (h.mono_threshold ?_)⟩
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  linarith only [hnQ]

end BurnsideX.Proof

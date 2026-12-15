/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CanonicalSourceBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerOriginalMarks

/-! # An actual run containing a supplied canonical-source mark -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Construct the full run on the canonical end word and locate the actual
eligible mark in its complete original family. Neither scan transport nor
admissibility correspondence is part of this construction. -/
theorem exists_canonical_source_run_containing_actual_mark
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n s)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s A L u R)
    (hb : b ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K b.toWord).flatten)
    (hlong : 78 * b.toWord.length ≤ u.length) :
    ∃ (N : ℕ) (lengths : Fin N → ℕ),
    ∃ cores : Fin N → List (Fin m × Bool), ∃ coreRoots : Fin N → FreeGroup (Fin m),
    ∃ words : Finset (Fin N) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideCores : Fin N → Bool → List (Fin m × Bool),
    ∃ sideCoreRoots : Fin N → Bool → FreeGroup (Fin m),
    ∃ cost : Fin N → Bool → Bool → Bool → ℚ,
    ∃ interacts : Fin N → Fin N → Prop,
    ∃ allowedLeft allowedRight : Fin N → Bool → Prop,
    ∃ minimum : Fin N → Bool → Bool × Bool,
    ∃ corners : Fin N → Bool → Finset (Fin N), ∃ choice : ℕ → Bool,
    ∃ j : Fin N,
      RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
        familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
        sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice ∧
      familyOcc ∅ j = (L, u, R) ∧ familyRoots ∅ j = b ∧
      lengths j = b.toWord.length ∧
      cost j false false false = (u.length : ℚ) / (b.toWord.length : ℚ) := by
  obtain ⟨hOld, hMu⟩ := canonical_source_in_winner_run_domain
    m n hm hn hbound s hs triangles hprev A hA
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, hRun⟩ :=
    exists_rank_winner_run_succ m n hm hn hbound s hs triangles hprev A hOld hMu
  obtain ⟨j, hOccurrence, hRoot, hLength, hCost⟩ :=
    hRun.toRankWinnerComparisonDataHypotheses.label_of_source_mark (by omega)
      L u R b K hmark hb hu hlong
  exact ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j,
    hRun, hOccurrence, hRoot, hLength, hCost⟩

end BurnsideX.Proof

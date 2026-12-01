/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedLabelInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.CanonicalRunPreferences

/-! # One observed label of an actual finite winner run

The displayed costs and bit are parameters. Their provenance is an actual
label of one complete run, including its selected minima and positioned
physical decision data. No unproved original-side preference is a field.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Canonical self-replay and SAME-family faithfulness give the actual
observed bit and its scalar preference. This does not assume either law
as part of the proof-interface bundle. -/
theorem RankWinnerObservedLabelHypotheses.original_choice
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ k, k ≤ s - 1 → RankConstructionHypotheses m n k triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n s)
    {falseCost trueCost : ℚ} {bit : Bool}
    (h : RankWinnerObservedLabelHypotheses m n s A falseCost trueCost bit) :
    bit = false ∧ falseCost ≤ trueCost := by
  obtain ⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, hx, hy, hbit⟩ := h.realizes
  have hfalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound s hs
    triangles hprev A hA M lengths cores coreRoots words familyOcc familyRoots familyLeft
    familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores
    sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice hRun
  refine ⟨hbit.trans (hfalse j), ?_⟩
  rw [hx, hy]
  simpa only [hfalse j, Bool.not_false] using hRun.winner j

end BurnsideX.Proof

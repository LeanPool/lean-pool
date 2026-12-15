/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun

/-! # Actual marked comparison of two source cubes -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Positioned comparison of two actual source cubes across at most one
base face. All candidate indices and words are parameters. Marginality is
quantified by an actual cost row, not by a weaker present-length estimate. -/
structure RankWinnerMarkedCubeComparisonHypotheses (m N M K : ℕ)
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (lengths : Fin N → ℕ) (otherLengths : Fin M → ℕ)
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (baseNew : Finset (Fin M)) : Prop where
  old_order : StrictMono oldIndex
  new_order : StrictMono newIndex
  base_face : baseNew = ∅ ∨ ∃ j : Fin K, baseNew = {newIndex j}
  corner_words : ∀ T : Finset (Fin K),
    words (T.image oldIndex) = otherWords (baseNew ∆ T.image newIndex)
  marks : ∀ (T : Finset (Fin K)) (j : Fin K),
    signedOcc (T.image oldIndex) (oldIndex j) =
      otherSignedOcc (baseNew ∆ T.image newIndex) (newIndex j)
  roots : ∀ (T : Finset (Fin K)) (j : Fin K),
    signedRoots (T.image oldIndex) (oldIndex j) =
      otherSignedRoots (baseNew ∆ T.image newIndex) (newIndex j)
  periods : ∀ j, lengths (oldIndex j) = otherLengths (newIndex j)
  old_marginal : ∀ i : Fin N, (∀ j, oldIndex j ≠ i) →
    ∃ l q : Bool, cost i l false q < 78
  new_marginal : ∀ i : Fin M, (∀ j, newIndex j ≠ i) →
    ∃ l q : Bool, otherCost i l false q < 78

end BurnsideX.Proof

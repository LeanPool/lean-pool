/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun

/-! # Actual finite winner outputs stay in the preceding canonical set -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every finite corner in the defining actual run is preceding-rank
canonical, including its selected output corner. No output uniqueness or
new-rank classification is used. -/
theorem IsRankWinnerOutput.mem_preceding {m n s : ℕ} {A W : FreeGroup (Fin m)}
    (h : IsRankWinnerOutput n s A W) : W ∈ canonicalWords n (s - 1) := by
  obtain ⟨_, _, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, hRun, hWord⟩ :=
    (isRankWinnerOutput_iff n s A W).mp h
  rw [hWord]
  exact (hRun.family.stage _).canonical

end BurnsideX.Proof

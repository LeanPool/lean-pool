/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerFrameInterface

/-! # The literal retained ends of a selected affected region -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The selected first/last-turn certificate retains literal outside ends
of both the prepared source and its actual winner output. The empty-mask
case uses the original prepared cuts. -/
theorem RankWinnerAffectedRegionHypotheses.retained_ends {m n s : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    {C W L Q R p q : FreeGroup (Fin m)}
    (h : RankWinnerAffectedRegionHypotheses (triangles := triangles) m n s C W L R p q)
    (hC : C.toWord = L.toWord ++ Q.toWord ++ R.toWord) :
    p.toWord <+: L.toWord ∧ q.toWord <:+ R.toWord ∧
      p.toWord <+: W.toWord ∧ q.toWord <:+ W.toWord := by
  have hLC : L.toWord <+: C.toWord := by
    rw [hC]
    exact ⟨Q.toWord ++ R.toWord, by simp only [List.append_assoc]⟩
  have hRC : R.toWord <:+ C.toWord := by
    rw [hC]
    exact List.suffix_append _ _
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, hRun, hWord, hcases⟩ := h.run
  rcases hcases with ⟨hempty, hp, hq⟩ |
    ⟨i, j, P, Qi, Pj, Q', hi, hj, _, _, _, hP, hQ, hpL, hpP, _, hqR, hqQ, _⟩
  · have hWC : W = C := hWord.trans ((congrArg words hempty).trans hRun.family.source)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp]
    · rw [hq]
    · rw [hp, hWC]
      exact hLC
    · rw [hq, hWC]
      exact hRC
  · refine ⟨hpL, hqR, ?_, ?_⟩
    · rw [hWord]
      exact hpP.trans (hP _ (fun _ hx => hx) hi)
    · rw [hWord]
      exact hqQ.trans (hQ _ (fun _ hx => hx) hj)

end BurnsideX.Proof

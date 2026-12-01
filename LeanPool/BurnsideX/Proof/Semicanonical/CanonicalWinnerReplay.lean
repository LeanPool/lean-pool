/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.NormalizationIngredients

/-! # Actual replay for lambda-domain outputs and canonical inputs

Both endpoints in this argument have the lambda bound. Their NEW ordered
mask path is bounded by the auxiliary band. No claim is made about the
intermediate words in the original winner history on a general mu input.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

include hm hn hbound hr hprev

/-- An actual winner output of a lambda-small input replays to itself.
The endpoints supply a NEW bounded ordered-mask connection. -/
theorem rank_winner_output_replays_of_lambda_input
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (hsmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) A)
    (hAB : IsRankWinnerOutput n (r + 1) A B) :
    IsRankWinnerOutput n (r + 1) B B := by
  classical
  have hlaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hmu : (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 123 := by linarith only [hnQ]
  have hAmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A :=
    fun h => hsmall (h.mono_threshold hmu)
  have hprops := hlaws.output_properties A B
    (by simpa only [Nat.add_sub_cancel] using hA) hAmu hAB
  obtain ⟨_, _, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, hRun, hBword⟩ :=
    (isRankWinnerOutput_iff n (r + 1) A B).mp hAB
  let T := Finset.univ.filter (fun i : Fin N => choice i.val = true)
  have hS : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) (words ∅) := by
    rw [hRun.family.source]
    intro h
    exact hsmall (h.mono_threshold (by linarith))
  have hT : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) (words T) := by
    change ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46)
      (words (Finset.univ.filter (fun i : Fin N => choice i.val = true)))
    rw [← hBword]
    intro h
    exact hprops.2.1 (h.mono_threshold (by linarith))
  have heq := rank_signed_masks_equivalent_of_kappa_bounds hRun.family hRun.signed
    hm hn hbound (by omega : 0 < r + 1)
    (fun i hi => (hprev i (by omega)).toRankCoreHypotheses)
    hRun.family.graph ∅ T hS hT
  have heqAB : IsSemicanonicalTurnEquivalent n (r + 1) A B := by
    simpa only [hRun.family.source, T, ← hBword] using heq
  obtain ⟨D, hBD⟩ := hlaws.exists_output B hprops.1
    (fun h => hprops.2.1 (h.mono_threshold hmu))
  have hout := rank_winner_output_eq_of_equivalent_succ
    m n hm hn hbound r hr triangles hprev A B B D hAB hBD heqAB
  rw [← hout] at hBD
  exact hBD

/-- The image definition uses lambda inputs, so every canonical word has
an actual self-replay. No current normalization law is needed. -/
theorem canonical_word_has_winner_self_replay
    (B : FreeGroup (Fin m)) (hB : B ∈ canonicalWords n (r + 1)) :
    IsRankWinnerOutput n (r + 1) B B := by
  obtain ⟨A, hA, hsmall, hAB⟩ :=
    (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) B).mp hB
  exact rank_winner_output_replays_of_lambda_input m n hm hn hbound r hr triangles hprev
    A B (by simpa only [Nat.add_sub_cancel] using hA) hsmall hAB

/-- Any actual run on a canonical input has that same output word.
This does not identify its individual choice bits without a separate
faithfulness argument for the signed family. -/
theorem winner_output_eq_canonical_input
    (B C : FreeGroup (Fin m)) (hB : B ∈ canonicalWords n (r + 1))
    (hBC : IsRankWinnerOutput n (r + 1) B C) : C = B := by
  have hBB := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev B hB
  have hdata := (isRankWinnerOutput_iff n (r + 1) B C).mp hBC
  exact rank_winner_output_unique_succ m n hm hn hbound r hr triangles hprev B C B
    (by simpa only [Nat.add_sub_cancel] using hdata.1) hdata.2.1 hBC hBB

end BurnsideX.Proof

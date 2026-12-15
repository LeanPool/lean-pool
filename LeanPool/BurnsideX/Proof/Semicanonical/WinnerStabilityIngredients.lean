/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunComparison

/-! # The immediate determinism and source-change obligations

Both concern actual runs using the same fixed threshold sequence. Their
proofs must establish physical tie-cut independence and the changed ≥78
label enumeration, including insertions and deletions. Neither property is
part of the deferred definition of a winner output.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: all actual winner runs at one μ-bounded input give one word.
This includes independence of minimizing witnesses and physical tie cuts. -/
theorem rank_winner_output_unique_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (A U V : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (hsmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A)
    (hAU : IsRankWinnerOutput n (r + 1) A U)
    (hAV : IsRankWinnerOutput n (r + 1) A V) : U = V := by
  obtain ⟨_, _, N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
      familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight, sideCores,
      sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners, choice, hRun,
      hU⟩ := (isRankWinnerOutput_iff n (r + 1) A U).mp hAU
  obtain ⟨_, _, M, otherLengths, otherCores, otherCoreRoots, otherWords, otherFamilyOcc,
      otherFamilyRoots, otherFamilyLeft, otherFamilyRight, otherSideOcc, otherSideRoots,
      otherSignedOcc, otherSignedRoots, otherSignedLeft, otherSignedRight, otherSideCores,
      otherSideCoreRoots, otherCost, otherInteracts, otherAllowedLeft, otherAllowedRight,
      otherMinimum, otherCorners, otherChoice, hOtherRun, hV⟩ := (isRankWinnerOutput_iff n (r +
      1) A V).mp hAV
  rw [hU, hV]
  exact rank_winner_output_words_eq_of_common_comparison m n hm hn hbound (r + 1) (by omega)
    triangles (fun i hi => hprev i (by omega))
    A A (by simpa only [Nat.add_sub_cancel] using hA)
      (by simpa only [Nat.add_sub_cancel] using hA) hsmall hsmall (Or.inl rfl) N M
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight minimum corners choice
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
        otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
        otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
        otherChoice
    hRun hOtherRun

/-- Higher: source-changing measured turns preserve actual winner outputs
on the whole μ domain. This is stronger than auxiliary-band stability and
must account for born/deleted labels and their threshold-sequence indices. -/
theorem rank_winner_output_eq_of_mu_turn_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (A B U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (hsmallA : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) B)
    (hturn : IsRankTurnAtLeast n (r + 1) 15 A B)
    (hAU : IsRankWinnerOutput n (r + 1) A U)
    (hBV : IsRankWinnerOutput n (r + 1) B V) : U = V := by
  obtain ⟨_, _, N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
      familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight, sideCores,
      sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners, choice, hRun,
      hU⟩ := (isRankWinnerOutput_iff n (r + 1) A U).mp hAU
  obtain ⟨_, _, M, otherLengths, otherCores, otherCoreRoots, otherWords, otherFamilyOcc,
      otherFamilyRoots, otherFamilyLeft, otherFamilyRight, otherSideOcc, otherSideRoots,
      otherSignedOcc, otherSignedRoots, otherSignedLeft, otherSignedRight, otherSideCores,
      otherSideCoreRoots, otherCost, otherInteracts, otherAllowedLeft, otherAllowedRight,
      otherMinimum, otherCorners, otherChoice, hOtherRun, hV⟩ := (isRankWinnerOutput_iff n (r +
      1) B V).mp hBV
  rw [hU, hV]
  exact rank_winner_output_words_eq_of_common_comparison m n hm hn hbound (r + 1) (by omega)
    triangles (fun i hi => hprev i (by omega))
    A B (by simpa only [Nat.add_sub_cancel] using hA)
      (by simpa only [Nat.add_sub_cancel] using hB) hsmallA hsmallB (Or.inr hturn) N M
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight minimum corners choice
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
        otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
        otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
        otherChoice
    hRun hOtherRun

end BurnsideX.Proof

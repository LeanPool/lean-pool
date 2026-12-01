/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SignedComplementUnprocessedComparison
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedComplementProcessedComparison

/-! # Independence of the marked opposite side from signed-family choices -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: matching actual signed sides determine the same marked opposite
side. The inputs retain their full literal cut and aligned root. This must
compare the actual inverse diagrams when one or both sides are processed;
equality of output words alone does not identify their marked occurrences. -/
theorem rank_signed_complement_data_eq_of_same_side {m n r N M : ℕ}
    {E : Fin N → Fin N → Prop} {otherE : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hother : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (hupper : ∀ T i, i ∉ T → (familyOcc T i).2.1.length ≤
      (n - 46) * (familyRoots T i).toWord.length)
    (hotherUpper : ∀ T i, i ∉ T → (otherFamilyOcc T i).2.1.length ≤
      (n - 46) * (otherFamilyRoots T i).toWord.length)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (S : Finset (Fin M)) (i : Fin N) (j : Fin M)
    (hword : words T = otherWords S)
    (hmark : signedOcc T i = otherSignedOcc S j)
    (hroot : signedRoots T i = otherSignedRoots S j) :
    signedOcc (if i ∈ T then T.erase i else insert i T) i =
        otherSignedOcc (if j ∈ S then S.erase j else insert j S) j ∧
      signedRoots (if i ∈ T then T.erase i else insert i T) i =
        otherSignedRoots (if j ∈ S then S.erase j else insert j S) j := by
  by_cases hi : i ∈ T
  · exact rank_signed_complement_data_eq_of_processed_side h hother hupper hotherUpper
      hm hn hbound hr hprev T S i j hword hmark hroot (Or.inl hi)
  · by_cases hj : j ∈ S
    · exact rank_signed_complement_data_eq_of_processed_side h hother hupper hotherUpper
        hm hn hbound hr hprev T S i j hword hmark hroot (Or.inr hj)
    · exact rank_signed_complement_data_eq_of_two_unprocessed_sides h hother hupper hotherUpper
        hm hn hbound hr hprev T S i j hword hmark hroot hi hj

end BurnsideX.Proof

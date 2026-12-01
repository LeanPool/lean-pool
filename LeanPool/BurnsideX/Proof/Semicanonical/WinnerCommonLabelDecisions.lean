/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonProfiles

/-! # Physical decisions on retained comparison labels -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Higher: actual retained labels have the same winner orientation,
with precisely the prescribed base-face bit reversed. Prove essential scan
transport across marginal insertions/deletions and physical minimum-cut
compatibility; scalar equality alone does not supply this conclusion. -/
theorem rank_winner_common_label_decisions (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n s ((n : ℚ) - 123) B)
    (hsource : A = B ∨ IsRankTurnAtLeast n s 15 A B) (N M : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M)) (otherChoice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n s M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (baseNew : Finset (Fin M))
    (hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc
        otherSignedOcc signedRoots otherSignedRoots
      lengths otherLengths cost otherCost oldIndex newIndex baseNew) :
    ∀ j : Fin K, choice (oldIndex j).val =
      if newIndex j ∈ baseNew then !(otherChoice (newIndex j).val)
      else otherChoice (newIndex j).val := by
  intro j
  let c := fun own : Bool => cost (oldIndex j)
    (minimum (oldIndex j) own).1 own (minimum (oldIndex j) own).2
  let d := fun own : Bool => otherCost (newIndex j)
    (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else own)).1
    (if newIndex j ∈ baseNew then !own else own)
    (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else own)).2
  have hmatch : ∀ own, c own = d own := rank_winner_common_minimum_profiles
      m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners choice
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice hRun hOtherRun
      K oldIndex newIndex baseNew hComparison j
  have hother : d (if newIndex j ∈ baseNew then !(otherChoice (newIndex j).val)
      else otherChoice (newIndex j).val) ≤
      d (!(if newIndex j ∈ baseNew then !(otherChoice (newIndex j).val)
        else otherChoice (newIndex j).val)) := by
    by_cases hflip : newIndex j ∈ baseNew
    · simpa [d, hflip] using hOtherRun.winner (newIndex j)
    · simpa [d, hflip] using hOtherRun.winner (newIndex j)
  apply bool_winner_agreement_of_matching_profiles c d (choice (oldIndex j).val)
    (if newIndex j ∈ baseNew then !(otherChoice (newIndex j).val)
      else otherChoice (newIndex j).val)
    hmatch (hRun.winner (oldIndex j)) hother
  intro htie
  exact rank_winner_common_tied_label_decision
      m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners choice
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice hRun hOtherRun
      K oldIndex newIndex baseNew hComparison j htie

end BurnsideX.Proof

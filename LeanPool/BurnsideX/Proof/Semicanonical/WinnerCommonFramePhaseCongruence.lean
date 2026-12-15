/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.BoundaryLiftCongruence
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonFrameBoundaryCongruence

/-! # Transport the physical circle and shared midpoint cut lift -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher, physical circle and cut-phase congruence: follow the actual minimizing scan cuts across
the common cube,
including marginal labels, and identify the oriented circle and the SUM of
its two starting lifts. Both correcting diagrams keep their physical prefix
classes. Scalar minimum equality or a root length alone does not supply
these equations. No equality of midpoint segments is assumed. -/
theorem exists_rank_winner_common_tied_frame_phase_congruence (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    (corners : Fin N → Bool → Finset (Fin N))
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
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (hRun : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherRun : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (baseNew : Finset (Fin M))
    (hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc
        otherSignedOcc signedRoots otherSignedRoots
      lengths otherLengths cost otherCost oldIndex newIndex baseNew)
    (j : Fin K)
    (htie : cost (oldIndex j) (minimum (oldIndex j) false).1 false (minimum (oldIndex j) false).2 =
      cost (oldIndex j) (minimum (oldIndex j) true).1 true (minimum (oldIndex j) true).2)
    (oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle : List (Fin m × Bool))
    (oldcycles oldIu oldIv oldFu oldFv : ℕ) (oldshifted : FreeGroup (Fin m))
    (oldu₀ oldv₀ oldc oldd : List (Fin m × Bool))
    (oldp oldd₁ oldd₂ oldd₃ olde : FreeGroup (Fin m)) (oldtail : List (Fin m × Bool))
    (newremovedLeft newremovedRight newcapLeft newcapRight newmiddle : List (Fin m × Bool))
    (newcycles newIu newIv newFu newFv : ℕ) (newshifted : FreeGroup (Fin m))
    (newu₀ newv₀ newc newd : List (Fin m × Bool))
    (newp newd₁ newd₂ newd₃ newe : FreeGroup (Fin m)) (newtail : List (Fin m × Bool))
    (hOldFrame : RankWinnerTiedFrameHypotheses m n s N lengths words familyOcc signedOcc
        familyRoots signedRoots signedLeft corners (oldIndex j)
      oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle oldcycles oldIu oldIv oldFu
          oldFv oldshifted oldu₀ oldv₀ oldc oldd oldp oldd₁ oldd₂ oldd₃ olde oldtail)
    (hNewFrame : RankWinnerTiedFrameHypotheses m n s M otherLengths otherWords otherFamilyOcc
        otherSignedOcc otherFamilyRoots otherSignedRoots otherSignedLeft otherCorners (newIndex j)
      newremovedLeft newremovedRight newcapLeft newcapRight newmiddle newcycles newIu newIv newFu
          newFv newshifted newu₀ newv₀ newc newd newp newd₁ newd₂ newd₃ newe newtail) :
    if newIndex j ∈ baseNew then
      ∃ origin : ℕ,
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord =
          FreeGroup.invRev ((familyRoots (corners (oldIndex j) true) (oldIndex j) ^
              n).toWord.rotate origin) ∧
        (newIu + newIv + oldIu + oldIv) % (2 * (familyRoots (corners (oldIndex j) true) (oldIndex
            j) ^ n).toWord.length) =
          (2 * origin) % (2 * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^
              n).toWord.length)
    else
      ∃ origin : ℕ,
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord = (familyRoots
            (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.rotate origin ∧
        (newIu + newIv + 2 * origin) % (2 * (familyRoots (corners (oldIndex j) true) (oldIndex j)
            ^ n).toWord.length) =
          (oldIu + oldIv) % (2 * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^
              n).toWord.length) := by
  classical
  have hcuts := exists_rank_winner_common_tied_frame_boundary_congruence
    m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
    (hRun := hRun) (hOtherRun := hOtherRun) (hComparison := hComparison) (j := j)
    (_htie := htie) (hOldFrame := hOldFrame) (hNewFrame := hNewFrame)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, holdU, holdV, _⟩ := hOldFrame.geometry
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnewU, hnewV, _⟩ := hNewFrame.geometry
  have hold := boundary_lift_sum_modEq (familyRoots (corners (oldIndex j) true) (oldIndex j) ^
      n).toWord.length oldcycles oldIu oldIv
    _ _ oldremovedLeft.length oldcapLeft.length holdU holdV
  by_cases hbase : newIndex j ∈ baseNew
  · rw [ite_eq_left hbase] at hcuts ⊢
    obtain ⟨origin, hcircle, hboundary⟩ := hcuts
    have hlength : (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^
        n).toWord.length = (familyRoots (corners (oldIndex j) true) (oldIndex j) ^
        n).toWord.length := by
      simpa only [FreeGroup.invRev_length, List.length_rotate] using congrArg List.length hcircle
    have hnew := boundary_lift_sum_modEq (otherFamilyRoots (otherCorners (newIndex j) true)
        (newIndex j) ^ n).toWord.length newcycles newIu newIv
      _ _ newremovedLeft.length newcapLeft.length hnewU hnewV
    rw [hlength] at hnew
    refine ⟨origin, hcircle, ?_⟩
    simpa only [Nat.ModEq, Nat.add_assoc] using boundary_lift_complement_congruence
      _ (oldIu + oldIv) (newIu + newIv) _ _ _ _ origin hold hnew hboundary
  · rw [ite_eq_right hbase] at hcuts ⊢
    obtain ⟨origin, hcircle, hboundary⟩ := hcuts
    have hlength : (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^
        n).toWord.length = (familyRoots (corners (oldIndex j) true) (oldIndex j) ^
        n).toWord.length := by
      simpa only [List.length_rotate] using congrArg List.length hcircle
    have hnew := boundary_lift_sum_modEq (otherFamilyRoots (otherCorners (newIndex j) true)
        (newIndex j) ^ n).toWord.length newcycles newIu newIv
      _ _ newremovedLeft.length newcapLeft.length hnewU hnewV
    rw [hlength] at hnew
    refine ⟨origin, hcircle, ?_⟩
    simpa only [Nat.ModEq] using boundary_lift_direct_congruence
      _ (oldIu + oldIv) (newIu + newIv) _ _ _ _ origin hold hnew hboundary

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonAdmissibleProfiles
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonPhysicalTie
public import LeanPool.BurnsideX.ART.Semicanonical.WinnerBoolComparison

/-! # Scalar profile transport and the separate physical tied comparison -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Transport essential certification scans across the genuinely
marginal inserted/deleted labels, then compare both actual minimum values.
This is a statement about the selected minima; it does not assert that their
marked physical cuts agree or determine the winner in the tied case. -/
theorem rank_winner_common_minimum_profiles (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
      lengths otherLengths cost otherCost oldIndex newIndex baseNew)
    (j : Fin K) :
    ∀ own : Bool, cost (oldIndex j) (minimum (oldIndex j) own).1 own (minimum (oldIndex j) own).2 =
      otherCost (newIndex j) (otherMinimum (newIndex j) (if newIndex j ∈ baseNew then !own else
          own)).1
        (if newIndex j ∈ baseNew then !own else own) (otherMinimum (newIndex j) (if newIndex j ∈
            baseNew then !own else own)).2 := by
  intro own
  obtain ⟨⟨p, hp, hpeq⟩, ⟨q, hq, hqeq⟩⟩ :=
    exists_rank_common_admissible_minimum_witnesses
      m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners choice
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice hRun hOtherRun
      K oldIndex newIndex baseNew hComparison j own
  apply le_antisymm
  · exact (hRun.minimum_le (oldIndex j) own q hq).trans_eq hqeq
  · exact (hOtherRun.minimum_le (newIndex j)
      (if newIndex j ∈ baseNew then !own else own) p hp).trans_eq hpeq

/-- When the actual two old minimum values tie, transport the
positioned midpoint frames and their six-word shortlex decisions across this
same marked comparison. Scalar equality alone is not a premise sufficient
for the conclusion. The complete runs, minima, corners and comparison are
retained; no assertion for arbitrary independently chosen frames is made. -/
theorem rank_winner_common_tied_label_decision (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
      lengths otherLengths cost otherCost oldIndex newIndex baseNew)
    (j : Fin K)
    (htie : cost (oldIndex j) (minimum (oldIndex j) false).1 false (minimum (oldIndex j) false).2 =
      cost (oldIndex j) (minimum (oldIndex j) true).1 true (minimum (oldIndex j) true).2) :
    choice (oldIndex j).val =
      if newIndex j ∈ baseNew then !(otherChoice (newIndex j).val)
      else otherChoice (newIndex j).val := by
  classical
  have hprofiles := rank_winner_common_minimum_profiles
      m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners choice
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice hRun hOtherRun
      K oldIndex newIndex baseNew hComparison j
  have hOtherTie :
      otherCost (newIndex j) (otherMinimum (newIndex j) false).1 false
        (otherMinimum (newIndex j) false).2 =
      otherCost (newIndex j) (otherMinimum (newIndex j) true).1 true
        (otherMinimum (newIndex j) true).2 := by
    by_cases hb : newIndex j ∈ baseNew
    · have h₀ := hprofiles false
      have h₁ := hprofiles true
      simp only [hb, ↓reduceIte, Bool.not_false, Bool.not_true] at h₀ h₁
      exact h₁.symm.trans (htie.symm.trans h₀)
    · have h₀ := hprofiles false
      have h₁ := hprofiles true
      simp only [hb, ↓reduceIte] at h₀ h₁
      exact h₀.symm.trans (htie.trans h₁)
  obtain ⟨oldremovedLeft, oldremovedRight, oldcapLeft, oldcapRight, oldmiddle, oldcycles, oldIu,
      oldIv, oldFu, oldFv, oldshifted, oldu₀, oldv₀, oldc, oldd, oldp, oldd₁, oldd₂, oldd₃, olde,
      oldtail, oldhdiagram, oldhremovedLeft, oldhremovedRight, oldhleft, oldhraw, oldhbody,
      oldhlong, oldhremovedLeftShort, oldhremovedRightShort, oldhcapLeftShort, oldhcapRightShort,
      oldhIu, oldhIv, oldhframe, oldhkeys⟩ :=
    hRun.tie (oldIndex j) htie
  obtain ⟨oldkey, oldhleast, oldhchoice⟩ := oldhkeys
  obtain ⟨newremovedLeft, newremovedRight, newcapLeft, newcapRight, newmiddle, newcycles, newIu,
      newIv, newFu, newFv, newshifted, newu₀, newv₀, newc, newd, newp, newd₁, newd₂, newd₃, newe,
      newtail, newhdiagram, newhremovedLeft, newhremovedRight, newhleft, newhraw, newhbody,
      newhlong, newhremovedLeftShort, newhremovedRightShort, newhcapLeftShort, newhcapRightShort,
      newhIu, newhIv, newhframe, newhkeys⟩ :=
    hOtherRun.tie (newIndex j) hOtherTie
  obtain ⟨newkey, newhleast, newhchoice⟩ := newhkeys
  have hmem := rank_winner_common_physical_tie_key_membership
      m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners
          hRun.toRankWinnerComparisonDataHypotheses hOtherRun.toRankWinnerComparisonDataHypotheses
      K oldIndex newIndex baseNew hComparison j htie
      oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle oldcycles oldIu oldIv oldFu
          oldFv oldshifted oldu₀ oldv₀ oldc oldd oldp oldd₁ oldd₂ oldd₃ olde oldtail
      newremovedLeft newremovedRight newcapLeft newcapRight newmiddle newcycles newIu newIv newFu
          newFv newshifted newu₀ newv₀ newc newd newp newd₁ newd₂ newd₃ newe newtail
      ⟨⟨oldhdiagram, oldhremovedLeft, oldhremovedRight, oldhleft, oldhraw, oldhbody, oldhlong,
          oldhremovedLeftShort, oldhremovedRightShort, oldhcapLeftShort, oldhcapRightShort,
          oldhIu, oldhIv, oldhframe⟩⟩ ⟨⟨newhdiagram, newhremovedLeft, newhremovedRight, newhleft,
          newhraw, newhbody, newhlong, newhremovedLeftShort, newhremovedRightShort,
          newhcapLeftShort, newhcapRightShort, newhIu, newhIv, newhframe⟩⟩
      oldkey newkey oldhleast newhleast
  exact bool_decisions_of_side_membership _ _ _ _ _ oldhchoice newhchoice hmem

end BurnsideX.Proof

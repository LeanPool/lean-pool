/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonFrameCutTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrameComplementTransport

/-! # Transport of the actual tied midpoint segments across a common cube -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Higher: identify the literal midpoint segments of the two actual
minimizing frames. This requires matching both physical endpoints modulo
the same period, through the actual scans and marginal labels. Equal minimum
values alone are insufficient. A processed base label exchanges the two
segments and reverses the endpoint letters; no winner choice is assumed. -/
theorem rank_winner_common_tied_frame_segments (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
      newu₀ = oldv₀ ∧ newv₀ = oldu₀ ∧
        newc = FreeGroup.invRev oldc ∧ newd = FreeGroup.invRev oldd
    else
      newu₀ = oldu₀ ∧ newv₀ = oldv₀ ∧ newc = oldc ∧ newd = oldd := by
  have hcut := exists_rank_winner_common_tied_frame_cut_transport
    m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
      (hRun := hRun) (hOtherRun := hOtherRun) (hComparison := hComparison) (j := j)
      (htie := htie) (hOldFrame := hOldFrame) (hNewFrame := hNewFrame)
  obtain ⟨_hD, _hremovedL, _hremovedR, _hcap, _hraw, _hnegative, _hmiddle,
    _hremovedLshort, _hremovedRshort, _hcapLshort, _hcapRshort, _hliftU, _hliftV, hOldProfile⟩ :=
      hOldFrame.geometry
  obtain ⟨_hD', _hremovedL', _hremovedR', _hcap', _hraw', _hnegative', _hmiddle',
    _hremovedLshort', _hremovedRshort', _hcapLshort', _hcapRshort', _hliftU', _hliftV',
        hNewProfile⟩ :=
      hNewFrame.geometry
  have hOldNot : oldIndex j ∉ corners (oldIndex j) true := by
    intro hmem
    rcases (hRun.corner (oldIndex j) true (oldIndex j)).mp hmem with hself | hself
    · exact (lt_irrefl _) hself.1.lt
    · exact (lt_irrefl _) hself.1.lt
  have hNewNot : newIndex j ∉ otherCorners (newIndex j) true := by
    intro hmem
    rcases (hOtherRun.corner (newIndex j) true (newIndex j)).mp hmem with hself | hself
    · exact (lt_irrefl _) hself.1.lt
    · exact (lt_irrefl _) hself.1.lt
  have hOldCyc := (root_properties_of_pow_mem_relators n s (by omega) (by omega)
    (familyRoots (corners (oldIndex j) true) (oldIndex j))
      ((hRun.family.stage _).relator _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hOldNot⟩))).2
  have hNewCyc := (root_properties_of_pow_mem_relators n s (by omega) (by omega)
    (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j))
      ((hOtherRun.family.stage _).relator _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNewNot⟩))).2
  by_cases hbase : newIndex j ∈ baseNew
  · rw [ite_eq_left hbase] at hcut ⊢
    obtain ⟨origin, cycles, hcircle, hstarts⟩ := hcut
    exact winner_profile_frame_segments_swap_of_complemented_start_sums (by omega) (by omega)
      _ oldshifted _ newshifted _ _ _ _ oldIu oldIv oldFu oldFv newIu newIv newFu newFv
      oldu₀ oldv₀ oldc oldd newu₀ newv₀ newc newd hOldProfile hNewProfile hOldCyc hNewCyc
      origin cycles hcircle hstarts
  · rw [ite_eq_right hbase] at hcut ⊢
    obtain ⟨origin, cycles, hcircle, hstarts⟩ := hcut
    exact winner_profile_frame_segments_eq_of_translated_start_sums (by omega) (by omega)
      _ oldshifted _ newshifted _ _ _ _ oldIu oldIv oldFu oldFv newIu newIv newFu newFv
      oldu₀ oldv₀ oldc oldd newu₀ newv₀ newc newd hOldProfile hNewProfile hOldCyc hNewCyc
      origin cycles hcircle hstarts

end BurnsideX.Proof

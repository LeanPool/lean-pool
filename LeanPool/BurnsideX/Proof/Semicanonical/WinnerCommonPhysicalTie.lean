/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonFrameSegments

/-! # Physical least-key transport across the same marked source comparison -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Higher: compare the least keys of the two actual positioned tied frames,
including the side exchange at a processed base label. Both full complement
diagrams and phase lifts are retained. No choice/side equivalence is a premise;
the parent applies the two actual decision certificates only afterwards. -/
theorem rank_winner_common_physical_tie_key_membership (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    let oldLeftWords : Finset (List (Fin m × Bool)) :=
      {oldu₀, FreeGroup.invRev oldu₀, oldc ++ oldu₀, oldu₀ ++ oldd,
        FreeGroup.invRev oldu₀ ++ FreeGroup.invRev oldc,
        FreeGroup.invRev oldd ++ FreeGroup.invRev oldu₀}
    let oldRightWords : Finset (List (Fin m × Bool)) :=
      {oldv₀, FreeGroup.invRev oldv₀, FreeGroup.invRev oldc ++ oldv₀,
        oldv₀ ++ FreeGroup.invRev oldd, FreeGroup.invRev oldv₀ ++ oldc,
        oldd ++ FreeGroup.invRev oldv₀}
    let oldLeftKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
      oldLeftWords.image (fun w => toLex (w.length, w.map toLex))
    let oldRightKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
      oldRightWords.image (fun w => toLex (w.length, w.map toLex))
    let newLeftWords : Finset (List (Fin m × Bool)) :=
      {newu₀, FreeGroup.invRev newu₀, newc ++ newu₀, newu₀ ++ newd,
        FreeGroup.invRev newu₀ ++ FreeGroup.invRev newc,
        FreeGroup.invRev newd ++ FreeGroup.invRev newu₀}
    let newRightWords : Finset (List (Fin m × Bool)) :=
      {newv₀, FreeGroup.invRev newv₀, FreeGroup.invRev newc ++ newv₀,
        newv₀ ++ FreeGroup.invRev newd, FreeGroup.invRev newv₀ ++ newc,
        newd ++ FreeGroup.invRev newv₀}
    let newLeftKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
      newLeftWords.image (fun w => toLex (w.length, w.map toLex))
    let newRightKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
      newRightWords.image (fun w => toLex (w.length, w.map toLex))
    ∀ (key otherKey : ℕ ×ₗ List (Fin m ×ₗ Bool)),
      IsLeast (↑(oldLeftKeys ∆ oldRightKeys) : Set (ℕ ×ₗ List (Fin m ×ₗ Bool))) key →
      IsLeast (↑(newLeftKeys ∆ newRightKeys) : Set (ℕ ×ₗ List (Fin m ×ₗ Bool))) otherKey →
      (key ∈ oldLeftKeys ↔
        if newIndex j ∈ baseNew then otherKey ∉ newLeftKeys else otherKey ∈ newLeftKeys) := by
  classical
  have hsegments := rank_winner_common_tied_frame_segments
    m n hm hn hbound s hs
    triangles hprev A B hA hB hsmallA
    hsmallB hsource N M lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost
    interacts allowedLeft allowedRight minimum corners otherLengths otherCores
    otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight
        otherSideOcc
    otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
        otherSideCoreRoots
    otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners hRun
    hOtherRun K oldIndex newIndex baseNew hComparison j
    htie oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle oldcycles
    oldIu oldIv oldFu oldFv oldshifted oldu₀ oldv₀
    oldc oldd oldp oldd₁ oldd₂ oldd₃ olde
    oldtail newremovedLeft newremovedRight newcapLeft newcapRight newmiddle newcycles
    newIu newIv newFu newFv newshifted newu₀ newv₀
    newc newd newp newd₁ newd₂ newd₃ newe
    newtail hOldFrame hNewFrame
  dsimp only
  intro key otherKey hOld hNew
  by_cases hbase : newIndex j ∈ baseNew
  · simp only [hbase, ↓reduceIte] at hsegments
    obtain ⟨hu, hv, hc, hd⟩ := hsegments
    simp only [hu, hv, hc, hd, FreeGroup.invRev_invRev] at hNew ⊢
    simp only [hbase, ↓reduceIte]
    have hkey : key = otherKey := hOld.unique (by simpa only [symmDiff_comm] using hNew)
    subst otherKey
    rcases Finset.mem_symmDiff.mp hOld.1 with ⟨hleft, hright⟩ | ⟨hright, hleft⟩
    · exact ⟨fun _ => hright, fun _ => hleft⟩
    · exact ⟨fun h => False.elim (hleft h), fun h => False.elim (h hright)⟩
  · simp only [hbase, ↓reduceIte] at hsegments
    obtain ⟨hu, hv, hc, hd⟩ := hsegments
    simp only [hu, hv, hc, hd] at hNew ⊢
    simp only [hbase, ↓reduceIte]
    exact (hOld.unique hNew) ▸ Iff.rfl

end BurnsideX.Proof

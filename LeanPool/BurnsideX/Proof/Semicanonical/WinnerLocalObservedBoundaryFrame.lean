/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerLocalTiedFrameBoundaryCongruence
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedBoundaryFrame
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerOriginalMarks
public import LeanPool.BurnsideX.Proof.Turns.ComplementCommonPrefixUniqueness

/-! # Actual local cuts construct the observed canonical-end boundary frame -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem exists_observed_boundary_frame_of_local_tied_data (m n : ℕ) (hm : 2 ≤ m) (hn : Odd
    n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (otherChoice : ℕ → Bool)
    (hOtherRun : RankWinnerRunHypotheses m n s M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (oldJ : Fin N) (newJ : Fin M)
    (hPeriod : lengths oldJ = otherLengths newJ)
    (hBaseRoot : familyRoots ∅ oldJ = otherFamilyRoots ∅ newJ)
    (hDirectional : ∀ own,
      otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false)
    (hValue : ∀ own, cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2 =
      otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2)
    (htie : cost oldJ (minimum oldJ false).1 false (minimum oldJ false).2 =
      cost oldJ (minimum oldJ true).1 true (minimum oldJ true).2)
    (oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle : List (Fin m × Bool))
    (oldcycles oldIu oldIv oldFu oldFv : ℕ) (oldshifted : FreeGroup (Fin m))
    (oldu₀ oldv₀ oldc oldd : List (Fin m × Bool))
    (oldp oldd₁ oldd₂ oldd₃ olde : FreeGroup (Fin m)) (oldtail : List (Fin m × Bool))
    (hOldFrame : RankWinnerTiedFrameHypotheses m n s N lengths words familyOcc signedOcc
        familyRoots signedRoots signedLeft corners oldJ
      oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle oldcycles oldIu oldIv oldFu
          oldFv oldshifted oldu₀ oldv₀ oldc oldd oldp oldd₁ oldd₂ oldd₃ olde oldtail)
    (remF capF rightF midF : List (Fin m × Bool))
    (pF d₁F d₂F d₃F eF : FreeGroup (Fin m)) (tailF : List (Fin m × Bool))
    (hF : RankComplementDiagramHypotheses m n s (familyOcc ∅ oldJ).1
      ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
      (words {oldJ}) pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ) midF tailF
      (signedOcc {oldJ} oldJ) (lengths oldJ))
    (hremF : remF = d₂F.toWord)
    (hcapF : (signedOcc {oldJ} oldJ).1 ++ capF = pF.toWord ++ d₃F.toWord)
    (hbodyF : (signedOcc {oldJ} oldJ).2.1 = capF ++ midF ++ rightF)
    (hlongF : 16 * lengths oldJ ≤ midF.length)
    (remG capG rightG midG : List (Fin m × Bool))
    (pG d₁G d₂G d₃G eG : FreeGroup (Fin m)) (tailG : List (Fin m × Bool))
    (hG : RankComplementDiagramHypotheses m n s (otherFamilyOcc ∅ newJ).1
      ((otherFamilyRoots ∅ newJ ^ n)⁻¹ * FreeGroup.mk (otherFamilyOcc ∅ newJ).2.1).toWord
      (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ) midG tailG
      (otherSignedOcc {newJ} newJ) (otherLengths newJ))
    (hremG : remG = d₂G.toWord)
    (hcapG : (otherSignedOcc {newJ} newJ).1 ++ capG = pG.toWord ++ d₃G.toWord)
    (hbodyG : (otherSignedOcc {newJ} newJ).2.1 = capG ++ midG ++ rightG)
    (hlongG : 16 * otherLengths newJ ≤ midG.length)
    (hBaselineDisplacement : capF.length + remG.length = capG.length + remF.length) :
    ∃ (bit : Bool) (a shifted : FreeGroup (Fin m)),
    ∃ positive negative : List (Fin m × Bool), ∃ Iu Iv Fu Fv : ℕ,
    ∃ u₀ v₀ c d : List (Fin m × Bool), ∃ origin : ℕ,
      RankWinnerObservedBoundaryFrameHypotheses m n s B
        (cost oldJ (minimum oldJ false).1 false (minimum oldJ false).2)
        (cost oldJ (minimum oldJ true).1 true (minimum oldJ true).2) bit
        (familyRoots (corners oldJ true) oldJ ^ n).toWord
        ((signedLeft (corners oldJ false) oldJ).length + oldremovedLeft.length)
        ((signedLeft (corners oldJ true) oldJ).length + oldcapLeft.length) origin
        a shifted positive negative Iu Iv Fu Fv u₀ v₀ c d := by
  have hOtherTie : otherCost newJ (otherMinimum newJ false).1 false (otherMinimum newJ false).2 =
      otherCost newJ (otherMinimum newJ true).1 true (otherMinimum newJ true).2 :=
    (hValue false).symm.trans (htie.trans (hValue true))
  obtain ⟨newremovedLeft, newremovedRight, newcapLeft, newcapRight, newmiddle, newcycles, newIu,
      newIv,
    newFu, newFv, newshifted, newu₀, newv₀, newc, newd, newp, newd₁, newd₂, newd₃, newe, newtail,
    newhdiagram, newhremovedLeft, newhremovedRight, newhleft, newhraw, newhbody, newhlong,
    newhremovedLeftShort, newhremovedRightShort, newhcapLeftShort, newhcapRightShort, newhIu,
        newhIv,
    newhframe, newhkeys⟩ := hOtherRun.tie newJ hOtherTie
  have hNewFrame : RankWinnerTiedFrameHypotheses m n s M otherLengths otherWords
      otherFamilyOcc otherSignedOcc otherFamilyRoots otherSignedRoots otherSignedLeft otherCorners
          newJ
      newremovedLeft newremovedRight newcapLeft newcapRight newmiddle newcycles newIu newIv newFu
          newFv
      newshifted newu₀ newv₀ newc newd newp newd₁ newd₂ newd₃ newe newtail :=
    ⟨⟨newhdiagram, newhremovedLeft, newhremovedRight, newhleft, newhraw, newhbody, newhlong,
      newhremovedLeftShort, newhremovedRightShort, newhcapLeftShort, newhcapRightShort,
      newhIu, newhIv, newhframe⟩⟩
  obtain ⟨origin, hCircle, hBoundary⟩ :=
    exists_rank_winner_local_tied_frame_boundary_congruence_of_left_minimum_differences
      m n hm hn hbound s hs triangles hprev A B N M
      (hRun := hRun) (hOtherRun := hOtherRun.toRankWinnerComparisonDataHypotheses)
      (oldJ := oldJ) (newJ := newJ) (hPeriod := hPeriod) (hBaseRoot := hBaseRoot)
      (hDirectional := hDirectional) (hOldFrame := hOldFrame) (hNewFrame := hNewFrame)
      (hF := hF) (hremF := hremF) (hcapF := hcapF) (hbodyF := hbodyF) (hlongF := hlongF)
      (hG := hG) (hremG := hremG) (hcapG := hcapG) (hbodyG := hbodyG) (hlongG := hlongG)
      (hBaselineDisplacement := hBaselineDisplacement)
  refine ⟨otherChoice newJ.val, otherFamilyRoots (otherCorners newJ true) newJ, newshifted,
    (otherSignedOcc (otherCorners newJ false) newJ).2.1,
    (otherSignedOcc (insert newJ (otherCorners newJ true)) newJ).2.1,
    newIu, newIv, newFu, newFv, newu₀, newv₀, newc, newd, origin, ?_⟩
  refine ⟨hCircle, ?_⟩
  exact ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherFamilyOcc, otherFamilyRoots,
    otherFamilyLeft, otherFamilyRight, otherSideOcc, otherSideRoots, otherSignedOcc,
        otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
        otherInteracts,
    otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice, newJ, hOtherRun,
    hValue false, hValue true, rfl, rfl, rfl, rfl,
    newremovedLeft, newremovedRight, newcapLeft, newcapRight, newmiddle, newcycles,
    newp, newd₁, newd₂, newd₃, newe, newtail, hNewFrame, hBoundary, newhkeys⟩

/-- Actual singleton body and relative input-prefix classes suffice for the
same observed frame. No generic cube, global comparison or unused endpoint
margin is assumed. -/
theorem exists_rank_observed_boundary_frame_of_matching_baseline_classes (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (otherChoice : ℕ → Bool)
    (hOtherRun : RankWinnerRunHypotheses m n s M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (oldJ : Fin N) (newJ : Fin M)
    (hPeriod : lengths oldJ = otherLengths newJ)
    (hBaseRoot : familyRoots ∅ oldJ = otherFamilyRoots ∅ newJ)
    (hBaseBody : (familyOcc ∅ oldJ).2.1 = (otherFamilyOcc ∅ newJ).2.1)
    (hNegativeBody : (signedOcc {oldJ} oldJ).2.1 = (otherSignedOcc {newJ} newJ).2.1)
    (hRelativeClass :
      let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
      (f (FreeGroup.mk (signedOcc {oldJ} oldJ).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ oldJ).1) =
        (f (FreeGroup.mk (otherSignedOcc {newJ} newJ).1))⁻¹ * f (FreeGroup.mk (otherFamilyOcc ∅
            newJ).1))
    (hDirectional : ∀ own,
      otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false)
    (hValue : ∀ own, cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2 =
      otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2)
    (htie : cost oldJ (minimum oldJ false).1 false (minimum oldJ false).2 =
      cost oldJ (minimum oldJ true).1 true (minimum oldJ true).2)
    (oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle : List (Fin m × Bool))
    (oldcycles oldIu oldIv oldFu oldFv : ℕ) (oldshifted : FreeGroup (Fin m))
    (oldu₀ oldv₀ oldc oldd : List (Fin m × Bool))
    (oldp oldd₁ oldd₂ oldd₃ olde : FreeGroup (Fin m)) (oldtail : List (Fin m × Bool))
    (hOldFrame : RankWinnerTiedFrameHypotheses m n s N lengths words familyOcc signedOcc
        familyRoots signedRoots signedLeft corners oldJ
      oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle oldcycles oldIu oldIv oldFu
          oldFv oldshifted oldu₀ oldv₀ oldc oldd oldp oldd₁ oldd₂ oldd₃ olde oldtail)
 :
    ∃ (bit : Bool) (a shifted : FreeGroup (Fin m)),
    ∃ positive negative : List (Fin m × Bool), ∃ Iu Iv Fu Fv : ℕ,
    ∃ u₀ v₀ c d : List (Fin m × Bool), ∃ origin : ℕ,
      RankWinnerObservedBoundaryFrameHypotheses m n s B
        (cost oldJ (minimum oldJ false).1 false (minimum oldJ false).2)
        (cost oldJ (minimum oldJ true).1 true (minimum oldJ true).2) bit
        (familyRoots (corners oldJ true) oldJ ^ n).toWord
        ((signedLeft (corners oldJ false) oldJ).length + oldremovedLeft.length)
        ((signedLeft (corners oldJ true) oldJ).length + oldcapLeft.length) origin
        a shifted positive negative Iu Iv Fu Fv u₀ v₀ c d := by
  classical
  have hcore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨remF, remRightF, capF, rightF, midF, pF, d₁F, d₂F, d₃F, eF, tailF,
    hF, hremF, _hremRightF, hcapF, _hrawF, hbodyF, hlongF,
    _hremShortF, _hremRightShortF, _hcapShortF, _hrightShortF,
    _hcircleF, _hboundF, hfracF, hrawLongF⟩ :=
    exists_rank_winner_profile_corner_caps hRun.family hRun.signed hm hn hbound
      (by omega) hcore ∅ oldJ (Finset.notMem_empty _)
  obtain ⟨remG, remRightG, capG, rightG, midG, pG, d₁G, d₂G, d₃G, eG, tailG,
    hG, hremG, _hremRightG, hcapG, _hrawG, hbodyG, hlongG,
    _hremShortG, _hremRightShortG, _hcapShortG, _hrightShortG,
    _hcircleG, _hboundG, _hfracG, _hrawLongG⟩ :=
    exists_rank_winner_profile_corner_caps hOtherRun.family hOtherRun.signed hm hn hbound
      (by omega) hcore ∅ newJ (Finset.notMem_empty _)
  simp only [Finset.insert_empty] at hF hcapF hbodyF hG hcapG hbodyG
  let c := (familyRoots ∅ oldJ)⁻¹
  let V := ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
  have hc : c ^ n ∈ relators n s := by
    simpa only [c, inv_pow] using relators_inv_of_core n s (by omega) (by omega) hcore
      (familyRoots ∅ oldJ ^ n) (hRun.original_mark oldJ).2.1
  have hcLength : c.toWord.length = lengths oldJ := by
    simp only [c, FreeGroup.toWord_inv, FreeGroup.invRev_length]
    exact (hRun.original_mark oldJ).2.2.1
  have hV : V <+: (List.replicate n c.toWord).flatten := hfracF
  have hVlong : 46 * c.toWord.length ≤ V.length := by simpa only [hcLength] using hrawLongF
  have hF' : RankComplementDiagramHypotheses m n s (familyOcc ∅ oldJ).1 V
      (words {oldJ}) pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ) midF tailF
      (signedOcc {oldJ} oldJ) c.toWord.length := by
    simpa only [hcLength] using hF
  have hG' : RankComplementDiagramHypotheses m n s (otherFamilyOcc ∅ newJ).1 V
      (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ) midG tailG
      (otherSignedOcc {newJ} newJ) c.toWord.length := by
    simpa only [← hBaseRoot, ← hBaseBody, hcLength, ← hPeriod] using hG
  have hDisplacement :=
    rank_complement_diagram_cap_displacement_eq_of_matching_body_and_prefix_classes
      m n hm hn hbound s (by omega) hcore c hc
      (familyOcc ∅ oldJ).1 (otherFamilyOcc ∅ newJ).1 V n hV hVlong
    (words {oldJ}) (otherWords {newJ}) (hRun.family.stage {oldJ}).canonical
    pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ)
    pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ)
    midF tailF midG tailG (signedOcc {oldJ} oldJ) (otherSignedOcc {newJ} newJ)
    hF' hG' hNegativeBody hRelativeClass capF capG hcapF hcapG
  have hBaselineDisplacement : capF.length + remG.length = capG.length + remF.length := by
    simpa only [hremF, hremG] using hDisplacement
  exact exists_observed_boundary_frame_of_local_tied_data m n hm hn hbound s hs triangles hprev A
      B N M
    (hRun := hRun) (otherChoice := otherChoice) (hOtherRun := hOtherRun)
    (oldJ := oldJ) (newJ := newJ) (hPeriod := hPeriod) (hBaseRoot := hBaseRoot)
    (hDirectional := hDirectional) (hValue := hValue) (htie := htie) (hOldFrame := hOldFrame)
    (hF := hF) (hremF := hremF) (hcapF := hcapF) (hbodyF := hbodyF) (hlongF := hlongF)
    (hG := hG) (hremG := hremG) (hcapG := hcapG) (hbodyG := hbodyG) (hlongG := hlongG)
    (hBaselineDisplacement := hBaselineDisplacement)

end BurnsideX.Proof

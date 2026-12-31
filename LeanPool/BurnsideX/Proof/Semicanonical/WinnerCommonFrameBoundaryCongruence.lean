/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerTiedFrameInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonMinimumLeftCapDisplacements
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileTraversalInvariant
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileCornerCaps
public import LeanPool.BurnsideX.Proof.Turns.ComplementPairCutOffset
public import LeanPool.BurnsideX.ART.Word.BoundaryPhaseOrigin

/-! # Transport the physical circle and shared midpoint cut lift -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

section

variable
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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


namespace exists_rank_winner_common_tied_frame_boundary_congruence

variable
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
          newFv newshifted newu₀ newv₀ newc newd newp newd₁ newd₂ newd₃ newe newtail)

private theorem inverse_alignment_at_two_cuts {m : ℕ} {X Y : List (Fin m × Bool)} {u v : ℕ}
    (h : X.rotate u = Y.rotate v) :
    (FreeGroup.invRev X).rotate v = (FreeGroup.invRev Y).rotate u := by
  calc
    _ = (FreeGroup.invRev (X.rotate u)).rotate (u + v) := by
      rw [← List.rotate_rotate, invRev_rotate_cancel]
    _ = (FreeGroup.invRev (Y.rotate v)).rotate (v + u) := by rw [h, Nat.add_comm u v]
    _ = _ := by rw [← List.rotate_rotate, invRev_rotate_cancel]

section AlignedDiagrams

variable
    (hcore : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles)
    (hMin : ∀ (own : Bool),
      (signedLeft (if own = true then insert (oldIndex j) (corners (oldIndex j) own) else
      corners (oldIndex j) own)
              (oldIndex j)).length +
          (otherSignedLeft
              (if (if newIndex j ∈ baseNew then !own else own) = true then insert (newIndex j)
      (baseNew.erase (newIndex j))
              else baseNew.erase (newIndex j))
              (newIndex j)).length =
        (otherSignedLeft
              (if (if newIndex j ∈ baseNew then !own else own) = true then
                insert (newIndex j) (otherCorners (newIndex j) (if newIndex j ∈ baseNew then
      !own else own))
              else otherCorners (newIndex j) (if newIndex j ∈ baseNew then !own else own))
              (newIndex j)).length +
          (signedLeft (if own = true then insert (oldIndex j) ∅ else ∅) (oldIndex j)).length)
    (hMarks : ∀ (own : Bool),
      signedOcc (if own = true then {oldIndex j} else ∅) (oldIndex j) =
        otherSignedOcc
          (if (if newIndex j ∈ baseNew then !own else own) = true then insert (newIndex j)
      (baseNew.erase (newIndex j))
          else baseNew.erase (newIndex j))
          (newIndex j))
    (hRoots : ∀ (own : Bool),
      signedRoots (if own = true then {oldIndex j} else ∅) (oldIndex j) =
        otherSignedRoots
          (if (if newIndex j ∈ baseNew then !own else own) = true then insert (newIndex j)
      (baseNew.erase (newIndex j))
          else baseNew.erase (newIndex j))
          (newIndex j))
    (hWords : ∀ (own : Bool),
      words (if own = true then {oldIndex j} else ∅) =
        otherWords
          (if (if newIndex j ∈ baseNew then !own else own) = true then insert (newIndex j)
      (baseNew.erase (newIndex j))
          else baseNew.erase (newIndex j)))
    (remF : List (Fin m × Bool)) (remRightF : List (Fin m × Bool)) (capF : List (Fin m × Bool))
    (rightF : List (Fin m × Bool))
    (midF : List (Fin m × Bool)) (pF : FreeGroup (Fin m)) (d₁F : FreeGroup (Fin m))
    (d₂F : FreeGroup (Fin m))
    (d₃F : FreeGroup (Fin m)) (eF : FreeGroup (Fin m)) (tailF : List (Fin m × Bool))
    (hF : RankComplementDiagramHypotheses m n s (familyOcc ∅ (oldIndex j)).1
      ((familyRoots ∅ (oldIndex j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ (oldIndex
      j)).2.1).toWord
      (words (insert (oldIndex j) ∅)) pF d₁F d₂F d₃F eF (signedRoots (insert (oldIndex j) ∅)
      (oldIndex j)) midF tailF
      (signedOcc (insert (oldIndex j) ∅) (oldIndex j)) (lengths (oldIndex j)))
    (hremF : remF = d₂F.toWord)
    (hcapF : (signedOcc (insert (oldIndex j) ∅) (oldIndex j)).1 ++ capF = pF.toWord ++
      d₃F.toWord)
    (hbodyF : (signedOcc (insert (oldIndex j) ∅) (oldIndex j)).2.1 = capF ++ midF ++ rightF)
    (hFirstMiddleLong : 16 * lengths (oldIndex j) ≤ midF.length)
    (hFirstRemovedRightShort : remRightF.length < 15 * lengths (oldIndex j))
    (hcircleF : (signedRoots (insert (oldIndex j) ∅) (oldIndex j) ^ n).toWord.rotate
      capF.length =
      (FreeGroup.invRev (familyRoots ∅ (oldIndex j) ^ n).toWord).rotate remF.length)
    (hboundF : (familyOcc ∅ (oldIndex j)).2.1.length ≤ n * lengths (oldIndex j))
    (hfracF : ((familyRoots ∅ (oldIndex j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ (oldIndex
      j)).2.1).toWord <+:
      (List.replicate n (familyRoots ∅ (oldIndex j))⁻¹.toWord).flatten)
    (hrawLongF : 46 * lengths (oldIndex j) ≤
      ((familyRoots ∅ (oldIndex j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ (oldIndex
      j)).2.1).toWord.length)
    (remG returnRemovedRight capG : List (Fin m × Bool))
    (rightG : List (Fin m × Bool))
    (midG : List (Fin m × Bool)) (pG : FreeGroup (Fin m)) (d₁G : FreeGroup (Fin m))
    (d₂G : FreeGroup (Fin m))
    (d₃G : FreeGroup (Fin m)) (eG : FreeGroup (Fin m)) (tailG : List (Fin m × Bool))
    (hG : RankComplementDiagramHypotheses m n s (otherFamilyOcc (baseNew.erase (newIndex j))
      (newIndex j)).1
      ((otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j) ^ n)⁻¹ *
          FreeGroup.mk (otherFamilyOcc (baseNew.erase (newIndex j)) (newIndex j)).2.1).toWord
      (otherWords (insert (newIndex j) (baseNew.erase (newIndex j)))) pG d₁G d₂G d₃G eG
      (otherSignedRoots (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex j)) midG
      tailG
      (otherSignedOcc (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex j))
      (otherLengths (newIndex j)))
    (hremG : remG = d₂G.toWord)
    (hcapG : (otherSignedOcc (insert (newIndex j) (baseNew.erase (newIndex j)))
      (newIndex j)).1 ++ capG = pG.toWord ++ d₃G.toWord)
    (hbodyG : (otherSignedOcc (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex
      j)).2.1 = capG ++ midG ++ rightG)
    (hReturnMiddleLong : 16 * otherLengths (newIndex j) ≤ midG.length)
    (hboundG : (otherFamilyOcc (baseNew.erase (newIndex j)) (newIndex j)).2.1.length ≤ n *
      otherLengths (newIndex j))
    (hOldCut : oldIv + oldremovedLeft.length =
      oldcycles * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length +
      oldcapLeft.length)
    (hNewCut : newIv + newremovedLeft.length =
      newcycles * (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^
      n).toWord.length + newcapLeft.length)
    (hOldWalk : (signedLeft (corners (oldIndex j) true) (oldIndex j)).length +
            (signedLeft (insert (oldIndex j) (corners (oldIndex j) true)) (oldIndex j)).length
      +
          oldremovedLeft.length +
        capF.length =
      (signedLeft ∅ (oldIndex j)).length + (signedLeft {oldIndex j} (oldIndex j)).length +
      remF.length + oldcapLeft.length)
    (hNewWalk : (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
            (otherSignedLeft (insert (newIndex j) (otherCorners (newIndex j) true)) (newIndex
      j)).length +
          newremovedLeft.length +
        capG.length =
      (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length +
            (otherSignedLeft (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex
      j)).length +
          remG.length +
        newcapLeft.length)
    (hOldAlign : (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.rotate
        (signedLeft (corners (oldIndex j) true) (oldIndex j)).length =
      (familyRoots ∅ (oldIndex j) ^ n).toWord.rotate (signedLeft ∅ (oldIndex j)).length)
    (hNewAlign : (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^
      n).toWord.rotate
        (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length =
      (otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j) ^ n).toWord.rotate
        (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length)
    (hOldRoot : familyRoots ∅ (oldIndex j) ^ n ∈ StageRaw.Input.relators n s m)
    (hOldPeriod : (familyRoots ∅ (oldIndex j)).toWord.length = lengths (oldIndex j))
    (hCommonPeriod : lengths (oldIndex j) = otherLengths (newIndex j))
    (hNewPeriod : (otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j)).toWord.length =
      otherLengths (newIndex j))
    (hPositive : 0 < (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length)

include m n hm hn hbound s hs triangles A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners hRun hOtherRun K oldIndex
    newIndex baseNew hComparison j oldremovedLeft oldcapLeft newremovedLeft
    newcapLeft hcore hMin hMarks hRoots hWords remF remRightF capF rightF midF
    pF d₁F d₂F d₃F eF tailF hF hremF hcapF hbodyF hFirstMiddleLong hFirstRemovedRightShort
    hcircleF hboundF hfracF hrawLongF remG capG rightG midG pG d₁G d₂G d₃G eG tailG hG hremG
    hcapG hbodyG hReturnMiddleLong hboundG hOldWalk hNewWalk hOldAlign hNewAlign hOldRoot
    hOldPeriod hCommonPeriod hNewPeriod hPositive in
private theorem congruence_with_aligned_diagrams :
    if newIndex j ∈ baseNew then
      ∃ origin,
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord =
            FreeGroup.invRev ((familyRoots (corners (oldIndex j) true) (oldIndex j) ^
      n).toWord.rotate origin) ∧
          (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
      newcapLeft.length +
              ((signedLeft (corners (oldIndex j) true) (oldIndex j)).length +
      oldcapLeft.length) ≡
            2 * origin + ((otherSignedLeft (otherCorners (newIndex j) false) (newIndex
      j)).length + newremovedLeft.length) +
              ((signedLeft (corners (oldIndex j) false) (oldIndex j)).length +
      oldremovedLeft.length) [MOD
            2 * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length]
    else
      ∃ origin,
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord =
            (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.rotate origin ∧
          (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
      newcapLeft.length +
                ((signedLeft (corners (oldIndex j) false) (oldIndex j)).length +
      oldremovedLeft.length) +
              2 * origin ≡
            (signedLeft (corners (oldIndex j) true) (oldIndex j)).length + oldcapLeft.length +
              ((otherSignedLeft (otherCorners (newIndex j) false) (newIndex j)).length +
      newremovedLeft.length) [MOD
            2 * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length] := by
  classical
  by_cases hflip : newIndex j ∈ baseNew
  · simp only [hflip, ↓reduceIte] at hMarks hRoots hWords hMin ⊢
    have hM₀ := hMarks false
    have hM₁ := hMarks true
    have hR₀ := hRoots false
    have hR₁ := hRoots true
    have hW₀ := hWords false
    have hW₁ := hWords true
    have hMin₀ := hMin false
    have hMin₁ := hMin true
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Finset.insert_empty] at hM₀ hM₁ hR₀ hR₁ hW₀ hW₁ hMin₀ hMin₁
    rw [((hRun.signed.side ∅ _).unprocessed (Finset.notMem_empty _)).1] at hM₀
    rw [((hRun.signed.side ∅ _).unprocessed (Finset.notMem_empty _)).2] at hR₀
    rw [((hOtherRun.signed.side _ _).unprocessed (Finset.notMem_erase _ _)).1] at hM₁
    rw [((hOtherRun.signed.side _ _).unprocessed (Finset.notMem_erase _ _)).2] at hR₁
    obtain ⟨KF, hSourceF⟩ := (hRun.family.stage ∅).fractional (oldIndex j)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩)
    obtain ⟨KG, hSourceG⟩ := (hOtherRun.family.stage (baseNew.erase (newIndex j))).fractional
        (newIndex j)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩)
    have hReturn := hG
    rw [← hM₁, ← hR₁, ← hM₀, ← hR₀, ← hW₀, ← hComparison.periods j] at hReturn
    have hForward := hF
    simp only [Finset.insert_empty] at hForward
    have hCapReturn := hcapG
    have hBodyReturn := hbodyG
    rw [← hM₀] at hCapReturn hBodyReturn
    have hperiod : (familyRoots ∅ (oldIndex j)).toWord.length =
        (signedRoots {oldIndex j} (oldIndex j)).toWord.length := by
      rw [hOldPeriod, (hRun.signed.side {oldIndex j} (oldIndex j)).period_length]
    have hReturnOffset := rank_complement_pair_return_cut_offset_eq m n hm hn hbound s hs hcore
      (words ∅) (words {oldIndex j}) (familyRoots ∅ (oldIndex j))
      (signedRoots {oldIndex j} (oldIndex j)) hOldRoot (hRun.signed.side _ _).relator
      (familyOcc ∅ (oldIndex j)) (signedOcc {oldIndex j} (oldIndex j)) KF KG hSourceF
      (by simpa only [← hM₁, ← hR₁] using hSourceG)
      (by simpa only [hOldPeriod] using hboundF)
      (by simpa only [← hM₁, (hRun.signed.side {oldIndex j} (oldIndex j)).period_length,
        ← hComparison.periods j] using hboundG) hperiod
      pF d₁F d₂F d₃F eF midF tailF remF capF rightF
      (by simpa only [hOldPeriod] using hForward) hremF
      (by simpa only [Finset.insert_empty] using hcapF)
      (by simpa only [Finset.insert_empty] using hbodyF) (by omega)
      pG d₁G d₂G d₃G eG midG tailG remG capG rightG
      (by simpa only [(hRun.signed.side {oldIndex j} (oldIndex j)).period_length] using hReturn)
      hremG hCapReturn hBodyReturn (by omega)
    have hBasePhase := hcircleF
    simp only [Finset.insert_empty] at hBasePhase
    rw [hR₁] at hBasePhase
    have hReflectedOld := inverse_alignment_at_two_cuts hOldAlign
    have hPhase :
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord.rotate
          ((otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
            capF.length + (signedLeft (corners (oldIndex j) true) (oldIndex j)).length) =
        (FreeGroup.invRev (familyRoots (corners (oldIndex j) true) (oldIndex j) ^
            n).toWord).rotate
          ((signedLeft ∅ (oldIndex j)).length + remF.length +
            (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length) := by
      calc
        _ = ((otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j) ^ n).toWord.rotate
              capF.length).rotate
              ((otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length +
                (signedLeft (corners (oldIndex j) true) (oldIndex j)).length) := by
          simpa only [List.rotate_rotate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            congrArg (fun w => w.rotate (capF.length +
              (signedLeft (corners (oldIndex j) true) (oldIndex j)).length)) hNewAlign
        _ = ((FreeGroup.invRev (familyRoots ∅ (oldIndex j) ^ n).toWord).rotate
              (signedLeft (corners (oldIndex j) true) (oldIndex j)).length).rotate
              (remF.length + (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length)
                  := by
          rw [hBasePhase]
          simp only [List.rotate_rotate, Nat.add_comm, Nat.add_left_comm]
        _ = _ := by
          rw [← hReflectedOld, List.rotate_rotate]
          congr 1; omega
    apply exists_complemented_boundary_phase_origin _ _ hPositive
      ((signedLeft ∅ (oldIndex j)).length + remF.length +
        (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length)
      ((otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
        capF.length + (signedLeft (corners (oldIndex j) true) (oldIndex j)).length)
      ((signedLeft (corners (oldIndex j) false) (oldIndex j)).length + oldremovedLeft.length)
      ((signedLeft (corners (oldIndex j) true) (oldIndex j)).length + oldcapLeft.length)
      ((otherSignedLeft (otherCorners (newIndex j) false) (newIndex j)).length +
          newremovedLeft.length)
      ((otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length + newcapLeft.length)
      hPhase
    omega
  · simp only [hflip, ↓reduceIte] at hMarks hRoots hWords hMin ⊢
    have hM₀ := hMarks false
    have hM₁ := hMarks true
    have hR₀ := hRoots false
    have hR₁ := hRoots true
    have hW₁ := hWords true
    have hMin₀ := hMin false
    have hMin₁ := hMin true
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.insert_empty]
      at hM₀ hM₁ hR₀ hR₁ hW₁ hMin₀ hMin₁
    rw [((hRun.signed.side ∅ _).unprocessed (Finset.notMem_empty _)).1,
      ((hOtherRun.signed.side _ _).unprocessed (Finset.notMem_erase _ _)).1] at hM₀
    rw [((hRun.signed.side ∅ _).unprocessed (Finset.notMem_empty _)).2,
      ((hOtherRun.signed.side _ _).unprocessed (Finset.notMem_erase _ _)).2] at hR₀
    have hSame := hG
    rw [← hM₀, ← hR₀, ← hW₁, ← hComparison.periods j] at hSame
    have hFirst := hF
    simp only [Finset.insert_empty] at hFirst
    have hInverseRoot : (familyRoots ∅ (oldIndex j))⁻¹ ^ n ∈ relators n s := by
      simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega)
        hcore _ hOldRoot
    have hDisplacement := rank_complement_diagram_cut_displacement_eq m n hm hn hbound s
      (by omega) hcore (familyRoots ∅ (oldIndex j))⁻¹ hInverseRoot
      (familyOcc ∅ (oldIndex j)).1
      ((familyRoots ∅ (oldIndex j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ (oldIndex j)).2.1).toWord
      n hfracF (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hOldPeriod] using
          hrawLongF)
      (words {oldIndex j}) (hRun.family.stage {oldIndex j}).canonical
      pF d₁F d₂F d₃F eF (signedRoots {oldIndex j} (oldIndex j))
      pG d₁G d₂G d₃G eG (otherSignedRoots (insert (newIndex j) (baseNew.erase (newIndex j)))
          (newIndex j))
      midF tailF midG tailG (signedOcc {oldIndex j} (oldIndex j))
      (otherSignedOcc (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex j))
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hOldPeriod] using hFirst)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hOldPeriod] using hSame)
      capF capG (by simpa only [Finset.insert_empty] using hcapF) hcapG
    rw [← hremF, ← hremG] at hDisplacement
    have hPhase :
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord.rotate
          ((otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
            (signedLeft ∅ (oldIndex j)).length) =
        (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.rotate
          ((signedLeft (corners (oldIndex j) true) (oldIndex j)).length +
            (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length) := by
      calc
        _ = (otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j) ^ n).toWord.rotate
              ((otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length +
                (signedLeft ∅ (oldIndex j)).length) := by
          simpa only [List.rotate_rotate] using
            congrArg (fun w => w.rotate (signedLeft ∅ (oldIndex j)).length) hNewAlign
        _ = _ := by
          rw [← hR₀]
          simpa only [List.rotate_rotate, Nat.add_comm] using
            (congrArg (fun w => w.rotate
              (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length) hOldAlign).symm
    apply exists_direct_boundary_phase_origin _ _ hPositive
      ((signedLeft (corners (oldIndex j) true) (oldIndex j)).length +
        (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length)
      ((otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
        (signedLeft ∅ (oldIndex j)).length)
      ((signedLeft (corners (oldIndex j) false) (oldIndex j)).length + oldremovedLeft.length)
      ((signedLeft (corners (oldIndex j) true) (oldIndex j)).length + oldcapLeft.length)
      ((otherSignedLeft (otherCorners (newIndex j) false) (newIndex j)).length +
          newremovedLeft.length)
      ((otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length + newcapLeft.length)
      hPhase
    omega

end AlignedDiagrams

include m n hm hn hbound s hs triangles A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners hRun hOtherRun K oldIndex
    newIndex baseNew hComparison j oldremovedLeft oldcapLeft oldcycles oldIv newremovedLeft
    newcapLeft newcycles newIv in
private theorem congruence_of_inverse_alignment
    (hcore : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles)
    (hMin : ∀ (own : Bool),
      (signedLeft (if own = true then insert (oldIndex j) (corners (oldIndex j) own) else
      corners (oldIndex j) own)
              (oldIndex j)).length +
          (otherSignedLeft
              (if (if newIndex j ∈ baseNew then !own else own) = true then insert (newIndex j)
      (baseNew.erase (newIndex j))
              else baseNew.erase (newIndex j))
              (newIndex j)).length =
        (otherSignedLeft
              (if (if newIndex j ∈ baseNew then !own else own) = true then
                insert (newIndex j) (otherCorners (newIndex j) (if newIndex j ∈ baseNew then
      !own else own))
              else otherCorners (newIndex j) (if newIndex j ∈ baseNew then !own else own))
              (newIndex j)).length +
          (signedLeft (if own = true then insert (oldIndex j) ∅ else ∅) (oldIndex j)).length)
    (hMarks : ∀ (own : Bool),
      signedOcc (if own = true then {oldIndex j} else ∅) (oldIndex j) =
        otherSignedOcc
          (if (if newIndex j ∈ baseNew then !own else own) = true then insert (newIndex j)
      (baseNew.erase (newIndex j))
          else baseNew.erase (newIndex j))
          (newIndex j))
    (hRoots : ∀ (own : Bool),
      signedRoots (if own = true then {oldIndex j} else ∅) (oldIndex j) =
        otherSignedRoots
          (if (if newIndex j ∈ baseNew then !own else own) = true then insert (newIndex j)
      (baseNew.erase (newIndex j))
          else baseNew.erase (newIndex j))
          (newIndex j))
    (hWords : ∀ (own : Bool),
      words (if own = true then {oldIndex j} else ∅) =
        otherWords
          (if (if newIndex j ∈ baseNew then !own else own) = true then insert (newIndex j)
      (baseNew.erase (newIndex j))
          else baseNew.erase (newIndex j)))
    (remF : List (Fin m × Bool)) (remRightF : List (Fin m × Bool)) (capF : List (Fin m × Bool))
    (rightF : List (Fin m × Bool))
    (midF : List (Fin m × Bool)) (pF : FreeGroup (Fin m)) (d₁F : FreeGroup (Fin m))
    (d₂F : FreeGroup (Fin m))
    (d₃F : FreeGroup (Fin m)) (eF : FreeGroup (Fin m)) (tailF : List (Fin m × Bool))
    (hF : RankComplementDiagramHypotheses m n s (familyOcc ∅ (oldIndex j)).1
      ((familyRoots ∅ (oldIndex j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ (oldIndex
      j)).2.1).toWord
      (words (insert (oldIndex j) ∅)) pF d₁F d₂F d₃F eF (signedRoots (insert (oldIndex j) ∅)
      (oldIndex j)) midF tailF
      (signedOcc (insert (oldIndex j) ∅) (oldIndex j)) (lengths (oldIndex j)))
    (hremF : remF = d₂F.toWord)
    (hcapF : (signedOcc (insert (oldIndex j) ∅) (oldIndex j)).1 ++ capF = pF.toWord ++
      d₃F.toWord)
    (hbodyF : (signedOcc (insert (oldIndex j) ∅) (oldIndex j)).2.1 = capF ++ midF ++ rightF)
    (hFirstMiddleLong : 16 * lengths (oldIndex j) ≤ midF.length)
    (hFirstRemovedRightShort : remRightF.length < 15 * lengths (oldIndex j))
    (hcircleF : (signedRoots (insert (oldIndex j) ∅) (oldIndex j) ^ n).toWord.rotate
      capF.length =
      (FreeGroup.invRev (familyRoots ∅ (oldIndex j) ^ n).toWord).rotate remF.length)
    (hboundF : (familyOcc ∅ (oldIndex j)).2.1.length ≤ n * lengths (oldIndex j))
    (hfracF : ((familyRoots ∅ (oldIndex j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ (oldIndex
      j)).2.1).toWord <+:
      (List.replicate n (familyRoots ∅ (oldIndex j))⁻¹.toWord).flatten)
    (hrawLongF : 46 * lengths (oldIndex j) ≤
      ((familyRoots ∅ (oldIndex j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ (oldIndex
      j)).2.1).toWord.length)
    (remG : List (Fin m × Bool)) (_ : List (Fin m × Bool)) (capG : List (Fin m × Bool))
    (rightG : List (Fin m × Bool))
    (midG : List (Fin m × Bool)) (pG : FreeGroup (Fin m)) (d₁G : FreeGroup (Fin m))
    (d₂G : FreeGroup (Fin m))
    (d₃G : FreeGroup (Fin m)) (eG : FreeGroup (Fin m)) (tailG : List (Fin m × Bool))
    (hG : RankComplementDiagramHypotheses m n s (otherFamilyOcc (baseNew.erase (newIndex j))
      (newIndex j)).1
      ((otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j) ^ n)⁻¹ *
          FreeGroup.mk (otherFamilyOcc (baseNew.erase (newIndex j)) (newIndex j)).2.1).toWord
      (otherWords (insert (newIndex j) (baseNew.erase (newIndex j)))) pG d₁G d₂G d₃G eG
      (otherSignedRoots (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex j)) midG
      tailG
      (otherSignedOcc (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex j))
      (otherLengths (newIndex j)))
    (hremG : remG = d₂G.toWord)
    (hcapG : (otherSignedOcc (insert (newIndex j) (baseNew.erase (newIndex j)))
      (newIndex j)).1 ++ capG = pG.toWord ++ d₃G.toWord)
    (hbodyG : (otherSignedOcc (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex
      j)).2.1 = capG ++ midG ++ rightG)
    (hReturnMiddleLong : 16 * otherLengths (newIndex j) ≤ midG.length)
    (hboundG : (otherFamilyOcc (baseNew.erase (newIndex j)) (newIndex j)).2.1.length ≤ n *
      otherLengths (newIndex j))
    (_ : oldIv + oldremovedLeft.length =
      oldcycles * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length +
      oldcapLeft.length)
    (_ : newIv + newremovedLeft.length =
      newcycles * (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^
      n).toWord.length + newcapLeft.length)
    (hOldWalk : (signedLeft (corners (oldIndex j) true) (oldIndex j)).length +
            (signedLeft (insert (oldIndex j) (corners (oldIndex j) true)) (oldIndex j)).length
      +
          oldremovedLeft.length +
        capF.length =
      (signedLeft ∅ (oldIndex j)).length + (signedLeft {oldIndex j} (oldIndex j)).length +
      remF.length + oldcapLeft.length)
    (hNewWalk : (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
            (otherSignedLeft (insert (newIndex j) (otherCorners (newIndex j) true)) (newIndex
      j)).length +
          newremovedLeft.length +
        capG.length =
      (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length +
            (otherSignedLeft (insert (newIndex j) (baseNew.erase (newIndex j))) (newIndex
      j)).length +
          remG.length +
        newcapLeft.length)
    (hOldAlign : (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.rotate
        (signedLeft (corners (oldIndex j) true) (oldIndex j)).length =
      (familyRoots ∅ (oldIndex j) ^ n).toWord.rotate (signedLeft ∅ (oldIndex j)).length)
    (hNewAlign : (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^
      n).toWord.rotate
        (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length =
      (otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j) ^ n).toWord.rotate
        (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length)
    (hOldRoot : familyRoots ∅ (oldIndex j) ^ n ∈ StageRaw.Input.relators n s m)
    (hOldPeriod : (familyRoots ∅ (oldIndex j)).toWord.length = lengths (oldIndex j))
    (hCommonPeriod : lengths (oldIndex j) = otherLengths (newIndex j))
    (hNewPeriod : (otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j)).toWord.length =
      otherLengths (newIndex j))
    (hPositive : 0 < (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length) :
    if newIndex j ∈ baseNew then
      ∃ origin,
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord =
            FreeGroup.invRev ((familyRoots (corners (oldIndex j) true) (oldIndex j) ^
      n).toWord.rotate origin) ∧
          (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
      newcapLeft.length +
              ((signedLeft (corners (oldIndex j) true) (oldIndex j)).length +
      oldcapLeft.length) ≡
            2 * origin + ((otherSignedLeft (otherCorners (newIndex j) false) (newIndex
      j)).length + newremovedLeft.length) +
              ((signedLeft (corners (oldIndex j) false) (oldIndex j)).length +
      oldremovedLeft.length) [MOD
            2 * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length]
    else
      ∃ origin,
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord =
            (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.rotate origin ∧
          (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
      newcapLeft.length +
                ((signedLeft (corners (oldIndex j) false) (oldIndex j)).length +
      oldremovedLeft.length) +
              2 * origin ≡
            (signedLeft (corners (oldIndex j) true) (oldIndex j)).length + oldcapLeft.length +
              ((otherSignedLeft (otherCorners (newIndex j) false) (newIndex j)).length +
      newremovedLeft.length) [MOD
            2 * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length] := by
  exact congruence_with_aligned_diagrams m n hm hn hbound s hs triangles A B N M lengths cores
    coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc
    signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft
    allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
    otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
    otherCorners hRun hOtherRun K oldIndex newIndex baseNew hComparison j oldremovedLeft
    oldcapLeft newremovedLeft newcapLeft hcore hMin hMarks
    hRoots hWords remF remRightF capF rightF midF pF d₁F d₂F d₃F eF tailF hF hremF hcapF hbodyF
    hFirstMiddleLong hFirstRemovedRightShort hcircleF hboundF hfracF hrawLongF remG capG rightG
    midG pG d₁G d₂G d₃G eG tailG hG hremG hcapG hbodyG hReturnMiddleLong hboundG hOldWalk
    hNewWalk hOldAlign hNewAlign hOldRoot hOldPeriod hCommonPeriod hNewPeriod hPositive


end exists_rank_winner_common_tied_frame_boundary_congruence

open exists_rank_winner_common_tied_frame_boundary_congruence

include m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M lengths
    cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
    otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
    otherCorners hRun hOtherRun K oldIndex newIndex baseNew hComparison j in
/-- Higher: compare the literal boundary cuts of the two actual minimizing
diagrams in the same oriented relator circle. Whole-circle cycle counts
and midpoint start lifts are absent from this conclusion. Both the direct
and complemented orientations retain their actual signed-side cuts. -/
theorem exists_rank_winner_common_tied_frame_boundary_congruence
    (_htie : cost (oldIndex j) (minimum (oldIndex j) false).1 false (minimum (oldIndex j) false).2 =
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
        Nat.ModEq (2 * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length)
          (((otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
              newcapLeft.length) + ((signedLeft (corners (oldIndex j) true) (oldIndex j)).length +
              oldcapLeft.length)) (2 * origin + ((otherSignedLeft (otherCorners (newIndex j)
              false) (newIndex j)).length + newremovedLeft.length) + ((signedLeft (corners
              (oldIndex j) false) (oldIndex j)).length + oldremovedLeft.length))
    else
      ∃ origin : ℕ,
        (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord = (familyRoots
            (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.rotate origin ∧
        Nat.ModEq (2 * (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length)
          (((otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length +
              newcapLeft.length) + ((signedLeft (corners (oldIndex j) false) (oldIndex j)).length
              + oldremovedLeft.length) + 2 * origin) (((signedLeft (corners (oldIndex j) true)
              (oldIndex j)).length + oldcapLeft.length) + ((otherSignedLeft (otherCorners
              (newIndex j) false) (newIndex j)).length + newremovedLeft.length)) := by
  classical
  have hcore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hOldNot (own : Bool) : oldIndex j ∉ corners (oldIndex j) own := by
    intro h
    rcases (hRun.corner (oldIndex j) own (oldIndex j)).mp h with h | h
    · exact (lt_irrefl _) h.1.lt
    · exact (lt_irrefl _) h.1.lt
  have hNewNot (own : Bool) : newIndex j ∉ otherCorners (newIndex j) own := by
    intro h
    rcases (hOtherRun.corner (newIndex j) own (newIndex j)).mp h with h | h
    · exact (lt_irrefl _) h.1.lt
    · exact (lt_irrefl _) h.1.lt
  have hOldSub (own : Bool) : corners (oldIndex j) own ⊆ Finset.univ.erase (oldIndex j) :=
    fun i hi => Finset.mem_erase.mpr ⟨fun he => hOldNot own (he ▸ hi), Finset.mem_univ i⟩
  have hNewSub (own : Bool) : otherCorners (newIndex j) own ⊆ Finset.univ.erase (newIndex j) :=
    fun i hi => Finset.mem_erase.mpr ⟨fun he => hNewNot own (he ▸ hi), Finset.mem_univ i⟩
  have hBaseSub : baseNew.erase (newIndex j) ⊆ Finset.univ.erase (newIndex j) :=
    fun i hi => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
  obtain ⟨reference, hRefL, hRefR, _⟩ :=
    exists_rank_certification_mask_reference_row hOtherRun.tables baseNew (newIndex j)
  have hMin := rank_winner_common_minimum_left_cap_displacements
    m n hm hn hbound s hs triangles hprev A B hA hB hsmallA hsmallB hsource N M
    (hData := hRun) (hOtherData := hOtherRun) (hComparison := hComparison)
    (j := j) (reference := reference) hRefL hRefR
  let rebased (own : Bool) := if (if newIndex j ∈ baseNew then !own else own)
    then insert (newIndex j) (baseNew.erase (newIndex j)) else baseNew.erase (newIndex j)
  have hMask (own : Bool) : baseNew ∆ (if own then {newIndex j} else ∅) = rebased own := by
    apply Finset.ext
    intro k
    cases own <;> by_cases hj : newIndex j ∈ baseNew <;> by_cases hk : k = newIndex j <;>
      simp [rebased, Finset.mem_symmDiff, hj, hk, Finset.erase_eq_of_notMem]
  have hImage {ι : Type} [DecidableEq ι] (f : Fin K → ι) (own : Bool) :
      (if own then {j} else ∅ : Finset (Fin K)).image f = if own then {f j} else ∅ := by
    cases own <;> simp
  have hMarks (own : Bool) : signedOcc (if own then {oldIndex j} else ∅) (oldIndex j) =
      otherSignedOcc (rebased own) (newIndex j) := by
    have h := hComparison.marks (if own then {j} else ∅) j
    rwa [hImage oldIndex own, hImage newIndex own, hMask own] at h
  have hRoots (own : Bool) : signedRoots (if own then {oldIndex j} else ∅) (oldIndex j) =
      otherSignedRoots (rebased own) (newIndex j) := by
    have h := hComparison.roots (if own then {j} else ∅) j
    rwa [hImage oldIndex own, hImage newIndex own, hMask own] at h
  have hWords (own : Bool) : words (if own then {oldIndex j} else ∅) =
      otherWords (rebased own) := by
    have h := hComparison.corner_words (if own then {j} else ∅)
    rwa [hImage oldIndex own, hImage newIndex own, hMask own] at h
  obtain ⟨remF, remRightF, capF, rightF, midF, pF, d₁F, d₂F, d₃F, eF, tailF,
    hF, hremF, hremRightF, hcapF, hrawF, hbodyF, hlongF,
    hremShortF, hremRightShortF, hcapShortF, hrightShortF,
    hcircleF, hboundF, hfracF, hrawLongF⟩ :=
    exists_rank_winner_profile_corner_caps hRun.family hRun.signed hm hn hbound
      (by omega) hcore ∅ (oldIndex j) (Finset.notMem_empty _)
  obtain ⟨remG, remRightG, capG, rightG, midG, pG, d₁G, d₂G, d₃G, eG, tailG,
    hG, hremG, hremRightG, hcapG, hrawG, hbodyG, hlongG,
    hremShortG, hremRightShortG, hcapShortG, hrightShortG,
    hcircleG, hboundG, hfracG, hrawLongG⟩ :=
    exists_rank_winner_profile_corner_caps hOtherRun.family hOtherRun.signed hm hn hbound
      (by omega) hcore (baseNew.erase (newIndex j)) (newIndex j) (Finset.notMem_erase _ _)
  obtain ⟨hOD, hOR, hORR, hOC, hORaw, hOB, hOLong, hORS, hORRS, hOCS, hOCRS,
    hOIu, hOIv, hOP⟩ := hOldFrame.geometry
  obtain ⟨hND, hNR, hNRR, hNC, hNRaw, hNB, hNLong, hNRS, hNRRS, hNCS, hNCRS,
    hNIu, hNIv, hNP⟩ := hNewFrame.geometry
  have hOldWalk := rank_winner_profile_coupled_signed_traversal_eq hRun.family hRun.signed
    hm hn hbound hs hcore (oldIndex j) (corners (oldIndex j) true) ∅
    (hOldSub true) (Finset.empty_subset _)
    oldremovedLeft oldcapLeft oldcapRight oldmiddle oldp oldd₁ oldd₂ oldd₃ olde oldtail
    hOD hOR hOC hOB hOLong
    remF capF rightF midF pF d₁F d₂F d₃F eF tailF hF hremF hcapF hbodyF hlongF
  have hNewWalk := rank_winner_profile_coupled_signed_traversal_eq hOtherRun.family hOtherRun.signed
    hm hn hbound hs hcore (newIndex j) (otherCorners (newIndex j) true) (baseNew.erase (newIndex j))
    (hNewSub true) hBaseSub
    newremovedLeft newcapLeft newcapRight newmiddle newp newd₁ newd₂ newd₃ newe newtail
    hND hNR hNC hNB hNLong
    remG capG rightG midG pG d₁G d₂G d₃G eG tailG hG hremG hcapG hbodyG hlongG
  simp only [Finset.insert_empty] at hOldWalk
  have hOldAlign :
      (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.rotate
          (signedLeft (corners (oldIndex j) true) (oldIndex j)).length =
        (familyRoots ∅ (oldIndex j) ^ n).toWord.rotate (signedLeft ∅ (oldIndex j)).length := by
    have h₁ := rank_signed_profile_core_circle_phase hRun.signed (by omega) (by omega)
      (corners (oldIndex j) true) (oldIndex j)
    have h₂ := rank_signed_profile_core_circle_phase hRun.signed (by omega) (by omega) ∅ (oldIndex
        j)
    rw [((hRun.signed.side _ _).unprocessed (hOldNot true)).2] at h₁
    rw [((hRun.signed.side ∅ _).unprocessed (Finset.notMem_empty _)).2] at h₂
    simp only [hOldNot true, Finset.notMem_empty, ↓reduceIte] at h₁ h₂
    exact h₁.trans h₂.symm
  have hNewAlign :
      (otherFamilyRoots (otherCorners (newIndex j) true) (newIndex j) ^ n).toWord.rotate
          (otherSignedLeft (otherCorners (newIndex j) true) (newIndex j)).length =
        (otherFamilyRoots (baseNew.erase (newIndex j)) (newIndex j) ^ n).toWord.rotate
          (otherSignedLeft (baseNew.erase (newIndex j)) (newIndex j)).length := by
    have h₁ := rank_signed_profile_core_circle_phase hOtherRun.signed (by omega) (by omega)
      (otherCorners (newIndex j) true) (newIndex j)
    have h₂ := rank_signed_profile_core_circle_phase hOtherRun.signed (by omega) (by omega)
      (baseNew.erase (newIndex j)) (newIndex j)
    rw [((hOtherRun.signed.side _ _).unprocessed (hNewNot true)).2] at h₁
    rw [((hOtherRun.signed.side _ _).unprocessed (Finset.notMem_erase _ _)).2] at h₂
    simp only [hNewNot true, Finset.notMem_erase, ↓reduceIte] at h₁ h₂
    exact h₁.trans h₂.symm
  have hOldRoot := (hRun.family.stage ∅).relator (oldIndex j)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩)
  have hNewRoot := (hOtherRun.family.stage (baseNew.erase (newIndex j))).relator (newIndex j)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩)
  have hOldPeriod := (hRun.family.stage ∅).period_length (oldIndex j)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩)
  have hCommonPeriod := hComparison.periods j
  have hNewPeriod := (hOtherRun.family.stage (baseNew.erase (newIndex j))).period_length (newIndex
      j)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩)
  have hPositive : 0 < (familyRoots (corners (oldIndex j) true) (oldIndex j) ^ n).toWord.length
      := by
    have hRel := (hRun.family.stage (corners (oldIndex j) true)).relator (oldIndex j)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hOldNot true⟩)
    have hp := root_properties_of_pow_mem_relators n s (by omega) (by omega) _ hRel
    rw [word_pow_of_cyclicallyReduced _ hp.2 n, PowerRemainder.length_flatten_replicate]
    have hroot : 0 < (familyRoots (corners (oldIndex j) true) (oldIndex j)).toWord.length := by
      have hne : (familyRoots (corners (oldIndex j) true) (oldIndex j)).toWord ≠ [] :=
        fun hnil => hp.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hnil)
      cases hword : (familyRoots (corners (oldIndex j) true) (oldIndex j)).toWord with
      | nil => exact False.elim (hne hword)
      | cons a W => simp only [List.length_cons]; omega
    exact Nat.mul_pos (by omega) hroot
  exact congruence_of_inverse_alignment
    m n hm hn hbound s hs triangles A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
    corners otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc
    otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight
    otherMinimum otherCorners hRun hOtherRun K oldIndex newIndex baseNew hComparison j
    oldremovedLeft oldcapLeft oldcycles oldIv newremovedLeft newcapLeft newcycles newIv
    hcore hMin hMarks hRoots hWords remF remRightF capF
    rightF midF pF d₁F d₂F d₃F eF tailF hF hremF hcapF hbodyF hlongF hremRightShortF hcircleF
    hboundF hfracF hrawLongF remG remRightG capG rightG midG pG d₁G d₂G d₃G eG tailG hG hremG
    hcapG hbodyG hlongG hboundG hOIv hNIv hOldWalk hNewWalk hOldAlign hNewAlign hOldRoot
    hOldPeriod hCommonPeriod hNewPeriod hPositive

end
end BurnsideX.Proof

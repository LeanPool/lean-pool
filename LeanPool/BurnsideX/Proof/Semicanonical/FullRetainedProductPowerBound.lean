/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedFullRetainedPhaseEndpoints
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedRightOwnerInputCyclicMarker
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedLastTurnInputCrossers
public import LeanPool.BurnsideX.Proof.Semicanonical.RetainedMiddleCyclicMarker

/-! # Periodic power bounds for a full retained middle -/

@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable {m n r Ns : ℕ} {C : FreeGroup (Fin m)}
    {lengths : Fin Ns → ℕ}
    {cores : Fin Ns → List (Fin m × Bool)} {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    {cost : Fin Ns → Bool → Bool → Bool → ℚ}
    {interacts : Fin Ns → Fin Ns → Prop}
    {allowedLeft allowedRight : Fin Ns → Bool → Prop}
    {minimum : Fin Ns → Bool → Bool × Bool}
    {corners : Fin Ns → Bool → Finset (Fin Ns)} {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice)

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (A B L Q R : FreeGroup (Fin m)) (inputTailA inputTailB : List (Fin m × Bool))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hSource : C.toWord = L.toWord ++ Q.toWord ++ R.toWord)
    (hInputLeft : A.toWord = L.toWord ++ inputTailA)
    (hInputRight : B.toWord = inputTailB ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (mask : Finset (Fin Ns)) (i j : Fin Ns) (hi : i ∈ mask) (hj : j ∈ mask) (hij : i < j)
    (hIChoice : choice i.val = true) (hJChoice : choice j.val = true)
    (hNoInterior : ∀ k ∈ mask, k ≤ i ∨ j ≤ k)
    (hEligibleI : 78 * lengths i ≤ (signedOcc mask i).2.1.length)
    (hEligibleJ : 78 * lengths j ≤ (signedOcc mask j).2.1.length)
    (hFinalBound : ∀ k, ((signedOcc mask k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (lostLeft capLeft lostRight capRight leftTail rightHead : List (Fin m × Bool))
    (hLeftCut : L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail)
    (hRightCut : R.toWord = rightHead ++ lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
    (hFinalGap : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++
      capLeft ++ leftTail ++ Q.toWord ++ rightHead ++ capRight)
    (hLeftOnly : (words (mask.filter (fun k => k ≤ i))).toWord =
      (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail ++ Q.toWord ++ R.toWord)
    (hRightOnly : (words (mask.filter (fun k => j ≤ k))).toWord =
      L.toWord ++ Q.toWord ++ rightHead ++ capRight ++ (signedOcc mask j).2.1 ++ (signedOcc mask
          j).2.2)
    (hFullLeftAfterCut : Q.toWord ++ rightHead ≠ [])
    (hFullRightAfterCut : leftTail ++ Q.toWord ≠ [])
    (hCapLeft : ∀ b, b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15 b.toWord).flatten <:+:
        capLeft)
    (hCapRight : ∀ b, b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15 b.toWord).flatten <:+:
        capRight)
    (hJAfterL : L.toWord.length < (familyOcc ∅ j).1.length)
    (hIBeforeR : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length +
        Q.toWord.length)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a) (hcyclic : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (N : ℕ) (hN : 15 ≤ N) (outsideOriginalLeft outsideOriginalRight : List (Fin m × Bool))
    (hOriginalWord : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N
        a.toWord).flatten ++ outsideOriginalRight)
    (hinterior : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hOriginalBrackets : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length + (signedOcc
          mask j).2.1.length)
    (p₀ q₀ X U V : FreeGroup (Fin m))
    (hPrepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (markerRoot : FreeGroup (Fin m)) (hMarkerRoot : markerRoot ^ n ∈ relators n (r + 1))
    (hCyclicMarker : ∃ cut : ℕ, (List.replicate 15 markerRoot.toWord).flatten <:+: a.toWord.rotate
        cut)

namespace rank_full_retained_middle_product_power_impossible

private abbrev PreparedCutCaseConstraints : Prop :=
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let fullNewLeft : List (Fin m × Bool) := retainedOutputHead ++ leftTail
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (ownerLeft : Fin Ns),
    ∀ (ownerRight : Fin Ns),
    let marker : List (Fin m × Bool) := (List.replicate 15 phaseRoot.toWord).flatten
    let low : ℕ := (signedOcc mask ownerLeft).1.length + (signedOcc mask ownerLeft).2.1.length
    let high : ℕ := (signedOcc mask ownerRight).1.length
    let cutLeft : ℕ := fullNewLeft.length
    let cutRight : ℕ := cutLeft + Q.toWord.length
    let count : ℕ → ℕ → ℕ := fun lo hi =>
      {k ∈ Finset.range phaseCount |
          lo ≤ phasePre.length + k * phaseBlock.length ∧ phasePre.length + k *
      phaseBlock.length + marker.length ≤ hi}.card
    let leftCount : ℕ := count low cutLeft
    let middleCount : ℕ := count cutLeft cutRight
    let rightCount : ℕ := count cutRight high
    ∀ (_ : leftCount ≤ 4),
    ∀ (_ : rightCount ≤ 4),
    ∀ (_ : ∀ (d : FreeGroup (Fin m)),
      IsPowerFreeModulo n r 15 d →
        ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: d.toWord),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: []),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)),
      b ^ n ∈ relators n (r + 1) → ∀ (J : ℕ), Q.toWord <:+: (List.replicate J
      b.toWord).flatten → middleCount ≤ 1),
    ∀ (_ : ∀ (D₀ E₀ : FreeGroup (Fin m)),
      Q.toWord = D₀.toWord ++ E₀.toWord → IsPowerFreeModulo n r 15 D₀ → IsPowerFreeModulo n r
      15 E₀ → middleCount ≤ 1),
    ∀ (_ : middleCount ≤ 1 → 3 ≤ leftCount),
    ∀ (_ : middleCount ≤ 1 → 3 ≤ rightCount),
    ∀ (_ : ∀ (z₀ : List (Fin m × Bool)),
      z₀ <:+: Q.toWord →
        ∀ (b₀ : FreeGroup (Fin m)),
          b₀ ^ n ∈ relators n (r + 1) →
            ∀ (J₀ : ℕ), z₀ <:+: (List.replicate J₀ b₀.toWord).flatten → 31 * b₀.toWord.length
      ≤ z₀.length → False),
    ∀ (_ : 3 ≤ leftCount →
      ∀ (inputCap inputBody inputRight : List (Fin m × Bool)) (inputRoot : FreeGroup (Fin m))
      (inputCopies : ℕ),
        (∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: inputCap) →
          IsMaximalRankOccurrence n (r + 1) A (L.toWord ++ inputCap) inputBody inputRight →
            inputRoot ^ n ∈ relators n (r + 1) →
              inputBody <+: (List.replicate inputCopies inputRoot.toWord).flatten →
                78 * inputRoot.toWord.length ≤ inputBody.length → False),
    ∀ (_ : 3 ≤ rightCount →
      ∀ (inputHead inputBody originalRight : List (Fin m × Bool)) (inputRoot : FreeGroup (Fin
      m)) (inputCopies : ℕ),
        IsMaximalRankOccurrence n (r + 1) B inputHead inputBody originalRight →
          inputRoot ^ n ∈ relators n (r + 1) →
            inputBody <+: (List.replicate inputCopies inputRoot.toWord).flatten →
              78 * inputRoot.toWord.length ≤ inputBody.length →
                ∀ (inputCap : FreeGroup (Fin m)),
                  originalRight = inputCap.toWord ++ R.toWord →
                    (∀ (b : FreeGroup (Fin m)),
                        b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15 b.toWord).flatten
      <:+: inputCap.toWord) →
                      False),
    ∀ (_ : ¬∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: Q.toWord),
    ∀ (_ : ∃ b, b ^ n ∈ relators n (r + 1) ∧ (List.replicate 15 b.toWord).flatten <:+:
      Q.toWord),
    ∀ (_ : ¬(leftCount ≤ 2 ∧ rightCount ≤ 2)),
    False

include hm hn hbound hr hprev A B L Q R hA hB mask i capLeft leftTail
    p₀ q₀ X U V hPrepared in
private theorem contradiction_of_prepared_cases :
    PreparedCutCaseConstraints (m := m) (n := n) (r := r) (Ns := Ns) (signedOcc := signedOcc) A B
      L Q R mask i capLeft leftTail := by
  unfold PreparedCutCaseConstraints
  classical
  intro retainedOutputHead fullNewLeft phaseRoot phaseBlock phasePre phaseCount ownerLeft
    ownerRight marker low high cutLeft cutRight count leftCount middleCount rightCount
    hLeftFour hRightFour hCapCurrentFree hEmptyCapFree hMiddleOneOfFraction
    hMiddleOneOfTwoCaps hLeftManyOfMiddleOne hRightManyOfMiddleOne hUseLongCenter
    hUseLeftTrace hUseRightTrace hQFree hQNonfree hNotBothFew
  rcases hPrepared.initial_or_last_center_or_input_crossers_with_geometry
      hm hn hbound (by omega) hprev hA hB with hInitial |
      ⟨previous, previousLeft, previousMiddle, previousRight,
        sourceLeft, sourceBody, sourceRight, inputLeftPart, inputRightPart,
        inputLeftTail, inputRightHead, inputRoot, sourceCopies,
        hStep, hSourceMax, hInputRoot, hSourcePeriod, hTarget,
        hPreviousLeft, hPreviousRight, hSourceSplit, hInputLeftNonempty, hInputRightNonempty,
        hAWord, hBWord, hGeometry, hLongOrNear⟩
  · obtain ⟨hC, hL, hR⟩ := hInitial
    obtain ⟨e1, e2, e3, hReal⟩ := hPrepared.old_triangle
    obtain ⟨hTriangle, hTriangleLeft, hTriangleRight, hTriangleReduced, hTriangleOutput⟩ :=
      (triangleRealizes_iff n r A B p₀ q₀ X e1 e2 e3).mp hReal
    have hInputOutput := (congrArg FreeGroup.toWord hC).trans hTriangleOutput
    have hQInitial : Q.toWord = e3.toWord := by
      apply List.append_cancel_left (as := L.toWord)
      apply List.append_cancel_right (bs := R.toWord)
      simpa only [hL, hR, List.append_assoc] using hPrepared.word.symm.trans hInputOutput
    obtain ⟨marker, hMarker, hMarkerInQ⟩ := hQNonfree
    exact hCapCurrentFree e3 hTriangle.free.2.2 marker hMarker
      (by simpa only [hQInitial] using hMarkerInQ)
  · rcases hLongOrNear with hLongCenter | hNear
    · obtain ⟨d1, d2, d3, e1, e2, e3, actualMiddle,
          hD, hE, hSourceLeftCut, hSourceRightCut, hRawMiddle, hActualQ, hMiddleLong,
          centerLeft, addedLeft, addedRight, centerRight, centerRoot, centerCopies,
          hCenterMax, hCenterRoot, hCenterPeriod, hCenterRootLength,
          hCenterLeftCut, hCenterRightCut, hAddedLeft, hAddedRight⟩ := hLongCenter
      have hActualMiddleFraction : actualMiddle <:+:
          (List.replicate centerCopies centerRoot.toWord).flatten := by
        have hMiddleIn : actualMiddle <:+: addedLeft ++ actualMiddle ++ addedRight :=
          ⟨addedLeft, addedRight, rfl⟩
        exact hMiddleIn.trans hCenterPeriod.isInfix
      have hActualMiddleLong : 31 * centerRoot.toWord.length ≤ actualMiddle.length := by
        rw [hCenterRootLength]
        omega
      exact hUseLongCenter actualMiddle ⟨d3.toWord, e3.toWord, hActualQ.symm⟩
        centerRoot hCenterRoot centerCopies hActualMiddleFraction hActualMiddleLong
    · obtain ⟨hLeftLarge, hRightLarge, hLeftSeventyeight, hRightSeventyeight,
          leftBody, leftRemainder, rightRemainder, rightBody, rightRoot,
          leftCopies, rightCopies, hMaxA, hPeriodA, hLeftPrefix,
          hMaxB, hRightRoot, hRightRootLength, hPeriodB, hRightSuffix⟩ := hNear
      have hLeftLong : 78 * inputRoot.toWord.length ≤ leftBody.length :=
        hLeftSeventyeight.trans hLeftPrefix.length_le
      have hRightLong : 78 * rightRoot.toWord.length ≤ rightBody.length := by
        rw [hRightRootLength]
        exact hRightSeventyeight.trans hRightSuffix.length_le
      rcases hGeometry with hPositive | hShort | hTwoTriangles
      · obtain ⟨hPositiveBody, hPositiveLeft, hPositiveRight, hPositiveQ⟩ := hPositive
        have hQFraction : Q.toWord <:+:
            (List.replicate sourceCopies inputRoot.toWord).flatten := by
          rw [hPositiveQ]
          have hRawSuffix : ((inputRoot ^ n)⁻¹ * FreeGroup.mk sourceBody).toWord <:+ sourceBody :=
            ⟨(List.replicate n inputRoot.toWord).flatten, hPositiveBody.symm⟩
          exact hRawSuffix.isInfix.trans hSourcePeriod.isInfix
        have hMiddleOne := hMiddleOneOfFraction inputRoot hInputRoot sourceCopies hQFraction
        have hMany := hLeftManyOfMiddleOne hMiddleOne
        have hMaxAtLeft : IsMaximalRankOccurrence n (r + 1) A
            (L.toWord ++ []) leftBody leftRemainder := by
          simpa only [hPositiveLeft, List.append_nil] using hMaxA
        exact hUseLeftTrace hMany [] leftBody leftRemainder inputRoot leftCopies
          hEmptyCapFree hMaxAtLeft hInputRoot hPeriodA hLeftLong
      · obtain ⟨hRawShort, shortLeft, shortRight, hShortQ,
          hShortLeftFree, hShortRightFree, hAuthorizedCut⟩ := hShort
        have hMiddleOne := hMiddleOneOfTwoCaps shortLeft shortRight hShortQ
          hShortLeftFree hShortRightFree
        rcases hAuthorizedCut with hQFree | ⟨inputCap, hInputCapFree, hActualLeftCut⟩ |
            ⟨inputCap, hInputCapFree, hActualRightCut⟩
        · obtain ⟨marker, hMarker, hMarkerInQ⟩ := hQNonfree
          exact hQFree marker hMarker hMarkerInQ
        · have hMany := hLeftManyOfMiddleOne hMiddleOne
          have hMaxAtLeft : IsMaximalRankOccurrence n (r + 1) A
              (L.toWord ++ inputCap.toWord) leftBody leftRemainder := by
            simpa only [hActualLeftCut] using hMaxA
          exact hUseLeftTrace hMany inputCap.toWord leftBody leftRemainder inputRoot leftCopies
            (hCapCurrentFree inputCap hInputCapFree) hMaxAtLeft hInputRoot hPeriodA hLeftLong
        · have hMany := hRightManyOfMiddleOne hMiddleOne
          exact hUseRightTrace hMany rightRemainder rightBody sourceRight rightRoot rightCopies
            hMaxB hRightRoot hPeriodB hRightLong inputCap hActualRightCut
            (hCapCurrentFree inputCap hInputCapFree)
      · obtain ⟨d1, d2, d3, e1, e2, e3, actualMiddle,
          hD, hE, hActualMiddleNonempty, hActualLeftCut, hActualRightCut,
          hRawMiddle, hActualQ⟩ := hTwoTriangles
        by_cases hManyLeft : 3 ≤ leftCount
        · have hMaxAtLeft : IsMaximalRankOccurrence n (r + 1) A
              (L.toWord ++ d1.toWord) leftBody leftRemainder := by
            simpa only [hActualLeftCut] using hMaxA
          exact hUseLeftTrace hManyLeft d1.toWord leftBody leftRemainder inputRoot leftCopies
            (hCapCurrentFree d1 hD.free.1) hMaxAtLeft hInputRoot hPeriodA hLeftLong
        · have hManyRight : 3 ≤ rightCount := by
            by_contra hNotRight
            exact hNotBothFew ⟨by omega, by omega⟩
          exact hUseRightTrace hManyRight rightRemainder rightBody sourceRight rightRoot
              rightCopies
            hMaxB hRightRoot hPeriodB hRightLong e2 hActualRightCut
            (hCapCurrentFree e2 hE.free.2.1)

private abbrev RetainedTraceConstraints : Prop :=
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    let retained : List (Fin m × Bool) := leftTail ++ Q.toWord ++ rightHead
    let fullNewLeft : List (Fin m × Bool) := retainedOutputHead ++ leftTail
    let fullNewRight : List (Fin m × Bool) := rightHead ++ retainedOutputTail
    ∀ (_ : R.toWord = rightHead ++ retainedSourceTail),
    ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
      retainedSourceTail),
    ∀ (_ : (words ({k ∈ mask | j ≤ k})).toWord = retainedSourceHead ++ retained ++
      retainedOutputTail),
    ∀ (_ : (words mask).toWord = fullNewLeft ++ Q.toWord ++ fullNewRight),
    ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
    ∀ (_ : 78 * (signedRoots mask i).toWord.length ≤ (signedOcc mask i).2.1.length),
    ∀ (_ : 78 * (signedRoots mask j).toWord.length ≤ (signedOcc mask j).2.1.length),
    ∀ (_ : ¬∃ L' u R',
        L' ≠ [] ∧
          R' ≠ [] ∧
            IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate N
      a.toWord).flatten) L' u R' ∧
              ∃ b K,
                b ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate K b.toWord).flatten ∧ 78 *
      b.toWord.length ≤ u.length),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)),
      b ^ n ∈ relators n (r + 1) → (∃ cut, (List.replicate 30 b.toWord).flatten <:+:
      a.toWord.rotate cut) → False),
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phaseH : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phasePost : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (ownerLeft : Fin Ns),
    ∀ (ownerRight : Fin Ns),
    ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
    ∀ (_ : phaseBlock ~r a.toWord),
    ∀ (_ : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
      phasePost),
    ∀ (_ : phaseCount = N - 1),
    ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
    ∀ (_ : phasePre.length ≤ outsideOriginalLeft.length + a.toWord.length),
    ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
      a.toWord.length),
    ∀ (_ : i ≤ ownerLeft),
    ∀ (_ : ownerLeft < j),
    ∀ (_ : i < ownerRight),
    ∀ (_ : ownerRight ≤ j),
    ∀ (_ : (familyOcc ∅ ownerLeft).1.length + (familyOcc ∅ ownerLeft).2.1.length ≤
      L.toWord.length),
    ∀ (_ : (familyOcc ∅ ownerRight).2.1.length + (familyOcc ∅ ownerRight).2.2.length ≤
      R.toWord.length),
    ∀ (_ : {k ∈ Finset.range phaseCount |
              (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤ phasePre.length +
      k * phaseBlock.length ∧
                phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
                  ((signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      leftTail).length}.card ≤
          2 ∧
        ownerLeft = i ∨
      ∀ (k : Fin Ns), (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ L.toWord.length
      → k ≤ ownerLeft),
    ∀ (_ : {k ∈ Finset.range phaseCount |
              ((signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail).length +
      Q.toWord.length ≤
                  phasePre.length + k * phaseBlock.length ∧
                phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
                  (signedOcc mask j).1.length}.card ≤
          2 ∧
        ownerRight = j ∨
      ∀ (k : Fin Ns), (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤
      R.toWord.length → ownerRight ≤ k),
    ∀ (_ : (signedOcc mask ownerLeft).1.length ≤ outsideOriginalLeft.length),
    ∀ (_ : outsideOriginalLeft.length + N * a.toWord.length ≤
      (signedOcc mask ownerRight).1.length + (signedOcc mask ownerRight).2.1.length),
    let marker : List (Fin m × Bool) := (List.replicate 15 phaseRoot.toWord).flatten
    let low : ℕ := (signedOcc mask ownerLeft).1.length + (signedOcc mask ownerLeft).2.1.length
    let high : ℕ := (signedOcc mask ownerRight).1.length
    let cutLeft : ℕ := fullNewLeft.length
    let cutRight : ℕ := cutLeft + Q.toWord.length
    let count : ℕ → ℕ → ℕ := fun lo hi =>
      {k ∈ Finset.range phaseCount |
          lo ≤ phasePre.length + k * phaseBlock.length ∧ phasePre.length + k *
      phaseBlock.length + marker.length ≤ hi}.card
    let leftCount : ℕ := count low cutLeft
    let middleCount : ℕ := count cutLeft cutRight
    let rightCount : ℕ := count cutRight high
    let centralCount : ℕ := count low high
    ∀ (_ : N - 4 ≤ centralCount),
    ∀ (_ : leftCount ≤ 4),
    ∀ (_ : rightCount ≤ 4),
    ∀ (_ : middleCount ≤ 3),
    ∀ (_ : centralCount ≤ leftCount + middleCount + rightCount + 2),
    ∀ (_ : ∀ (d : FreeGroup (Fin m)),
      IsPowerFreeModulo n r 15 d →
        ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: d.toWord),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: []),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)),
      b ^ n ∈ relators n (r + 1) → ∀ (J : ℕ), Q.toWord <:+: (List.replicate J
      b.toWord).flatten → middleCount ≤ 1),
    ∀ (_ : ∀ (D₀ E₀ : FreeGroup (Fin m)),
      Q.toWord = D₀.toWord ++ E₀.toWord → IsPowerFreeModulo n r 15 D₀ → IsPowerFreeModulo n r
      15 E₀ → middleCount ≤ 1),
    ∀ (_ : middleCount ≤ 1 → 3 ≤ leftCount),
    ∀ (_ : middleCount ≤ 1 → 3 ≤ rightCount),
    ∀ (_ : ∀ (z₀ : List (Fin m × Bool)),
      z₀ <:+: Q.toWord →
        ∀ (b₀ : FreeGroup (Fin m)),
          b₀ ^ n ∈ relators n (r + 1) →
            ∀ (J₀ : ℕ), z₀ <:+: (List.replicate J₀ b₀.toWord).flatten → 31 * b₀.toWord.length
      ≤ z₀.length → False),
    False

include hRun hm hn hbound hr hprev A B L Q R inputTailA inputTailB hA hB hSource hInputLeft
    hInputRight hSourceSmall mask i j hIChoice hJChoice hNoInterior hFinalBound lostLeft capLeft
    lostRight capRight leftTail rightHead hLeftCut hFinalGap hCapLeft hCapRight a ha hcyclic
    hnot N hN outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior p₀ q₀ X U V
    hPrepared in
private theorem contradiction_of_retained_traces :
    RetainedTraceConstraints (m := m) (n := n) (r := r) (Ns := Ns) (C := C) (words := words)
      (familyOcc := familyOcc) (signedOcc := signedOcc) (signedRoots := signedRoots) L Q R mask i
      j lostLeft capLeft lostRight capRight leftTail rightHead a N outsideOriginalLeft := by
  unfold RetainedTraceConstraints
  classical
  intro retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail retained
    fullNewLeft fullNewRight hFullSourceRight hCoherentSource hCoherentLeftOutput
    hCoherentRightOutput hFullWord hCoherentOutput hLongI hLongJ hOriginalSmall
    hThirtyImpossible phaseRoot phaseBlock phaseH phasePre phasePost phaseCount ownerLeft
    ownerRight hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount hPhaseStart
    hPhaseUpper hPhaseEnd hIOwnerLeft hOwnerLeftJ hIOwnerRight hOwnerRightJ hWholeLeft
    hWholeRight hLeftAlternative hRightAlternative hOwnerLeftStart hOwnerRightEnd marker low
    high cutLeft cutRight count leftCount middleCount rightCount centralCount hCentral
    hLeftFour hRightFour hMiddleThree hSplit hCapCurrentFree hEmptyCapFree
    hMiddleOneOfFraction hMiddleOneOfTwoCaps hLeftManyOfMiddleOne hRightManyOfMiddleOne
    hUseLongCenter
  have hUseLeftTrace
      (hMany : 3 ≤ leftCount)
      (inputCap inputBody inputRight : List (Fin m × Bool))
      (inputRoot : FreeGroup (Fin m)) (inputCopies : ℕ)
      (hInputCap : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: inputCap)
      (hInputMax : IsMaximalRankOccurrence n (r + 1) A (L.toWord ++ inputCap) inputBody
          inputRight)
      (hInputRoot : inputRoot ^ n ∈ relators n (r + 1))
      (hInputPeriod : inputBody <+: (List.replicate inputCopies inputRoot.toWord).flatten)
      (hInputLong : 78 * inputRoot.toWord.length ≤ inputBody.length) : False := by
    have hLastWhole : ∀ k : Fin Ns,
        (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ L.toWord.length → k ≤
            ownerLeft := by
      rcases hLeftAlternative with ⟨hFew, hSame⟩ | hLast
      · have hManyInitial := hMany
        simp only [leftCount, count, low, cutLeft, fullNewLeft, retainedOutputHead, marker, hSame,
          List.length_append, Nat.add_assoc] at hManyInitial
        simp only [List.length_append, Nat.add_assoc] at hFew
        omega
      · exact hLast
    have hGiantWord : A.toWord = L.toWord ++ inputCap ++ inputBody ++ inputRight := by
      simpa only [List.append_assoc] using
        ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hInputMax).2.1
    obtain ⟨b, hb, hCyclic⟩ := rank_actual_prepared_owner_has_cyclic_thirty_marker (hRun := hRun)
      hm hn hbound hr hprev A hA mask i ownerLeft j hIChoice hIOwnerLeft hOwnerLeftJ hNoInterior
      L.toWord fullNewLeft (Q.toWord ++ R.toWord) inputTailA (Q.toWord ++ fullNewRight)
      lostLeft capLeft leftTail (Q.toWord ++ rightHead ++ capRight)
      hWholeLeft (by simpa only [List.append_assoc] using hSource) hInputLeft
      (by simpa only [fullNewLeft, retained, hFullSourceRight, List.append_assoc] using
          hCoherentLeftOutput)
      (by simpa only [List.append_assoc] using hFullWord)
      hLeftCut (by simp only [fullNewLeft, retainedOutputHead, List.append_assoc])
      (by simpa only [fullNewLeft, retainedOutputHead, List.append_assoc] using hFinalGap)
      hLastWhole hFinalBound hLongJ a phaseRoot ha hcyclic hnot hPhaseRoot
      (hCapLeft phaseRoot hPhaseRoot) outsideOriginalLeft outsideOriginalRight N hN
      hOriginalWord hOriginalSmall hOwnerLeftStart phaseBlock phaseH phasePre phasePost phaseCount
      hPhaseRotation hPhaseBlock hPhaseWord (by rw [hPhaseCount]; omega) hPhaseStart
      (by omega)
      (by simpa only [leftCount, count, low, cutLeft, Nat.add_assoc] using hLeftFour)
      (by simpa only [leftCount, count, low, cutLeft, Nat.add_assoc] using hMany)
      inputCap inputBody inputRight inputRoot inputCopies hGiantWord hInputCap hInputMax
          hInputRoot
      hInputPeriod hInputLong
    exact hThirtyImpossible b hb hCyclic
  have hUseRightTrace
      (hMany : 3 ≤ rightCount)
      (inputHead inputBody originalRight : List (Fin m × Bool))
      (inputRoot : FreeGroup (Fin m)) (inputCopies : ℕ)
      (hInputMax : IsMaximalRankOccurrence n (r + 1) B inputHead inputBody originalRight)
      (hInputRoot : inputRoot ^ n ∈ relators n (r + 1))
      (hInputPeriod : inputBody <+: (List.replicate inputCopies inputRoot.toWord).flatten)
      (hInputLong : 78 * inputRoot.toWord.length ≤ inputBody.length)
      (inputCap : FreeGroup (Fin m)) (hOriginalRight : originalRight = inputCap.toWord ++
          R.toWord)
      (hCapFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: inputCap.toWord) : False := by
    have hFirstWhole : ∀ k : Fin Ns,
        (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ R.toWord.length → ownerRight ≤
            k := by
      rcases hRightAlternative with ⟨hFew, hSame⟩ | hFirst
      · have hManyInitial := hMany
        simp only [rightCount, count, high, cutRight, cutLeft, fullNewLeft, retainedOutputHead,
            marker, hSame,
          List.length_append, Nat.add_assoc] at hManyInitial
        simp only [List.length_append, Nat.add_assoc] at hFew
        omega
      · exact hFirst
    have hGlobal : 5 ≤ ((Finset.range phaseCount).filter (fun k =>
        low ≤ phasePre.length + k * phaseBlock.length ∧
        phasePre.length + k * phaseBlock.length + (List.replicate 15
            phaseRoot.toWord).flatten.length ≤
          (signedOcc mask ownerRight).1.length)).card := by
      have hFive : 5 ≤ centralCount := by omega
      simpa only [centralCount, count, high, Nat.add_assoc] using hFive
    obtain ⟨b, hb, hCyclic⟩ := rank_right_actual_prepared_owner_has_cyclic_thirty_marker
        (hRun := hRun)
      hm hn hbound hr hprev B hB hSourceSmall mask i ownerRight j hIOwnerRight hOwnerRightJ
      hNoInterior hJChoice hFinalBound hLongI
      R.toWord (L.toWord ++ Q.toWord) inputTailB retainedSourceHead retainedSourceTail
      retainedOutputHead retainedOutputTail retained lostRight capRight capLeft rightHead
          (leftTail ++ Q.toWord)
      (by simpa only [List.append_assoc] using hSource) hInputRight
      hCoherentSource hCoherentRightOutput hCoherentOutput
      rfl rfl rfl hFullSourceRight (by simp only [retained, List.append_assoc]) hCapRight
      hWholeRight hFirstWhole a phaseRoot ha hcyclic hnot hPhaseRoot
      outsideOriginalLeft outsideOriginalRight phaseBlock phaseH phasePre phasePost N phaseCount
          hN
      hOriginalWord hinterior hOwnerRightEnd hPhaseRotation hPhaseBlock hPhaseCount hPhaseWord
      hPhaseStart hPhaseEnd low hGlobal
      (by simpa only [rightCount, count, high, cutRight, cutLeft, fullNewLeft,
          List.length_append, Nat.add_assoc] using hRightFour)
      (by simpa only [rightCount, count, high, cutRight, cutLeft, fullNewLeft,
          List.length_append, Nat.add_assoc] using hMany)
      inputHead inputBody originalRight inputRoot inputCopies hInputMax hInputRoot hInputPeriod
          hInputLong
      inputCap hOriginalRight hCapFree
    exact hThirtyImpossible b hb hCyclic
  by_cases hQFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: Q.toWord
  · have hZero : middleCount ≤ 0 :=
      periodic_marker_corridor_count_le_zero_of_free phaseBlock marker phaseH (words mask).toWord
          phasePre phasePost
        fullNewLeft Q.toWord fullNewRight hPhaseBlock phaseCount hPhaseWord hFullWord
        (hQFree phaseRoot hPhaseRoot)
    omega
  have hQNonfree : ∃ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) ∧
      (List.replicate 15 b.toWord).flatten <:+: Q.toWord := by
    by_contra hNone
    apply hQFree
    intro b hb hSub
    exact hNone ⟨b, hb, hSub⟩
  by_cases hNotBothFew : leftCount ≤ 2 ∧ rightCount ≤ 2
  · omega
  exact contradiction_of_prepared_cases
    hm hn hbound hr hprev A B L Q R hA hB mask i capLeft leftTail
    p₀ q₀ X U V hPrepared phaseRoot phaseBlock phasePre phaseCount
    ownerLeft ownerRight hLeftFour hRightFour hCapCurrentFree hEmptyCapFree
    hMiddleOneOfFraction hMiddleOneOfTwoCaps hLeftManyOfMiddleOne hRightManyOfMiddleOne
    hUseLongCenter hUseLeftTrace hUseRightTrace hQFree hQNonfree hNotBothFew

end rank_full_retained_middle_product_power_impossible

open rank_full_retained_middle_product_power_impossible

include hRun hm hn hbound hr hprev A B L Q R inputTailA inputTailB hA hB hSource hInputLeft
    hInputRight hSourceSmall mask i j hi hj hij hIChoice hJChoice hNoInterior hEligibleI
    hEligibleJ hFinalBound lostLeft capLeft lostRight capRight leftTail rightHead hLeftCut
    hRightCut hFinalGap hLeftOnly hRightOnly hFullLeftAfterCut hFullRightAfterCut hCapLeft
    hCapRight hJAfterL hIBeforeR a ha hcyclic hnot N hN outsideOriginalLeft outsideOriginalRight
    hOriginalWord hinterior hOriginalBrackets p₀ q₀ X U V hPrepared markerRoot hMarkerRoot
    hCyclicMarker in
theorem rank_full_retained_middle_product_power_impossible : False := by
  classical
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  obtain ⟨D, E, z, hQ, hD, hE, hz⟩ := hPrepared.middle
  have hMiddle : RankFreePeriodicMiddleHypotheses m n (r + 1) Q.toWord D.toWord z E.toWord := by
    refine ⟨hQ, hD, hE, ?_⟩
    rcases hz with hZero | ⟨b, J, hb, hPeriod⟩
    · exact Or.inl hZero
    · exact Or.inr ⟨b, J, hb, hPeriod.isInfix⟩
  let retainedSourceHead := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft
  let retainedSourceTail := lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2
  let retainedOutputHead := (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft
  let retainedOutputTail := capRight ++ (signedOcc mask j).2.1 ++ (signedOcc mask j).2.2
  let retained := leftTail ++ Q.toWord ++ rightHead
  let fullNewLeft := retainedOutputHead ++ leftTail
  let fullNewRight := rightHead ++ retainedOutputTail
  have hFullSourceLeft : L.toWord = retainedSourceHead ++ leftTail := by
    simpa only [retainedSourceHead, List.append_assoc] using hLeftCut
  have hFullSourceRight : R.toWord = rightHead ++ retainedSourceTail := by
    simpa only [retainedSourceTail, List.append_assoc] using hRightCut
  have hFullRetained : retained = leftTail ++ Q.toWord ++ rightHead := rfl
  have hCoherentSource : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail := by
    simpa only [hFullSourceLeft, hFullSourceRight, retained, List.append_assoc] using hSource
  have hCoherentLeftOutput : (words (mask.filter (fun k => k ≤ i))).toWord =
      retainedOutputHead ++ retained ++ retainedSourceTail := by
    simpa only [retainedOutputHead, retained, hFullSourceRight, List.append_assoc] using hLeftOnly
  have hCoherentRightOutput : (words (mask.filter (fun k => j ≤ k))).toWord =
      retainedSourceHead ++ retained ++ retainedOutputTail := by
    simpa only [retainedOutputTail, retained, hFullSourceLeft, List.append_assoc] using hRightOnly
  have hWordJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side mask j).maximal).2.1
  have hFullWord : (words mask).toWord = fullNewLeft ++ Q.toWord ++ fullNewRight := by
    simpa only [fullNewLeft, fullNewRight, retainedOutputHead, retainedOutputTail,
      hFinalGap, List.append_assoc] using hWordJ
  have hCoherentOutput : (words mask).toWord = retainedOutputHead ++ retained ++
      retainedOutputTail := by
    simpa only [fullNewLeft, fullNewRight, retained, List.append_assoc] using hFullWord
  have hLongI : 78 * (signedRoots mask i).toWord.length ≤ (signedOcc mask i).2.1.length := by
    simpa only [(hRun.signed.side mask i).period_length] using hEligibleI
  have hLongJ : 78 * (signedRoots mask j).toWord.length ≤ (signedOcc mask j).2.1.length := by
    simpa only [(hRun.signed.side mask j).period_length] using hEligibleJ
  have hOriginalPower : FreeGroup.mk (List.replicate N a.toWord).flatten = a ^ N := by
    rw [← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hOriginalSmall : ¬(∃ L' u R' : List (Fin m × Bool), L' ≠ [] ∧ R' ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate N a.toWord).flatten) L' u R' ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    simpa only [hOriginalPower] using hinterior
  have hThirtyImpossible (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1))
      (hCyclicThirty : ∃ cut : ℕ, (List.replicate 30 b.toWord).flatten <:+: a.toWord.rotate cut) :
          False := by
    exact rank_full_retained_middle_power_impossible_of_current_cyclic_thirty_marker (hRun := hRun)
      hm hn hbound hr hprev A B L Q R D E z inputTailA inputTailB hA hB hSource hInputLeft
          hInputRight
      hSourceSmall hMiddle mask i j hi hj hij hIChoice hJChoice hNoInterior hEligibleI hEligibleJ
          hFinalBound
      lostLeft capLeft lostRight capRight leftTail rightHead hLeftCut hRightCut hFinalGap
          hLeftOnly hRightOnly
      hFullLeftAfterCut hFullRightAfterCut hCapLeft hCapRight hJAfterL hIBeforeR
      a ha hcyclic hnot N hN outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior
          hOriginalBrackets
      b hb hCyclicThirty
  obtain ⟨phaseRoot, phaseBlock, phaseH, phasePre, phasePost, phaseCount, cropBefore, cropAfter,
      ownerLeft, ownerRight, hPhaseRoot, _hPhaseRootRotation, hPhaseRotation, hPhaseBlock,
          hPhaseWord, hPhaseCount,
      hOriginalPhaseCrop, hPhaseStart, hPhaseUpper, hPhaseEnd,
      hIOwnerLeft, hOwnerLeftJ, hIOwnerRight, hOwnerRightJ, hWholeLeft, hWholeRight,
      hLeftAlternative, hRightAlternative, hOwnerLeftLong, hOwnerRightLong,
      hOwnerLeftStart, hOwnerRightEnd, hLeftBudgetRaw, hRightBudgetRaw, hFullMarkerLower⟩ :=
    rank_full_retained_middle_selected_phase_endpoints (hRun := hRun)
      hm hn hbound hr hprev A B L Q R inputTailA inputTailB hA hB hSource hInputLeft hInputRight
      hSourceSmall mask i j hi hj hij hIChoice hJChoice hNoInterior hEligibleI hEligibleJ
          hFinalBound
      lostLeft capLeft lostRight capRight leftTail rightHead hLeftCut hRightCut hFinalGap
          hLeftOnly hRightOnly
      hFullLeftAfterCut hFullRightAfterCut hCapLeft hCapRight hJAfterL hIBeforeR
      a ha hcyclic hnot N hN outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior
          hOriginalBrackets
      markerRoot hMarkerRoot 15 (Or.inl rfl) hCyclicMarker
  let marker := (List.replicate 15 phaseRoot.toWord).flatten
  let low := (signedOcc mask ownerLeft).1.length + (signedOcc mask ownerLeft).2.1.length
  let high := (signedOcc mask ownerRight).1.length
  let cutLeft := fullNewLeft.length
  let cutRight := cutLeft + Q.toWord.length
  let count (lo hi : ℕ) : ℕ := ((Finset.range phaseCount).filter (fun k =>
    lo ≤ phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + marker.length ≤ hi)).card
  let leftCount := count low cutLeft
  let middleCount := count cutLeft cutRight
  let rightCount := count cutRight high
  let centralCount := count low high
  have hMarkerLength : marker.length ≤ phaseBlock.length := by
    simp only [hPhaseBlock, List.length_append, marker]
    omega
  have hCentral : N - 4 ≤ centralCount := hFullMarkerLower
  have hLeftFour : leftCount ≤ 4 := by
    simpa only [ite_true] using hLeftBudgetRaw
  have hRightFour : rightCount ≤ 4 := by
    simpa only [ite_true] using hRightBudgetRaw
  have hMiddleThree : middleCount ≤ 3 :=
    periodic_marker_count_le_three_in_free_periodic_middle m n hm hn hbound (r + 1) (by omega) hCore
      a phaseRoot ha hcyclic hnot hPhaseRoot phaseBlock phaseH (words mask).toWord phasePre
          phasePost
      fullNewLeft Q.toWord fullNewRight D.toWord z E.toWord hPhaseRotation hPhaseBlock phaseCount
      hPhaseWord hFullWord hMiddle
  have hSplit : centralCount ≤ leftCount + middleCount + rightCount + 2 :=
    periodic_marker_count_three_parts_le phaseCount phasePre.length phaseBlock.length marker.length
      low cutLeft cutRight high hMarkerLength
  have hCapCurrentFree (d : FreeGroup (Fin m)) (hd : IsPowerFreeModulo n r 15 d) :
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: d.toWord := by
    intro b hb
    exact not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega)
      d hd d.toWord (List.infix_refl _) b hb
  have hEmptyCapFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: ([] : List (Fin m × Bool)) := by
    intro b hb hSub
    have hLength := hSub.length_le
    have hPositive : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) b hb).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
    simp only [List.length_nil, PowerRemainder.length_flatten_replicate] at hLength
    omega
  have hMiddleOneOfFraction (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1)) (J : ℕ)
      (hFraction : Q.toWord <:+: (List.replicate J b.toWord).flatten) : middleCount ≤ 1 :=
    periodic_marker_corridor_count_le_one_in_relator_fraction m n hm hn hbound (r + 1) (by omega)
        hCore
      a b phaseRoot ha hcyclic hnot hb hPhaseRoot phaseBlock phaseH (words mask).toWord phasePre
          phasePost
      fullNewLeft Q.toWord fullNewRight hPhaseRotation hPhaseBlock phaseCount J hPhaseWord
          hFullWord hFraction
  have hMiddleOneOfTwoCaps (D₀ E₀ : FreeGroup (Fin m)) (hQDE : Q.toWord = D₀.toWord ++ E₀.toWord)
      (hD₀ : IsPowerFreeModulo n r 15 D₀) (hE₀ : IsPowerFreeModulo n r 15 E₀) : middleCount ≤ 1 :=
    periodic_marker_count_le_one_in_two_free_caps phaseBlock marker phaseH (words mask).toWord
        phasePre phasePost
      fullNewLeft Q.toWord fullNewRight D₀.toWord E₀.toWord hPhaseBlock phaseCount hPhaseWord
          hFullWord
      hQDE (hCapCurrentFree D₀ hD₀ phaseRoot hPhaseRoot) (hCapCurrentFree E₀ hE₀ phaseRoot
          hPhaseRoot)
  have hLeftManyOfMiddleOne (hMid : middleCount ≤ 1) : 3 ≤ leftCount := by omega
  have hRightManyOfMiddleOne (hMid : middleCount ≤ 1) : 3 ≤ rightCount := by omega
  have hUseLongCenter (z₀ : List (Fin m × Bool))
      (hQ₀ : z₀ <:+: Q.toWord)
      (b₀ : FreeGroup (Fin m)) (hb₀ : b₀ ^ n ∈ relators n (r + 1)) (J₀ : ℕ)
      (hFraction₀ : z₀ <:+: (List.replicate J₀ b₀.toWord).flatten)
      (hLong₀ : 31 * b₀.toWord.length ≤ z₀.length) : False := by
    have hLeft : 0 < leftCount := by omega
    have hRight : 0 < rightCount := by omega
    have hInside := infix_of_phase_markers_on_both_sides (words mask).toWord outsideOriginalLeft
      (List.replicate N a.toWord).flatten outsideOriginalRight fullNewLeft Q.toWord fullNewRight
      phasePre.length phaseBlock.length marker.length phaseCount low high hOriginalWord hFullWord
      hPhaseStart (by simpa only [PowerRemainder.length_flatten_replicate] using hPhaseEnd) hLeft
          hRight
    obtain ⟨d, hd, _hCenterPeriodLength, hCyclic⟩ := cyclic_thirty_marker_of_retained_fraction hm
        hn hbound
      (by omega) hCore a b₀ ha hcyclic hnot hb₀ N J₀ z₀ hFraction₀ hLong₀ (hQ₀.trans hInside)
    exact hThirtyImpossible d hd hCyclic
  exact contradiction_of_retained_traces
    hRun hm hn hbound hr hprev A B L Q R inputTailA inputTailB hA hB hSource hInputLeft
    hInputRight hSourceSmall mask i j hIChoice hJChoice hNoInterior hFinalBound lostLeft
    capLeft lostRight capRight leftTail rightHead hLeftCut hFinalGap hCapLeft hCapRight a ha
    hcyclic hnot N hN outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior p₀ q₀
    X U V hPrepared hFullSourceRight hCoherentSource
    hCoherentLeftOutput hCoherentRightOutput hFullWord hCoherentOutput hLongI hLongJ
    hOriginalSmall hThirtyImpossible phaseRoot phaseBlock phaseH phasePre phasePost phaseCount
    ownerLeft ownerRight hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount
    hPhaseStart hPhaseUpper hPhaseEnd hIOwnerLeft hOwnerLeftJ hIOwnerRight hOwnerRightJ
    hWholeLeft hWholeRight hLeftAlternative hRightAlternative hOwnerLeftStart hOwnerRightEnd
    hCentral hLeftFour hRightFour hMiddleThree hSplit hCapCurrentFree hEmptyCapFree
    hMiddleOneOfFraction hMiddleOneOfTwoCaps hLeftManyOfMiddleOne hRightManyOfMiddleOne
    hUseLongCenter

end
end BurnsideX.Proof

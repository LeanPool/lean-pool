/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ReflectedPreparedPhaseOwners
public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerGlobalEndpoints

/-! # Selected phase endpoints in a full retained middle -/

@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations
section ActualPrefixStop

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

include hRun in
theorem rank_full_retained_middle_selected_phase_endpoints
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
    (markerRoot : FreeGroup (Fin m)) (hMarkerRoot : markerRoot ^ n ∈ relators n (r + 1))
    (d : ℕ) (hd : d = 15 ∨ d = 30)
    (hCyclicMarker : ∃ cut : ℕ, (List.replicate d markerRoot.toWord).flatten <:+: a.toWord.rotate
        cut) :
    ∃ phaseRoot : FreeGroup (Fin m), ∃ block gap pre post : List (Fin m × Bool),
      ∃ M : ℕ, ∃ cropBefore cropAfter : List (Fin m × Bool), ∃ p q : Fin Ns,
      phaseRoot ^ n ∈ relators n (r + 1) ∧
      List.IsRotated phaseRoot.toWord markerRoot.toWord ∧
      List.IsRotated block a.toWord ∧
      block = (List.replicate d phaseRoot.toWord).flatten ++ gap ∧
      (words mask).toWord = pre ++ (List.replicate M block).flatten ++ post ∧
      M = N - 1 ∧
      (List.replicate N a.toWord).flatten = cropBefore ++ (List.replicate M block).flatten ++
          cropAfter ∧
      outsideOriginalLeft.length ≤ pre.length ∧
      pre.length ≤ outsideOriginalLeft.length + a.toWord.length ∧
      pre.length + M * block.length ≤ outsideOriginalLeft.length + N * a.toWord.length ∧
      i ≤ p ∧ p < j ∧ i < q ∧ q ≤ j ∧
      (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤ L.toWord.length ∧
      (familyOcc ∅ q).2.1.length + (familyOcc ∅ q).2.2.length ≤ R.toWord.length ∧
      ((((Finset.range M).filter (fun k =>
          (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤ pre.length + k *
              block.length ∧
          pre.length + k * block.length + (List.replicate d phaseRoot.toWord).flatten.length ≤
            ((signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail).length)).card
                ≤ 2 ∧ p = i) ∨
        ∀ k : Fin Ns, (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ L.toWord.length
            → k ≤ p) ∧
      ((((Finset.range M).filter (fun k =>
          ((signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail).length +
              Q.toWord.length ≤
            pre.length + k * block.length ∧
          pre.length + k * block.length + (List.replicate d phaseRoot.toWord).flatten.length ≤
            (signedOcc mask j).1.length)).card ≤ 2 ∧ q = j) ∨
        ∀ k : Fin Ns, (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ R.toWord.length
            → q ≤ k) ∧
      78 * (signedRoots mask p).toWord.length ≤ (signedOcc mask p).2.1.length ∧
      78 * (signedRoots mask q).toWord.length ≤ (signedOcc mask q).2.1.length ∧
      (signedOcc mask p).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask q).1.length + (signedOcc
          mask q).2.1.length ∧
      ((Finset.range M).filter (fun k =>
          (signedOcc mask p).1.length + (signedOcc mask p).2.1.length ≤ pre.length + k *
              block.length ∧
          pre.length + k * block.length + (List.replicate d phaseRoot.toWord).flatten.length ≤
            ((signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail).length)).card ≤
        (if d = 15 then 4 else 3) ∧
      ((Finset.range M).filter (fun k =>
          ((signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail).length +
              Q.toWord.length ≤
            pre.length + k * block.length ∧
          pre.length + k * block.length + (List.replicate d phaseRoot.toWord).flatten.length ≤
            (signedOcc mask q).1.length)).card ≤ (if d = 15 then 4 else 3) ∧
      N - 4 ≤ ((Finset.range M).filter (fun k =>
          (signedOcc mask p).1.length + (signedOcc mask p).2.1.length ≤ pre.length + k *
              block.length ∧
          pre.length + k * block.length + (List.replicate d phaseRoot.toWord).flatten.length ≤
            (signedOcc mask q).1.length)).card := by
  classical
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  let retainedSourceHead := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft
  let retainedSourceTail := lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2
  let retainedOutputHead := (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft
  let retainedOutputTail := capRight ++ (signedOcc mask j).2.1 ++ (signedOcc mask j).2.2
  let retained := leftTail ++ Q.toWord ++ rightHead
  let G := capLeft ++ retained ++ capRight
  let fullNewLeft := retainedOutputHead ++ leftTail
  let fullNewRight := rightHead ++ retainedOutputTail
  have hFullSourceLeft : L.toWord = retainedSourceHead ++ leftTail := by
    simpa only [retainedSourceHead, List.append_assoc] using hLeftCut
  have hFullSourceRight : R.toWord = rightHead ++ retainedSourceTail := by
    simpa only [retainedSourceTail, List.append_assoc] using hRightCut
  have hFullRetained : retained = leftTail ++ Q.toWord ++ rightHead := rfl
  have hCoherentSource : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail := by
    simpa only [hFullSourceLeft, hFullSourceRight, retained, List.append_assoc] using hSource
  have hCoherentGap : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++
      capLeft ++ retained ++ capRight := by
    simpa only [retained, List.append_assoc] using hFinalGap
  have hGap : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ G := by
    simpa only [G, List.append_assoc] using hCoherentGap
  have hWordI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hRun.signed.side mask
      i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hRun.signed.side mask
      j).maximal).2.1
  obtain ⟨I, hPeriodI⟩ := (hRun.signed.side mask i).fractional
  obtain ⟨J, hPeriodJ⟩ := (hRun.signed.side mask j).fractional
  have hActualSpanWord : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++
      G ++ (signedOcc mask j).2.1 ++ (signedOcc mask j).2.2 := by
    simpa only [hGap, List.append_assoc] using hWordJ
  have hCoherentOutput : (words mask).toWord = retainedOutputHead ++ retained ++
      retainedOutputTail := by
    simpa only [G, retainedOutputHead, retainedOutputTail, List.append_assoc] using hActualSpanWord
  have hCoherentLeftOutput : (words (mask.filter (fun k => k ≤ i))).toWord =
      retainedOutputHead ++ retained ++ retainedSourceTail := by
    simpa only [retainedOutputHead, retained, hFullSourceRight, List.append_assoc] using hLeftOnly
  have hCoherentRightOutput : (words (mask.filter (fun k => j ≤ k))).toWord =
      retainedSourceHead ++ retained ++ retainedOutputTail := by
    simpa only [retainedOutputTail, retained, hFullSourceLeft, List.append_assoc] using hRightOnly
  have hFullWord : (words mask).toWord = fullNewLeft ++ Q.toWord ++ fullNewRight := by
    simpa only [fullNewLeft, fullNewRight, retained, List.append_assoc] using hCoherentOutput
  have hSourceWholeRight : R.toWord.length < (familyOcc ∅ i).2.2.length := by
    have hOldWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      ((hRun.family.stage ∅).maximal i (by simp))).2.1
    rw [hRun.family.source] at hOldWord
    have hLength := congrArg List.length (hOldWord.symm.trans hSource)
    simp only [List.length_append] at hLength
    omega
  have hRightFoldedOwner := rank_right_selected_phase_owner (hRun := hRun)
    hm hn hbound hr hprev B hB hSourceSmall mask i j hNoInterior hFinalBound hJChoice
    R.toWord inputTailB retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail
    retained lostRight capRight hInputRight hCoherentSource hCoherentOutput hCoherentRightOutput
    rfl rfl hCapRight hSourceWholeRight hj hEligibleI hEligibleJ a ha hcyclic hnot N hN
    outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior hi hOriginalBrackets.1
        hOriginalBrackets.2
  have hRightMarkerBudget := rank_right_prepared_owner_selected_marker_budget (hRun := hRun)
    hm hn hbound hr hprev B hB hSourceSmall mask i j hNoInterior hFinalBound hJChoice
    R.toWord (L.toWord ++ Q.toWord) inputTailB retainedSourceHead retainedSourceTail
        retainedOutputHead retainedOutputTail
    retained lostRight capRight hSource hInputRight hCoherentSource hCoherentOutput
        hCoherentRightOutput
    rfl rfl hCapRight hSourceWholeRight outsideOriginalLeft.length hOriginalBrackets.1
  have hFirstTwo : (words mask).toWord = outsideOriginalLeft ++
      (List.replicate 2 a.toWord).flatten ++
        ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight) := by
    rw [hOriginalWord]
    conv_lhs => rw [show N = 2 + (N - 2) by omega,
      List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hLastTwo : (words mask).toWord =
      (outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten) ++
        (List.replicate 2 a.toWord).flatten ++ outsideOriginalRight := by
    rw [hOriginalWord]
    conv_lhs => rw [show N = (N - 2) + 2 by omega,
      List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  obtain ⟨localPre, hLocalPre⟩ := List.prefix_of_prefix_length_le
    (show (signedOcc mask i).1 <+: (words mask).toWord from
      ⟨(signedOcc mask i).2.1 ++ (signedOcc mask i).2.2,
        by simpa only [List.append_assoc] using hWordI.symm⟩)
    (show outsideOriginalLeft <+: (words mask).toWord from
      ⟨(List.replicate N a.toWord).flatten ++ outsideOriginalRight,
        by simpa only [List.append_assoc] using hOriginalWord.symm⟩)
    hOriginalBrackets.1
  have hRightLength : (signedOcc mask j).2.2.length ≤ outsideOriginalRight.length := by
    have hWordLength := congrArg List.length (hWordJ.symm.trans hOriginalWord)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hWordLength
    omega
  obtain ⟨localPost, hLocalPost⟩ := List.suffix_of_suffix_length_le
    (show (signedOcc mask j).2.2 <:+ (words mask).toWord from
      ⟨(signedOcc mask j).1 ++ (signedOcc mask j).2.1, hWordJ.symm⟩)
    (show outsideOriginalRight <:+ (words mask).toWord from
      ⟨outsideOriginalLeft ++ (List.replicate N a.toWord).flatten, hOriginalWord.symm⟩)
    hRightLength
  have hLiteralPowerCut : (signedOcc mask i).2.1 ++ G ++ (signedOcc mask j).2.1 =
      localPre ++ (List.replicate N a.toWord).flatten ++ localPost := by
    apply List.append_cancel_left (as := (signedOcc mask i).1)
    apply List.append_cancel_right (bs := (signedOcc mask j).2.2)
    simpa only [← hLocalPre, ← hLocalPost, List.append_assoc] using
      hActualSpanWord.symm.trans hOriginalWord
  have hActualRightContext : (signedOcc mask i).2.2 =
      G ++ (signedOcc mask j).2.1 ++ (signedOcc mask j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc mask i).1 ++ (signedOcc mask i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  obtain ⟨phaseRoot, phaseBlock, phaseH, phasePre, phasePost, phaseCount,
      hPhaseRoot, hPhaseRootRotation, hPhaseRotation, hPhaseBlock, hPhaseWord,
      hPhaseStartLocal, hPhaseEndLocal, hPhaseCount,
      goodU, goodV, longMarker, markerTail, markerCopies, endRoot,
      hGoodUV, hGoodVU, hGoodPrefix, hGoodSuffix, hLongMarkerWord,
      hLongMarkerFraction, hLongMarkerLength, hEndRoot, hEndRootLength,
      hEndRootSuffix, hGoodExclusions,
      leftLoss, rightLoss, hPhaseBudget, hPhaseInside⟩ :=
    exists_good_periodic_marker_phase_with_endpoint_losses_and_fractional_prefix
      m n hm hn hbound (r + 1) (by omega) hCore (words mask)
      (signedOcc mask i).1 (signedOcc mask i).2.1 G
      (signedOcc mask j).2.1 (signedOcc mask j).2.2
      (hRun.family.stage mask).canonical
      (by simpa only [List.append_assoc] using hActualSpanWord)
      (by simpa only [hActualRightContext, List.append_assoc] using (hRun.signed.side mask
          i).maximal)
      (by simpa only [hGap, List.append_assoc] using (hRun.signed.side mask j).maximal)
      ⟨signedRoots mask i, I, (hRun.signed.side mask i).relator, hPeriodI,
        (Nat.mul_le_mul_right _ (show 16 ≤ 78 by omega)).trans
          (by simpa only [(hRun.signed.side mask i).period_length] using hEligibleI)⟩
      ⟨signedRoots mask j, J, (hRun.signed.side mask j).relator, hPeriodJ,
        (Nat.mul_le_mul_right _ (show 16 ≤ 78 by omega)).trans
          (by simpa only [(hRun.signed.side mask j).period_length] using hEligibleJ)⟩
      a markerRoot ha hcyclic hnot hMarkerRoot d hd
      hCyclicMarker N hN localPre localPost hLiteralPowerCut
  have hLocalPreLength := congrArg List.length hLocalPre
  have hPhaseStart : outsideOriginalLeft.length ≤ phasePre.length := by
    simp only [List.length_append] at hLocalPreLength hPhaseStartLocal
    omega
  have hPhaseEnd : phasePre.length + phaseCount * phaseBlock.length ≤
      outsideOriginalLeft.length + N * a.toWord.length := by
    simp only [List.length_append] at hLocalPreLength hPhaseEndLocal
    omega
  have hInitialMarkerLower : N - 4 ≤ ((Finset.range phaseCount).filter (fun k =>
      ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤
        phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate d phaseRoot.toWord).flatten.length ≤
        ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length)).card :=
    range_filter_card_lower_bound_of_endpoint_losses N phaseCount 4 leftLoss rightLoss _
      hPhaseBudget hPhaseInside
  have hGlobalPhase : (words mask).toWord = outsideOriginalLeft ++ goodU ++
      (List.replicate phaseCount phaseBlock).flatten ++ goodV ++ outsideOriginalRight := by
    calc
      (words mask).toWord = ((signedOcc mask i).1 ++ localPre) ++ goodU ++
          (List.replicate phaseCount phaseBlock).flatten ++ goodV ++
            (localPost ++ (signedOcc mask j).2.2) := by
        simpa only [hGoodPrefix, hGoodSuffix, List.append_assoc] using hPhaseWord
      _ = _ := by rw [hLocalPre, hLocalPost]
  exact phase_endpoints_of_aligned_prefix hCore hFullSourceLeft hFullSourceRight hFullRetained
    hCoherentSource hCoherentGap hWordJ J hCoherentOutput hCoherentLeftOutput hFullWord
    hRightFoldedOwner hRightMarkerBudget hFirstTwo hLastTwo localPre phaseRoot phaseBlock
    phaseH phasePre phasePost phaseCount hPhaseRoot hPhaseRootRotation hPhaseRotation
    hPhaseBlock hPhaseWord hPhaseCount goodU goodV longMarker markerTail markerCopies endRoot
    hGoodUV hGoodVU hGoodPrefix hLongMarkerWord hLongMarkerFraction hLongMarkerLength
    hEndRootLength hEndRootSuffix hGoodExclusions leftLoss rightLoss hPhaseBudget hPhaseInside
    hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower hGlobalPhase
where
  lower_bound_on_phase_slots_between_endpoints
      (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
      (hFirstTwo : (words mask).toWord =
        outsideOriginalLeft ++ (List.replicate 2 a.toWord).flatten ++
          ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight))
      (hLastTwo : (words mask).toWord =
        outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
        a.toWord).flatten ++
          outsideOriginalRight)
      (localPre : List (Fin m × Bool)) (phaseRoot : FreeGroup (Fin m))
      (phaseBlock : List (Fin m × Bool))
      (phasePre : List (Fin m × Bool)) (phaseCount : ℕ) (goodU : List (Fin m × Bool))
      (goodV : List (Fin m × Bool))
      (_ : List (Fin m × Bool)) (_ : FreeGroup (Fin m)) (_ : ℕ) (_ : ℕ)
      (_ : ((signedOcc mask i).1 ++ localPre).length = outsideOriginalLeft.length)
      (_ : (outsideOriginalLeft ++ goodU ++ (List.replicate phaseCount phaseBlock).flatten ++
        goodV).length =
        outsideOriginalLeft.length + N * a.toWord.length)
      (hFixedPhaseLower : ∀ (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool)),
        (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight →
          cutLeft.length ≤ outsideOriginalLeft.length →
            outsideOriginalLeft.length + N * a.toWord.length ≤ (cutLeft ++ bodyLeft ++ central
        ++ bodyRight).length →
              (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J
        b.toWord).flatten) →
                (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J
        b.toWord).flatten) →
                  N - 4 ≤
                    {k ∈ Finset.range phaseCount |
                        (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
                          phasePre.length + k * phaseBlock.length + (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                            (cutLeft ++ bodyLeft ++ central).length}.card)
      (_ : Fin Ns) (p : Fin Ns) (q : Fin Ns)
      (hPStart : (signedOcc mask p).1.length ≤ outsideOriginalLeft.length)
      (hQEnd : outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask q).1.length +
        (signedOcc mask q).2.1.length) :
      N - 4 ≤
        {k ∈ Finset.range phaseCount |
            (signedOcc mask p).1.length + (signedOcc mask p).2.1.length ≤ phasePre.length + k *
        phaseBlock.length ∧
              phasePre.length + k * phaseBlock.length + (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                (signedOcc mask q).1.length}.card := by
    classical
    obtain ⟨pCopies, hPPeriod⟩ := (hRun.signed.side mask p).fractional
    obtain ⟨qCopies, hQPeriod⟩ := (hRun.signed.side mask q).fractional
    have hPWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side mask p).maximal).2.1
    have hQWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side mask q).maximal).2.1
    have hPEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots mask p) ha hcyclic hnot
      (hRun.signed.side mask p).relator 2 pCopies (words mask) outsideOriginalLeft
      (List.replicate 2 a.toWord).flatten
      ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)
      (signedOcc mask p).1 (signedOcc mask p).2.1 (signedOcc mask p).2.2
      hFirstTwo hPWord (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
          hPPeriod hPStart
    have hQStart := rank_fractional_occurrence_starts_after_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots mask q) ha hcyclic hnot
      (hRun.signed.side mask q).relator 2 qCopies (words mask)
      (outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten)
      (List.replicate 2 a.toWord).flatten outsideOriginalRight
      (signedOcc mask q).1 (signedOcc mask q).2.1 (signedOcc mask q).2.2
      hLastTwo hQWord (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
          hQPeriod
      (by
        have hSplit : (N - 2) * a.toWord.length + 2 * a.toWord.length = N * a.toWord.length := by
          rw [← Nat.add_mul, show N - 2 + 2 = N by omega]
        simp only [List.length_append, PowerRemainder.length_flatten_replicate]
        omega)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hPEnd hQStart
    have hDisjoint : (signedOcc mask p).1.length + (signedOcc mask p).2.1.length ≤
        (signedOcc mask q).1.length := by
      have hMul := Nat.mul_le_mul_right a.toWord.length (show 2 ≤ N - 2 by omega)
      omega
    obtain ⟨gap, hGapWord⟩ := List.prefix_of_prefix_length_le
      (show (signedOcc mask p).1 ++ (signedOcc mask p).2.1 <+: (words mask).toWord from
        ⟨(signedOcc mask p).2.2, hPWord.symm⟩)
      (show (signedOcc mask q).1 <+: (words mask).toWord from
        ⟨(signedOcc mask q).2.1 ++ (signedOcc mask q).2.2,
          by simpa only [List.append_assoc] using hQWord.symm⟩)
      (by simpa only [List.length_append] using hDisjoint)
    have hGapCut : (signedOcc mask q).1 = (signedOcc mask p).1 ++ (signedOcc mask p).2.1 ++
        gap := by
      simpa only [List.append_assoc] using hGapWord.symm
    have hNewWord : (words mask).toWord = (signedOcc mask p).1 ++ (signedOcc mask p).2.1 ++
        gap ++ (signedOcc mask q).2.1 ++ (signedOcc mask q).2.2 := by
      simpa only [hGapCut, List.append_assoc] using hQWord
    have hLower := hFixedPhaseLower
      (signedOcc mask p).1 (signedOcc mask p).2.1 gap (signedOcc mask q).2.1 (signedOcc mask
          q).2.2
      hNewWord hPStart
      (by simpa only [hGapCut, List.length_append, Nat.add_assoc] using hQEnd)
      ⟨signedRoots mask p, pCopies, (hRun.signed.side mask p).relator, hPPeriod⟩
      ⟨signedRoots mask q, qCopies, (hRun.signed.side mask q).relator, hQPeriod⟩
    have hGapLength := congrArg List.length hGapCut
    simp only [List.length_append, Nat.add_assoc] at hLower hGapLength
    rw [← hGapLength] at hLower
    simpa only [Nat.add_assoc] using hLower
  phase_endpoints_of_left_owner
      (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles) :
      let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
        ++ lostLeft
      let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
        (familyOcc ∅ j).2.2
      let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
        i).2.1 ++ capLeft
      let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
        (signedOcc mask j).2.2
      let retained : List (Fin m × Bool) := leftTail ++ Q.toWord ++ rightHead
      let G : List (Fin m × Bool) := capLeft ++ retained ++ capRight
      let fullNewLeft : List (Fin m × Bool) := retainedOutputHead ++ leftTail
      let fullNewRight : List (Fin m × Bool) := rightHead ++ retainedOutputTail
      ∀ (_ : L.toWord = retainedSourceHead ++ leftTail),
      ∀ (_ : R.toWord = rightHead ++ retainedSourceTail),
      ∀ (_ : retained = leftTail ++ Q.toWord ++ rightHead),
      ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
      ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
        retained ++ capRight),
      ∀ (_ : (words mask).toWord = (signedOcc mask j).1 ++ (signedOcc mask j).2.1 ++ (signedOcc
        mask j).2.2),
      ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
      ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
        retainedSourceTail),
      ∀ (_ : (words mask).toWord = fullNewLeft ++ Q.toWord ++ fullNewRight),
      ∀ (_ : ∀ (rightHead F : List (Fin m × Bool)),
        R.toWord = rightHead ++ retainedSourceTail →
          retained = F ++ rightHead →
            F ≠ [] →
              ∀ (markRootR : FreeGroup (Fin m)),
                markRootR ^ n ∈ relators n (r + 1) →
                  ∀ (dR : ℕ),
                    dR = 15 ∨ dR = 30 →
                      ∀ (blockR gapR preR postR cropBeforeR cropAfterR : List (Fin m × Bool)),
                        blockR ~r a.toWord →
                          blockR = (List.replicate dR markRootR.toWord).flatten ++ gapR →
                            ∀ (countR : ℕ),
                              countR = N - 1 →
                                (words mask).toWord = preR ++ (List.replicate countR
        blockR).flatten ++ postR →
                                  outsideOriginalLeft.length ≤ preR.length →
                                    preR.length + countR * blockR.length ≤
        outsideOriginalLeft.length + N * a.toWord.length →
                                      (List.replicate N a.toWord).flatten =
                                          cropBeforeR ++ (List.replicate countR blockR).flatten
        ++ cropAfterR →
                                        (List.replicate 2 blockR).flatten ++ (List.replicate dR
        markRootR.toWord).flatten <:+:
                                            rightHead ++ capRight →
                                          ∃ owner,
                                            i < owner ∧
                                              owner ≤ j ∧
                                                (familyOcc ∅ owner).2.1.length + (familyOcc ∅
        owner).2.2.length ≤
                                                    R.toWord.length ∧
                                                  (∀ (k : Fin Ns),
                                                      (familyOcc ∅ k).2.1.length + (familyOcc ∅
        k).2.2.length ≤
                                                          R.toWord.length →
                                                        owner ≤ k) ∧
                                                    78 * (signedRoots mask owner).toWord.length
        ≤
                                                        (signedOcc mask owner).2.1.length ∧
                                                      outsideOriginalLeft.length + N *
        a.toWord.length ≤
                                                        (signedOcc mask owner).1.length +
        (signedOcc mask owner).2.1.length),
      ∀ (_ : ∀ owner ≤ j,
        (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ R.toWord.length →
          (∀ (k : Fin Ns), (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤
        R.toWord.length → owner ≤ k) →
            ∀ (rightHead F : List (Fin m × Bool)),
              R.toWord = rightHead ++ retainedSourceTail →
                retained = F ++ rightHead →
                  ∀ (period markRoot : FreeGroup (Fin m)),
                    IsPrimitive period →
                      IsCyclicallyCanonical n r period →
                        period ^ n ∉ ⋃ q, ⋃ (_ : q ≤ r + 1), relators n q →
                          markRoot ^ n ∈ relators n (r + 1) →
                            ∀ (d : ℕ),
                              d = 15 ∨ d = 30 →
                                ∀ (block gap pre post : List (Fin m × Bool)),
                                  block ~r period.toWord →
                                    block = (List.replicate d markRoot.toWord).flatten ++ gap →
                                      ∀ (M : ℕ),
                                        1 ≤ M →
                                          (words mask).toWord = pre ++ (List.replicate M
        block).flatten ++ post →
                                            outsideOriginalLeft.length ≤ pre.length →
                                              (if d = 15 then 4 else 3) + 2 ≤
                                                  {k ∈ Finset.range M |
                                                      (signedOcc mask i).1.length + (signedOcc
        mask i).2.1.length ≤
                                                          pre.length + k * block.length ∧
                                                        pre.length + k * block.length +
                                                            (List.replicate d
        markRoot.toWord).flatten.length ≤
                                                          (signedOcc mask owner).1.length}.card
        →
                                                {k ∈ Finset.range M |
                                                      (words mask).toWord.length - (rightHead ++
        retainedOutputTail).length ≤
                                                          pre.length + k * block.length ∧
                                                        pre.length + k * block.length +
                                                            (List.replicate d
        markRoot.toWord).flatten.length ≤
                                                          (signedOcc mask owner).1.length}.card
        ≤
                                                  if d = 15 then 4 else 3),
      ∀ (_ : (words mask).toWord =
        outsideOriginalLeft ++ (List.replicate 2 a.toWord).flatten ++
          ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)),
      ∀ (_ : (words mask).toWord =
        outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
        a.toWord).flatten ++
          outsideOriginalRight),
      ∀ (localPre : List (Fin m × Bool)),
      ∀ (phaseRoot : FreeGroup (Fin m)),
      ∀ (phaseBlock : List (Fin m × Bool)),
      ∀ (phaseH : List (Fin m × Bool)),
      ∀ (phasePre : List (Fin m × Bool)),
      ∀ (phasePost : List (Fin m × Bool)),
      ∀ (phaseCount : ℕ),
      ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
      ∀ (_ : phaseRoot.toWord ~r markerRoot.toWord),
      ∀ (_ : phaseBlock ~r a.toWord),
      ∀ (_ : phaseBlock = (List.replicate d phaseRoot.toWord).flatten ++ phaseH),
      ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
        phasePost),
      ∀ (_ : phaseCount = N - 1),
      ∀ (goodU : List (Fin m × Bool)),
      ∀ (goodV : List (Fin m × Bool)),
      ∀ (longMarker : List (Fin m × Bool)),
      ∀ (_ : FreeGroup (Fin m)),
      ∀ (_ : a.toWord = goodU ++ goodV),
      ∀ (_ : d * phaseRoot.toWord.length ≤ longMarker.length),
      ∀ (leftLoss : ℕ),
      ∀ (rightLoss : ℕ),
      ∀ (_ : ∀ (k : ℕ),
        leftLoss ≤ k →
          k + rightLoss < phaseCount →
            ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
        phaseBlock.length ∧
              phasePre.length + k * phaseBlock.length + (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length),
      ∀ (_ : ((signedOcc mask i).1 ++ localPre).length = outsideOriginalLeft.length),
      ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
      ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
        a.toWord.length),
      ∀ (_ : N - 4 ≤
        {k ∈ Finset.range phaseCount |
            ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
        phaseBlock.length ∧
              phasePre.length + k * phaseBlock.length + (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length}.card),
      ∀ (_ : phasePre.length = (outsideOriginalLeft ++ goodU).length),
      ∀ (_ : (List.replicate d phaseRoot.toWord).flatten <+: longMarker),
      ∀ (_ : (outsideOriginalLeft ++ goodU ++ (List.replicate phaseCount phaseBlock).flatten ++
        goodV).length =
        outsideOriginalLeft.length + N * a.toWord.length),
      ∀ (_ : ∀ (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool)),
        (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight →
          cutLeft.length ≤ outsideOriginalLeft.length →
            outsideOriginalLeft.length + N * a.toWord.length ≤ (cutLeft ++ bodyLeft ++ central
        ++ bodyRight).length →
              (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J
        b.toWord).flatten) →
                (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J
        b.toWord).flatten) →
                  N - 4 ≤
                    {k ∈ Finset.range phaseCount |
                        (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
                          phasePre.length + k * phaseBlock.length + (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                            (cutLeft ++ bodyLeft ++ central).length}.card),
      let phasePeriod : FreeGroup (Fin m) := FreeGroup.mk phaseBlock
      ∀ (_ : phasePeriod.toWord = phaseBlock),
      ∀ (_ : IsPrimitive phasePeriod),
      ∀ (_ : IsCyclicallyCanonical n r phasePeriod),
      ∀ (_ : phasePeriod ^ n ∉ ⋃ k, ⋃ (_ : k ≤ r + 1), relators n k),
      ∀ (_ : (List.replicate N a.toWord).flatten = goodU ++ (List.replicate phaseCount
        phaseBlock).flatten ++ goodV),
      ∀ (_ : ¬∃ L' u R',
          L' ≠ [] ∧
            R' ≠ [] ∧
              IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate phaseCount
        phasePeriod.toWord).flatten) L' u
                  R' ∧
                ∃ d J,
                  d ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J d.toWord).flatten ∧ 78 *
        d.toWord.length ≤ u.length),
      ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount
        phasePeriod.toWord).flatten ++ phasePost),
      ∀ (_ : 9 ≤ phaseCount),
      ∀ (_ : (signedOcc mask i).1.length ≤ phasePre.length),
      ∃ phaseRoot block gap pre post M cropBefore cropAfter p q,
        phaseRoot ^ n ∈ relators n (r + 1) ∧
          phaseRoot.toWord ~r markerRoot.toWord ∧
            block ~r a.toWord ∧
              block = (List.replicate d phaseRoot.toWord).flatten ++ gap ∧
                (words mask).toWord = pre ++ (List.replicate M block).flatten ++ post ∧
                  M = N - 1 ∧
                    (List.replicate N a.toWord).flatten = cropBefore ++ (List.replicate M
        block).flatten ++ cropAfter ∧
                      outsideOriginalLeft.length ≤ pre.length ∧
                        pre.length ≤ outsideOriginalLeft.length + a.toWord.length ∧
                          pre.length + M * block.length ≤ outsideOriginalLeft.length + N *
        a.toWord.length ∧
                            i ≤ p ∧
                              p < j ∧
                                i < q ∧
                                  q ≤ j ∧
                                    (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤
        L.toWord.length ∧
                                      (familyOcc ∅ q).2.1.length + (familyOcc ∅ q).2.2.length ≤
        R.toWord.length ∧
                                        ({k ∈ Finset.range M |
                                                    (signedOcc mask i).1.length + (signedOcc
        mask i).2.1.length ≤
                                                        pre.length + k * block.length ∧
                                                      pre.length + k * block.length +
                                                          (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                        ((signedOcc mask i).1 ++ (signedOcc mask
        i).2.1 ++ capLeft ++
                                                            leftTail).length}.card ≤
                                                2 ∧
                                              p = i ∨
                                            ∀ (k : Fin Ns),
                                              (familyOcc ∅ k).1.length + (familyOcc ∅
        k).2.1.length ≤ L.toWord.length →
                                                k ≤ p) ∧
                                          ({k ∈ Finset.range M |
                                                      ((signedOcc mask i).1 ++ (signedOcc mask
        i).2.1 ++ capLeft ++
                                                                leftTail).length +
                                                            Q.toWord.length ≤
                                                          pre.length + k * block.length ∧
                                                        pre.length + k * block.length +
                                                            (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                          (signedOcc mask j).1.length}.card ≤
                                                  2 ∧
                                                q = j ∨
                                              ∀ (k : Fin Ns),
                                                (familyOcc ∅ k).2.1.length + (familyOcc ∅
        k).2.2.length ≤ R.toWord.length →
                                                  q ≤ k) ∧
                                            78 * (signedRoots mask p).toWord.length ≤ (signedOcc
        mask p).2.1.length ∧
                                              78 * (signedRoots mask q).toWord.length ≤
        (signedOcc mask q).2.1.length ∧
                                                (signedOcc mask p).1.length ≤
        outsideOriginalLeft.length ∧
                                                  outsideOriginalLeft.length + N *
        a.toWord.length ≤
                                                      (signedOcc mask q).1.length + (signedOcc
        mask q).2.1.length ∧
                                                    ({k ∈ Finset.range M |
                                                            (signedOcc mask p).1.length +
        (signedOcc mask p).2.1.length ≤
                                                                pre.length + k * block.length ∧
                                                              pre.length + k * block.length +
                                                                  (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                                ((signedOcc mask i).1 ++
        (signedOcc mask i).2.1 ++ capLeft ++
                                                                    leftTail).length}.card ≤
                                                        if d = 15 then 4 else 3) ∧
                                                      ({k ∈ Finset.range M |
                                                              ((signedOcc mask i).1 ++
        (signedOcc mask i).2.1 ++ capLeft ++
                                                                        leftTail).length +
                                                                    Q.toWord.length ≤
                                                                  pre.length + k * block.length
        ∧
                                                                pre.length + k * block.length +
                                                                    (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                                  (signedOcc mask
        q).1.length}.card ≤
                                                          if d = 15 then 4 else 3) ∧
                                                        N - 4 ≤
                                                          {k ∈ Finset.range M |
                                                              (signedOcc mask p).1.length +
        (signedOcc mask p).2.1.length ≤
                                                                  pre.length + k * block.length
        ∧
                                                                pre.length + k * block.length +
                                                                    (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                                  (signedOcc mask
        q).1.length}.card := by
    classical
    intro retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail retained G
      fullNewLeft fullNewRight hFullSourceLeft hFullSourceRight hFullRetained hCoherentSource
      hCoherentGap hWordJ hCoherentOutput hCoherentLeftOutput hFullWord hRightFoldedOwner
      hRightMarkerBudget hFirstTwo hLastTwo localPre phaseRoot phaseBlock phaseH phasePre
      phasePost phaseCount hPhaseRoot hPhaseRootRotation hPhaseRotation hPhaseBlock hPhaseWord
      hPhaseCount goodU goodV longMarker endRoot hGoodUV hLongMarkerLength leftLoss rightLoss
      hPhaseInside hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower hPhasePrefixLength
      hShortMarkerPrefix hCropEnd hFixedPhaseLower phasePeriod hPhasePeriodWord
      hPhasePeriodPrimitive hPhasePeriodCanonical hPhasePeriodAbsent hOriginalPhaseCrop
      hPhaseSmall hPhaseFoldWord hFoldCount hLeftOrigin
    obtain ⟨ownerLeft, hIOwnerLeft, hOwnerLeftJ, hWholeLeft, hLeftAlternative,
        hOwnerLeftLong, hOwnerLeftFold, hLeftBudgetRaw⟩ :=
      rank_left_selected_phase_owner_with_budget (hRun := hRun)
        hm hn hbound hr hprev A hA mask i j hi hIChoice hNoInterior
        (by simpa only [(hRun.signed.side mask i).period_length] using hEligibleI)
        hFinalBound retainedSourceHead retainedOutputHead retained retainedSourceTail
            retainedOutputTail
        L.toWord inputTailA lostLeft capLeft leftTail (Q.toWord ++ rightHead)
        hCoherentSource hCoherentLeftOutput hCoherentOutput rfl rfl hFullSourceLeft
        (by simpa only [List.append_assoc] using hFullRetained) hFullLeftAfterCut
        (by simpa only [List.append_assoc] using hInputLeft) hJAfterL
        phasePeriod phaseRoot hPhasePeriodPrimitive hPhasePeriodCanonical hPhasePeriodAbsent
            hPhaseRoot
        d hd phaseH phasePre phasePost
        (by simpa only [hPhasePeriodWord] using hPhaseBlock) (hCapLeft phaseRoot hPhaseRoot)
        phaseCount hFoldCount hPhaseFoldWord hPhaseSmall hLeftOrigin
        phasePre phasePost phaseCount (outsideOriginalLeft.length + N * a.toWord.length)
        hPhaseFoldWord (by simpa only [hPhasePeriodWord] using hPhaseEnd) hOriginalBrackets.2
    have hGoodULength := (show goodU <+: a.toWord from ⟨goodV, hGoodUV.symm⟩).length_le
    have hOwnerLeftApprox : (signedOcc mask ownerLeft).1.length ≤
        outsideOriginalLeft.length + a.toWord.length := by
      simp only [List.length_append] at hPhasePrefixLength
      omega
    have hOriginalLeft := rank_signed_endpoints_bracket_original_foreign_power (hRun := hRun)
      hm hn hbound hr hprev mask a ha hcyclic hnot N (by omega)
      outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior ownerLeft j hOwnerLeftLong
      (by simpa only [(hRun.signed.side mask j).period_length] using hEligibleJ)
      hOwnerLeftApprox
      (by have hMul := Nat.mul_le_mul_right a.toWord.length (show 3 ≤ N by omega); omega)
    have hNewPhaseLower (p q : Fin Ns)
        (hPStart : (signedOcc mask p).1.length ≤ outsideOriginalLeft.length)
        (hQEnd : outsideOriginalLeft.length + N * a.toWord.length ≤
          (signedOcc mask q).1.length + (signedOcc mask q).2.1.length) :
        N - 4 ≤ ((Finset.range phaseCount).filter (fun k =>
          (signedOcc mask p).1.length + (signedOcc mask p).2.1.length ≤
            phasePre.length + k * phaseBlock.length ∧
          phasePre.length + k * phaseBlock.length + (List.replicate d
              phaseRoot.toWord).flatten.length ≤
            (signedOcc mask q).1.length)).card := by
      exact lower_bound_on_phase_slots_between_endpoints hCore hFirstTwo hLastTwo localPre
        phaseRoot phaseBlock phasePre phaseCount goodU goodV longMarker endRoot leftLoss
        rightLoss hLocalPreLength hCropEnd hFixedPhaseLower ownerLeft p q hPStart hQEnd
    let oldRightSlots := (Finset.range phaseCount).filter (fun k =>
      fullNewLeft.length + Q.toWord.length ≤ phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate d phaseRoot.toWord).flatten.length ≤
        (signedOcc mask j).1.length)
    have hRightSourceJWhole : (familyOcc ∅ j).2.1.length + (familyOcc ∅ j).2.2.length ≤
        R.toWord.length := by
      have hLength := congrArg List.length hFullSourceRight
      simp only [retainedSourceTail, List.length_append] at hLength
      omega
    have hRightSelected : ∃ q : Fin Ns, i < q ∧ q ≤ j ∧
        (familyOcc ∅ q).2.1.length + (familyOcc ∅ q).2.2.length ≤ R.toWord.length ∧
        ((oldRightSlots.card ≤ 2 ∧ q = j) ∨ ∀ k : Fin Ns,
          (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ R.toWord.length → q ≤ k) ∧
        78 * (signedRoots mask q).toWord.length ≤ (signedOcc mask q).2.1.length ∧
        outsideOriginalLeft.length + N * a.toWord.length ≤
          (signedOcc mask q).1.length + (signedOcc mask q).2.1.length := by
      by_cases hFew : oldRightSlots.card ≤ 2
      · exact ⟨j, hij, le_rfl, hRightSourceJWhole, Or.inl ⟨hFew, rfl⟩,
          by simpa only [(hRun.signed.side mask j).period_length] using hEligibleJ,
          hOriginalBrackets.2⟩
      have hRightCut : (signedOcc mask j).1 = fullNewLeft ++ Q.toWord ++ (rightHead ++ capRight) :=
          by
        simpa only [fullNewLeft, retainedOutputHead, hFullRetained, List.append_assoc] using
            hCoherentGap
      have hRightWord : (words mask).toWord = (fullNewLeft ++ Q.toWord) ++ (rightHead ++ capRight)
          ++
          ((signedOcc mask j).2.1 ++ (signedOcc mask j).2.2) := by
        simpa only [hRightCut, List.append_assoc] using hWordJ
      have hSpan : (List.replicate 2 phaseBlock).flatten ++
          (List.replicate d phaseRoot.toWord).flatten <:+: rightHead ++ capRight := by
        by_contra hNo
        have hBound := periodic_marker_count_le_of_forbidden_span phaseBlock
          (List.replicate d phaseRoot.toWord).flatten phaseH (words mask).toWord phasePre phasePost
          (fullNewLeft ++ Q.toWord) (rightHead ++ capRight)
          ((signedOcc mask j).2.1 ++ (signedOcc mask j).2.2) hPhaseBlock phaseCount 2
          hPhaseWord hRightWord hNo
        apply hFew
        simpa only [oldRightSlots, hRightCut, List.length_append, Nat.add_assoc] using hBound
      obtain ⟨q, hiq, hqj, hWhole, hFirst, hLong, hEnd⟩ :=
        hRightFoldedOwner rightHead (leftTail ++ Q.toWord) hFullSourceRight
          (by simpa only [List.append_assoc] using hFullRetained) hFullRightAfterCut
          phaseRoot hPhaseRoot d hd phaseBlock phaseH phasePre phasePost goodU goodV
          hPhaseRotation hPhaseBlock phaseCount hPhaseCount hPhaseWord hPhaseStart hPhaseEnd
          hOriginalPhaseCrop hSpan
      exact ⟨q, hiq, hqj, hWhole, Or.inr hFirst, hLong, hEnd⟩
    obtain ⟨ownerRight, hIOwnerRight, hOwnerRightJ, hWholeRight, hRightAlternative,
        hOwnerRightLong, hOwnerRightEnd⟩ := hRightSelected
    have hLeftBudget : ((Finset.range phaseCount).filter (fun k =>
        (signedOcc mask ownerLeft).1.length + (signedOcc mask ownerLeft).2.1.length ≤
          phasePre.length + k * phaseBlock.length ∧
        phasePre.length + k * phaseBlock.length + (List.replicate d
            phaseRoot.toWord).flatten.length ≤
          fullNewLeft.length)).card ≤ (if d = 15 then 4 else 3) := by
      simpa only [hPhasePeriodWord, fullNewLeft] using hLeftBudgetRaw
    have hRightBudget : ((Finset.range phaseCount).filter (fun k =>
        fullNewLeft.length + Q.toWord.length ≤ phasePre.length + k * phaseBlock.length ∧
        phasePre.length + k * phaseBlock.length + (List.replicate d
            phaseRoot.toWord).flatten.length ≤
          (signedOcc mask ownerRight).1.length)).card ≤ (if d = 15 then 4 else 3) := by
      rcases hRightAlternative with hFallback | hFirst
      · obtain ⟨hFew, hSame⟩ := hFallback
        subst ownerRight
        exact hFew.trans (by rcases hd with rfl | rfl <;> norm_num)
      have hLower := hNewPhaseLower i ownerRight hOriginalBrackets.1 hOwnerRightEnd
      have hEnough : (if d = 15 then 4 else 3) + 2 ≤
          ((Finset.range phaseCount).filter (fun k =>
            (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤
              phasePre.length + k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate d
                phaseRoot.toWord).flatten.length ≤
              (signedOcc mask ownerRight).1.length)).card := by
        have hBudgetConstant : (if d = 15 then 4 else 3) + 2 ≤ 6 := by split <;> omega
        omega
      have hBound := hRightMarkerBudget ownerRight hOwnerRightJ hWholeRight hFirst rightHead
        (leftTail ++ Q.toWord) hFullSourceRight
        (by simpa only [List.append_assoc] using hFullRetained)
        a phaseRoot ha hcyclic hnot hPhaseRoot d hd phaseBlock phaseH phasePre phasePost
        hPhaseRotation hPhaseBlock phaseCount (by rw [hPhaseCount]; omega)
        hPhaseWord hPhaseStart hEnough
      have hLength := congrArg List.length hFullWord
      have hLowCut : (words mask).toWord.length - (rightHead ++ retainedOutputTail).length =
          fullNewLeft.length + Q.toWord.length := by
        simp only [fullNewRight, List.length_append] at hLength ⊢
        omega
      simpa only [hLowCut] using hBound
    have hLower := hNewPhaseLower ownerLeft ownerRight hOriginalLeft.1 hOwnerRightEnd
    have hPhaseUpper : phasePre.length ≤ outsideOriginalLeft.length + a.toWord.length := by
      simp only [List.length_append] at hPhasePrefixLength
      omega
    refine ⟨phaseRoot, phaseBlock, phaseH, phasePre, phasePost, phaseCount, goodU, goodV,
      ownerLeft, ownerRight, hPhaseRoot, hPhaseRootRotation, hPhaseRotation, hPhaseBlock,
          hPhaseWord, hPhaseCount,
      hOriginalPhaseCrop, hPhaseStart, hPhaseUpper, hPhaseEnd, hIOwnerLeft, hOwnerLeftJ,
      hIOwnerRight, hOwnerRightJ, hWholeLeft, hWholeRight, ?_, ?_, hOwnerLeftLong,
      hOwnerRightLong, hOriginalLeft.1, hOwnerRightEnd, ?_, ?_, hLower⟩
    · simpa only [hPhasePeriodWord, retainedOutputHead, fullNewLeft] using hLeftAlternative
    · simpa only [oldRightSlots, retainedOutputHead, fullNewLeft] using hRightAlternative
    · simpa only [retainedOutputHead, fullNewLeft] using hLeftBudget
    · simpa only [retainedOutputHead, fullNewLeft] using hRightBudget
  phase_endpoints_of_aligned_prefix
      (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles) :
      let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
        ++ lostLeft
      let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
        (familyOcc ∅ j).2.2
      let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
        i).2.1 ++ capLeft
      let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
        (signedOcc mask j).2.2
      let retained : List (Fin m × Bool) := leftTail ++ Q.toWord ++ rightHead
      let G : List (Fin m × Bool) := capLeft ++ retained ++ capRight
      let fullNewLeft : List (Fin m × Bool) := retainedOutputHead ++ leftTail
      let fullNewRight : List (Fin m × Bool) := rightHead ++ retainedOutputTail
      ∀ (_ : L.toWord = retainedSourceHead ++ leftTail),
      ∀ (_ : R.toWord = rightHead ++ retainedSourceTail),
      ∀ (_ : retained = leftTail ++ Q.toWord ++ rightHead),
      ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
      ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
        retained ++ capRight),
      ∀ (_ : (words mask).toWord = (signedOcc mask j).1 ++ (signedOcc mask j).2.1 ++ (signedOcc
        mask j).2.2),
      ∀ (J : ℕ),
      ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
      ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
        retainedSourceTail),
      ∀ (_ : (words mask).toWord = fullNewLeft ++ Q.toWord ++ fullNewRight),
      ∀ (_ : ∀ (rightHead F : List (Fin m × Bool)),
        R.toWord = rightHead ++ retainedSourceTail →
          retained = F ++ rightHead →
            F ≠ [] →
              ∀ (markRootR : FreeGroup (Fin m)),
                markRootR ^ n ∈ relators n (r + 1) →
                  ∀ (dR : ℕ),
                    dR = 15 ∨ dR = 30 →
                      ∀ (blockR gapR preR postR cropBeforeR cropAfterR : List (Fin m × Bool)),
                        blockR ~r a.toWord →
                          blockR = (List.replicate dR markRootR.toWord).flatten ++ gapR →
                            ∀ (countR : ℕ),
                              countR = N - 1 →
                                (words mask).toWord = preR ++ (List.replicate countR
        blockR).flatten ++ postR →
                                  outsideOriginalLeft.length ≤ preR.length →
                                    preR.length + countR * blockR.length ≤
        outsideOriginalLeft.length + N * a.toWord.length →
                                      (List.replicate N a.toWord).flatten =
                                          cropBeforeR ++ (List.replicate countR blockR).flatten
        ++ cropAfterR →
                                        (List.replicate 2 blockR).flatten ++ (List.replicate dR
        markRootR.toWord).flatten <:+:
                                            rightHead ++ capRight →
                                          ∃ owner,
                                            i < owner ∧
                                              owner ≤ j ∧
                                                (familyOcc ∅ owner).2.1.length + (familyOcc ∅
        owner).2.2.length ≤
                                                    R.toWord.length ∧
                                                  (∀ (k : Fin Ns),
                                                      (familyOcc ∅ k).2.1.length + (familyOcc ∅
        k).2.2.length ≤
                                                          R.toWord.length →
                                                        owner ≤ k) ∧
                                                    78 * (signedRoots mask owner).toWord.length
        ≤
                                                        (signedOcc mask owner).2.1.length ∧
                                                      outsideOriginalLeft.length + N *
        a.toWord.length ≤
                                                        (signedOcc mask owner).1.length +
        (signedOcc mask owner).2.1.length),
      ∀ (_ : ∀ owner ≤ j,
        (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ R.toWord.length →
          (∀ (k : Fin Ns), (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤
        R.toWord.length → owner ≤ k) →
            ∀ (rightHead F : List (Fin m × Bool)),
              R.toWord = rightHead ++ retainedSourceTail →
                retained = F ++ rightHead →
                  ∀ (period markRoot : FreeGroup (Fin m)),
                    IsPrimitive period →
                      IsCyclicallyCanonical n r period →
                        period ^ n ∉ ⋃ q, ⋃ (_ : q ≤ r + 1), relators n q →
                          markRoot ^ n ∈ relators n (r + 1) →
                            ∀ (d : ℕ),
                              d = 15 ∨ d = 30 →
                                ∀ (block gap pre post : List (Fin m × Bool)),
                                  block ~r period.toWord →
                                    block = (List.replicate d markRoot.toWord).flatten ++ gap →
                                      ∀ (M : ℕ),
                                        1 ≤ M →
                                          (words mask).toWord = pre ++ (List.replicate M
        block).flatten ++ post →
                                            outsideOriginalLeft.length ≤ pre.length →
                                              (if d = 15 then 4 else 3) + 2 ≤
                                                  {k ∈ Finset.range M |
                                                      (signedOcc mask i).1.length + (signedOcc
        mask i).2.1.length ≤
                                                          pre.length + k * block.length ∧
                                                        pre.length + k * block.length +
                                                            (List.replicate d
        markRoot.toWord).flatten.length ≤
                                                          (signedOcc mask owner).1.length}.card
        →
                                                {k ∈ Finset.range M |
                                                      (words mask).toWord.length - (rightHead ++
        retainedOutputTail).length ≤
                                                          pre.length + k * block.length ∧
                                                        pre.length + k * block.length +
                                                            (List.replicate d
        markRoot.toWord).flatten.length ≤
                                                          (signedOcc mask owner).1.length}.card
        ≤
                                                  if d = 15 then 4 else 3),
      ∀ (_ : (words mask).toWord =
        outsideOriginalLeft ++ (List.replicate 2 a.toWord).flatten ++
          ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)),
      ∀ (_ : (words mask).toWord =
        outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
        a.toWord).flatten ++
          outsideOriginalRight),
      ∀ (localPre : List (Fin m × Bool)),
      ∀ (phaseRoot : FreeGroup (Fin m)),
      ∀ (phaseBlock : List (Fin m × Bool)),
      ∀ (phaseH : List (Fin m × Bool)),
      ∀ (phasePre : List (Fin m × Bool)),
      ∀ (phasePost : List (Fin m × Bool)),
      ∀ (phaseCount : ℕ),
      ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
      ∀ (_ : phaseRoot.toWord ~r markerRoot.toWord),
      ∀ (_ : phaseBlock ~r a.toWord),
      ∀ (_ : phaseBlock = (List.replicate d phaseRoot.toWord).flatten ++ phaseH),
      ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
        phasePost),
      ∀ (_ : phaseCount = N - 1),
      ∀ (goodU : List (Fin m × Bool)),
      ∀ (goodV : List (Fin m × Bool)),
      ∀ (longMarker : List (Fin m × Bool)),
      ∀ (markerTail : List (Fin m × Bool)),
      ∀ (markerCopies : ℕ),
      ∀ (endRoot : FreeGroup (Fin m)),
      ∀ (_ : a.toWord = goodU ++ goodV),
      ∀ (_ : phaseBlock = goodV ++ goodU),
      ∀ (_ : phasePre = (signedOcc mask i).1 ++ localPre ++ goodU),
      ∀ (_ : phaseBlock = longMarker ++ markerTail),
      ∀ (_ : longMarker <+: (List.replicate markerCopies phaseRoot.toWord).flatten),
      ∀ (_ : d * phaseRoot.toWord.length ≤ longMarker.length),
      ∀ (_ : endRoot.toWord.length = phaseRoot.toWord.length),
      ∀ (_ : (List.replicate 2 endRoot.toWord).flatten <:+ longMarker),
      ∀ (_ : ∀ (B : FreeGroup (Fin m)),
        B ^ n ∈ relators n (r + 1) →
          ∀ (J : ℕ),
            ¬phaseBlock ++ (List.replicate 2 phaseRoot.toWord).flatten <:+: (List.replicate J
        B.toWord).flatten ∧
              ¬(List.replicate 2 endRoot.toWord).flatten ++ markerTail ++ longMarker <:+:
        (List.replicate J B.toWord).flatten),
      ∀ (leftLoss : ℕ),
      ∀ (rightLoss : ℕ),
      ∀ (_ : N + leftLoss + rightLoss ≤ phaseCount + 4),
      ∀ (_ : ∀ (k : ℕ),
        leftLoss ≤ k →
          k + rightLoss < phaseCount →
            ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
        phaseBlock.length ∧
              phasePre.length + k * phaseBlock.length + (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length),
      ∀ (_ : ((signedOcc mask i).1 ++ localPre).length = outsideOriginalLeft.length),
      ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
      ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
        a.toWord.length),
      ∀ (_ : N - 4 ≤
        {k ∈ Finset.range phaseCount |
            ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
        phaseBlock.length ∧
              phasePre.length + k * phaseBlock.length + (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length}.card),
      ∀ (_ : (words mask).toWord =
        outsideOriginalLeft ++ goodU ++ (List.replicate phaseCount phaseBlock).flatten ++ goodV
        ++ outsideOriginalRight),
      ∃ phaseRoot block gap pre post M cropBefore cropAfter p q,
        phaseRoot ^ n ∈ relators n (r + 1) ∧
          phaseRoot.toWord ~r markerRoot.toWord ∧
            block ~r a.toWord ∧
              block = (List.replicate d phaseRoot.toWord).flatten ++ gap ∧
                (words mask).toWord = pre ++ (List.replicate M block).flatten ++ post ∧
                  M = N - 1 ∧
                    (List.replicate N a.toWord).flatten = cropBefore ++ (List.replicate M
        block).flatten ++ cropAfter ∧
                      outsideOriginalLeft.length ≤ pre.length ∧
                        pre.length ≤ outsideOriginalLeft.length + a.toWord.length ∧
                          pre.length + M * block.length ≤ outsideOriginalLeft.length + N *
        a.toWord.length ∧
                            i ≤ p ∧
                              p < j ∧
                                i < q ∧
                                  q ≤ j ∧
                                    (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤
        L.toWord.length ∧
                                      (familyOcc ∅ q).2.1.length + (familyOcc ∅ q).2.2.length ≤
        R.toWord.length ∧
                                        ({k ∈ Finset.range M |
                                                    (signedOcc mask i).1.length + (signedOcc
        mask i).2.1.length ≤
                                                        pre.length + k * block.length ∧
                                                      pre.length + k * block.length +
                                                          (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                        ((signedOcc mask i).1 ++ (signedOcc mask
        i).2.1 ++ capLeft ++
                                                            leftTail).length}.card ≤
                                                2 ∧
                                              p = i ∨
                                            ∀ (k : Fin Ns),
                                              (familyOcc ∅ k).1.length + (familyOcc ∅
        k).2.1.length ≤ L.toWord.length →
                                                k ≤ p) ∧
                                          ({k ∈ Finset.range M |
                                                      ((signedOcc mask i).1 ++ (signedOcc mask
        i).2.1 ++ capLeft ++
                                                                leftTail).length +
                                                            Q.toWord.length ≤
                                                          pre.length + k * block.length ∧
                                                        pre.length + k * block.length +
                                                            (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                          (signedOcc mask j).1.length}.card ≤
                                                  2 ∧
                                                q = j ∨
                                              ∀ (k : Fin Ns),
                                                (familyOcc ∅ k).2.1.length + (familyOcc ∅
        k).2.2.length ≤ R.toWord.length →
                                                  q ≤ k) ∧
                                            78 * (signedRoots mask p).toWord.length ≤ (signedOcc
        mask p).2.1.length ∧
                                              78 * (signedRoots mask q).toWord.length ≤
        (signedOcc mask q).2.1.length ∧
                                                (signedOcc mask p).1.length ≤
        outsideOriginalLeft.length ∧
                                                  outsideOriginalLeft.length + N *
        a.toWord.length ≤
                                                      (signedOcc mask q).1.length + (signedOcc
        mask q).2.1.length ∧
                                                    ({k ∈ Finset.range M |
                                                            (signedOcc mask p).1.length +
        (signedOcc mask p).2.1.length ≤
                                                                pre.length + k * block.length ∧
                                                              pre.length + k * block.length +
                                                                  (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                                ((signedOcc mask i).1 ++
        (signedOcc mask i).2.1 ++ capLeft ++
                                                                    leftTail).length}.card ≤
                                                        if d = 15 then 4 else 3) ∧
                                                      ({k ∈ Finset.range M |
                                                              ((signedOcc mask i).1 ++
        (signedOcc mask i).2.1 ++ capLeft ++
                                                                        leftTail).length +
                                                                    Q.toWord.length ≤
                                                                  pre.length + k * block.length
        ∧
                                                                pre.length + k * block.length +
                                                                    (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                                  (signedOcc mask
        q).1.length}.card ≤
                                                          if d = 15 then 4 else 3) ∧
                                                        N - 4 ≤
                                                          {k ∈ Finset.range M |
                                                              (signedOcc mask p).1.length +
        (signedOcc mask p).2.1.length ≤
                                                                  pre.length + k * block.length
        ∧
                                                                pre.length + k * block.length +
                                                                    (List.replicate d
        phaseRoot.toWord).flatten.length ≤
                                                                  (signedOcc mask
        q).1.length}.card := by
    classical
    intro retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail retained G
      fullNewLeft fullNewRight hFullSourceLeft hFullSourceRight hFullRetained hCoherentSource
      hCoherentGap hWordJ J hCoherentOutput hCoherentLeftOutput hFullWord hRightFoldedOwner
      hRightMarkerBudget hFirstTwo hLastTwo localPre phaseRoot phaseBlock phaseH phasePre
      phasePost phaseCount hPhaseRoot hPhaseRootRotation hPhaseRotation hPhaseBlock hPhaseWord
      hPhaseCount goodU goodV longMarker markerTail markerCopies endRoot hGoodUV hGoodVU
      hGoodPrefix hLongMarkerWord hLongMarkerFraction hLongMarkerLength hEndRootLength
      hEndRootSuffix hGoodExclusions leftLoss rightLoss hPhaseBudget hPhaseInside
      hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower hGlobalPhase
    have hPhasePrefixLength : phasePre.length = (outsideOriginalLeft ++ goodU).length := by
      have hLength := congrArg List.length hGoodPrefix
      simp only [List.length_append] at hLength hLocalPreLength ⊢
      omega
    have hShortMarkerPrefix : (List.replicate d phaseRoot.toWord).flatten <+: longMarker := by
      apply List.prefix_of_prefix_length_le
        (flatten_replicate_prefix phaseRoot.toWord (le_max_left d markerCopies))
        (hLongMarkerFraction.trans
          (flatten_replicate_prefix phaseRoot.toWord (le_max_right d markerCopies)))
      simpa only [PowerRemainder.length_flatten_replicate] using hLongMarkerLength
    have hTwoPrefix : (List.replicate 2 phaseRoot.toWord).flatten <+: longMarker :=
      (flatten_replicate_prefix phaseRoot.toWord (show 2 ≤ d by rcases hd with rfl | rfl <;>
          omega)).trans hShortMarkerPrefix
    have hTwoLength : (List.replicate 2 phaseRoot.toWord).flatten.length +
        (List.replicate 2 endRoot.toWord).flatten.length ≤ longMarker.length := by
      simp only [PowerRemainder.length_flatten_replicate, hEndRootLength]
      have hMul := Nat.mul_le_mul_right phaseRoot.toWord.length (show 4 ≤ d by rcases hd with rfl |
          rfl <;> omega)
      omega
    have hPhaseBlockLength : phaseBlock.length = a.toWord.length := hPhaseRotation.perm.length_eq
    have hCropEnd : (outsideOriginalLeft ++ goodU ++
        (List.replicate phaseCount phaseBlock).flatten ++ goodV).length =
        outsideOriginalLeft.length + N * a.toWord.length := by
      have hLength := congrArg List.length hGoodUV
      have hMul : N * a.toWord.length = (N - 1) * a.toWord.length + a.toWord.length := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      simp only [List.length_append] at hLength
      simp only [List.length_append, PowerRemainder.length_flatten_replicate,
        hPhaseBlockLength, hPhaseCount]
      omega
    have hFixedPhaseLower
        (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool))
        (hNewWord : (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight)
        (hNewBefore : cutLeft.length ≤ outsideOriginalLeft.length)
        (hNewAfter : outsideOriginalLeft.length + N * a.toWord.length ≤
          (cutLeft ++ bodyLeft ++ central ++ bodyRight).length)
        (hLeftFraction : ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
          b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J b.toWord).flatten)
        (hRightFraction : ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
          b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J b.toWord).flatten) :
        N - 4 ≤ ((Finset.range phaseCount).filter (fun k =>
          (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate d
                phaseRoot.toWord).flatten.length ≤
              (cutLeft ++ bodyLeft ++ central).length)).card := by
      obtain ⟨leftRoot, leftCopies, hLeftRoot, hLeftPeriod⟩ := hLeftFraction
      obtain ⟨rightRoot, rightCopies, hRightRoot, hRightPeriod⟩ := hRightFraction
      have hSpan (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1))
          (J : ℕ) (x : List (Fin m × Bool))
          (hx : x <+: (List.replicate J b.toWord).flatten) : ¬phaseBlock ++ longMarker <:+: x := by
        intro hSub
        have hPrefix : phaseBlock ++ (List.replicate 2 phaseRoot.toWord).flatten <+:
            phaseBlock ++ longMarker := (List.prefix_append_right_inj _).mpr hTwoPrefix
        exact (hGoodExclusions b hb J).1 (hPrefix.isInfix.trans (hSub.trans hx.isInfix))
      have hLongLower := periodic_marker_global_endpoint_count_lower_bound
        (words mask).toWord outsideOriginalLeft outsideOriginalRight
        cutLeft bodyLeft central bodyRight cutRight goodU goodV phaseBlock longMarker markerTail
        (List.replicate 2 phaseRoot.toWord).flatten (List.replicate 2 endRoot.toWord).flatten
        phaseCount (by rw [hPhaseCount]; omega) hGlobalPhase hNewWord hNewBefore
        (by rw [hCropEnd]; exact hNewAfter) hLongMarkerWord hGoodVU
        hTwoPrefix hEndRootSuffix hTwoLength
        (hSpan leftRoot hLeftRoot leftCopies bodyLeft hLeftPeriod)
        (hSpan rightRoot hRightRoot rightCopies bodyRight hRightPeriod)
        (fun h => (hGoodExclusions leftRoot hLeftRoot leftCopies).2 (h.trans hLeftPeriod.isInfix))
        (fun h => (hGoodExclusions rightRoot hRightRoot rightCopies).1 (h.trans
            hRightPeriod.isInfix))
      have hSubset : ((Finset.range phaseCount).filter (fun k =>
          (cutLeft ++ bodyLeft).length ≤ (outsideOriginalLeft ++ goodU).length + k *
              phaseBlock.length ∧
            (outsideOriginalLeft ++ goodU).length + k * phaseBlock.length + longMarker.length ≤
              (cutLeft ++ bodyLeft ++ central).length)) ⊆
          ((Finset.range phaseCount).filter (fun k =>
            (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
              phasePre.length + k * phaseBlock.length + (List.replicate d
                  phaseRoot.toWord).flatten.length ≤
                (cutLeft ++ bodyLeft ++ central).length)) := by
        intro k hk
        have hData := Finset.mem_filter.mp hk
        have hLength := hShortMarkerPrefix.length_le
        rw [hPhasePrefixLength]
        exact Finset.mem_filter.mpr ⟨hData.1, hData.2.1, by omega⟩
      have hLower := hLongLower.trans (Finset.card_le_card hSubset)
      have hLossEqual : phaseCount - 3 = N - 4 := by rw [hPhaseCount]; omega
      rw [hLossEqual] at hLower
      exact hLower
    obtain ⟨phaseIndex, hPhaseAsRotate⟩ := hPhaseRotation.symm
    let phasePeriod := FreeGroup.mk phaseBlock
    have hPhaseCyclicallyReduced : FreeGroup.IsCyclicallyReduced phaseBlock := by
      rw [← hPhaseAsRotate]
      exact cyclicallyReduced_rotate a.toWord hcyclic.cyclicallyReduced phaseIndex
    have hPhasePeriodWord : phasePeriod.toWord = phaseBlock := by
      rw [FreeGroup.toWord_mk, hPhaseCyclicallyReduced.isReduced.reduce_eq]
    have hPhasePeriodPrimitive : IsPrimitive phasePeriod := by
      change IsPrimitive (FreeGroup.mk phaseBlock)
      rw [← hPhaseAsRotate]
      exact ha.rotate phaseIndex
    have hPhasePeriodCanonical : IsCyclicallyCanonical n r phasePeriod := by
      change IsCyclicallyCanonical n r (FreeGroup.mk phaseBlock)
      rw [← hPhaseAsRotate]
      exact IsCyclicallyCanonical.rotate_of_core m n hm hn hbound r hCore hcyclic phaseIndex
    have hPhasePeriodAbsent : phasePeriod ^ n ∉ (⋃ k ≤ r + 1, relators n k) := by
      change (FreeGroup.mk phaseBlock) ^ n ∉ _
      rw [← hPhaseAsRotate]
      exact rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound (r + 1)
        (by omega) hCore a hcyclic.cyclicallyReduced hnot phaseIndex
    have hOriginalPhaseCrop : (List.replicate N a.toWord).flatten =
        goodU ++ (List.replicate phaseCount phaseBlock).flatten ++ goodV := by
      rw [hPhaseCount]
      have hFirst : (List.replicate N a.toWord).flatten =
          a.toWord ++ (List.replicate (N - 1) a.toWord).flatten := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [List.replicate_succ, List.flatten_cons]
      rw [hFirst, hGoodUV, List.append_assoc, append_flatten_replicate_swap, ← hGoodVU]
      simp only [List.append_assoc]
    have hPhasePowerWord : (FreeGroup.mk (List.replicate phaseCount
        phasePeriod.toWord).flatten).toWord =
        (List.replicate phaseCount phasePeriod.toWord).flatten := by
      rw [FreeGroup.toWord_mk,
        (hPhasePeriodCanonical.cyclicallyReduced.flatten_replicate phaseCount).isReduced.reduce_eq]
    have hPhaseSmall : ¬(∃ L' u R' : List (Fin m × Bool), L' ≠ [] ∧ R' ≠ [] ∧
        IsMaximalRankOccurrence n (r + 1)
          (FreeGroup.mk (List.replicate phaseCount phasePeriod.toWord).flatten) L' u R' ∧
        ∃ d : FreeGroup (Fin m), ∃ J : ℕ, d ^ n ∈ relators n (r + 1) ∧
          u <+: (List.replicate J d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length) := by
      rintro ⟨L', u, R', hL, hR, hMax, d, J, hd, hPeriod, hLong⟩
      have hLocalWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
      rw [hPhasePowerWord, hPhasePeriodWord] at hLocalWord
      have hTarget : (a ^ N).toWord = (goodU ++ L') ++ u ++ (R' ++ goodV) := by
        rw [word_pow_of_cyclicallyReduced a hcyclic.cyclicallyReduced N,
          hOriginalPhaseCrop, hLocalWord]
        simp only [List.append_assoc]
      have hMaxOriginal := hMax.of_same_neighbors m n hm hn hbound (r + 1) hCore
        (FreeGroup.mk (List.replicate phaseCount phasePeriod.toWord).flatten) (a ^ N)
        L' u R' (goodU ++ L') (R' ++ goodV) hTarget
        (by simp only [List.getLast?_append_of_ne_nil goodU hL])
        (by simp only [List.head?_append_of_ne_nil R' hR])
      apply hinterior
      exact ⟨goodU ++ L', u, R' ++ goodV,
        fun h => hL (List.append_eq_nil_iff.mp h).2,
        fun h => hR (List.append_eq_nil_iff.mp h).1,
        hMaxOriginal, d, J, hd, hPeriod, hLong⟩
    have hPhaseFoldWord : (words mask).toWord = phasePre ++
        (List.replicate phaseCount phasePeriod.toWord).flatten ++ phasePost := by
      simpa only [hPhasePeriodWord] using hPhaseWord
    have hFoldCount : 9 ≤ phaseCount := by rw [hPhaseCount]; omega
    have hLeftOrigin : (signedOcc mask i).1.length ≤ phasePre.length :=
      hOriginalBrackets.1.trans hPhaseStart
    exact phase_endpoints_of_left_owner hCore hFullSourceLeft hFullSourceRight hFullRetained
      hCoherentSource hCoherentGap hWordJ hCoherentOutput hCoherentLeftOutput hFullWord
      hRightFoldedOwner hRightMarkerBudget hFirstTwo hLastTwo localPre phaseRoot phaseBlock
      phaseH phasePre phasePost phaseCount hPhaseRoot hPhaseRootRotation hPhaseRotation
      hPhaseBlock hPhaseWord hPhaseCount goodU goodV longMarker endRoot hGoodUV
      hLongMarkerLength leftLoss rightLoss hPhaseInside hLocalPreLength hPhaseStart hPhaseEnd
      hInitialMarkerLower hPhasePrefixLength hShortMarkerPrefix hCropEnd hFixedPhaseLower
      hPhasePeriodWord hPhasePeriodPrimitive hPhasePeriodCanonical hPhasePeriodAbsent
      hOriginalPhaseCrop hPhaseSmall hPhaseFoldWord hFoldCount hLeftOrigin

include hRun in
theorem rank_full_retained_middle_power_impossible_of_current_cyclic_thirty_marker
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (A B L Q R D E : FreeGroup (Fin m)) (z inputTailA inputTailB : List (Fin m × Bool))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hSource : C.toWord = L.toWord ++ Q.toWord ++ R.toWord)
    (hInputLeft : A.toWord = L.toWord ++ inputTailA)
    (hInputRight : B.toWord = inputTailB ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (hMiddle : RankFreePeriodicMiddleHypotheses m n (r + 1) Q.toWord D.toWord z E.toWord)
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
    (markerRoot : FreeGroup (Fin m)) (hMarkerRoot : markerRoot ^ n ∈ relators n (r + 1))
    (hCyclicMarker : ∃ cut : ℕ, (List.replicate 30 markerRoot.toWord).flatten <:+: a.toWord.rotate
        cut) : False := by
  classical
  obtain ⟨root, block, gap, pre, post, M, cropBefore, cropAfter, p, q,
      hRoot, _hRootRotation, hRotate, hBlock, hWord, hM, hCrop, hStart, hUpper, hEnd,
      hIP, hPJ, hIQ, hQJ, hPWhole, hQWhole, hPAlternative, hQAlternative,
      hPLong, hQLong, hPStart, hQEnd, hLeftBudget, hRightBudget, hLower⟩ :=
    rank_full_retained_middle_selected_phase_endpoints (hRun := hRun)
      hm hn hbound hr hprev A B L Q R inputTailA inputTailB hA hB hSource
      hInputLeft hInputRight hSourceSmall mask i j hi hj hij hIChoice hJChoice
      hNoInterior hEligibleI hEligibleJ hFinalBound lostLeft capLeft lostRight capRight leftTail
          rightHead
      hLeftCut hRightCut hFinalGap hLeftOnly hRightOnly hFullLeftAfterCut hFullRightAfterCut
      hCapLeft hCapRight hJAfterL hIBeforeR a ha hcyclic hnot N hN
      outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior hOriginalBrackets
      markerRoot hMarkerRoot 30 (Or.inr rfl) hCyclicMarker
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  let newLeft := (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail
  let newRight := rightHead ++ capRight ++ (signedOcc mask j).2.1 ++ (signedOcc mask j).2.2
  have hFullWord : (words mask).toWord = newLeft ++ Q.toWord ++ newRight := by
    have hWordJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side mask j).maximal).2.1
    simpa only [newLeft, newRight, hFinalGap, List.append_assoc] using hWordJ
  have hMiddleCount := periodic_double_marker_count_le_two_in_free_periodic_middle
    m n hm hn hbound (r + 1) (by omega) hCore a root ha hcyclic hnot hRoot
    block gap (words mask).toWord pre post newLeft Q.toWord newRight
    D.toWord z E.toWord hRotate hBlock M hWord hFullWord hMiddle
  have hMarkerLength : (List.replicate 30 root.toWord).flatten.length ≤ block.length := by
    rw [hBlock, List.length_append]
    omega
  have hParts := periodic_marker_count_three_parts_le M pre.length block.length
    (List.replicate 30 root.toWord).flatten.length
    ((signedOcc mask p).1.length + (signedOcc mask p).2.1.length)
    newLeft.length (newLeft.length + Q.toWord.length) (signedOcc mask q).1.length hMarkerLength
  simp only [ite_eq_right (show (30 : ℕ) ≠ 15 by omega)] at hLeftBudget hRightBudget
  change ((Finset.range M).filter (fun k =>
    (signedOcc mask p).1.length + (signedOcc mask p).2.1.length ≤ pre.length + k * block.length ∧
    pre.length + k * block.length + (List.replicate 30 root.toWord).flatten.length ≤
        newLeft.length)).card ≤ 3 at hLeftBudget
  change ((Finset.range M).filter (fun k =>
    newLeft.length + Q.toWord.length ≤ pre.length + k * block.length ∧
    pre.length + k * block.length + (List.replicate 30 root.toWord).flatten.length ≤
      (signedOcc mask q).1.length)).card ≤ 3 at hRightBudget
  omega

end ActualPrefixStop
end BurnsideX.Proof

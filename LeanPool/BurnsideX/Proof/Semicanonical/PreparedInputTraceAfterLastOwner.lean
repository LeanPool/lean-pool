/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedNoIntermediateInputMark
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedRetainedTraceExposure

/-! # Tracing a prepared input past its last whole owner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable {m n r N M : ℕ} {A B : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool}
    {corners : Fin N → Bool → Finset (Fin N)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool}
    {otherCorners : Fin M → Bool → Finset (Fin M)}
    {choice otherChoice : ℕ → Bool}
    {hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice}
    {hOtherRun : RankWinnerRunHypotheses m n (r + 1) M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice}

include hRun hOtherRun in
/-- The first input label after the last whole source owner supplies a trace
ending at the actual preparation cut. The whole-before-cut alternative is
excluded by completeness of the original source family, at that same cut. -/
theorem rank_prepared_input_trace_after_last_whole_owner
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (i : Fin N) (hKN : i.val + 1 ≤ N) (hKM : i.val + 1 ≤ M)
    (hCube : ∀ S : Finset (Fin (i.val + 1)), ∀ k : Fin (i.val + 1),
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).1 ∧
      (signedOcc (S.image (Fin.castLE hKN)) (Fin.castLE hKN k)).2.1 =
          (otherSignedOcc (S.image (Fin.castLE hKM)) (Fin.castLE hKM k)).2.1 ∧
      signedRoots (S.image (Fin.castLE hKN)) (Fin.castLE hKN k) =
          otherSignedRoots (S.image (Fin.castLE hKM)) (Fin.castLE hKM k))
    (S : Finset (Fin (i.val + 1))) (T : Finset (Fin N))
    (hSubset : S.image (Fin.castLE hKN) ⊆ T)
    (hLater : ∀ k ∈ T, k ∉ S.image (Fin.castLE hKN) → i < k)
    (oldPrefix newPrefix sourceTail inputTail lostPrefix cap leftTail : List (Fin m × Bool))
    (hSourceWord : A.toWord = oldPrefix ++ sourceTail)
    (hInputWord : B.toWord = oldPrefix ++ inputTail)
    (hLeftSourceWord : (words (S.image (Fin.castLE hKN))).toWord = newPrefix ++ sourceTail)
    (hLeftInputWord : (otherWords (S.image (Fin.castLE hKM))).toWord = newPrefix ++ inputTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hOriginalCut : oldPrefix = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix ++ leftTail)
    (hActualCut : newPrefix = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ cap ++ leftTail)
    (hLastWhole : ∀ k : Fin N,
      (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length → k ≤ i)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (block H : List (Fin m × Bool)) (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (hAvoid : ¬(List.replicate 15 c.toWord).flatten <:+: cap)
    (hThree : (List.replicate 15 c.toWord).flatten ++ H ++
      (List.replicate 15 c.toWord).flatten ++ H ++
      (List.replicate 15 c.toWord).flatten <:+: cap ++ leftTail)
    (hFinalBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hProcessedLong : ∀ k ∈ T, i ⋖ k →
      78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (right : Fin N) (hRight : i < right)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ right ≤ k)
    (hRightStart : newPrefix.length ≤ (signedOcc T right).1.length)
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 4 ≤ Npow)
    (hPower : (words T).toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (hLeftRoom : P.length + 2 * a.toWord.length < newPrefix.length)
    (hRightRoom : newPrefix.length < P.length + (Npow - 2) * a.toWord.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate Npow a.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (query : Fin (i.val + 1)) (hDifferent : choice query.val ≠ otherChoice query.val)
    (D giantBody giantTail : List (Fin m × Bool)) (giantRoot : FreeGroup (Fin m)) (Kgiant : ℕ)
    (hGiantWord : B.toWord = oldPrefix ++ D ++ giantBody ++ giantTail)
    (hD : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hGiant : IsMaximalRankOccurrence n (r + 1) B (oldPrefix ++ D) giantBody giantTail)
    (hGiantRoot : giantRoot ^ n ∈ relators n (r + 1))
    (hGiantPeriod : giantBody <+: (List.replicate Kgiant giantRoot.toWord).flatten)
    (hGiantLong : 78 * giantRoot.toWord.length ≤ giantBody.length) :
    ∃ b : FreeGroup (Fin m), ∃ start trace tail : List (Fin m × Bool), ∃ J : ℕ,
      b ^ n ∈ relators n (r + 1) ∧ trace <+: (List.replicate J b.toWord).flatten ∧
      A.toWord = start ++ trace ++ tail ∧
      47 * b.toWord.length < trace.length ∧ start.length + trace.length = oldPrefix.length ∧
      trace <:+ leftTail ∧ (List.replicate 31 b.toWord).flatten <:+: cap ++ leftTail := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  let marker := (List.replicate 15 c.toWord).flatten
  have hThreeSaved := hThree
  obtain ⟨before, after, hThreeWord⟩ := hThree
  obtain ⟨rest, _hCapCut, _hRestNe, hLeftTail⟩ :=
    second_guard_retained_after_avoiding_prefix cap leftTail before marker H marker
      (H ++ marker ++ after)
      (by simpa only [marker, List.append_assoc] using hThreeWord.symm) hAvoid
  have hTailBlock : leftTail = (rest ++ H) ++ block ++ marker ++ after := by
    simpa only [hBlock, marker, List.append_assoc] using hLeftTail
  have hSourceGuard : oldPrefix = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++
      (lostPrefix ++ rest ++ H) ++ marker ++ (H ++ marker ++ after) := by
    simpa only [((hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty i)).1,
      hLeftTail, marker, List.append_assoc] using hOriginalCut
  have hGiantMember : (oldPrefix ++ D, giantBody, giantTail) ∈ Set.range (otherFamilyOcc ∅) := by
    rw [hOtherRun.family.complete]
    exact ⟨hGiant, giantRoot, hGiantRoot, Kgiant, hGiantPeriod, hGiantLong⟩
  obtain ⟨giant, hGiantLabel⟩ := hGiantMember
  have hGiantStart : oldPrefix.length ≤ (otherSignedOcc ∅ giant).1.length := by
    rw [((hOtherRun.signed.side ∅ giant).unprocessed (Finset.notMem_empty giant)).1, hGiantLabel]
    simp only [List.length_append]
    omega
  obtain ⟨first, hFirstAfter, hFirstBefore, _hFirstMin⟩ :=
    rank_exists_first_intermediate_input_label_before_giant (hRun := hRun) (hOtherRun := hOtherRun)
      hm hn hbound hr hprev i hKN hKM giant hCube S T hSubset hLater
      oldPrefix newPrefix sourceTail inputTail (lostPrefix ++ rest ++ H) (H ++ marker ++ after)
      (cap ++ leftTail) hSourceWord hInputWord hLeftSourceWord hLeftInputWord hRetained
      (by simpa only [List.append_assoc] using hActualCut) c hc hSourceGuard hGiantStart
      c c c hc hc hc H H hThreeSaved hFinalBound hProcessedLong right hRight hNoInterior hRightStart
      a ha hcan hnot P Q Npow hNpow hPower hLeftRoom hRightRoom hSmall query hDifferent
  have hFirstActive : first ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hMaxFirst : IsMaximalRankOccurrence n (r + 1) B
      (otherFamilyOcc ∅ first).1 (otherFamilyOcc ∅ first).2.1 (otherFamilyOcc ∅ first).2.2 := by
    simpa only [hOtherRun.family.source] using (hOtherRun.family.stage ∅).maximal first hFirstActive
  obtain ⟨J, hFirstPeriod⟩ := (hOtherRun.family.stage ∅).fractional first hFirstActive
  have hFirstRoot := (hOtherRun.family.stage ∅).relator first hFirstActive
  have hFirstLong : 78 * (otherFamilyRoots ∅ first).toWord.length ≤ (otherFamilyOcc ∅
      first).2.1.length := by
    simpa only [(hOtherRun.family.stage ∅).period_length first hFirstActive] using
      (hOtherRun.family.original_bounds first).1
  have hBeforeGiant : (otherFamilyOcc ∅ first).1.length < (oldPrefix ++ D).length := by
    simpa only [hGiantLabel] using hOtherRun.family.ordered hFirstBefore
  rcases prepared_input_mark_exposes_thirtyone_in_retained_left_tail hm hn hbound (by omega) hCore
      B A giantRoot (otherFamilyRoots ∅ first) hGiantRoot hFirstRoot
      oldPrefix D giantBody giantTail (otherFamilyOcc ∅ first).1 (otherFamilyOcc ∅ first).2.1
      (otherFamilyOcc ∅ first).2.2 sourceTail Kgiant J hGiantWord hSourceWord hD hGiant hMaxFirst
      hGiantPeriod hFirstPeriod (by omega) hFirstLong hBeforeGiant a c ha hcan hnot hc
      block H ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix) leftTail cap
      (rest ++ H) after hRotate hBlock
      (by simpa only [List.append_assoc] using hOriginalCut) hTailBlock
    with hWhole | ⟨v, endTail, I, trace, hMaxA, hPeriodA, _hTraceOld, hTraceNew, hLong, hEnd,
        hTraceIn, h31⟩
  · obtain ⟨endTail, hWholeMax, hWholeEnd⟩ := hWhole
    have hMember : ((otherFamilyOcc ∅ first).1, (otherFamilyOcc ∅ first).2.1, endTail) ∈
        Set.range (familyOcc ∅) := by
      rw [hRun.family.complete]
      exact ⟨hWholeMax, otherFamilyRoots ∅ first, hFirstRoot, J, hFirstPeriod, hFirstLong⟩
    obtain ⟨k, hLabel⟩ := hMember
    have hk : k ≤ i := hLastWhole k (by rw [hLabel]; exact hWholeEnd.le)
    have hOrder := hRun.family.ordered.monotone hk
    rw [hLabel] at hOrder
    change (otherFamilyOcc ∅ first).1.length ≤ (familyOcc ∅ i).1.length at hOrder
    let last : Fin (i.val + 1) := Fin.last i.val
    have hIndex : Fin.castLE hKN last = i := Fin.ext rfl
    have hBoundary := (hCube ∅ last).1
    simp only [Finset.image_empty, hIndex,
      ((hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty i)).1,
      ((hOtherRun.signed.side ∅ (Fin.castLE hKM last)).unprocessed
         (Finset.notMem_empty _)).1] at hBoundary
    have hInputOrder := hOtherRun.family.ordered hFirstAfter
    change (otherFamilyOcc ∅ (Fin.castLE hKM last)).1.length <
      (otherFamilyOcc ∅ first).1.length at hInputOrder
    rw [← hBoundary] at hInputOrder
    omega
  · obtain ⟨traceRest, hTraceRest⟩ := hTraceNew
    have hTraceWord : A.toWord = (otherFamilyOcc ∅ first).1 ++ trace ++ (traceRest ++ endTail) := by
      simpa only [← hTraceRest, List.append_assoc] using
        ((isMaximalRankOccurrence_iff n (r + 1) A _ _ _).mp hMaxA).2.1
    have hTraceCut : (otherFamilyOcc ∅ first).1 ++ trace = oldPrefix :=
      (List.prefix_of_prefix_length_le
        (show (otherFamilyOcc ∅ first).1 ++ trace <+: A.toWord from
          ⟨traceRest ++ endTail, hTraceWord.symm⟩)
        (show oldPrefix <+: A.toWord from ⟨sourceTail, hSourceWord.symm⟩)
        (by simpa only [List.length_append] using hEnd.le)).eq_of_length
          (by simpa only [List.length_append] using hEnd)
    have hTraceSuffix : trace <:+ leftTail := List.suffix_of_suffix_length_le
      (show trace <:+ oldPrefix from ⟨(otherFamilyOcc ∅ first).1, hTraceCut⟩)
      (show leftTail <:+ oldPrefix from
        ⟨(familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix,
          by simpa only [List.append_assoc] using hOriginalCut.symm⟩) hTraceIn.length_le
    refine ⟨otherFamilyRoots ∅ first, (otherFamilyOcc ∅ first).1, trace, traceRest ++ endTail, I,
      hFirstRoot, (show trace <+: v from ⟨traceRest, hTraceRest⟩).trans hPeriodA,
      hTraceWord, hLong, hEnd, hTraceSuffix, h31⟩

end BurnsideX.Proof

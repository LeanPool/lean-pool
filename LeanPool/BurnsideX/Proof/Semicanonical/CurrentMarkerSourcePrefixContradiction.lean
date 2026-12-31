/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ActualCorrectionGapFreeCaps
public import LeanPool.BurnsideX.Proof.Semicanonical.ForeignPowerPrefixWinner
public import LeanPool.BurnsideX.ART.Word.RepeatedMarkerCut
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunReflection
public import LeanPool.BurnsideX.Proof.Rank.SuccessorNormalizationIngredients

/-! # A retained source prefix excludes the actual two-held current-marker power -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r Ns : ℕ} {C : FreeGroup (Fin m)}
    {lengths : Fin Ns → ℕ}
    {cores : Fin Ns → List (Fin m × Bool)} {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    {cost : Fin Ns → Bool → Bool → Bool → ℚ}
    {interacts : Fin Ns → Fin Ns → Prop}
    {allowedLeft allowedRight : Fin Ns → Bool → Prop}
    {minimum : Fin Ns → Bool → Bool × Bool}
    {corners : Fin Ns → Bool → Finset (Fin Ns)} {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (A a c : FreeGroup (Fin m)) (hCanonical : A ∈ canonicalWords n (r + 1))
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ k ≤ r + 1, relators n k)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (common tailC tailA : List (Fin m × Bool))
    (hSource : C.toWord = common ++ tailC) (hCompare : A.toWord = common ++ tailA)
    (hProcessedLong : ∀ U : Finset (Fin Ns), ∀ k ∈ U,
      47 * (signedRoots U k).toWord.length ≤ (signedOcc U k).2.1.length)
    (T : Finset (Fin Ns)) (i j : Fin Ns) (hij : i < j)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k) (hi : choice i.val = true)
    (hSourceEnd : (familyOcc ∅ j).1.length ≤ common.length)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hStart : (signedOcc T i).1.length ≤ P.length)
    (hEnd : P.length + 14 * a.toWord.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))

include hRun hm hn hbound hr hprev A a c hCanonical ha hcan hnot hc hMarker common tailC tailA
    hSource hCompare hProcessedLong T i j hij hNoInterior hi hSourceEnd P S hPower hStart hEnd
    hSmall in
theorem current_marker_product_source_prefix_contradiction : False := by
  classical
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  have hPos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hSplit (k l : ℕ) : (List.replicate (k + l) a.toWord).flatten =
      (List.replicate k a.toWord).flatten ++ (List.replicate l a.toWord).flatten := by
    rw [List.replicate_add, List.flatten_append]
  have hFirstWord : (words T).toWord = P ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate 12 a.toWord).flatten ++ S) := by
    rw [hPower, show (List.replicate 14 a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate 12 a.toWord).flatten from hSplit 2 12]
    simp only [List.append_assoc]
  have hLastWord : (words T).toWord = (P ++ (List.replicate 12 a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ S := by
    rw [hPower, show (List.replicate 14 a.toWord).flatten =
      (List.replicate 12 a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten from hSplit 12 2]
    simp only [List.append_assoc]
  have hI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  have hJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T j).maximal).2.1
  obtain ⟨Ki, hPeriodI⟩ := (hRun.signed.side T i).fractional
  obtain ⟨Kj, hPeriodJ⟩ := (hRun.signed.side T j).fractional
  have hBeforeTwo := rank_fractional_occurrence_ends_before_foreign_periodic_span m n hm hn hbound
    (r + 1) (by omega) hCore a (signedRoots T i) ha hcan hnot (hRun.signed.side T i).relator
    2 Ki (words T) P (List.replicate 2 a.toWord).flatten ((List.replicate 12 a.toWord).flatten ++ S)
    (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2 hFirstWord hI
    (List.infix_refl _) (by simpa only [PowerRemainder.length_flatten_replicate] using
      (le_refl (2 * a.toWord.length))) hPeriodI hStart
  have hAfterTwelve := rank_fractional_occurrence_starts_after_foreign_periodic_span m n hm hn
      hbound
    (r + 1) (by omega) hCore a (signedRoots T j) ha hcan hnot (hRun.signed.side T j).relator
    2 Kj (words T) (P ++ (List.replicate 12 a.toWord).flatten) (List.replicate 2 a.toWord).flatten S
    (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2 hLastWord hJ
    (List.infix_refl _) (by simpa only [PowerRemainder.length_flatten_replicate] using
      (le_refl (2 * a.toWord.length))) hPeriodJ
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hBeforeTwo hAfterTwelve
  have hIPrefix : (signedOcc T i).1 ++ (signedOcc T i).2.1 <+: (words T).toWord :=
    ⟨(signedOcc T i).2.2, hI.symm⟩
  have hJPrefix : (signedOcc T j).1 <+: (words T).toWord :=
    ⟨(signedOcc T j).2.1 ++ (signedOcc T j).2.2,
      by simpa only [List.append_assoc] using hJ.symm⟩
  obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hIPrefix hJPrefix
    (by simp only [List.length_append]; omega)
  have hSourceI := ((hRun.signed.side ∅ i).unprocessed (by simp)).1
  have hSourceJ := ((hRun.signed.side ∅ j).unprocessed (by simp)).1
  obtain ⟨M, hSourceGaps, hOriginalGap⟩ : ∃ M : List (Fin m × Bool),
      (∀ M' : List (Fin m × Bool),
        (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ M' → M' <:+: M) ∧
      (M = [] ∨ (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ M) := by
    by_cases hOriginal : ∃ M : List (Fin m × Bool),
        (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ M
    · obtain ⟨M, hM⟩ := hOriginal
      refine ⟨M, ?_, Or.inr hM⟩
      intro M' hM'
      have hEq : M' = M := List.append_cancel_left (hM'.symm.trans hM)
      rw [hEq]
    · exact ⟨[], fun M' hM' => False.elim (hOriginal ⟨M', hM'⟩), Or.inl rfl⟩
  obtain ⟨leftCap, Z, rightCap, hGapWord, hLeftFree, hZ, hRightFree⟩ :=
    rank_signed_gap_has_two_free_caps_and_original_gap_factor
      (hFamily := hRun.family) (hSigned := hRun.signed) hm hn hbound (by omega) hCore
      hProcessedLong T i j hij hNoInterior M hSourceGaps G hG.symm
  have hSpan : (words T).toWord = ((signedOcc T i).1 ++ (signedOcc T i).2.1) ++
      leftCap ++ Z ++ rightCap ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    simpa only [← hG, hGapWord, List.append_assoc] using hJ
  have hGapLength := congrArg List.length hG
  have hGapPiecesLength := congrArg List.length hGapWord
  simp only [List.length_append] at hGapLength hGapPiecesLength
  have hAt (k : ℕ) (hk : k < 14) : (words T).toWord =
      (P ++ (List.replicate k a.toWord).flatten) ++ a.toWord ++
        ((List.replicate (14 - k - 1) a.toWord).flatten ++ S) := by
    rw [hPower]
    simpa only [List.nil_append, List.append_nil, List.replicate_zero, List.flatten_nil,
      Nat.sub_zero, Nat.add_zero] using
      repeated_marker_cut a.toWord a.toWord [] P S (by simp) 14 k 0 (by omega)
  have hZStart : (signedOcc T i).1.length + (signedOcc T i).2.1.length + leftCap.length ≤
      P.length + 3 * a.toWord.length := by
    by_contra hNot
    apply hLeftFree c hc
    apply hMarker.trans
    exact isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 2 a.toWord).flatten) a.toWord
      ((List.replicate (14 - 2 - 1) a.toWord).flatten ++ S)
      ((signedOcc T i).1 ++ (signedOcc T i).2.1) leftCap
      (Z ++ rightCap ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2)
      (hAt 2 (by omega)) (by simpa only [List.append_assoc] using hSpan)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hZEnd : P.length + 11 * a.toWord.length ≤
      (signedOcc T i).1.length + (signedOcc T i).2.1.length + leftCap.length + Z.length := by
    by_contra hNot
    apply hRightFree c hc
    apply hMarker.trans
    exact isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 11 a.toWord).flatten) a.toWord
      ((List.replicate (14 - 11 - 1) a.toWord).flatten ++ S)
      ((signedOcc T i).1 ++ (signedOcc T i).2.1 ++ leftCap ++ Z) rightCap
      ((signedOcc T j).2.1 ++ (signedOcc T j).2.2)
      (hAt 11 (by omega)) (by simpa only [List.append_assoc] using hSpan)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hThreeEightThree : (List.replicate 14 a.toWord).flatten =
      (List.replicate 3 a.toWord).flatten ++ (List.replicate 8 a.toWord).flatten ++
        (List.replicate 3 a.toWord).flatten := by
    simpa only [List.append_assoc] using (hSplit 3 11).trans (congrArg
      (fun Z => (List.replicate 3 a.toWord).flatten ++ Z) (hSplit 8 3))
  have hEightZ : (List.replicate 8 a.toWord).flatten <:+: Z :=
    isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 3 a.toWord).flatten) (List.replicate 8 a.toWord).flatten
      ((List.replicate 3 a.toWord).flatten ++ S)
      ((signedOcc T i).1 ++ (signedOcc T i).2.1 ++ leftCap) Z
      (rightCap ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2)
      (by simpa only [hThreeEightThree, List.append_assoc] using hPower)
      (by simpa only [List.append_assoc] using hSpan)
      (by simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using hZStart)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hEightM := hEightZ.trans hZ
  rcases hOriginalGap with hEmpty | hOriginalGap
  · have hLength := hEightM.length_le
    simp only [hEmpty, List.length_nil, PowerRemainder.length_flatten_replicate] at hLength
    omega
  obtain ⟨before, after, hEightM⟩ := hEightM
  have hOriginalJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side ∅ j).maximal).2.1
  let sourcePrefix := (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ before
  have hSourceEight : C.toWord = sourcePrefix ++ (List.replicate 8 a.toWord).flatten ++
      (after ++ (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2) := by
    simpa only [sourcePrefix, hRun.family.source, hOriginalGap, ← hEightM,
      List.append_assoc] using hOriginalJ
  have hCommonPrefix : common <+: C.toWord := ⟨tailC, hSource.symm⟩
  have hEightPrefix : sourcePrefix ++ (List.replicate 8 a.toWord).flatten <+: C.toWord :=
    ⟨after ++ (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2, hSourceEight.symm⟩
  have hOriginalGapLength := congrArg List.length hOriginalGap
  have hCropLength := congrArg List.length hEightM
  simp only [hSourceI, hSourceJ, List.length_append,
    PowerRemainder.length_flatten_replicate] at hOriginalGapLength hCropLength
  obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hEightPrefix hCommonPrefix
    (by simp only [sourcePrefix, hSourceI, List.length_append,
      PowerRemainder.length_flatten_replicate]; omega)
  have hCompareEight : A.toWord = sourcePrefix ++ (List.replicate 8 a.toWord).flatten ++
      (rest ++ tailA) := by
    rw [hCompare, ← hRest]
    simp only [List.append_assoc]
  have hWord8 : (FreeGroup.mk (List.replicate 8 a.toWord).flatten).toWord =
      (List.replicate 8 a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate 8).isReduced.reduce_eq]
  have hWord14 : (FreeGroup.mk (List.replicate 14 a.toWord).flatten).toWord =
      (List.replicate 14 a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate 14).isReduced.reduce_eq]
  have hSmall8 : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 8 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMax, b, K, hb, hPeriod, hLong⟩
    have hEightWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
    rw [hWord8] at hEightWord
    have hTarget : (FreeGroup.mk (List.replicate 14 a.toWord).flatten).toWord =
        L ++ u ++ (R ++ (List.replicate 6 a.toWord).flatten) := by
      rw [hWord14, show (List.replicate 14 a.toWord).flatten =
        (List.replicate 8 a.toWord).flatten ++ (List.replicate 6 a.toWord).flatten from hSplit 8 6,
        hEightWord]
      simp only [List.append_assoc]
    have hMax14 := hMax.of_same_neighbors m n hm hn hbound (r + 1) hCore
      (FreeGroup.mk (List.replicate 8 a.toWord).flatten)
      (FreeGroup.mk (List.replicate 14 a.toWord).flatten)
      L u R L (R ++ (List.replicate 6 a.toWord).flatten) hTarget rfl
      (by cases R with
        | nil => exact False.elim (hR rfl)
        | cons x xs => rfl)
    apply hSmall
    exact ⟨L, u, R ++ (List.replicate 6 a.toWord).flatten, hL,
      fun h => hR (List.append_eq_nil_iff.mp h).1, hMax14, b, K, hb, hPeriod, hLong⟩
  have hFalse :=
    rank_winner_choice_false_before_common_eight_foreign_periods_of_canonical_comparison
    (hRun := hRun) hm hn hbound hr hprev hCanonical a c ha hcan hnot hc hMarker
    sourcePrefix (after ++ (signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2) (rest ++ tailA)
    hSourceEight hCompareEight hSmall8 i
    (by simp only [sourcePrefix, hSourceI, List.length_append]; omega)
  cases hi.symm.trans hFalse

end

include hRun in
theorem current_marker_product_source_suffix_contradiction
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (A a c : FreeGroup (Fin m)) (hCanonical : A ∈ canonicalWords n (r + 1))
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ k ≤ r + 1, relators n k)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (common tailC tailA : List (Fin m × Bool))
    (hSource : C.toWord = tailC ++ common) (hCompare : A.toWord = tailA ++ common)
    (hProcessedLong : ∀ U : Finset (Fin Ns), ∀ k ∈ U,
      47 * (signedRoots U k).toWord.length ≤ (signedOcc U k).2.1.length)
    (T : Finset (Fin Ns)) (i j : Fin Ns) (hij : i < j)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k) (hj : choice j.val = true)
    (hSourceStart : (familyOcc ∅ i).2.2.length ≤ common.length)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hStart : (signedOcc T i).1.length ≤ P.length)
    (hEnd : P.length + 14 * a.toWord.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length)) : False  := by
  classical
  have hPrevious : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles :=
    fun k hk => hprev k (by omega)
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hPrevious k hk).toRankCoreHypotheses
  have hSourceCan : C ∈ canonicalWords n r := by
    have hStageCan : words ∅ ∈ canonicalWords n r := (hRun.family.stage ∅).canonical
    simpa only [hRun.family.source] using hStageCan
  have hRunInv := rank_winner_run_inv_of_previous
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (s := r + 1) (hs := by omega)
    (triangles := triangles) (hprev := hPrevious) (A := C) (hA := hSourceCan)
    (hsmall := hSourceSmall) (hRun := hRun)
  dsimp only at hRunInv
  have hCanonicalInv : A⁻¹ ∈ canonicalWords n (r + 1) :=
    (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).inv A hCanonical
  have hNotInv : a⁻¹ ^ n ∉ (⋃ k ≤ r + 1, relators n k) := by
    intro hMem
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨hkr, hRel⟩ := Set.mem_iUnion.mp hk
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n k := by
      by_cases hCurrent : k = r + 1
      · subst k
        exact relators_inv_of_core n (r + 1) (by omega) (by omega) hCore _ hRel
      · exact (hCore k (by omega)).rel_inv _ hRel
    rw [inv_pow, inv_inv] at hBack
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkr, hBack⟩⟩)
  have hcInv : c⁻¹ ^ n ∈ relators n (r + 1) := by
    simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (c ^ n) hc
  have hMarkerInv : (List.replicate 15 c⁻¹.toWord).flatten <:+: a⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate] using invRev_isInfix hMarker
  have hMirror (U : Finset (Fin Ns)) : (U.image Fin.rev).image Fin.rev = U := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev]
    change Finset.image id U = U
    exact Finset.image_id
  have hInvLong : ∀ U : Finset (Fin Ns), ∀ k ∈ U,
      47 * (((FreeGroup.mk (signedOcc (U.image Fin.rev) k.rev).2.1)⁻¹ *
        (signedRoots (U.image Fin.rev) k.rev)⁻¹ *
        FreeGroup.mk (signedOcc (U.image Fin.rev) k.rev).2.1).toWord.length) ≤
          (FreeGroup.invRev (signedOcc (U.image Fin.rev) k.rev).2.1).length := by
    intro U k hk
    have h := hProcessedLong (U.image Fin.rev) k.rev (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    rw [(hRun.signed.side (U.image Fin.rev) k.rev).period_length] at h
    have hInvLength := (hRunInv.signed.side U k).period_length
    simpa only [hInvLength, FreeGroup.invRev_length] using h
  have hInvNoInterior : ∀ k ∈ T.image Fin.rev, k ≤ j.rev ∨ i.rev ≤ k := by
    intro k hk
    obtain ⟨old, hOld, rfl⟩ := Finset.mem_image.mp hk
    rcases hNoInterior old hOld with hLeft | hRight
    · exact Or.inr (Fin.rev_le_rev.mpr hLeft)
    · exact Or.inl (Fin.rev_le_rev.mpr hRight)
  have hSourceInv : C⁻¹.toWord = FreeGroup.invRev common ++ FreeGroup.invRev tailC := by
    simp only [FreeGroup.toWord_inv, hSource, FreeGroup.invRev_append]
  have hCompareInv : A⁻¹.toWord = FreeGroup.invRev common ++ FreeGroup.invRev tailA := by
    simp only [FreeGroup.toWord_inv, hCompare, FreeGroup.invRev_append]
  have hPowerInv : (words T)⁻¹.toWord = FreeGroup.invRev S ++
      (List.replicate 14 a⁻¹.toWord).flatten ++ FreeGroup.invRev P := by
    simp only [FreeGroup.toWord_inv, hPower, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hSmallInv : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a⁻¹.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMax, b, K, hb, hPeriod, hLong⟩
    obtain ⟨hbInv, hbLength, ⟨J, hPeriodInv⟩, _⟩ := inverse_rank_fractional_period_properties
      m n hm hn hbound (r + 1) (by omega) hCore b hb u K hPeriod
    have hMaxInv := hMax.inv m n hm hn hbound (r + 1) hCore
    have hInverseWord : (FreeGroup.mk (List.replicate 14 a⁻¹.toWord).flatten)⁻¹ =
        FreeGroup.mk (List.replicate 14 a.toWord).flatten := by
      simp only [FreeGroup.inv_mk, invRev_flatten_replicate,
        FreeGroup.toWord_inv, FreeGroup.invRev_invRev]
    rw [hInverseWord] at hMaxInv
    have hRInv : FreeGroup.invRev R ≠ [] := by
      intro hNil
      have hLength := congrArg List.length hNil
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hR (List.length_eq_zero_iff.mp hLength)
    have hLInv : FreeGroup.invRev L ≠ [] := by
      intro hNil
      have hLength := congrArg List.length hNil
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hL (List.length_eq_zero_iff.mp hLength)
    apply hSmall
    exact ⟨FreeGroup.invRev R, FreeGroup.invRev u, FreeGroup.invRev L, hRInv, hLInv,
      hMaxInv, (FreeGroup.mk u)⁻¹ * b⁻¹ * FreeGroup.mk u, J, hbInv, hPeriodInv,
      by simpa only [hbLength, FreeGroup.invRev_length] using hLong⟩
  have hILength := congrArg List.length (((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1.symm.trans hPower)
  have hJLength := congrArg List.length (((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T j).maximal).2.1.symm.trans hPower)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hILength hJLength
  exact current_marker_product_source_prefix_contradiction (hRun := hRunInv)
    hm hn hbound hr hprev A⁻¹ a⁻¹ c⁻¹ hCanonicalInv ha.inv (hcan.inv_of_core hCore)
    hNotInv hcInv hMarkerInv (FreeGroup.invRev common) (FreeGroup.invRev tailC)
    (FreeGroup.invRev tailA) hSourceInv hCompareInv hInvLong (T.image Fin.rev) j.rev i.rev
    (Fin.rev_lt_rev.mpr hij) hInvNoInterior
    (by simpa only [ite_eq_left j.rev.isLt, ← Fin.val_rev, Fin.rev_rev] using hj)
    (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using hSourceStart)
    (FreeGroup.invRev S) (FreeGroup.invRev P)
    (by simpa only [hMirror] using hPowerInv)
    (by simp only [hMirror, Fin.rev_rev, FreeGroup.invRev_length]; omega)
    (by simp only [hMirror, Fin.rev_rev, FreeGroup.toWord_inv, FreeGroup.invRev_length]; omega)
    hSmallInv

end

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.ChosenBoundaryObserver
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerExtremePersistence

/-! # Actual source prefixes and suffixes at missing held endpoints in every rank -/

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

include hRun in
theorem rank_first_processed_prefix_before_chosen_cap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (T : Finset (Fin Ns)) (i : Fin Ns) (hi : i ∈ T) (hFirst : ∀ k ∈ T, i ≤ k)
    (P Q : FreeGroup (Fin m))
    (hChosen : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words {i})
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 (familyRoots ∅ i) P Q)
    :
    ∃ Z cap tailC : List (Fin m × Bool),
      C.toWord = Z ++ tailC ∧
      (words T).toWord = Z ++ cap ++ (signedOcc T i).2.1 ++ (signedOcc T i).2.2 ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: cap) ∧
      Z.length ≤ (familyOcc ∅ i).1.length ∧ Z.length ≤ P.toWord.length := by
  classical
  have hcore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  have hActive : i ∈ Finset.univ \ (∅ : Finset (Fin Ns)) := by simp
  have hStage := hRun.family.stage ∅
  obtain ⟨K, hPeriod⟩ := hStage.fractional i hActive
  have hOld : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n (r + 1) (familyOcc ∅ i).1
        ((familyRoots ∅ i ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ i).2.1).toWord
        (words {i}) p d₁ d₂ d₃ e (signedRoots {i} i) middle tail
          (signedOcc {i} i) (familyRoots ∅ i).toWord.length := by
    simpa only [Finset.erase_singleton, hStage.period_length i hActive] using
      hRun.signed.processed_diagram {i} i (Finset.mem_singleton_self i)
  obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, _hR, _hE, hFresh, _hSelected, _hESelected⟩ :=
    hChosen.exists_diagram_at_observer_with_right_triangle hm hn hbound (by omega) hcore
      (words {i}) (familyRoots ∅ i) P Q
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
      (hRun.family.stage {i}).canonical (hStage.relator i hActive) K hPeriod
      (hStage.upper_le_n_sub_fortysix hActive) (signedOcc {i} i) (signedRoots {i} i) hOld
  have hLeftEq := hRun.signed.left_context_eq_singleton_of_first_processed i T hi hFirst
  have hSourceWord : C.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++
      (familyOcc ∅ i).2.2 := by
    simpa only [hRun.family.source] using
      ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hStage.maximal i hActive)).2.1
  have hSourcePrefix : P.toWord <+: C.toWord :=
    ⟨d₁.toWord ++ (familyOcc ∅ i).2.1 ++ (familyOcc ∅ i).2.2,
      by simpa only [hFresh.left, List.append_assoc] using hSourceWord.symm⟩
  have hSingletonWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hFresh.maximal).2.1
  have hObserverPrefix : (signedOcc {i} i).1 <+: (words {i}).toWord :=
    ⟨(signedOcc {i} i).2.1 ++ (signedOcc {i} i).2.2,
      by simpa only [List.append_assoc] using hSingletonWord.symm⟩
  have hPPrefix : P.toWord <+: (words {i}).toWord :=
    ⟨d₃.toWord ++ middle ++ (e₃.toWord ++ Q.toWord),
      by simpa only [List.append_assoc] using hFresh.word.symm⟩
  have hRawPrefix : P.toWord ++ d₃.toWord <+: (words {i}).toWord :=
    ⟨middle ++ (e₃.toWord ++ Q.toWord),
      by simpa only [List.append_assoc] using hFresh.word.symm⟩
  have hOldLength := congrArg List.length hFresh.left
  simp only [List.length_append] at hOldLength
  obtain ⟨common, cap, hCommonSource, hCommonCap, hCapFactor, hCommonBound, hPBound⟩ :
      ∃ common cap : List (Fin m × Bool), common <+: C.toWord ∧
        common ++ cap = (signedOcc T i).1 ∧ cap <:+: d₃.toWord ∧
        common.length ≤ (familyOcc ∅ i).1.length ∧ common.length ≤ P.toWord.length := by
    by_cases hPBefore : P.toWord.length ≤ (signedOcc {i} i).1.length
    · obtain ⟨cap, hCap⟩ := List.prefix_of_prefix_length_le hPPrefix hObserverPrefix hPBefore
      obtain ⟨tail, hTail⟩ := List.prefix_of_prefix_length_le hObserverPrefix hRawPrefix
        (by simpa only [List.length_append] using hFresh.contains_start)
      have hFactor : cap <+: d₃.toWord := ⟨tail, by
        apply List.append_cancel_left (as := P.toWord)
        simpa only [← hCap, List.append_assoc] using hTail⟩
      exact ⟨P.toWord, cap, hSourcePrefix, hCap.trans hLeftEq.symm, hFactor.isInfix,
        by omega, le_rfl⟩
    · have hPrefixP := List.prefix_of_prefix_length_le hObserverPrefix hPPrefix
        (by omega : (signedOcc {i} i).1.length ≤ P.toWord.length)
      refine ⟨(signedOcc T i).1, [], ?_, by simp, List.nil_infix, ?_, ?_⟩
      · rw [hLeftEq]
        exact hPrefixP.trans hSourcePrefix
      · rw [hLeftEq]
        omega
      · rw [hLeftEq]
        omega
  have hCurrentWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  obtain ⟨tailC, hTailC⟩ := hCommonSource
  refine ⟨common, cap, tailC, hTailC.symm, ?_,
    (fun b hb => not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega)
      d₃ (IsCanonicalTriangle.free hFresh.triangle).2.2 cap hCapFactor b hb), hCommonBound, hPBound⟩
  simpa only [← hCommonCap, List.append_assoc] using hCurrentWord

include hRun in
theorem rank_last_processed_suffix_before_chosen_cap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (T : Finset (Fin Ns)) (i : Fin Ns) (hi : i ∈ T) (hLast : ∀ k ∈ T, k ≤ i)
    (P Q : FreeGroup (Fin m))
    (hChosen : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words {i})
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 (familyRoots ∅ i) P Q)
    :
    ∃ Z cap headC : List (Fin m × Bool),
      C.toWord = headC ++ Z ∧
      (words T).toWord = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ cap ++ Z ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: cap) ∧
      Z.length ≤ (familyOcc ∅ i).2.2.length ∧ Z.length ≤ Q.toWord.length := by
  classical
  have hcore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  have hActive : i ∈ Finset.univ \ (∅ : Finset (Fin Ns)) := by simp
  have hStage := hRun.family.stage ∅
  obtain ⟨K, hPeriod⟩ := hStage.fractional i hActive
  have hOld : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n (r + 1) (familyOcc ∅ i).1
        ((familyRoots ∅ i ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ i).2.1).toWord
        (words {i}) p d₁ d₂ d₃ e (signedRoots {i} i) middle tail
          (signedOcc {i} i) (familyRoots ∅ i).toWord.length := by
    simpa only [Finset.erase_singleton, hStage.period_length i hActive] using
      hRun.signed.processed_diagram {i} i (Finset.mem_singleton_self i)
  obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hR, hE, hFresh, _hDSelected, _hSelected⟩ :=
    hChosen.exists_diagram_at_observer_with_right_triangle hm hn hbound (by omega) hcore
      (words {i}) (familyRoots ∅ i) P Q
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
      (hRun.family.stage {i}).canonical (hStage.relator i hActive) K hPeriod
      (hStage.upper_le_n_sub_fortysix hActive) (signedOcc {i} i) (signedRoots {i} i) hOld
  have hRightEq := hRun.signed.right_context_eq_singleton_of_last_processed i T hi hLast
  have hSourceWord : C.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++
      (familyOcc ∅ i).2.2 := by
    simpa only [hRun.family.source] using
      ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hStage.maximal i hActive)).2.1
  have hSourceSuffix : Q.toWord <:+ C.toWord :=
    ⟨(familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ e₂.toWord,
      by simpa only [hR, List.append_assoc] using hSourceWord.symm⟩
  have hSingletonWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hFresh.maximal).2.1
  have hObserverSuffix : (signedOcc {i} i).2.2 <:+ (words {i}).toWord :=
    ⟨(signedOcc {i} i).1 ++ (signedOcc {i} i).2.1, hSingletonWord.symm⟩
  have hQSuffix : Q.toWord <:+ (words {i}).toWord :=
    ⟨P.toWord ++ d₃.toWord ++ middle ++ e₃.toWord,
      by simpa only [List.append_assoc] using hFresh.word.symm⟩
  have hRawSuffix : e₃.toWord ++ Q.toWord <:+ (words {i}).toWord :=
    ⟨P.toWord ++ d₃.toWord ++ middle,
      by simpa only [List.append_assoc] using hFresh.word.symm⟩
  have hTailFits : (signedOcc {i} i).2.2.length ≤ (e₃.toWord ++ Q.toWord).length := by
    have hOutLength := congrArg List.length hFresh.word
    have hObsLength := congrArg List.length hSingletonWord
    have hCut := hFresh.contains_end
    simp only [List.length_append] at hOutLength hObsLength ⊢
    omega
  have hOldLength := congrArg List.length hR
  simp only [List.length_append] at hOldLength
  obtain ⟨common, cap, hCommonSource, hCapCommon, hCapFactor, hCommonBound, hQBound⟩ :
      ∃ common cap : List (Fin m × Bool), common <:+ C.toWord ∧
        cap ++ common = (signedOcc T i).2.2 ∧ cap <:+: e₃.toWord ∧
        common.length ≤ (familyOcc ∅ i).2.2.length ∧ common.length ≤ Q.toWord.length := by
    by_cases hQBefore : Q.toWord.length ≤ (signedOcc {i} i).2.2.length
    · obtain ⟨cap, hCap⟩ := List.suffix_of_suffix_length_le hQSuffix hObserverSuffix hQBefore
      obtain ⟨head, hHead⟩ := List.suffix_of_suffix_length_le hObserverSuffix hRawSuffix hTailFits
      have hFactor : cap <:+ e₃.toWord := ⟨head, by
        apply List.append_cancel_right (bs := Q.toWord)
        simpa only [← hCap, List.append_assoc] using hHead⟩
      exact ⟨Q.toWord, cap, hSourceSuffix, hCap.trans hRightEq.symm, hFactor.isInfix,
        by omega, le_rfl⟩
    · have hSuffixQ := List.suffix_of_suffix_length_le hObserverSuffix hQSuffix
        (by omega : (signedOcc {i} i).2.2.length ≤ Q.toWord.length)
      refine ⟨(signedOcc T i).2.2, [], ?_, by simp, List.nil_infix, ?_, ?_⟩
      · rw [hRightEq]
        exact hSuffixQ.trans hSourceSuffix
      · rw [hRightEq]
        omega
      · rw [hRightEq]
        omega
  have hCurrentWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  obtain ⟨headC, hHeadC⟩ := hCommonSource
  refine ⟨common, cap, headC, hHeadC.symm, ?_,
    (fun b hb => not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega)
      e₃ hE.free.2.2 cap hCapFactor b hb), hCommonBound, hQBound⟩
  simpa only [← hCapCommon, List.append_assoc] using hCurrentWord

end

end BurnsideX.Proof

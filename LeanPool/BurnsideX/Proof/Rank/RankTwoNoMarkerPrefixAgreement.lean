/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankTwoNonemptyCorrectionPerimeters
public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerFromSixteen
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunReflection
public import LeanPool.BurnsideX.Proof.Rank.SuccessorNormalizationIngredients

/-! # Actual rank-two winner agreement across a marker-free common block -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Read the universal rank-two power exclusion at its actual literal
constant marker. This is the same short/long-root split used by
`rankTwo_fraction_mem_canonicalWords_one`. -/
theorem rank_two_power_avoids_constant_fifteen
    {m n : ℕ} (hn : 0 < n)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2)
    (letter : Fin m × Bool) (J : ℕ) :
    ¬List.replicate 15 letter <:+: (List.replicate J b.toWord).flatten := by
  intro hRun
  have hPrimitive := (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) b hb).1
  have hNotOne := relator_not_mem_earlier_of_definition n 2 (by omega) (by omega) (b ^ n) hb
  by_cases hLength : 15 ≤ b.toWord.length
  · obtain ⟨root, _hRootPrimitive, _hRootLong, hPower, _hCanonical, hNoPowers⟩ :=
      (mem_relators_two_iff n (b ^ n)).mp hb
    have hRoot : b = root := pow_left_injective (by omega : n ≠ 0) hPower
    rw [← hRoot] at hNoPowers
    let c : FreeGroup (Fin m) := FreeGroup.mk [letter]
    have hCWord : c.toWord = [letter] := by
      rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq]
    have hCCyclic : FreeGroup.IsCyclicallyReduced c.toWord := by
      rw [hCWord]
      exact FreeGroup.IsCyclicallyReduced.singleton
    have hCNe : c ≠ 1 := by
      intro hOne
      have h := congrArg FreeGroup.toWord hOne
      simp only [hCWord, FreeGroup.toWord_one, List.cons_ne_nil] at h
    apply hNoPowers c hCCyclic hCNe
    exact isCyclicPowerSubword_of_infix_repetitions J
      (by simpa only [hCWord, List.flatten_replicate_singleton] using hRun)
      (by simpa only [hCWord, List.flatten_replicate_singleton, List.length_replicate] using
          hLength)
  · have hShort := constant_run_overlap_lt_period b.toWord (List.replicate 15 letter)
      J 15 letter (primitive_word_not_constant_of_pow_absent n 1 le_rfl b hPrimitive hNotOne)
      hRun (List.infix_refl _)
    simp only [List.length_replicate] at hShort
    omega

theorem rank_two_power_avoids_period_containing_constant_fifteen
    {m n : ℕ} (hn : 0 < n)
    (a b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2)
    (letter : Fin m × Bool)
    (hMarker : List.replicate 15 letter <:+: a.toWord) (J : ℕ) :
    ¬a.toWord <:+: (List.replicate J b.toWord).flatten :=
  fun hSub => rank_two_power_avoids_constant_fifteen hn b hb letter J (hMarker.trans hSub)

section

variable {m n N M : ℕ} {A B : FreeGroup (Fin m)}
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
    (hRun : RankWinnerRunHypotheses m n 2 N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n 2 M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (hPeriodAvoids : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ∀ J : ℕ,
      ¬a.toWord <:+: (List.replicate J b.toWord).flatten)
    (P Qold Qnew : List (Fin m × Bool))
    (hA : A.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ Qold)
    (hB : B.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ Qnew)
    (j : Fin N) (hj : (familyOcc ∅ j).1.length ≤ P.length)

namespace rank_two_winner_choices_agree_before_common_three_periods_without_current_marker

include hRun hOtherRun hm hn hbound hprev a P Qold Qnew hA hB j hj in
private theorem prefix_agreement_of_nonconstant_gap
    (_ : 0 < a.toWord.length)
    (hNonconstant : ∀ (c : Fin m × Bool), a.toWord ≠ List.replicate a.toWord.length c)
    (hBlockTail : (List.replicate 3 a.toWord).flatten = (List.replicate 2 a.toWord).flatten ++
      (List.replicate 1 a.toWord).flatten)
    (hCommonSplit : (List.replicate 2 a.toWord).flatten = (List.replicate 1 a.toWord).flatten
      ++ a.toWord)
    (hRightStart : ∀ (D b : FreeGroup (Fin m)) (tail L u R : List (Fin m × Bool)) (J : ℕ),
      D.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ tail →
        D.toWord = L ++ u ++ R →
          b ^ n ∈ relators n 2 →
            u <+: (List.replicate J b.toWord).flatten →
              16 * b.toWord.length ≤ u.length → P.length < L.length → P.length + 2 *
      a.toWord.length < L.length)
    (hActive : ∀ (i : Fin N), i ∈ Finset.univ \ ∅)
    (hOtherActive : ∀ (i : Fin M), i ∈ Finset.univ \ ∅)
    (hMax : ∀ (i : Fin N), IsMaximalRankOccurrence n 2 A (familyOcc ∅ i).1 (familyOcc ∅ i).2.1
      (familyOcc ∅ i).2.2)
    (hOtherMax : ∀ (i : Fin M), IsMaximalRankOccurrence n 2 B (otherFamilyOcc ∅ i).1
      (otherFamilyOcc ∅ i).2.1 (otherFamilyOcc ∅ i).2.2)
    (hEndOld : ∀ (i : Fin N),
      (familyOcc ∅ i).1.length ≤ P.length →
        (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + a.toWord.length)
    (hEndNew : ∀ (i : Fin M),
      (otherFamilyOcc ∅ i).1.length ≤ P.length →
        (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length +
      a.toWord.length) :
    let labels : Finset (Fin N) := {i | (familyOcc ∅ i).1.length ≤ P.length}
    ∀ (hNonempty : labels.Nonempty),
    let boundary : Fin N := labels.max' hNonempty
    let K : ℕ := (↑boundary : ℕ)
    ∀ (hKN : K + 1 ≤ N),
    ∀ (_ : (familyOcc ∅ boundary).1.length ≤ P.length),
    ∀ (_ : ∀ (i : Fin N), (↑i : ℕ) < K + 1 → (familyOcc ∅ i).1.length ≤ P.length),
    ∀ (_ : ∀ (i : Fin N), K + 1 ≤ (↑i : ℕ) → P.length < (familyOcc ∅ i).1.length),
    let common : List (Fin m × Bool) := P ++ (List.replicate 2 a.toWord).flatten
    let tailOld : List (Fin m × Bool) := (List.replicate 1 a.toWord).flatten ++ Qold
    let tailNew : List (Fin m × Bool) := (List.replicate 1 a.toWord).flatten ++ Qnew
    ∀ (_ : A.toWord = common ++ tailOld),
    ∀ (otherBoundary : Fin M),
    ∀ (remaining : List (Fin m × Bool)),
    ∀ (_ : (↑otherBoundary : ℕ) = (↑boundary : ℕ)),
    ∀ (_ : common = (familyOcc ∅ boundary).1 ++ (familyOcc ∅ boundary).2.1 ++ remaining),
    ∀ (_ : (familyOcc ∅ boundary).2.2 = remaining ++ tailOld),
    ∀ (_ : otherFamilyOcc ∅ otherBoundary = ((familyOcc ∅ boundary).1, (familyOcc ∅
      boundary).2.1, remaining ++ tailNew)),
    ∀ (hKM : K + 1 ≤ M),
    ∀ (_ : Fin.castLE hKN (Fin.last K) = boundary),
    ∀ (_ : Fin.castLE hKM (Fin.last K) = otherBoundary),
    ∀ (_ : ∀ (q : Fin (K + 1)),
      (signedOcc ∅ (Fin.castLE hKN q)).1 = (otherSignedOcc ∅ (Fin.castLE hKM q)).1 ∧
        (signedOcc ∅ (Fin.castLE hKN q)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM q)).2.1 ∧
          signedRoots ∅ (Fin.castLE hKN q) = otherSignedRoots ∅ (Fin.castLE hKM q)),
    ∀ (_ : ∀ (i : Fin M), (↑i : ℕ) < K + 1 → (otherFamilyOcc ∅ i).1.length ≤ P.length),
    ∀ (_ : ∀ (i : Fin M), K + 1 ≤ (↑i : ℕ) → P.length < (otherFamilyOcc ∅ i).1.length),
    ∃ j' : Fin M, j'.val = j.val ∧ choice j.val = otherChoice j'.val := by
  classical
  intro labels hNonempty boundary K hKN hBoundaryStart hLeft hRight common tailOld tailNew
    hAcommon otherBoundary remaining hValue hCommon hOldRight hMark hKM hBoundary
    hOtherBoundary hInitial hOtherLeft hOtherRight
  have hGapNonconstant : ¬∃ letter : Fin m × Bool, remaining = List.replicate remaining.length
      letter := by
    have hWord : A.toWord = ((familyOcc ∅ boundary).1 ++ (familyOcc ∅ boundary).2.1) ++
        remaining ++ tailOld := by simpa only [← hCommon, List.append_assoc] using hAcommon
    have hThird : A.toWord = (P ++ (List.replicate 1 a.toWord).flatten) ++ a.toWord ++ tailOld :=
        by
      simpa only [common, hCommonSplit, List.append_assoc] using hAcommon
    have hBound := hEndOld boundary hBoundaryStart
    have hThirdIn : a.toWord <:+: remaining := isInfix_of_literal_interval_containment A.toWord
      (P ++ (List.replicate 1 a.toWord).flatten) a.toWord tailOld
      ((familyOcc ∅ boundary).1 ++ (familyOcc ∅ boundary).2.1) remaining tailOld
      hThird hWord (by
        simp only [List.length_append, PowerRemainder.length_flatten_replicate]
        omega)
      (by have hLen := congrArg List.length hCommon
          simp only [common,
            List.length_append, PowerRemainder.length_flatten_replicate] at hLen ⊢
          omega)
    rintro ⟨letter, hConstant⟩
    have hFactorConstant : a.toWord <:+: List.replicate remaining.length letter := by
      rw [← hConstant]
      exact hThirdIn
    exact hNonconstant letter (eq_replicate_of_infix_constant_run hFactorConstant)
  have hRightOld : (signedOcc ∅ (Fin.castLE hKN (Fin.last K))).2.2 = remaining ++ tailOld := by
    simpa only [hBoundary, ((hRun.signed.side ∅ boundary).unprocessed (by simp)).1] using
        hOldRight
  have hRightNew : (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).2.2 = remaining ++ tailNew :=
      by
    rw [((hOtherRun.signed.side ∅ _).unprocessed (by simp)).1, hOtherBoundary, hMark]
  have hUpper (T : Finset (Fin N)) (i : Fin N) (hi : i ∉ T) :
      (familyOcc T i).2.1.length ≤ (n - 46) * (familyRoots T i).toWord.length := by
    have hActive : i ∈ Finset.univ \ T := by simpa only [Finset.mem_sdiff, Finset.mem_univ,
        true_and] using hi
    simpa only [(hRun.family.stage T).period_length i hActive] using
      (hRun.family.stage T).upper_le_n_sub_fortysix hActive
  have hCubes := rank_two_signed_complete_prefix_cubes hRun.signed hOtherRun.signed hUpper
    hm hn hbound hprev hKN hKM hInitial remaining tailOld tailNew hGapNonconstant hRightOld
        hRightNew
  have hClose {J : ℕ} (D : FreeGroup (Fin m)) (tail : List (Fin m × Bool))
      (marks : Fin J → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
      (edges : Fin J → Fin J → Prop)
      (hWord : D.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ tail)
      (hMaxima : ∀ i, IsMaximalRankOccurrence n 2 D (marks i).1 (marks i).2.1 (marks i).2.2)
      (hConstant : ∀ i k : Fin J, i < k → edges i k → ∀ G : List (Fin m × Bool),
        (marks k).1 = (marks i).1 ++ (marks i).2.1 ++ G →
        ∃ letter : Fin m × Bool, G = List.replicate G.length letter)
      (hLeftCuts : ∀ i : Fin J, i.val < K + 1 →
        (marks i).1.length + (marks i).2.1.length < P.length + a.toWord.length)
      (hRightCuts : ∀ i : Fin J, K + 1 ≤ i.val → P.length + 2 * a.toWord.length <
          (marks i).1.length) :
      ∀ i k : Fin J, i ⋖ k → i.val < K + 1 → K + 1 ≤ k.val → ¬edges i k := by
    intro i k hik hi hk hEssential
    have hEnd := hLeftCuts i hi
    have hStart := hRightCuts k hk
    have hWi := ((isMaximalRankOccurrence_iff n 2 D _ _ _).mp (hMaxima i)).2.1
    have hWk := ((isMaximalRankOccurrence_iff n 2 D _ _ _).mp (hMaxima k)).2.1
    obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le
      (show (marks i).1 ++ (marks i).2.1 <+: D.toWord from ⟨(marks i).2.2, hWi.symm⟩)
      (show (marks k).1 <+: D.toWord from ⟨(marks k).2.1 ++ (marks k).2.2, by
        simpa only [List.append_assoc] using hWk.symm⟩)
      (by simp only [List.length_append]; omega)
    have hGap : (marks k).1 = (marks i).1 ++ (marks i).2.1 ++ G := hG.symm
    have hGapWord : D.toWord = ((marks i).1 ++ (marks i).2.1) ++ G ++
        ((marks k).2.1 ++ (marks k).2.2) := by simpa only [hGap, List.append_assoc] using hWk
    have hThird : D.toWord = (P ++ (List.replicate 1 a.toWord).flatten) ++ a.toWord ++
        ((List.replicate 1 a.toWord).flatten ++ tail) := by
      simpa only [hBlockTail, hCommonSplit, List.append_assoc] using hWord
    have hFactor : a.toWord <:+: G := isInfix_of_literal_interval_containment D.toWord
      (P ++ (List.replicate 1 a.toWord).flatten) a.toWord ((List.replicate 1 a.toWord).flatten ++
          tail)
      ((marks i).1 ++ (marks i).2.1) G ((marks k).2.1 ++ (marks k).2.2)
      hThird hGapWord (by
        simp only [List.length_append, PowerRemainder.length_flatten_replicate]
        omega)
      (by have hLen := congrArg List.length hGap
          simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLen ⊢
          omega)
    obtain ⟨letter, hLetter⟩ := hConstant i k hik.lt hEssential G hGap
    have hFactorConstant : a.toWord <:+: List.replicate G.length letter := by
      rw [← hLetter]
      exact hFactor
    exact hNonconstant letter (eq_replicate_of_infix_constant_run hFactorConstant)
  have hClosedOld := hClose A Qold (familyOcc ∅) interacts hA hMax
    (by
      intro i k hik hEssential G hGap
      obtain ⟨letter, hConstant, _hBalanced⟩ := rank_two_essential_gap_is_balanced_constant
        hm hn hbound hprev hRun.family hRun.signed hRun.policy i k hik hEssential G
        (by simpa only [((hRun.signed.side ∅ i).unprocessed (by simp)).1,
          ((hRun.signed.side ∅ k).unprocessed (by simp)).1] using hGap)
      exact ⟨letter, hConstant⟩)
    (fun i hi => hEndOld i (hLeft i hi))
    (by
      intro i hi
      obtain ⟨J, hFraction⟩ := (hRun.family.stage ∅).fractional i (hActive i)
      apply hRightStart A (familyRoots ∅ i) Qold _ _ _ J hA
        (((isMaximalRankOccurrence_iff n 2 A _ _ _).mp (hMax i)).2.1)
        ((hRun.family.stage ∅).relator i (hActive i)) hFraction
      · simpa only [← (hRun.family.stage ∅).period_length i (hActive i)] using
          (hRun.family.stage ∅).sixteen_periods (hActive i)
      · exact hRight i hi)
  have hClosedNew := hClose B Qnew (otherFamilyOcc ∅) otherInteracts hB hOtherMax
    (by
      intro i k hik hEssential G hGap
      obtain ⟨letter, hConstant, _hBalanced⟩ := rank_two_essential_gap_is_balanced_constant
        hm hn hbound hprev hOtherRun.family hOtherRun.signed hOtherRun.policy i k hik hEssential G
        (by simpa only [((hOtherRun.signed.side ∅ i).unprocessed (by simp)).1,
          ((hOtherRun.signed.side ∅ k).unprocessed (by simp)).1] using hGap)
      exact ⟨letter, hConstant⟩)
    (fun i hi => hEndNew i (hOtherLeft i hi))
    (by
      intro i hi
      obtain ⟨J, hFraction⟩ := (hOtherRun.family.stage ∅).fractional i (hOtherActive i)
      apply hRightStart B (otherFamilyRoots ∅ i) Qnew _ _ _ J hB
        (((isMaximalRankOccurrence_iff n 2 B _ _ _).mp (hOtherMax i)).2.1)
        ((hOtherRun.family.stage ∅).relator i (hOtherActive i)) hFraction
      · simpa only [← (hOtherRun.family.stage ∅).period_length i (hOtherActive i)] using
          (hOtherRun.family.stage ∅).sixteen_periods (hOtherActive i)
      · exact hOtherRight i hi)
  have hAgreement := rank_winner_choices_eq_of_matching_closed_prefix
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (r := 2) (hr := le_rfl)
    (triangles := triangles) (hprev := hprev) (hRun := hRun) (hOtherRun := hOtherRun)
    (hKN := hKN) (hKM := hKM)
    (hCube := fun T q => (hCubes T).choose_spec.2.2 q)
    (hClosedOld := hClosedOld) (hClosedNew := hClosedNew)
  have hjBoundary : j ≤ boundary := Finset.le_max' labels j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  let q : Fin (K + 1) := ⟨j.val, by
    change j.val ≤ boundary.val at hjBoundary
    dsimp only [K]
    omega⟩
  exact ⟨Fin.castLE hKM q, rfl, hAgreement q⟩

end rank_two_winner_choices_agree_before_common_three_periods_without_current_marker

open rank_two_winner_choices_agree_before_common_three_periods_without_current_marker

include hRun hOtherRun hm hn hbound hprev a ha hcan hnot hNoMarker hPeriodAvoids P Qold Qnew hA
    hB j hj in
theorem rank_two_winner_choices_agree_before_common_three_periods_without_current_marker :
    ∃ j' : Fin M, j'.val = j.val ∧ choice j.val = otherChoice j'.val := by
  classical
  have hCore : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have haPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hNotOne : a ^ n ∉ (⋃ k ≤ 1, relators n k) := by
    intro hMem
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨hk1, hRel⟩ := Set.mem_iUnion.mp hk
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨by omega, hRel⟩⟩)
  have hNonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl a ha hNotOne
  have hBlockHead : (List.replicate 3 a.toWord).flatten =
      (List.replicate 1 a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten := by
    rw [show 3 = 1 + 2 from rfl, List.replicate_add, List.flatten_append]
  have hBlockTail : (List.replicate 3 a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate 1 a.toWord).flatten := by
    rw [show 3 = 2 + 1 from rfl, List.replicate_add, List.flatten_append]
  have hCommonSplit : (List.replicate 2 a.toWord).flatten =
      (List.replicate 1 a.toWord).flatten ++ a.toWord := by
    rw [show 2 = 1 + 1 from rfl, List.replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
  have hLeftEnd (D b : FreeGroup (Fin m)) (tail L u R : List (Fin m × Bool))
      (J : ℕ) (hD : D.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ tail)
      (hOccurrence : D.toWord = L ++ u ++ R) (hb : b ^ n ∈ relators n 2)
      (hFraction : u <+: (List.replicate J b.toWord).flatten) (hStart : L.length ≤ P.length) :
      L.length + u.length < P.length + a.toWord.length := by
    by_contra hEnd
    have hFirst : D.toWord = P ++ a.toWord ++ ((List.replicate 2 a.toWord).flatten ++ tail) := by
      simpa only [hBlockHead, List.replicate_one, List.flatten_singleton, List.append_assoc] using
          hD
    have hFactor : a.toWord <:+: u := isInfix_of_literal_interval_containment D.toWord
      P a.toWord ((List.replicate 2 a.toWord).flatten ++ tail) L u R hFirst hOccurrence
      hStart (by omega)
    exact hPeriodAvoids b hb J (hFactor.trans hFraction.isInfix)
  have hRightStart (D b : FreeGroup (Fin m)) (tail L u R : List (Fin m × Bool))
      (J : ℕ) (hD : D.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ tail)
      (hOccurrence : D.toWord = L ++ u ++ R) (hb : b ^ n ∈ relators n 2)
      (hFraction : u <+: (List.replicate J b.toWord).flatten)
      (hLong : 16 * b.toWord.length ≤ u.length) (hStart : P.length < L.length) :
      P.length + 2 * a.toWord.length < L.length := by
    have hEnd : P.length + (List.replicate 3 a.toWord).flatten.length ≤ L.length + u.length := by
      by_contra hNot
      have hBody : u <:+: (List.replicate 3 a.toWord).flatten :=
        isInfix_of_literal_interval_containment D.toWord L u R P
          (List.replicate 3 a.toWord).flatten tail hOccurrence hD hStart.le (by omega)
      have hCopies : (List.replicate 16 b.toWord).flatten <+: u :=
        List.prefix_of_prefix_length_le
          (flatten_replicate_prefix b.toWord (Nat.le_max_left 16 J))
          (hFraction.trans (flatten_replicate_prefix b.toWord (Nat.le_max_right 16 J)))
          (by simpa only [PowerRemainder.length_flatten_replicate] using hLong)
      exact hNoMarker b hb (isCyclicPowerSubword_of_sixteen_current_periods (s := 2) hm hn hbound
        (by omega) hCore a b ha hcan.cyclicallyReduced hnot hb 3 (hCopies.isInfix.trans hBody))
    by_contra hBefore
    have hThird : D.toWord = (P ++ (List.replicate 2 a.toWord).flatten) ++ a.toWord ++ tail := by
      simpa only [hBlockTail, List.replicate_one, List.flatten_singleton, List.append_assoc] using
          hD
    have hFactor : a.toWord <:+: u := isInfix_of_literal_interval_containment D.toWord
      (P ++ (List.replicate 2 a.toWord).flatten) a.toWord tail L u R hThird hOccurrence
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hEnd ⊢; omega)
    exact hPeriodAvoids b hb J (hFactor.trans hFraction.isInfix)
  have hActive (i : Fin N) : i ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hOtherActive (i : Fin M) : i ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hMax (i : Fin N) : IsMaximalRankOccurrence n 2 A
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hRun.family.source] using (hRun.family.stage ∅).maximal i (hActive i)
  have hOtherMax (i : Fin M) : IsMaximalRankOccurrence n 2 B
      (otherFamilyOcc ∅ i).1 (otherFamilyOcc ∅ i).2.1 (otherFamilyOcc ∅ i).2.2 := by
    simpa only [hOtherRun.family.source] using (hOtherRun.family.stage ∅).maximal i (hOtherActive i)
  have hEndOld (i : Fin N) (hi : (familyOcc ∅ i).1.length ≤ P.length) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + a.toWord.length := by
    obtain ⟨J, hFraction⟩ := (hRun.family.stage ∅).fractional i (hActive i)
    exact hLeftEnd A (familyRoots ∅ i) Qold _ _ _ J hA
      (((isMaximalRankOccurrence_iff n 2 A _ _ _).mp (hMax i)).2.1)
      ((hRun.family.stage ∅).relator i (hActive i)) hFraction hi
  have hEndNew (i : Fin M) (hi : (otherFamilyOcc ∅ i).1.length ≤ P.length) :
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length +
          a.toWord.length := by
    obtain ⟨J, hFraction⟩ := (hOtherRun.family.stage ∅).fractional i (hOtherActive i)
    exact hLeftEnd B (otherFamilyRoots ∅ i) Qnew _ _ _ J hB
      (((isMaximalRankOccurrence_iff n 2 B _ _ _).mp (hOtherMax i)).2.1)
      ((hOtherRun.family.stage ∅).relator i (hOtherActive i)) hFraction hi
  let labels := Finset.univ.filter (fun i : Fin N => (familyOcc ∅ i).1.length ≤ P.length)
  have hNonempty : labels.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let boundary := labels.max' hNonempty
  let K := boundary.val
  have hKN : K + 1 ≤ N := by have := boundary.isLt; dsimp only [K]; omega
  have hBoundaryStart : (familyOcc ∅ boundary).1.length ≤ P.length :=
    (Finset.mem_filter.mp (Finset.max'_mem labels hNonempty)).2
  have hLeft (i : Fin N) (hi : i.val < K + 1) : (familyOcc ∅ i).1.length ≤ P.length := by
    have hib : i ≤ boundary := by change i.val ≤ boundary.val; dsimp only [K] at hi; omega
    exact (hRun.family.ordered.monotone hib).trans hBoundaryStart
  have hRight (i : Fin N) (hi : K + 1 ≤ i.val) : P.length < (familyOcc ∅ i).1.length := by
    by_contra hNot
    have hib : i ≤ boundary := Finset.le_max' labels i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hNot⟩)
    change i.val ≤ boundary.val at hib
    dsimp only [K] at hi
    omega
  let common := P ++ (List.replicate 2 a.toWord).flatten
  let tailOld := (List.replicate 1 a.toWord).flatten ++ Qold
  let tailNew := (List.replicate 1 a.toWord).flatten ++ Qnew
  have hAcommon : A.toWord = common ++ tailOld := by
    simpa only [common, tailOld, hBlockTail, List.append_assoc] using hA
  have hBcommon : B.toWord = common ++ tailNew := by
    simpa only [common, tailNew, hBlockTail, List.append_assoc] using hB
  have hInside (i : Fin N) (hi : i.val < K + 1) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < common.length := by
    have hBound := hEndOld i (hLeft i hi)
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨otherBoundary, remaining, hValue, hCommon, hOldRight, hMark, _hBoundaryRoot, _hLength⟩ :=
    rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hCore
      common tailOld tailNew hAcommon hBcommon boundary (hInside boundary (by
        dsimp only [K]
        omega))
  have hKM : K + 1 ≤ M := by have := otherBoundary.isLt; dsimp only [K]; omega
  have hBoundary : Fin.castLE hKN (Fin.last K) = boundary := Fin.ext rfl
  have hOtherBoundary : Fin.castLE hKM (Fin.last K) = otherBoundary := Fin.ext hValue.symm
  have hInitial (q : Fin (K + 1)) :
      (signedOcc ∅ (Fin.castLE hKN q)).1 = (otherSignedOcc ∅ (Fin.castLE hKM q)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN q)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM q)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN q) = otherSignedRoots ∅ (Fin.castLE hKM q) := by
    obtain ⟨q', _rest, hVal, _hCut, _hTail, hEq, hEqRoot, _hLen⟩ :=
      rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hCore
        common tailOld tailNew hAcommon hBcommon (Fin.castLE hKN q) (hInside _ q.isLt)
    have hIndex : q' = Fin.castLE hKM q := Fin.ext hVal
    rw [((hRun.signed.side ∅ _).unprocessed (by simp)).1,
      ((hRun.signed.side ∅ _).unprocessed (by simp)).2,
      ((hOtherRun.signed.side ∅ _).unprocessed (by simp)).1,
      ((hOtherRun.signed.side ∅ _).unprocessed (by simp)).2]
    exact ⟨by simpa only [hIndex] using (congrArg (fun t => t.1) hEq).symm,
      by simpa only [hIndex] using (congrArg (fun t => t.2.1) hEq).symm,
      by simpa only [hIndex] using hEqRoot.symm⟩
  have hOtherLeft (i : Fin M) (hi : i.val < K + 1) : (otherFamilyOcc ∅ i).1.length ≤ P.length := by
    let q : Fin (K + 1) := ⟨i.val, hi⟩
    have hIndex : Fin.castLE hKM q = i := Fin.ext rfl
    have h := (hInitial q).1
    rw [((hRun.signed.side ∅ _).unprocessed (by simp)).1,
      ((hOtherRun.signed.side ∅ _).unprocessed (by simp)).1] at h
    rw [hIndex] at h
    rw [← h]
    exact hLeft _ q.isLt
  have hOtherRight (i : Fin M) (hi : K + 1 ≤ i.val) : P.length < (otherFamilyOcc ∅ i).1.length := by
    by_contra hNot
    have hBound := hEndNew i (le_of_not_gt hNot)
    have hFits : (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length <
        common.length := by
      simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    obtain ⟨old, _rest, hVal, _hCut, _hTail, hEq, _hRoot, _hLen⟩ :=
      rank_original_label_value_in_common_prefix hOtherRun.family hRun.family hm hn hbound hCore
        common tailNew tailOld hBcommon hAcommon i hFits
    have hStart : (familyOcc ∅ old).1.length ≤ P.length := by
      simpa only [hEq] using le_of_not_gt hNot
    have hBefore : old ≤ boundary := Finset.le_max' labels old
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hStart⟩)
    change old.val ≤ boundary.val at hBefore
    dsimp only [K] at hi
    omega
  exact prefix_agreement_of_nonconstant_gap
    hRun hOtherRun hm hn hbound hprev a P Qold Qnew hA hB j hj haPositive
    hNonconstant hBlockTail hCommonSplit
    hRightStart hActive hOtherActive hMax hOtherMax hEndOld hEndNew hNonempty hKN
    hBoundaryStart hLeft hRight hAcommon otherBoundary remaining hValue hCommon hOldRight
    hMark hKM hBoundary hOtherBoundary hInitial hOtherLeft hOtherRight

end
include hRun in
theorem rank_two_winner_choice_false_before_common_three_periods_without_current_marker
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hCanonical : B ∈ canonicalWords n 2)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (hPeriodAvoids : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ∀ J : ℕ,
      ¬a.toWord <:+: (List.replicate J b.toWord).flatten)
    (P Qold Qnew : List (Fin m × Bool))
    (hA : A.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ Qold)
    (hB : B.toWord = P ++ (List.replicate 3 a.toWord).flatten ++ Qnew)
    (j : Fin N) (hj : (familyOcc ∅ j).1.length ≤ P.length) : choice j.val = false := by
  have hSelf := canonical_word_has_winner_self_replay m n hm hn hbound 1 le_rfl
    triangles hprev B hCanonical
  obtain ⟨_, _, M', ls, cs, crs, ws, fs, frs, fls, frrs, ss, srs,
      os, ors, ols, orrs, scs, scrs, costs, edges, als, ars, mins, cns, bits, hComparison, _⟩ :=
    (isRankWinnerOutput_iff n 2 B B).mp hSelf
  have hFalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound
    2 le_rfl triangles hprev B hCanonical M' ls cs crs ws fs frs fls frrs ss srs
    os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
  obtain ⟨j', _, hChoice⟩ :=
    rank_two_winner_choices_agree_before_common_three_periods_without_current_marker
      (hRun := hRun) (hOtherRun := hComparison) hm hn hbound hprev a ha hcan hnot
      hNoMarker hPeriodAvoids P Qold Qnew hA hB j hj
  exact hChoice.trans (hFalse j')

include hRun in
theorem rank_two_winner_choice_false_after_common_three_periods_without_current_marker
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ 1 → RankConstructionHypotheses m n k triangles)
    (hSmall : ¬HasLargeRankPower n 2 ((n : ℚ) - 123) A)
    (hCanonical : B ∈ canonicalWords n 2)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ k ≤ 2, relators n k))
    (hNoMarker : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ¬IsCyclicPowerSubword b a)
    (hPeriodAvoids : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n 2 → ∀ J : ℕ,
      ¬a.toWord <:+: (List.replicate J b.toWord).flatten)
    (P Qold Qnew : List (Fin m × Bool))
    (hA : A.toWord = Qold ++ (List.replicate 3 a.toWord).flatten ++ P)
    (hB : B.toWord = Qnew ++ (List.replicate 3 a.toWord).flatten ++ P)
    (j : Fin N) (hj : (familyOcc ∅ j).2.2.length ≤ P.length) : choice j.val = false := by
  classical
  have hCore : ∀ k, k ≤ 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k hk).toRankCoreHypotheses
  have hSourceCan : A ∈ canonicalWords n 1 := by
    simpa only [hRun.family.source] using (hRun.family.stage ∅).canonical
  have hRunInv := rank_winner_run_inv_of_previous
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (s := 2) (hs := le_rfl)
    (triangles := triangles) (hprev := hprev) (A := A) (hA := hSourceCan) (hsmall := hSmall)
    (hRun := hRun)
  dsimp only at hRunInv
  have hCanonicalInv : B⁻¹ ∈ canonicalWords n 2 :=
    (rank_canonical_set_succ m n hm hn hbound 1 le_rfl triangles hprev).inv B hCanonical
  have hNotInv : a⁻¹ ^ n ∉ (⋃ k ≤ 2, relators n k) := by
    intro hMem
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨hk2, hRel⟩ := Set.mem_iUnion.mp hk
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n k := by
      by_cases hCurrent : k = 2
      · subst k
        exact relators_inv_of_core n 2 (by omega) (by omega) hCore _ hRel
      · exact (hCore k (by omega)).rel_inv _ hRel
    rw [inv_pow, inv_inv] at hBack
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk2, hBack⟩⟩)
  have hNoMarkerInv (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2) :
      ¬IsCyclicPowerSubword b a⁻¹ := by
    intro hMarker
    have hbInv : b⁻¹ ^ n ∈ relators n 2 := by
      simpa only [inv_pow] using relators_inv_of_core n 2 (by omega) (by omega) hCore (b ^ n) hb
    exact hNoMarker b⁻¹ hbInv (by simpa only [inv_inv] using hMarker.inv)
  have hAvoidInv (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2) (J : ℕ) :
      ¬a⁻¹.toWord <:+: (List.replicate J b.toWord).flatten := by
    intro hSub
    have hbInv : b⁻¹ ^ n ∈ relators n 2 := by
      simpa only [inv_pow] using relators_inv_of_core n 2 (by omega) (by omega) hCore (b ^ n) hb
    apply hPeriodAvoids b⁻¹ hbInv J
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_invRev, invRev_flatten_replicate] using
      invRev_isInfix hSub
  have hAInv : A⁻¹.toWord = FreeGroup.invRev P ++
      (List.replicate 3 a⁻¹.toWord).flatten ++ FreeGroup.invRev Qold := by
    simp only [FreeGroup.toWord_inv, hA, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hBInv : B⁻¹.toWord = FreeGroup.invRev P ++
      (List.replicate 3 a⁻¹.toWord).flatten ++ FreeGroup.invRev Qnew := by
    simp only [FreeGroup.toWord_inv, hB, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hResult := rank_two_winner_choice_false_before_common_three_periods_without_current_marker
    (hRun := hRunInv) hm hn hbound hprev hCanonicalInv a⁻¹ ha.inv (hcan.inv_of_core hCore)
      hNotInv hNoMarkerInv hAvoidInv (FreeGroup.invRev P) (FreeGroup.invRev Qold)
      (FreeGroup.invRev Qnew) hAInv hBInv j.rev
      (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using hj)
  simpa only [ite_eq_left j.rev.isLt, ← Fin.val_rev, Fin.rev_rev] using hResult

end

end BurnsideX.Proof

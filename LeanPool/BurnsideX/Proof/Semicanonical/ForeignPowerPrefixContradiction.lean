/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ForeignPowerPrefixWinner
public import LeanPool.BurnsideX.Proof.Semicanonical.GoodPhaseHeldForeignPower
public import LeanPool.BurnsideX.Proof.Semicanonical.MarkerSpanPrefixPersistence

/-! # A tested long power cannot lie after the maximal canonical common prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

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
    (hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n (r + 1) M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)

include hRun hOtherRun in
theorem rank_prefix_tested_power_impossible_of_actual_two_sided_reverse_cut
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ t, t ≤ r → RankConstructionHypotheses m n t triangles)
    (D p₀ e₃ p : FreeGroup (Fin m)) (hCanonical : D ∈ canonicalWords n (r + 1))
    (hCut : A.toWord = p₀.toWord ++ e₃.toWord)
    (hPrefix : p₀.toWord <+: D.toWord) (hFree : IsPowerFreeModulo n r 15 e₃)
    (hMaxPrefix : ∀ T : List (Fin m × Bool), T <+: p₀.toWord → T <+: B.toWord →
      T.length ≤ p.toWord.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ t ≤ r + 1, relators n t)) (hc : c ^ n ∈ relators n (r + 1))
    (hCyclic : ∃ phase : ℕ,
      (List.replicate 15 c.toWord).flatten <:+: a.toWord.rotate phase)
    (copies : ℕ) (hCopies : 15 ≤ copies) (P Q : List (Fin m × Bool))
    (hP : p.toWord.length ≤ P.length)
    (hWord : B.toWord = P ++ (List.replicate copies a.toWord).flatten ++ Q)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate copies a.toWord).flatten) L
          u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (i j : Fin M) (hij : i ≤ j) (hInitial : (otherFamilyOcc ∅ i).1.length ≤ P.length)
    (hTerminal : P.length + (List.replicate copies a.toWord).flatten.length ≤
      (otherFamilyOcc ∅ j).1.length + (otherFamilyOcc ∅ j).2.1.length)
    (reverseBase : Finset (Fin M)) (hBack : otherWords reverseBase = A)
    (hProcessed : ∀ y ∈ reverseBase, ∃ x : Fin N,
      familyOcc ∅ x = otherSignedOcc reverseBase y ∧ choice x.val = true) : False := by
  classical
  have hCore : ∀ t, t ≤ (r + 1) - 1 → RankCoreHypotheses m n t triangles :=
    fun t ht => (hprev t (by omega)).toRankCoreHypotheses
  obtain ⟨k, l, b, a', H, before, after, hCover, _hik, _hlj, hb, _hRotate, hPrim',
      hCan', hNot', hBlock, hEightInTest, hSpanStart, hOriginalGap, hRestore⟩ :=
    exists_rank_good_phase_nine_copies_at_every_actual_mask hm hn hbound (by omega) hCore
      hOtherRun.family hOtherRun.signed a c ha hcan hnot hc hCyclic copies hCopies
        P Q hWord hSmall i j hij hInitial hTerminal
  have hMarker : (List.replicate 15 b.toWord).flatten <:+: a'.toWord :=
    (show (List.replicate 15 b.toWord).flatten <+: a'.toWord from ⟨H, hBlock.symm⟩).isInfix
  have hTestReduced : FreeGroup.IsReduced (List.replicate copies a.toWord).flatten :=
    FreeGroup.isReduced_toWord.infix ⟨P, Q, hWord.symm⟩
  have hEightReduced := hTestReduced.infix hEightInTest
  have hSmallEight : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 8 a'.toWord).flatten) L u R ∧
      ∃ d : FreeGroup (Fin m), ∃ K : ℕ, d ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMax, d, K, hd, hPeriod, hLong⟩
    obtain ⟨X, Y, hXY⟩ := hEightInTest
    have hSmallWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
    simp only [FreeGroup.toWord_mk, hEightReduced.reduce_eq] at hSmallWord
    have hTargetWord : (FreeGroup.mk (List.replicate copies a.toWord).flatten).toWord =
        (X ++ L) ++ u ++ (R ++ Y) := by
      rw [FreeGroup.toWord_mk, hTestReduced.reduce_eq, ← hXY, hSmallWord]
      simp only [List.append_assoc]
    have hLift := hMax.of_same_neighbors m n hm hn hbound (r + 1) hCore
      (FreeGroup.mk (List.replicate 8 a'.toWord).flatten)
      (FreeGroup.mk (List.replicate copies a.toWord).flatten) L u R (X ++ L) (R ++ Y)
        hTargetWord (by rw [List.getLast?_append_of_ne_nil X hL])
          (by rw [List.head?_append_of_ne_nil R hR])
    apply hSmall
    refine ⟨X ++ L, u, R ++ Y, ?_, ?_, hLift, d, K, hd, hPeriod, hLong⟩
    · intro hNil
      exact hL (List.append_eq_nil_iff.mp hNil).2
    · intro hNil
      exact hR (List.append_eq_nil_iff.mp hNil).1
  obtain ⟨Pnew, Qnew, hRestored, hLeftStart, _hLeftEnd, _hLeftCut⟩ := hRestore reverseBase
  rw [hBack] at hRestored
  have hSelected : ∀ y ∈ reverseBase, k < y := by
    intro y hy
    by_contra hNot
    have hyk : y ≤ k := le_of_not_gt hNot
    obtain ⟨x, hMap, hChoice⟩ := hProcessed y hy
    have hXStart : (familyOcc ∅ x).1.length ≤ Pnew.length := by
      rw [hMap]
      exact ((hOtherRun.signed.ordered reverseBase).monotone hyk).trans hLeftStart
    have hFalse := rank_winner_choice_false_before_nine_foreign_periods_and_free_suffix
      hRun hm hn hbound hr hprev hCanonical a' b hPrim' hCan' hNot' hb hMarker
        Pnew Qnew p₀ e₃ hRestored hCut hPrefix hFree hSmallEight x hXStart
    simp only [hFalse, Bool.false_eq_true] at hChoice
  let HEAD := (otherFamilyOcc ∅ k).1 ++ (otherFamilyOcc ∅ k).2.1 ++ before
  have hKept := rank_prefix_through_eight_foreign_periods_of_selected_labels_after_span
    hm hn hbound (by omega) hCore hOtherRun.family hOtherRun.signed k l hCover
      a' b hPrim' hCan' hNot' hb before after hOriginalGap reverseBase hSelected
  have hKeptA : HEAD ++ (List.replicate 8 a'.toWord).flatten <+: A.toWord := by
    simpa only [HEAD, hBack] using hKept
  have hKeptB : HEAD ++ (List.replicate 8 a'.toWord).flatten <+: B.toWord := by
    have h := rank_prefix_through_eight_foreign_periods_of_selected_labels_after_span
      hm hn hbound (by omega) hCore hOtherRun.family hOtherRun.signed k l hCover
        a' b hPrim' hCan' hNot' hb before after hOriginalGap ∅ (by simp)
    simpa only [HEAD, hOtherRun.family.source] using h
  obtain ⟨tail, hTail⟩ := hKeptA
  have hEightSplit : (List.replicate 8 a'.toWord).flatten =
      (List.replicate 7 a'.toWord).flatten ++ a'.toWord := by
    rw [show 8 = 7 + 1 from rfl, List.replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
  have hAvoid : ¬(List.replicate 15 b.toWord).flatten <:+: e₃.toWord :=
    (isPowerFreeModulo_iff n r 15 e₃).mp hFree b
      (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) b hb).1
      (relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega) (b ^ n) hb)
  have hKeptP : HEAD ++ (List.replicate 7 a'.toWord).flatten <+: p₀.toWord :=
    isPrefix_of_suffix_avoids _ (a'.toWord ++ tail) _ _
      (by simpa only [hEightSplit, List.append_assoc] using hTail.trans hCut)
      (fun h => hAvoid (hMarker.trans ((List.prefix_append a'.toWord tail).isInfix.trans h)))
  have hSevenB : HEAD ++ (List.replicate 7 a'.toWord).flatten <+: B.toWord :=
    (show HEAD ++ (List.replicate 7 a'.toWord).flatten <+:
      HEAD ++ (List.replicate 8 a'.toWord).flatten from
        ⟨a'.toWord, by simp only [hEightSplit, List.append_assoc]⟩).trans hKeptB
  have hBound := hMaxPrefix _ hKeptP hSevenB
  have hPositive : 0 < a'.toWord.length := List.length_pos_iff.mpr
    (fun h => hPrim'.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  change P.length ≤ HEAD.length at hSpanStart
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hBound
  omega

end

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ForeignPowerPrefixContradiction
public import LeanPool.BurnsideX.Proof.Semicanonical.OneSidedForeignPower
public import LeanPool.BurnsideX.Proof.Rank.GoodCyclicMarkerCrop

/-! # Exhaust the actual source endpoints of the tested prefix power -/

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

section

variable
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
    (reverseBase : Finset (Fin M)) (hBack : otherWords reverseBase = A)
    (hProcessed : ∀ y ∈ reverseBase, ∃ x : Fin N,
      familyOcc ∅ x = otherSignedOcc reverseBase y ∧ choice x.val = true)

namespace rank_prefix_tested_power_impossible_of_actual_reverse_cut

include hRun hOtherRun hm hn hbound hr hprev D p₀ e₃ p hCanonical hCut hPrefix hFree a copies
    hCopies P Q hP reverseBase hBack hProcessed in
private theorem contradiction_of_prepared_head_bound
    (hCore : ∀ t ≤ r + 1 - 1, RankCoreHypotheses m n t triangles)
    (hNoInside : ∀ (y : Fin M),
      ¬(P.length < (otherFamilyOcc ∅ y).1.length ∧
          (otherFamilyOcc ∅ y).1.length + (otherFamilyOcc ∅ y).2.1.length <
            P.length + (List.replicate copies a.toWord).flatten.length))
    (hLeftEnd : ∀ (y : Fin M),
      (otherFamilyOcc ∅ y).1.length ≤ P.length →
        (otherFamilyOcc ∅ y).1.length + (otherFamilyOcc ∅ y).2.1.length < P.length + 2 *
      a.toWord.length)
    (hRightStart : ∀ (y : Fin M),
      P.length + (List.replicate copies a.toWord).flatten.length ≤
          (otherFamilyOcc ∅ y).1.length + (otherFamilyOcc ∅ y).2.1.length →
        P.length + (copies - 2) * a.toWord.length < (otherFamilyOcc ∅ y).1.length)
    (hBoth : ¬∃ i j,
        (otherFamilyOcc ∅ i).1.length ≤ P.length ∧
          P.length + (List.replicate copies a.toWord).flatten.length ≤
            (otherFamilyOcc ∅ j).1.length + (otherFamilyOcc ∅ j).2.1.length)
    (b : FreeGroup (Fin m)) (a' : FreeGroup (Fin m)) (U : List (Fin m × Bool))
    (V : List (Fin m × Bool))
    (hb : b ^ n ∈ relators n (r + 1)) (hPrim' : IsPrimitive a')
    (hCan' : IsCyclicallyCanonical n (r + 1 - 1) a')
    (hNot' : a' ^ n ∉ ⋃ j, ⋃ (_ : j ≤ r + 1), relators n j) (_ : U.length ≤ a.toWord.length)
    (hRotLength : a'.toWord.length = a.toWord.length) :
    let P' : List (Fin m × Bool) := P ++ U
    let Q' : List (Fin m × Bool) := V ++ Q
    ∀ (_ : B.toWord = P' ++ (List.replicate (copies - 1) a'.toWord).flatten ++ Q'),
    ∀ (_ : (List.replicate 15 b.toWord).flatten <:+: a'.toWord),
    ∀ (_ : ¬∃ L u R,
        L ≠ [] ∧
          R ≠ [] ∧
            IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 8
      a'.toWord).flatten) L u R ∧
              ∃ d K,
                d ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate K d.toWord).flatten ∧ 78 *
      d.toWord.length ≤ u.length),
    ∀ (_ : ∀ (HEAD : List (Fin m × Bool)),
      p.toWord.length ≤ HEAD.length →
        HEAD ++ (List.replicate 9 a'.toWord).flatten <+: A.toWord →
          HEAD ++ (List.replicate 9 a'.toWord).flatten <+: B.toWord → False),
    ∀ (_ : P' ++ (List.replicate 9 a'.toWord).flatten <+: B.toWord),
    False := by
  classical
  intro P' Q' hPhaseWord hMarker hSmallEight hImpossibleCommon hNineB
  have hHead : p.toWord.length ≤ P'.length := by
    simp only [P', List.length_append]
    omega
  by_cases hInitial : ∃ i : Fin M, (otherFamilyOcc ∅ i).1.length ≤ P.length
  · obtain ⟨i, hi⟩ := hInitial
    have hNoTerminal : ∀ y : Fin M, (otherFamilyOcc ∅ y).1.length +
        (otherFamilyOcc ∅ y).2.1.length < P.length + (List.replicate copies
            a.toWord).flatten.length := by
      intro y
      by_contra hNot
      exact hBoth ⟨i, y, hi, le_of_not_gt hNot⟩
    have hStarts (y : Fin M) : (otherFamilyOcc ∅ y).1.length ≤ P.length := by
      by_contra hNot
      exact hNoInside y ⟨lt_of_not_ge hNot, hNoTerminal y⟩
    let HEAD := P' ++ (List.replicate 2 a'.toWord).flatten
    have hEnds (y : Fin M) : (otherFamilyOcc ∅ y).1.length +
        (otherFamilyOcc ∅ y).2.1.length ≤ HEAD.length := by
      have h := hLeftEnd y (hStarts y)
      simp only [HEAD, P', List.length_append, PowerRemainder.length_flatten_replicate,
          hRotLength]
      omega
    have hPhaseSplit : (List.replicate (copies - 1) a'.toWord).flatten =
        (List.replicate 2 a'.toWord).flatten ++ (List.replicate (copies - 3) a'.toWord).flatten
            := by
      rw [show copies - 1 = 2 + (copies - 3) by omega, List.replicate_add, List.flatten_append]
    obtain ⟨Pnew, Qnew, hRestored, hAllStarts⟩ :=
      rank_foreign_power_after_all_original_ends_retained_at_actual_cut
        hm hn hbound (by omega) hCore hOtherRun.family hOtherRun.signed a' b hb hMarker
          (copies - 3) (by omega) HEAD Q'
          (by simpa only [HEAD, hPhaseSplit, List.append_assoc] using hPhaseWord) hEnds
              reverseBase
    rw [hBack] at hRestored
    have hFinalSplit : (List.replicate (copies - 3 - 1) a'.toWord).flatten =
        (List.replicate 9 a'.toWord).flatten ++ (List.replicate (copies - 13) a'.toWord).flatten
            := by
      rw [show copies - 3 - 1 = 9 + (copies - 13) by omega,
        List.replicate_add, List.flatten_append]
    have hNineWord : A.toWord = Pnew ++ (List.replicate 9 a'.toWord).flatten ++
        ((List.replicate (copies - 13) a'.toWord).flatten ++ Qnew) := by
      simpa only [hFinalSplit, List.append_assoc] using hRestored
    by_cases hEmpty : reverseBase = ∅
    · have hAB : A = B := by simpa only [hEmpty, hOtherRun.family.source] using hBack.symm
      exact hImpossibleCommon P' hHead (by simpa only [hAB] using hNineB) hNineB
    · obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      obtain ⟨x, hMap, hTrue⟩ := hProcessed y hy
      have hXStart : (familyOcc ∅ x).1.length ≤ Pnew.length := by
        rw [hMap]
        exact hAllStarts y hy
      have hFalse := rank_winner_choice_false_before_nine_foreign_periods_and_free_suffix
        hRun hm hn hbound hr hprev hCanonical a' b hPrim' hCan' hNot' hb hMarker
          Pnew ((List.replicate (copies - 13) a'.toWord).flatten ++ Qnew) p₀ e₃
          hNineWord hCut hPrefix hFree hSmallEight x hXStart
      simp only [hFalse, Bool.false_eq_true] at hTrue
  · have hEnds (y : Fin M) : P.length + (List.replicate copies a.toWord).flatten.length ≤
        (otherFamilyOcc ∅ y).1.length + (otherFamilyOcc ∅ y).2.1.length := by
      by_contra hNot
      have hStart : P.length < (otherFamilyOcc ∅ y).1.length := by
        by_contra hNo
        exact hInitial ⟨y, le_of_not_gt hNo⟩
      exact hNoInside y ⟨hStart, lt_of_not_ge hNot⟩
    have hStarts (y : Fin M) : P'.length +
        (List.replicate (copies - 3) a'.toWord).flatten.length ≤ (otherFamilyOcc ∅ y).1.length :=
            by
      have h := hRightStart y (hEnds y)
      have hCoefficient : (copies - 2) * a.toWord.length =
          (copies - 3) * a.toWord.length + a.toWord.length := by
        rw [show copies - 2 = (copies - 3) + 1 by omega, Nat.add_mul, Nat.one_mul]
      simp only [P', List.length_append, PowerRemainder.length_flatten_replicate, hRotLength]
      omega
    have hPhaseSplit : (List.replicate (copies - 1) a'.toWord).flatten =
        (List.replicate (copies - 3) a'.toWord).flatten ++ (List.replicate 2 a'.toWord).flatten
            := by
      rw [show copies - 1 = (copies - 3) + 2 by omega, List.replicate_add, List.flatten_append]
    have hKept := rank_foreign_power_before_all_original_starts_retained_at_any_mask
      hbound (by omega) hOtherRun.family hOtherRun.signed a' b hb hMarker
        (copies - 3) (by omega) P' ((List.replicate 2 a'.toWord).flatten ++ Q')
        (by simpa only [hPhaseSplit, List.append_assoc] using hPhaseWord) hStarts reverseBase
    rw [hBack] at hKept
    have hNineA : P' ++ (List.replicate 9 a'.toWord).flatten <+: A.toWord :=
      ((List.prefix_append_right_inj P').mpr
        (flatten_replicate_prefix a'.toWord (show 9 ≤ copies - 3 - 1 by omega))).trans hKept
    exact hImpossibleCommon P' hHead hNineA hNineB

end rank_prefix_tested_power_impossible_of_actual_reverse_cut

open rank_prefix_tested_power_impossible_of_actual_reverse_cut

include hRun hOtherRun hm hn hbound hr hprev D p₀ e₃ p hCanonical hCut hPrefix hFree hMaxPrefix
    a c ha hcan hnot hc hCyclic copies hCopies P Q hP hWord hSmall reverseBase hBack hProcessed
    in
theorem rank_prefix_tested_power_impossible_of_actual_reverse_cut : False := by
  classical
  have hCore : ∀ t, t ≤ (r + 1) - 1 → RankCoreHypotheses m n t triangles :=
    fun t ht => (hprev t (by omega)).toRankCoreHypotheses
  have hActive (y : Fin M) : y ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hMax (y : Fin M) : IsMaximalRankOccurrence n (r + 1) B
      (otherFamilyOcc ∅ y).1 (otherFamilyOcc ∅ y).2.1 (otherFamilyOcc ∅ y).2.2 := by
    simpa only [hOtherRun.family.source] using (hOtherRun.family.stage ∅).maximal y (hActive y)
  have hMarkWord (y : Fin M) : B.toWord =
      (otherFamilyOcc ∅ y).1 ++ (otherFamilyOcc ∅ y).2.1 ++ (otherFamilyOcc ∅ y).2.2 :=
    ((isMaximalRankOccurrence_iff n (r + 1) B _ _ _).mp (hMax y)).2.1
  have hPeriod (y : Fin M) : ∃ K : ℕ, (otherFamilyOcc ∅ y).2.1 <+:
      (List.replicate K (otherFamilyRoots ∅ y).toWord).flatten :=
    (hOtherRun.family.stage ∅).fractional y (hActive y)
  have hRel (y : Fin M) : otherFamilyRoots ∅ y ^ n ∈ relators n (r + 1) :=
    (hOtherRun.family.stage ∅).relator y (hActive y)
  have hTestReduced : FreeGroup.IsReduced (List.replicate copies a.toWord).flatten :=
    FreeGroup.isReduced_toWord.infix ⟨P, Q, hWord.symm⟩
  have hNoInside (y : Fin M) : ¬(P.length < (otherFamilyOcc ∅ y).1.length ∧
      (otherFamilyOcc ∅ y).1.length + (otherFamilyOcc ∅ y).2.1.length <
        P.length + (List.replicate copies a.toWord).flatten.length) := by
    intro hInside
    have hLocalWord : (FreeGroup.mk (List.replicate copies a.toWord).flatten).toWord =
        [] ++ (List.replicate copies a.toWord).flatten ++ [] := by
      rw [FreeGroup.toWord_mk, hTestReduced.reduce_eq]
      simp only [List.nil_append, List.append_nil]
    obtain ⟨L, R, _hCutL, hL, hR, _hCutR, _hPosition, hLocal⟩ := (hMax y).in_common_middle
      m n hm hn hbound (r + 1) hCore B (FreeGroup.mk (List.replicate copies a.toWord).flatten)
      (otherFamilyOcc ∅ y).1 (otherFamilyOcc ∅ y).2.1 (otherFamilyOcc ∅ y).2.2 P Q [] []
      (List.replicate copies a.toWord).flatten hWord hLocalWord hInside.1 hInside.2
    obtain ⟨K, hPeriodK⟩ := hPeriod y
    apply hSmall
    refine ⟨L, (otherFamilyOcc ∅ y).2.1, R, hL, hR, ?_, otherFamilyRoots ∅ y, K,
      hRel y, hPeriodK, ?_⟩
    · simpa only [List.nil_append, List.append_nil] using hLocal
    · simpa only [(hOtherRun.family.stage ∅).period_length y (hActive y)] using
        (hOtherRun.family.original_bounds y).1
  have hFirstSplit : (List.replicate copies a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate (copies - 2) a.toWord).flatten := by
    conv_lhs => rw [show copies = 2 + (copies - 2) by omega, List.replicate_add,
        List.flatten_append]
  have hLastSplit : (List.replicate copies a.toWord).flatten =
      (List.replicate (copies - 2) a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten := by
    conv_lhs => rw [show copies = (copies - 2) + 2 by omega, List.replicate_add,
        List.flatten_append]
  have hLeftEnd (y : Fin M) (hy : (otherFamilyOcc ∅ y).1.length ≤ P.length) :
      (otherFamilyOcc ∅ y).1.length + (otherFamilyOcc ∅ y).2.1.length <
        P.length + 2 * a.toWord.length := by
    obtain ⟨K, hPeriodK⟩ := hPeriod y
    have h := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (otherFamilyRoots ∅ y)
        ha hcan hnot (hRel y) 2 K B P (List.replicate 2 a.toWord).flatten
          ((List.replicate (copies - 2) a.toWord).flatten ++ Q)
          (otherFamilyOcc ∅ y).1 (otherFamilyOcc ∅ y).2.1 (otherFamilyOcc ∅ y).2.2
          (by simpa only [hFirstSplit, List.append_assoc] using hWord) (hMarkWord y)
          (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriodK hy
    simpa only [PowerRemainder.length_flatten_replicate] using h
  have hRightStart (y : Fin M)
      (hy : P.length + (List.replicate copies a.toWord).flatten.length ≤
        (otherFamilyOcc ∅ y).1.length + (otherFamilyOcc ∅ y).2.1.length) :
      P.length + (copies - 2) * a.toWord.length < (otherFamilyOcc ∅ y).1.length := by
    obtain ⟨K, hPeriodK⟩ := hPeriod y
    have h := rank_fractional_occurrence_starts_after_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (otherFamilyRoots ∅ y)
        ha hcan hnot (hRel y) 2 K B (P ++ (List.replicate (copies - 2) a.toWord).flatten)
          (List.replicate 2 a.toWord).flatten Q
          (otherFamilyOcc ∅ y).1 (otherFamilyOcc ∅ y).2.1 (otherFamilyOcc ∅ y).2.2
          (by simpa only [hLastSplit, List.append_assoc] using hWord) (hMarkWord y)
          (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriodK (by
            have hLength := congrArg List.length hLastSplit
            simp only [List.length_append] at hLength ⊢
            omega)
    simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using h
  by_cases hBoth : ∃ i j : Fin M,
      (otherFamilyOcc ∅ i).1.length ≤ P.length ∧
      P.length + (List.replicate copies a.toWord).flatten.length ≤
        (otherFamilyOcc ∅ j).1.length + (otherFamilyOcc ∅ j).2.1.length
  · obtain ⟨i, j, hInitial, hTerminal⟩ := hBoth
    have hij : i ≤ j := by
      by_contra hNot
      have hji : j < i := lt_of_not_ge hNot
      have hjStart := (hOtherRun.family.ordered hji).le.trans hInitial
      have hjEnd := hLeftEnd j hjStart
      have hPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
        (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
      have hEnough := Nat.mul_le_mul_right a.toWord.length (show 2 ≤ copies by omega)
      rw [PowerRemainder.length_flatten_replicate] at hTerminal
      omega
    exact rank_prefix_tested_power_impossible_of_actual_two_sided_reverse_cut hRun hOtherRun
      hm hn hbound hr hprev D p₀ e₃ p hCanonical hCut hPrefix hFree hMaxPrefix
      a c ha hcan hnot hc hCyclic copies hCopies P Q hP hWord hSmall
      i j hij hInitial hTerminal reverseBase hBack hProcessed
  obtain ⟨b, a', U, V, H, hb, hUV, hVU, hBlock, hRotate, hPrim', hCan', hNot', hULength, hCrop⟩ :=
    exists_good_cyclic_marker_crop hm hn hbound (by omega) hCore a c ha hcan hnot hc hCyclic
  have hCropN := hCrop copies (by omega)
  have hRotLength : a'.toWord.length = a.toWord.length := hRotate.perm.length_eq
  let P' := P ++ U
  let Q' := V ++ Q
  have hPhaseWord : B.toWord = P' ++ (List.replicate (copies - 1) a'.toWord).flatten ++ Q' := by
    simpa only [hCropN, P', Q', List.append_assoc] using hWord
  have hMarker : (List.replicate 15 b.toWord).flatten <:+: a'.toWord :=
    (show (List.replicate 15 b.toWord).flatten <+: a'.toWord from ⟨H, hBlock.symm⟩).isInfix
  have hEightInTest : (List.replicate 8 a'.toWord).flatten <:+:
      (List.replicate copies a.toWord).flatten :=
    (flatten_replicate_prefix a'.toWord (show 8 ≤ copies - 1 by omega)).isInfix.trans
      ⟨U, V, hCropN.symm⟩
  have hEightReduced := hTestReduced.infix hEightInTest
  have hSmallEight : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 8 a'.toWord).flatten) L u R ∧
      ∃ d : FreeGroup (Fin m), ∃ K : ℕ, d ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMaximal, d, K, hd, hPeriodK, hLong⟩
    obtain ⟨X, Y, hXY⟩ := hEightInTest
    have hSmallWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMaximal).2.1
    simp only [FreeGroup.toWord_mk, hEightReduced.reduce_eq] at hSmallWord
    have hTargetWord : (FreeGroup.mk (List.replicate copies a.toWord).flatten).toWord =
        (X ++ L) ++ u ++ (R ++ Y) := by
      rw [FreeGroup.toWord_mk, hTestReduced.reduce_eq, ← hXY, hSmallWord]
      simp only [List.append_assoc]
    have hLift := hMaximal.of_same_neighbors m n hm hn hbound (r + 1) hCore
      (FreeGroup.mk (List.replicate 8 a'.toWord).flatten)
      (FreeGroup.mk (List.replicate copies a.toWord).flatten) L u R (X ++ L) (R ++ Y)
        hTargetWord (by rw [List.getLast?_append_of_ne_nil X hL])
          (by rw [List.head?_append_of_ne_nil R hR])
    exact hSmall ⟨X ++ L, u, R ++ Y,
      fun h => hL (List.append_eq_nil_iff.mp h).2,
      fun h => hR (List.append_eq_nil_iff.mp h).1, hLift, d, K, hd, hPeriodK, hLong⟩
  have hImpossibleCommon (HEAD : List (Fin m × Bool)) (hHead : p.toWord.length ≤ HEAD.length)
      (hA : HEAD ++ (List.replicate 9 a'.toWord).flatten <+: A.toWord)
      (hB : HEAD ++ (List.replicate 9 a'.toWord).flatten <+: B.toWord) : False := by
    obtain ⟨tail, hTail⟩ := hA
    have hNineSplit : (List.replicate 9 a'.toWord).flatten =
        (List.replicate 8 a'.toWord).flatten ++ a'.toWord := by
      rw [show 9 = 8 + 1 from rfl, List.replicate_add, List.flatten_append]
      simp only [List.replicate_one, List.flatten_singleton]
    have hAvoid : ¬(List.replicate 15 b.toWord).flatten <:+: e₃.toWord :=
      (isPowerFreeModulo_iff n r 15 e₃).mp hFree b
        (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) b hb).1
        (relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega) (b ^ n) hb)
    have hP₀ : HEAD ++ (List.replicate 8 a'.toWord).flatten <+: p₀.toWord :=
      isPrefix_of_suffix_avoids _ (a'.toWord ++ tail) _ _
        (by simpa only [hNineSplit, List.append_assoc] using hTail.trans hCut)
        (fun h => hAvoid (hMarker.trans ((List.prefix_append a'.toWord tail).isInfix.trans h)))
    have hB₈ : HEAD ++ (List.replicate 8 a'.toWord).flatten <+: B.toWord :=
      (show HEAD ++ (List.replicate 8 a'.toWord).flatten <+:
        HEAD ++ (List.replicate 9 a'.toWord).flatten from
          ⟨a'.toWord, by simp only [hNineSplit, List.append_assoc]⟩).trans hB
    have hBound := hMaxPrefix _ hP₀ hB₈
    have hPositive : 0 < a'.toWord.length := List.length_pos_iff.mpr
      (fun h => hPrim'.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hBound
    omega
  have hNineB : P' ++ (List.replicate 9 a'.toWord).flatten <+: B.toWord :=
    ((List.prefix_append_right_inj P').mpr
      (flatten_replicate_prefix a'.toWord (show 9 ≤ copies - 1 by omega))).trans ⟨Q',
          hPhaseWord.symm⟩
  exact contradiction_of_prepared_head_bound
    hRun hOtherRun hm hn hbound hr hprev D p₀ e₃ p hCanonical hCut hPrefix hFree a copies
    hCopies P Q hP reverseBase hBack hProcessed hCore hNoInside hLeftEnd hRightStart hBoth b a' U
    V hb hPrim' hCan' hNot' hULength hRotLength hPhaseWord hMarker hSmallEight
    hImpossibleCommon hNineB

end
end

end BurnsideX.Proof

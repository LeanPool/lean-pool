/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ForeignPowerEssentialChains
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationThreeGuardIsolation
public import LeanPool.BurnsideX.Proof.Semicanonical.ClosedPrefixWinnerDecisions
public import LeanPool.BurnsideX.Proof.Semicanonical.CanonicalRunPreferences

/-! # Seven actual foreign periods close the current-marker prefix

The unfinished product missing-boundary case retains seven copies. The
existing eight-copy exports are unchanged. The same original three-guard
isolation closes the two actual cuts; the existing two-marker cube and
closed-prefix winner comparison then give the actual canonical decision.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
    familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCert hSigned in
/-- The complete original label cut before a displayed seven-period block
has no essential edge across it. Both endpoints are the actual supplied
family's occurrences; no raw short occurrence is inserted as a label. -/
theorem rank_prefix_cut_closed_by_seven_foreign_periods
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words signedOcc
      signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k)) (hc : c ^ n ∈ relators n s)
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (P Q : List (Fin m × Bool))
    (hWord : A.toWord = P ++ (List.replicate 7 a.toWord).flatten ++ Q)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate 7 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (K : ℕ)
    (hLeft : ∀ i : Fin N, i.val < K → (familyOcc ∅ i).1.length ≤ P.length)
    (hRight : ∀ i : Fin N, K ≤ i.val → P.length < (familyOcc ∅ i).1.length) :
    ∀ i j : Fin N, i ⋖ j → i.val < K → K ≤ j.val → ¬interacts i j := by
  classical
  intro i j hij hi hj
  have hActive : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hMax : IsMaximalRankOccurrence n s A
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 := by
    simpa only [hCert.source] using (hCert.stage ∅).maximal j hActive
  obtain ⟨J, hPeriod⟩ := (hCert.stage ∅).fractional j hActive
  have hTerminal : P.length + (List.replicate 7 a.toWord).flatten.length ≤
      (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length := by
    by_contra hNot
    have hFactor : (List.replicate 7 a.toWord).flatten <:+: A.toWord := ⟨P, Q, hWord.symm⟩
    have hReduced := FreeGroup.isReduced_toWord.infix hFactor
    have hLocalWord : (FreeGroup.mk (List.replicate 7 a.toWord).flatten).toWord =
        [] ++ (List.replicate 7 a.toWord).flatten ++ [] := by
      rw [FreeGroup.toWord_mk, hReduced.reduce_eq]
      simp only [List.nil_append, List.append_nil]
    obtain ⟨L, R, _, hL, hR, _, _, hLocal⟩ := hMax.in_common_middle
      m n hm hn hbound s hprev A (FreeGroup.mk (List.replicate 7 a.toWord).flatten)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 P Q [] []
      (List.replicate 7 a.toWord).flatten hWord hLocalWord (hRight j hj) (by omega)
    apply hSmall
    refine ⟨L, (familyOcc ∅ j).2.1, R, hL, hR, ?_, familyRoots ∅ j, J,
      (hCert.stage ∅).relator j hActive, hPeriod, ?_⟩
    · simpa only [List.nil_append, List.append_nil] using hLocal
    · simpa only [(hCert.stage ∅).period_length j hActive] using (hCert.original_bounds j).1
  obtain ⟨k, l, G, hkl, hik, hlj, hGap, hPower⟩ :=
    exists_rank_consecutive_boundary_gap_of_foreign_power hm hn hbound hs hprev hCert
      a ha hcan hnot 3 7 (by omega) P Q hWord hSmall i j hij.le (hLeft i hi) hTerminal
  have hCover := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
  have hCover' := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkl)
  have hki : k = i := Fin.ext (by change i.val ≤ k.val at hik; change l.val ≤ j.val at hlj; omega)
  have hlj' : l = j := Fin.ext (by change i.val ≤ k.val at hik; change l.val ≤ j.val at hlj; omega)
  subst k
  subst l
  obtain ⟨before, after, hG⟩ := hPower
  have hZero (v : Fin N) := (hSigned.side ∅ v).unprocessed (by simp)
  have hOriginalGap : (familyOcc ∅ j).1 =
      (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ G := by
    simpa only [(hZero i).1, (hZero j).1] using hGap
  obtain ⟨markerBefore, markerAfter, hMarkerCut⟩ := hMarker
  have hGuards : (List.replicate 15 c.toWord).flatten ++ (markerAfter ++ markerBefore) ++
      (List.replicate 15 c.toWord).flatten ++ (markerAfter ++ markerBefore) ++
      (List.replicate 15 c.toWord).flatten <:+: G := by
    refine ⟨before ++ markerBefore, markerAfter ++ after, ?_⟩
    rw [← hG]
    simp only [← hMarkerCut, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  exact rank_no_essential_interaction_of_three_original_guards hCert hSigned
    hm hn hbound (by omega) hprev sequence interacts allowedLeft allowedRight hPolicy
    i j hij.lt G hOriginalGap c c c hc hc hc
    (markerAfter ++ markerBefore) (markerAfter ++ markerBefore) hGuards

end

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
/-- Two actual winner runs sharing seven foreign periods agree on all
original labels starting before that block. The cut is selected from the
complete source enumeration and proved closed in both actual families. -/
theorem rank_winner_choices_agree_before_common_seven_foreign_periods
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ k ≤ r + 1, relators n k)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (P Qold Qnew : List (Fin m × Bool))
    (hA : A.toWord = P ++ (List.replicate 7 a.toWord).flatten ++ Qold)
    (hB : B.toWord = P ++ (List.replicate 7 a.toWord).flatten ++ Qnew)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 7 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (j : Fin N) (hj : (familyOcc ∅ j).1.length ≤ P.length) :
    ∃ j' : Fin M, j'.val = j.val ∧ choice j.val = otherChoice j'.val := by
  classical
  have hPrevious : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hPrevious k hk).toRankCoreHypotheses
  have hActive (i : Fin N) : i ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hOtherActive (i : Fin M) : i ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hMax (i : Fin N) : IsMaximalRankOccurrence n (r + 1) A
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hRun.family.source] using (hRun.family.stage ∅).maximal i (hActive i)
  have hOtherMax (i : Fin M) : IsMaximalRankOccurrence n (r + 1) B
      (otherFamilyOcc ∅ i).1 (otherFamilyOcc ∅ i).2.1 (otherFamilyOcc ∅ i).2.2 := by
    simpa only [hOtherRun.family.source] using (hOtherRun.family.stage ∅).maximal i (hOtherActive i)
  have hSeven : (List.replicate 7 a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate 5 a.toWord).flatten := by
    rw [show 7 = 2 + 5 from rfl, List.replicate_add, List.flatten_append]
  have hLeftEnd (D b : FreeGroup (Fin m)) (tail L u R : List (Fin m × Bool))
      (J : ℕ) (hD : D.toWord = P ++ (List.replicate 7 a.toWord).flatten ++ tail)
      (hOccurrence : D.toWord = L ++ u ++ R) (hb : b ^ n ∈ relators n (r + 1))
      (hFraction : u <+: (List.replicate J b.toWord).flatten) (hStart : L.length ≤ P.length) :
      L.length + u.length < P.length + 2 * a.toWord.length := by
    have hFirstWord : D.toWord = P ++ (List.replicate 2 a.toWord).flatten ++
        ((List.replicate 5 a.toWord).flatten ++ tail) := by
      simpa only [hSeven, List.append_assoc] using hD
    have hBound := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a b ha hcan hnot hb 2 J D P
      (List.replicate 2 a.toWord).flatten ((List.replicate 5 a.toWord).flatten ++ tail)
      L u R hFirstWord hOccurrence (List.infix_refl _)
      (by rw [PowerRemainder.length_flatten_replicate]) hFraction hStart
    simpa only [PowerRemainder.length_flatten_replicate] using hBound
  let labels := Finset.univ.filter (fun i : Fin N => (familyOcc ∅ i).1.length ≤ P.length)
  have hNonempty : labels.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let boundary := labels.max' hNonempty
  let K := boundary.val + 1
  have hKN : K ≤ N := by have := boundary.isLt; dsimp only [K]; omega
  have hBoundaryStart : (familyOcc ∅ boundary).1.length ≤ P.length :=
    (Finset.mem_filter.mp (Finset.max'_mem labels hNonempty)).2
  have hLeft (i : Fin N) (hi : i.val < K) : (familyOcc ∅ i).1.length ≤ P.length := by
    have hib : i ≤ boundary := by change i.val ≤ boundary.val; dsimp only [K] at hi; omega
    exact (hRun.family.ordered.monotone hib).trans hBoundaryStart
  have hRight (i : Fin N) (hi : K ≤ i.val) : P.length < (familyOcc ∅ i).1.length := by
    by_contra hNot
    have hib : i ≤ boundary := Finset.le_max' labels i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hNot⟩)
    change i.val ≤ boundary.val at hib
    dsimp only [K] at hi
    omega
  have hMarkerCopy := hMarker
  obtain ⟨before, after, hBlock⟩ := hMarkerCopy
  let initial := P ++ (List.replicate 2 a.toWord).flatten ++ before
  let between := after ++ (List.replicate 2 a.toWord).flatten ++ before
  let tailOld := after ++ (List.replicate 1 a.toWord).flatten ++ Qold
  let tailNew := after ++ (List.replicate 1 a.toWord).flatten ++ Qnew
  have hSevenPieces : (List.replicate 7 a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ a.toWord ++
        (List.replicate 2 a.toWord).flatten ++ a.toWord ++ (List.replicate 1 a.toWord).flatten := by
    rw [show 7 = 2 + 1 + 2 + 1 + 1 from rfl]
    simp only [List.replicate_add, List.flatten_append, List.replicate_one,
      List.flatten_singleton, List.append_assoc]
  have hFourPieces : (List.replicate 4 a.toWord).flatten =
      a.toWord ++ (List.replicate 2 a.toWord).flatten ++ a.toWord := by
    rw [show 4 = 1 + 2 + 1 from rfl]
    simp only [List.replicate_add, List.flatten_append, List.replicate_one,
      List.flatten_singleton, List.append_assoc]
  have hFirstWord : A.toWord = initial ++ (List.replicate 15 c.toWord).flatten ++ between ++
      (List.replicate 15 c.toWord).flatten ++ tailOld := by
    rw [hA, hSevenPieces]
    simp only [initial, between, tailOld, ← hBlock, List.append_assoc]
  have hSecondWord : B.toWord = initial ++ (List.replicate 15 c.toWord).flatten ++ between ++
      (List.replicate 15 c.toWord).flatten ++ tailNew := by
    rw [hB, hSevenPieces]
    simp only [initial, between, tailNew, ← hBlock, List.append_assoc]
  have hSpan : between ++ (List.replicate 15 c.toWord).flatten <:+:
      (List.replicate 4 a.toWord).flatten := by
    refine ⟨before ++ (List.replicate 15 c.toWord).flatten, after, ?_⟩
    rw [hFourPieces]
    simp only [between, ← hBlock, List.append_assoc]
  have hLong : 2 * a.toWord.length ≤
      (between ++ (List.replicate 15 c.toWord).flatten).length := by
    have hLength := congrArg List.length hBlock
    simp only [List.length_append] at hLength
    simp only [between, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  have hEnd (q : Fin K) : (familyOcc ∅ (Fin.castLE hKN q)).1.length +
      (familyOcc ∅ (Fin.castLE hKN q)).2.1.length ≤ initial.length := by
    obtain ⟨J, hFraction⟩ := (hRun.family.stage ∅).fractional (Fin.castLE hKN q) (hActive _)
    have hBound := hLeftEnd A (familyRoots ∅ (Fin.castLE hKN q)) Qold
      (familyOcc ∅ (Fin.castLE hKN q)).1 (familyOcc ∅ (Fin.castLE hKN q)).2.1
      (familyOcc ∅ (Fin.castLE hKN q)).2.2 J hA
      (((isMaximalRankOccurrence_iff n (r + 1) A _ _ _).mp (hMax _)).2.1)
      ((hRun.family.stage ∅).relator _ (hActive _)) hFraction (hLeft _ q.isLt)
    simp only [initial, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨hKM, hCubes⟩ := rank_signed_prefix_cubes_eq_of_original_separated_marker_geometry
    hRun.family hOtherRun.family hRun.signed hOtherRun.signed hm hn hbound (by omega) hCore
    c c a hc hc ha hcan hnot initial between tailOld tailNew 4 hFirstWord hSecondWord
    hSpan hLong K hKN hEnd
  have hCube (T : Finset (Fin K)) := (hCubes T).choose_spec.2.2
  have hOtherLeft (i : Fin M) (hi : i.val < K) : (otherFamilyOcc ∅ i).1.length ≤ P.length := by
    let q : Fin K := ⟨i.val, hi⟩
    have hCast : Fin.castLE hKM q = i := Fin.ext rfl
    have hMatch := (hCube ∅ q).1
    simp only [Finset.image_empty] at hMatch
    rw [((hRun.signed.side ∅ (Fin.castLE hKN q)).unprocessed (by simp)).1,
      ((hOtherRun.signed.side ∅ (Fin.castLE hKM q)).unprocessed (by simp)).1] at hMatch
    rw [hCast] at hMatch
    rw [← hMatch]
    exact hLeft _ q.isLt
  let common := P ++ (List.replicate 7 a.toWord).flatten
  have hAcommon : A.toWord = common ++ Qold := hA
  have hBcommon : B.toWord = common ++ Qnew := hB
  have hOtherRight (i : Fin M) (hi : K ≤ i.val) : P.length < (otherFamilyOcc ∅ i).1.length := by
    by_contra hNot
    obtain ⟨J, hFraction⟩ := (hOtherRun.family.stage ∅).fractional i (hOtherActive i)
    have hBound := hLeftEnd B (otherFamilyRoots ∅ i) Qnew
      (otherFamilyOcc ∅ i).1 (otherFamilyOcc ∅ i).2.1 (otherFamilyOcc ∅ i).2.2 J hB
      (((isMaximalRankOccurrence_iff n (r + 1) B _ _ _).mp (hOtherMax i)).2.1)
      ((hOtherRun.family.stage ∅).relator i (hOtherActive i)) hFraction (le_of_not_gt hNot)
    have haPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
      (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
    have hInside : (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length <
        common.length := by
      simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    obtain ⟨old, rest, hValue, _, _, hMatch, _, _⟩ :=
      rank_original_label_value_in_common_prefix hOtherRun.family hRun.family hm hn hbound hCore
        common Qnew Qold hBcommon hAcommon i hInside
    have hOldLeft : (familyOcc ∅ old).1.length ≤ P.length := by
      simpa only [hMatch] using le_of_not_gt hNot
    have hBefore : old ≤ boundary := Finset.le_max' labels old
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOldLeft⟩)
    change old.val ≤ boundary.val at hBefore
    dsimp only [K] at hi
    omega
  have hClosedOld := rank_prefix_cut_closed_by_seven_foreign_periods hRun.family hRun.signed
    hm hn hbound (by omega) hCore rankCertificationSequence interacts allowedLeft allowedRight
    hRun.policy a c ha hcan hnot hc hMarker P Qold hA hSmall K hLeft hRight
  have hClosedNew := rank_prefix_cut_closed_by_seven_foreign_periods hOtherRun.family
      hOtherRun.signed
    hm hn hbound (by omega) hCore rankCertificationSequence otherInteracts otherAllowedLeft
        otherAllowedRight
    hOtherRun.policy a c ha hcan hnot hc hMarker P Qnew hB hSmall K hOtherLeft hOtherRight
  have hAgreement := rank_winner_choices_eq_of_matching_closed_prefix m n hm hn hbound
    (r + 1) (by omega) triangles hPrevious A B N M
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight
    minimum corners otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc
        otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun hOtherRun
    hKN hKM hCube hClosedOld hClosedNew
  have hjBoundary : j ≤ boundary := Finset.le_max' labels j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hjK : j.val < K := by change j.val ≤ boundary.val at hjBoundary; dsimp only [K]; omega
  let q : Fin K := ⟨j.val, hjK⟩
  exact ⟨Fin.castLE hKM q, rfl, hAgreement q⟩

include hRun in
/-- An actual source winner cannot change a label before seven foreign
periods that it shares with a canonical comparison word. -/
theorem rank_winner_choice_false_before_common_seven_foreign_periods_of_canonical_comparison
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (hCanonical : B ∈ canonicalWords n (r + 1))
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ k ≤ r + 1, relators n k)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (P Qold Qnew : List (Fin m × Bool))
    (hA : A.toWord = P ++ (List.replicate 7 a.toWord).flatten ++ Qold)
    (hB : B.toWord = P ++ (List.replicate 7 a.toWord).flatten ++ Qnew)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 7 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (j : Fin N) (hj : (familyOcc ∅ j).1.length ≤ P.length) : choice j.val = false := by
  have hSelf := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev B
      hCanonical
  obtain ⟨_, _, M', ls, cs, crs, ws, fs, frs, fls, frrs, ss, srs,
      os, ors, ols, orrs, scs, scrs, costs, edges, als, ars, mins, cns, bits, hComparison, _⟩ :=
    (isRankWinnerOutput_iff n (r + 1) B B).mp hSelf
  have hPrevious : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hFalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound
    (r + 1) (by omega) triangles hPrevious B hCanonical M' ls cs crs ws fs frs fls frrs ss srs
    os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
  obtain ⟨j', _, hChoice⟩ := rank_winner_choices_agree_before_common_seven_foreign_periods
    (hRun := hRun) (hOtherRun := hComparison) hm hn hbound hr hprev
    a c ha hcan hnot hc hMarker P Qold Qnew hA hB hSmall j hj
  exact hChoice.trans (hFalse j')

end

end BurnsideX.Proof

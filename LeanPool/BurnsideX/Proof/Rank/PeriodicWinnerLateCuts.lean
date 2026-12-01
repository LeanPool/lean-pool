/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerEarlyCuts

/-! # The actual late periodic side by reflection of the same winner run -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_winner_matching_late_periodic_side (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (choice otherChoice : ℕ → Bool)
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
    (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (hMuA : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) A)
    (hMuB : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) B)
    (a L S R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (Npow Mpow q phase : ℕ) (hNpow : q + 20 ≤ Npow) (hMpow : q + 20 ≤ Mpow)
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hBword : B.toWord = S.toWord ++ (List.replicate Mpow a.toWord).flatten ++ R.toWord)
    (j : Fin N) (hPhase : 0 < phase) (hPhaseLe : phase ≤ a.toWord.length)
    (hStart : (familyOcc ∅ j).2.2.length = R.toWord.length + q * a.toWord.length + phase)
    (hShort : (familyOcc ∅ j).2.1.length < 2 * a.toWord.length)
    (T : Finset (Fin N)) (U : Finset (Fin M))
    (hSelected : ∀ i : Fin N, i ∈ T ↔ choice i.val = true)
    (hOtherSelected : ∀ i : Fin M, i ∈ U ↔ otherChoice i.val = true) :
    ∃ otherJ : Fin M,
      (otherFamilyOcc ∅ otherJ).2.2.length = (familyOcc ∅ j).2.2.length ∧
      (otherFamilyOcc ∅ otherJ).2.1 = (familyOcc ∅ j).2.1 ∧
      (signedOcc T j).2.2 = (otherSignedOcc U otherJ).2.2 ∧
      (signedOcc T j).2.1 = (otherSignedOcc U otherJ).2.1 := by
  classical
  have hprev' : ∀ i, i ≤ (r + 1) - 1 → RankConstructionHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hCore : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hDataInv := rank_winner_comparison_data_inv m n hm hn hbound (r + 1) (by omega) triangles
      hprev' A hA hMuA N
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners hRun.toRankWinnerComparisonDataHypotheses
  have hDecisionInv := rank_winner_profile_decision_inv m n hm hn hbound (r + 1) (by omega)
      triangles hprev' A hA hMuA N
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun
  have hRunInv := RankWinnerRunHypotheses.mk hDataInv hDecisionInv
  have hOtherDataInv := rank_winner_comparison_data_inv m n hm hn hbound (r + 1) (by omega)
      triangles hprev' B hB hMuB M
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
        otherFamilyLeft otherFamilyRight
    otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
        otherCorners
    hOtherRun.toRankWinnerComparisonDataHypotheses
  have hOtherDecisionInv := rank_winner_profile_decision_inv m n hm hn hbound (r + 1) (by omega)
      triangles hprev' B hB hMuB M
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
        otherFamilyLeft otherFamilyRight
    otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
        otherCorners
    otherChoice hOtherRun
  have hOtherRunInv := RankWinnerRunHypotheses.mk hOtherDataInv hOtherDecisionInv
  have hNotInv : a⁻¹ ^ n ∉ (⋃ q ≤ r + 1, relators n q) := by
    intro hmem
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hqr, haq⟩ := Set.mem_iUnion.mp hq
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n q := by
      by_cases hCurrent : q = r + 1
      · subst q
        exact relators_inv_of_core n (r + 1) (by omega) (by omega) hCore _ haq
      · exact (hCore q (by omega)).rel_inv _ haq
    rw [inv_pow, inv_inv] at hBack
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqr, hBack⟩⟩)
  have hWordInv : A⁻¹.toWord = R⁻¹.toWord ++
      (List.replicate Npow (a⁻¹).toWord).flatten ++ L⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, invRev_flatten_replicate,
      List.append_assoc] using congrArg FreeGroup.invRev hAword
  have hOtherWordInv : B⁻¹.toWord = R⁻¹.toWord ++
      (List.replicate Mpow (a⁻¹).toWord).flatten ++ S⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, invRev_flatten_replicate,
      List.append_assoc] using congrArg FreeGroup.invRev hBword
  have hChosenInv (J : ℕ) (S : Finset (Fin J)) (chosen : ℕ → Bool)
      (hChosen : ∀ i : Fin J, i ∈ S ↔ chosen i.val = true) (i : Fin J) :
      i ∈ S.image Fin.rev ↔ (if i.val < J then chosen (J - (i.val + 1)) else false) = true := by
    simp only [Fin.isLt, ite_true]
    change i ∈ S.image Fin.rev ↔ chosen i.rev.val = true
    constructor
    · intro hi
      obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hi
      have hk' : k = i.rev := by simpa only [Fin.rev_rev] using congrArg Fin.rev hki
      simpa only [hk'] using (hChosen k).mp hk
    · intro hi
      exact Finset.mem_image.mpr ⟨i.rev, (hChosen i.rev).mpr hi, Fin.rev_rev i⟩
  obtain ⟨otherJ, _hIndex, hOriginalSuffix, hOriginalBody, _hOriginalRoot, _hChoice,
    hFinalSuffix, hFinalBody, _hFinalRoot⟩ := exists_rank_winner_matching_early_periodic_side
    (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev := hprev)
    (hRun := hRunInv) (hOtherRun := hOtherRunInv)
    (a := a⁻¹) (L := R⁻¹) (R := L⁻¹) (S := S⁻¹) (ha := ha.inv)
    (hacyc := cyclicallyReduced_inv a hacyc) (hnot := hNotInv)
    (Npow := Npow) (Mpow := Mpow) (q := q) (phase := phase) (hNpow := hNpow) (hMpow := hMpow)
    (hAword := hWordInv) (hBword := hOtherWordInv) (j := j.rev) (hPhase := hPhase)
    (hPhaseLe := by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hPhaseLe)
    (hStart := by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length,
        FreeGroup.toWord_inv] using hStart)
    (hShort := by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length,
        FreeGroup.toWord_inv] using hShort)
    (T := T.image Fin.rev) (U := U.image Fin.rev) (hSelected := hChosenInv N T choice hSelected)
    (hOtherSelected := hChosenInv M U otherChoice hOtherSelected)
  refine ⟨otherJ.rev, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using hOriginalSuffix
  · simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_invRev] using congrArg
      FreeGroup.invRev hOriginalBody
  · simpa only [Finset.image_image, Function.comp_def, Fin.rev_rev, Finset.image_id',
      FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hFinalSuffix
  · simpa only [Finset.image_image, Function.comp_def, Fin.rev_rev, Finset.image_id',
      FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hFinalBody

end BurnsideX.Proof

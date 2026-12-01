/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerEndGroups
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPrefixActions

/-! # Exact old-quotient actions of the actual periodic end groups -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem chosen_initial_interval_image {K J : ℕ} (hKJ : K ≤ J)
    (choice otherChoice : ℕ → Bool) (p : Fin J → Prop) [DecidablePred p]
    (hPosition : ∀ i : Fin J, p i ↔ i.val < K)
    (hChoice : ∀ i : Fin K, choice i.val = otherChoice i.val) :
    (Finset.univ.filter (fun i : Fin K => choice i.val = true)).image (Fin.castLE hKJ) =
      Finset.univ.filter (fun i : Fin J => otherChoice i.val = true ∧ p i) := by
  classical
  ext i
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(hChoice j).symm.trans hj, (hPosition _).mpr j.isLt⟩
  · rintro ⟨hChosen, hPos⟩
    let j : Fin K := ⟨i.val, (hPosition i).mp hPos⟩
    exact ⟨j, (hChoice j).trans hChosen, Fin.ext rfl⟩

theorem rank_no_interior_left_winner_action_eq (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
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
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n r M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (hA : A ∈ canonicalWords n (r - 1))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ q ≤ r, relators n q))
    (P Q otherQ : List (Fin m × Bool)) (Npow Mpow : ℕ)
    (hNpow : 15 ≤ Npow) (hMpow : 15 ≤ Mpow)
    (hAword : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (hBword : B.toWord = P ++ (List.replicate Mpow a.toWord).flatten ++ otherQ)
    (hNoInterior : ∀ i : Fin N, ¬(P.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + Npow * a.toWord.length))
    (hOtherNoInterior : ∀ i : Fin M, ¬(P.length < (otherFamilyOcc ∅ i).1.length ∧
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + Mpow *
          a.toWord.length)) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators (m := m) n q))
    f (words (Finset.univ.filter (fun i : Fin N => choice i.val = true ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 * a.toWord.length))) *
        (f A)⁻¹ =
      f (otherWords (Finset.univ.filter (fun i : Fin M => otherChoice i.val = true ∧
        (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
            a.toWord.length))) *
          (f B)⁻¹ := by
  classical
  obtain ⟨K, hKN, hKM, hLeft, hOtherLeft, hCube, hChoices⟩ :=
    exists_rank_no_interior_matching_left_end_cube
      (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev := hprev)
      (hRun := hRun) (hOtherRun := hOtherRun) (hA := hA) (a := a) (ha := ha) (hnot := hnot)
      (P := P) (Q := Q) (otherQ := otherQ) (Npow := Npow) (Mpow := Mpow)
      (hNpow := hNpow) (hMpow := hMpow) (hAword := hAword) (hBword := hBword)
      (hNoInterior := hNoInterior) (hOtherNoInterior := hOtherNoInterior)
  let S := Finset.univ.filter (fun i : Fin K => choice i.val = true)
  have hOldImage := chosen_initial_interval_image hKN choice choice
    (fun i => (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 *
        a.toWord.length)
    hLeft (fun _ => rfl)
  have hNewImage := chosen_initial_interval_image hKM choice otherChoice
    (fun i => (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
        a.toWord.length)
    hOtherLeft hChoices
  have hOld := rank_certification_marked_cube_restrict hRun.signed (Fin.castLE hKN)
    (Fin.strictMono_castLE hKN) ∅ (fun _ => Finset.notMem_empty _)
  have hNew := rank_certification_marked_cube_restrict hOtherRun.signed (Fin.castLE hKM)
    (Fin.strictMono_castLE hKM) ∅ (fun _ => Finset.notMem_empty _)
  simp only [Finset.union_empty] at hOld hNew
  have hAction := rank_marked_turn_cube_relative_left_action_eq
    (hprev (r - 1) le_rfl).toRankCoreHypotheses hOld hNew
    (fun T i _hi => ⟨(hCube T i).1, (hCube T i).2.2⟩) S
  simpa only [Finset.image_empty, hRun.family.source, hOtherRun.family.source,
    S, hOldImage, hNewImage] using hAction

private theorem reversed_filter {J : ℕ} (p : Fin J → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin J => p i.rev)).image Fin.rev = Finset.univ.filter p := by
  classical
  rw [← Finset.filter_image, Finset.image_univ_of_surjective Fin.rev_surjective]

theorem rank_no_interior_right_winner_action_eq (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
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
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n r M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (hA : A ∈ canonicalWords n (r - 1)) (hB : B ∈ canonicalWords n (r - 1))
    (hMuA : ¬HasLargeRankPower n r ((n : ℚ) - 123) A)
    (hMuB : ¬HasLargeRankPower n r ((n : ℚ) - 123) B)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ q ≤ r, relators n q))
    (P otherP Q : List (Fin m × Bool)) (Npow Mpow : ℕ)
    (hNpow : 15 ≤ Npow) (hMpow : 15 ≤ Mpow)
    (hAword : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (hBword : B.toWord = otherP ++ (List.replicate Mpow a.toWord).flatten ++ Q)
    (hNoInterior : ∀ i : Fin N, ¬(P.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + Npow * a.toWord.length))
    (hOtherNoInterior : ∀ i : Fin M, ¬(otherP.length < (otherFamilyOcc ∅ i).1.length ∧
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < otherP.length + Mpow *
          a.toWord.length)) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators (m := m) n q))
    (f A)⁻¹ * f (words (Finset.univ.filter (fun i : Fin N => choice i.val = true ∧
      (familyOcc ∅ i).2.2.length + (familyOcc ∅ i).2.1.length < Q.length + 2 * a.toWord.length))) =
      (f B)⁻¹ * f (otherWords (Finset.univ.filter (fun i : Fin M => otherChoice i.val = true ∧
        (otherFamilyOcc ∅ i).2.2.length + (otherFamilyOcc ∅ i).2.1.length < Q.length + 2 *
            a.toWord.length))) := by
  classical
  have hCore : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hDataInv := rank_winner_comparison_data_inv m n hm hn hbound r hr triangles hprev A hA hMuA N
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners hRun.toRankWinnerComparisonDataHypotheses
  have hDecisionInv := rank_winner_profile_decision_inv m n hm hn hbound r hr triangles hprev A hA
      hMuA N
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun
  have hRunInv := RankWinnerRunHypotheses.mk hDataInv hDecisionInv
  have hOtherDataInv := rank_winner_comparison_data_inv m n hm hn hbound r hr triangles hprev B hB
      hMuB M
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
        otherFamilyLeft otherFamilyRight
    otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
        otherCorners
    hOtherRun.toRankWinnerComparisonDataHypotheses
  have hOtherDecisionInv := rank_winner_profile_decision_inv m n hm hn hbound r hr triangles hprev
      B hB hMuB M
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
        otherFamilyLeft otherFamilyRight
    otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
        otherCorners
    otherChoice hOtherRun
  have hOtherRunInv := RankWinnerRunHypotheses.mk hOtherDataInv hOtherDecisionInv
  have hNotInv : a⁻¹ ^ n ∉ (⋃ q ≤ r, relators n q) := by
    intro hmem
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hqr, haq⟩ := Set.mem_iUnion.mp hq
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n q := by
      by_cases hCurrent : q = r
      · subst q
        exact relators_inv_of_core n r (by omega) (by omega) hCore _ haq
      · exact (hCore q (by omega)).rel_inv _ haq
    rw [inv_pow, inv_inv] at hBack
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqr, hBack⟩⟩)
  have hWordInv : A⁻¹.toWord = FreeGroup.invRev Q ++
      (List.replicate Npow (a⁻¹).toWord).flatten ++ FreeGroup.invRev P := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, invRev_flatten_replicate,
      List.append_assoc] using congrArg FreeGroup.invRev hAword
  have hOtherWordInv : B⁻¹.toWord = FreeGroup.invRev Q ++
      (List.replicate Mpow (a⁻¹).toWord).flatten ++ FreeGroup.invRev otherP := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, invRev_flatten_replicate,
      List.append_assoc] using congrArg FreeGroup.invRev hBword
  have hActionInv := rank_no_interior_left_winner_action_eq
    (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev := hprev)
    (hRun := hRunInv) (hOtherRun := hOtherRunInv)
    (hA := canonicalWords_inv (hCore (r - 1) le_rfl) A hA)
    (a := a⁻¹) (ha := ha.inv) (hnot := hNotInv)
    (P := FreeGroup.invRev Q) (Q := FreeGroup.invRev P) (otherQ := FreeGroup.invRev otherP)
    (Npow := Npow) (Mpow := Mpow) (hNpow := hNpow) (hMpow := hMpow)
    (hAword := hWordInv) (hBword := hOtherWordInv)
    (hNoInterior := by
      intro i hInside
      simp only [Finset.image_empty, FreeGroup.invRev_length, FreeGroup.toWord_inv] at hInside
      have hMark := congrArg List.length
        (((isMaximalRankOccurrence_iff n r A _ _ _).mp (hRun.original_mark i.rev).1).2.1)
      have hWhole := congrArg List.length hAword
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hMark hWhole
      apply hNoInterior i.rev
      constructor <;> omega)
    (hOtherNoInterior := by
      intro i hInside
      simp only [Finset.image_empty, FreeGroup.invRev_length, FreeGroup.toWord_inv] at hInside
      have hMark := congrArg List.length
        (((isMaximalRankOccurrence_iff n r B _ _ _).mp (hOtherRun.original_mark i.rev).1).2.1)
      have hWhole := congrArg List.length hBword
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hMark hWhole
      apply hOtherNoInterior i.rev
      constructor <;> omega)
  have hMask (J : ℕ) (chosen : ℕ → Bool)
      (occ : Finset (Fin J) → Fin J → List (Fin m × Bool) × List (Fin m × Bool) × List
          (Fin m × Bool)) :
      (Finset.univ.filter (fun i : Fin J => (if i.val < J then chosen (J - (i.val + 1)) else
          false) = true ∧
        (FreeGroup.invRev (occ ((∅ : Finset (Fin J)).image Fin.rev) i.rev).2.2).length +
            (FreeGroup.invRev (occ ((∅ : Finset (Fin J)).image Fin.rev) i.rev).2.1).length <
          (FreeGroup.invRev Q).length + 2 * (a⁻¹).toWord.length)).image Fin.rev =
      Finset.univ.filter (fun i : Fin J => chosen i.val = true ∧
        (occ ∅ i).2.2.length + (occ ∅ i).2.1.length < Q.length + 2 * a.toWord.length) := by
    simpa only [Finset.image_empty, Fin.isLt, ite_true, Fin.val_rev, FreeGroup.invRev_length,
        FreeGroup.toWord_inv] using
      reversed_filter (fun i : Fin J => chosen i.val = true ∧
        (occ ∅ i).2.2.length + (occ ∅ i).2.1.length < Q.length + 2 * a.toWord.length)
  simp only [map_inv, inv_inv] at hActionInv
  have hRight := congrArg Inv.inv hActionInv
  simp only [mul_inv_rev, inv_inv] at hRight
  rw [hMask N choice familyOcc, hMask M otherChoice otherFamilyOcc] at hRight
  exact hRight

end BurnsideX.Proof

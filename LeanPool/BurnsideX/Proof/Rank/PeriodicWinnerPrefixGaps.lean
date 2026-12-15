/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerWindowMatch
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedPrefixGapLocality

/-! # The literal final gaps between consecutive periodic original marks

Both winner choices and actual output starting cuts are transported. External
selected turns are removed only through the checked local-gap theorem.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_winner_periodic_final_prefix_gaps (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (N : ℕ)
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
    (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hA : A ∈ canonicalWords n (r - 1))
    (a L R : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (j : Fin N) (q phase : ℕ) (hPhase : 0 < phase) (hPhaseLe : phase ≤ a.toWord.length)
    (hStart : (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase)
    (hDeepLeft : L.toWord.length + 8 * a.toWord.length < (familyOcc ∅ j).1.length)
    (hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 12) * a.toWord.length)
    (T : Finset (Fin N)) (hSelected : ∀ i : Fin N, i ∈ T ↔ choice i.val = true) :
    ∃ next nextNext : Fin N,
      (familyOcc ∅ next).1.length = (familyOcc ∅ j).1.length + a.toWord.length ∧
      (familyOcc ∅ nextNext).1.length = (familyOcc ∅ next).1.length + a.toWord.length ∧
      (familyOcc ∅ next).2.1 = (familyOcc ∅ j).2.1 ∧
      (familyOcc ∅ nextNext).2.1 = (familyOcc ∅ j).2.1 ∧
      familyRoots ∅ next = familyRoots ∅ j ∧ familyRoots ∅ nextNext = familyRoots ∅ j ∧
      (signedOcc T next).1.drop (signedOcc T j).1.length =
        (signedOcc T nextNext).1.drop (signedOcc T next).1.length ∧
      (signedOcc T next).1.length + (signedOcc T next).1.length =
        (signedOcc T nextNext).1.length + (signedOcc T j).1.length := by
  classical
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hq : 6 ≤ q := by
    by_contra hSmall
    have hMul := Nat.mul_le_mul_right a.toWord.length (show q ≤ 5 by omega)
    omega
  have hqUpper : q < Npow - 12 := by
    apply (Nat.mul_lt_mul_right hapos).mp
    omega
  have hFit : (q - 5) + 15 ≤ Npow := by omega
  let newHead := L.toWord ++ (List.replicate (q - 5) a.toWord).flatten
  let newTail := (List.replicate (Npow - ((q - 5) + 15)) a.toWord).flatten ++ R.toWord
  have hWindow : A.toWord = newHead ++ (List.replicate 15 a.toWord).flatten ++ newTail := by
    have hSplit : (List.replicate Npow a.toWord).flatten =
        (List.replicate (q - 5) a.toWord).flatten ++ (List.replicate 15 a.toWord).flatten ++
          (List.replicate (Npow - ((q - 5) + 15)) a.toWord).flatten := by
      conv_lhs => rw [show Npow = ((q - 5) + 15) + (Npow - ((q - 5) + 15)) by omega]
      rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
    simpa only [newHead, newTail, hSplit, List.append_assoc] using hAword
  have hRightSix : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 6) * a.toWord.length := by
    have hMul := Nat.mul_le_mul_right a.toWord.length (show Npow - 12 ≤ Npow - 6 by omega)
    omega
  obtain ⟨otherJ, q', phase', hPhase', hPhaseLe', hStart', hTargetStart, _hBody, _hRoot,
    _hLength, _hRows, _hAllowed, K, oldBase, newBase, f, g, jK, hF, hG, hf, _hg,
    hjF, hjG, hPrevious, _hNext, previous, next, hPrevOrder, hNextOrder,
    _hPreviousBody, hNextBody, _hPreviousRoot, hNextRoot, hPreviousStart, hNextStart,
    b, c, H, H', tail, tail', _hbRoot, _hb, _hc, hCube⟩ :=
    exists_rank_data_matching_periodic_window_with_anchors m n hm hn hbound r hr triangles hprev A
        A N N
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners
      hRun.toRankWinnerComparisonDataHypotheses hRun.toRankWinnerComparisonDataHypotheses
      hA a L R Npow hNpow ha hnot hAword newHead newTail hWindow j
      (by omega) hRightSix
  have hqEq : q = q' := by
    rcases lt_trichotomy q q' with hlt | heq | hgt
    · have hMul := Nat.mul_le_mul_right a.toWord.length (show q + 1 ≤ q' by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hMul
      omega
    · exact heq
    · have hMul := Nat.mul_le_mul_right a.toWord.length (show q' + 1 ≤ q by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hMul
      omega
  have hPhaseEq : phase = phase' := by rw [← hqEq] at hStart'; omega
  have hCenterShift : (familyOcc ∅ (g jK)).1.length = (familyOcc ∅ j).1.length +
      a.toWord.length := by
    rw [hjG, hTargetStart, ← hPhaseEq, hStart]
    dsimp only [newHead]
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    have hMul : (q - 5) * a.toWord.length + 5 * a.toWord.length = q * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 5 ≤ q)]
    omega
  obtain ⟨_emptyMiddle, _hOldEmpty, _hNewEmpty, hEmptyMarks, _hOldInside, _hNewInside⟩ := hCube ∅
  have hOriginal (i : Fin K) : ∃ P : List (Fin m × Bool),
      (familyOcc ∅ (f i)).1 = H ++ P ∧ (familyOcc ∅ (g i)).1 = H' ++ P ∧
      (familyOcc ∅ (f i)).2.1 = (familyOcc ∅ (g i)).2.1 ∧
      familyRoots ∅ (f i) = familyRoots ∅ (g i) := by
    obtain ⟨P, hOld, hNew, hBody, hRoot⟩ := hEmptyMarks i
    have hOldEmpty := (hRun.signed.side ∅ (f i)).unprocessed (Finset.notMem_empty _)
    have hNewEmpty := (hRun.signed.side ∅ (g i)).unprocessed (Finset.notMem_empty _)
    refine ⟨P, ?_⟩
    simpa only [Finset.image_empty, hOldEmpty.1, hOldEmpty.2, hNewEmpty.1, hNewEmpty.2] using
      And.intro hOld (And.intro hNew (And.intro hBody hRoot))
  have hShift (i : Fin K) : (familyOcc ∅ (g i)).1.length =
      (familyOcc ∅ (f i)).1.length + a.toWord.length := by
    obtain ⟨P, hOld, hNew, _hBody, _hRoot⟩ := hOriginal i
    obtain ⟨Pc, hOldC, hNewC, _hBodyC, _hRootC⟩ := hOriginal jK
    have hOldLength := congrArg List.length hOld
    have hNewLength := congrArg List.length hNew
    have hOldCenter := congrArg List.length hOldC
    have hNewCenter := congrArg List.length hNewC
    rw [hjF] at hOldCenter
    simp only [List.length_append] at hOldLength hNewLength hOldCenter hNewCenter
    omega
  have hNextIdent : g jK = f next := hRun.family.ordered.injective
    (hCenterShift.trans hNextStart.symm)
  have hLocalBits (i : Fin K) (hi : jK.val ≤ i.val + 1 ∧ i ≤ next) :
      f i ∈ T ↔ g i ∈ T := by
    have hPrevLe : previous ≤ i := by
      change previous.val ≤ i.val
      have hP : previous.val < jK.val := hPrevOrder
      omega
    have hSourceLeft := hRun.family.ordered.monotone (hf.monotone hPrevLe)
    have hSourceRight : (familyOcc ∅ (f i)).1.length + (familyOcc ∅ (f i)).2.1.length ≤
        (familyOcc ∅ (f next)).1.length + (familyOcc ∅ (f next)).2.1.length := by
      rcases eq_or_lt_of_le hi.2 with rfl | hlt
      · exact le_rfl
      · have hStartLt := hRun.family.ordered (hf hlt)
        exact ((hRun.original_mark (f i)).1.end_lt_of_start_lt A
          (familyOcc ∅ (f i)).1 (familyOcc ∅ (f i)).2.1 (familyOcc ∅ (f i)).2.2
          (familyOcc ∅ (f next)).1 (familyOcc ∅ (f next)).2.1 (familyOcc ∅ (f next)).2.2
          (hRun.original_mark (f next)).1 hStartLt).le
    have hDeepILeft : L.toWord.length + 6 * a.toWord.length < (familyOcc ∅ (f i)).1.length := by
      omega
    have hDeepIRight : (familyOcc ∅ (f i)).1.length + (familyOcc ∅ (f i)).2.1.length <
        L.toWord.length + (Npow - 10) * a.toWord.length := by
      rw [hNextBody] at hSourceRight
      have hMul := Nat.mul_le_mul_right a.toWord.length
        (show (Npow - 12) + 1 ≤ Npow - 10 by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hMul
      omega
    obtain ⟨successor, hSuccessorStart, _hSuccessorBody, _hSuccessorRoot,
      _hSuccessorLength, hChoice⟩ :=
      exists_rank_winner_periodic_successor m n hm hn hbound r hr triangles hprev A N
        lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight minimum corners choice hRun hA a L R Npow hNpow ha hnot hAword
        (f i) hDeepILeft hDeepIRight
    have hSuccessorEq : successor = g i := hRun.family.ordered.injective
      (hSuccessorStart.trans (hShift i).symm)
    rw [hSelected, hSelected, ← hSuccessorEq, hChoice]
  have hGap := rank_signed_final_prefix_gap_eq_of_matching_window_interval
    hRun.signed hRun.signed hRun.family.graph hRun.family.graph
    f g oldBase newBase hF hG H H'
    (by
      intro S i
      obtain ⟨middle, _hOld, _hNew, hMarks, _hInside, _hOtherInside⟩ := hCube S
      obtain ⟨P, hOld, hNew, _hBody, _hRoot⟩ := hMarks i
      exact ⟨P, hOld, hNew⟩)
    T T jK next hNextOrder.le hPrevious hLocalBits
  refine ⟨f next, g next, hNextStart, hShift next, hNextBody, ?_, hNextRoot, ?_, ?_, ?_⟩
  · exact (hOriginal next).choose_spec.2.2.1.symm.trans hNextBody
  · exact (hOriginal next).choose_spec.2.2.2.symm.trans hNextRoot
  · simpa only [hjF, hNextIdent] using hGap.1
  · simpa only [hjF, hNextIdent] using hGap.2

end BurnsideX.Proof

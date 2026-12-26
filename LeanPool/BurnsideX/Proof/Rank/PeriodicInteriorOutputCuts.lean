/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerLateCuts
public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerPrefixChain
public import LeanPool.BurnsideX.Proof.Rank.PeriodicInteriorLabelsPersistent

/-! # The actual winner template with an eligible periodic interior mark

The seed fixes two consecutive final prefixes and the final suffix at the
same phase anchor. Actual positioned labels and their repeated final gaps
then give the whole literal output for every longer exponent.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable
    (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (a L R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (step : ℕ) (hStep : 0 < step) (Nbase : ℕ) (hbase : 15 ≤ Nbase)
    (hscan : ∀ N, Nbase ≤ N →
      FreeGroup.IsReduced (L.toWord ++ (List.replicate (step * N) a.toWord).flatten ++ R.toWord) ∧
        L * a ^ (step * N) * R ∈ canonicalWords n r ∧
          ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (L * a ^ (step * N) * R))
    (sourceLeft u sourceRight : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (K : ℕ)
    (hMax : IsMaximalRankOccurrence n (r + 1) (L * a ^ (step * Nbase) * R) sourceLeft u sourceRight)
    (hb : b ^ n ∈ relators n (r + 1))
    (hFraction : u <+: (List.replicate K b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ u.length)
    (hLeft : L.toWord.length < sourceLeft.length)
    (hRight : sourceLeft.length + u.length < L.toWord.length + (step * Nbase) * a.toWord.length)

namespace exists_periodic_interior_winner_template_sampled

private abbrev SampledWinnerOutputProgram : Prop :=
    let Nseed : ℕ := max Nbase 60
    ∀ (_ : 60 ≤ step * Nseed),
    let A : FreeGroup (Fin m) := L * a ^ (step * Nseed) * R
    ∀ (_ : L * a ^ (step * Nseed) * R ∈ canonicalWords n r),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) (L * a ^ (step * Nseed) * R)),
    ∀ (_ : (L * a ^ (step * Nseed) * R).toWord = L.toWord ++ (List.replicate (step * Nseed)
      a.toWord).flatten ++ R.toWord),
    ∀ (_ : ∀ i ≤ r + 1 - 1, RankConstructionHypotheses m n i triangles),
    ∀ (_ : ∀ i ≤ r + 1 - 1, RankCoreHypotheses m n i triangles),
    ∀ (_ : IsCyclicallyCanonical n r a),
    ∀ (J : ℕ),
    ∀ (lengths : Fin J → ℕ),
    ∀ (cores : Fin J → List (Fin m × Bool)),
    ∀ (coreRoots : Fin J → FreeGroup (Fin m)),
    ∀ (words : Finset (Fin J) → FreeGroup (Fin m)),
    ∀ (occ : Finset (Fin J) → Fin J → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m
      × Bool)),
    ∀ (roots : Finset (Fin J) → Fin J → FreeGroup (Fin m)),
    ∀ (left : Finset (Fin J) → Fin J → List (Fin m × Bool)),
    ∀ (right : Finset (Fin J) → Fin J → List (Fin m × Bool)),
    ∀ (sideOcc : Finset (Fin J) → Fin J → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)),
    ∀ (signedOcc : Finset (Fin J) → Fin J → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)),
    ∀ (signedLeft : Finset (Fin J) → Fin J → List (Fin m × Bool)),
    ∀ (signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)),
    ∀ (sideCores : Fin J → Bool → List (Fin m × Bool)),
    ∀ (sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)),
    ∀ (cost : Fin J → Bool → Bool → Bool → ℚ),
    ∀ (interacts : Fin J → Fin J → Prop),
    ∀ (allowedLeft : Fin J → Bool → Prop),
    ∀ (allowedRight : Fin J → Bool → Prop),
    ∀ (minimum : Fin J → Bool → Bool × Bool),
    ∀ (corners : Fin J → Bool → Finset (Fin J)),
    ∀ (choice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) J A lengths cores coreRoots words occ roots
      left right sideOcc sideRoots signedOcc
      signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft
      allowedRight minimum corners
      choice),
    ∀ (base : Fin J),
    ∀ (phase : ℕ),
    ∀ (_ : 0 < phase),
    ∀ (_ : phase ≤ a.toWord.length),
    ∀ (_ : (occ ∅ base).2.1 = u),
    ∀ (_ : (occ ∅ base).1.length = L.toWord.length + 6 * a.toWord.length + phase),
    ∀ (_ : u.length < 2 * a.toWord.length),
    ∀ (_ : L.toWord.length < (occ ∅ base).1.length),
    let q : ℕ := step * Nseed - 21
    ∀ (_ : q + 21 = step * Nseed),
    ∀ (_ : 9 ≤ q),
    ∀ (_ : q * a.toWord.length + 21 * a.toWord.length = step * Nseed * a.toWord.length),
    ∀ (_ : (occ ∅ base).1.length - L.toWord.length = 6 * a.toWord.length + phase),
    ∀ (anchor : Fin J),
    ∀ (_ : (occ ∅ anchor).2.1 = u),
    ∀ (_ : (occ ∅ anchor).1.length = L.toWord.length + q * a.toWord.length + phase),
    ∀ (_ : (occ ∅ anchor).2.1.length = u.length),
    ∀ (next : Fin J),
    ∀ (_ : (occ ∅ next).2.1 = u),
    ∀ (_ : (occ ∅ next).1.length = L.toWord.length + (q + 1) * a.toWord.length + phase),
    let T : Finset (Fin J) := {i | choice (↑i : ℕ) = true}
    ∀ (_ : ∀ (i : Fin J), i ∈ T ↔ choice (↑i : ℕ) = true),
    let Praw : List (Fin m × Bool) := (signedOcc T anchor).1
    let Qraw : List (Fin m × Bool) := (signedOcc T anchor).2.1 ++ (signedOcc T anchor).2.2
    let Graw : List (Fin m × Bool) := List.drop Praw.length (signedOcc T next).1
    ∀ (_ : (signedOcc T next).1 = Praw ++ Graw),
    let P : FreeGroup (Fin m) := FreeGroup.mk Praw
    let period : FreeGroup (Fin m) := FreeGroup.mk Graw
    let Q : FreeGroup (Fin m) := FreeGroup.mk Qraw
    ∀ (_ : P.toWord = Praw),
    ∀ (_ : period.toWord = Graw),
    ∀ (_ : Q.toWord = Qraw),
    ∀ (_ : A.toWord.length = (occ ∅ anchor).1.length + (occ ∅ anchor).2.1.length + (occ ∅
      anchor).2.2.length),
    ∀ (_ : A.toWord.length = L.toWord.length + step * Nseed * a.toWord.length +
      R.toWord.length),
    ∀ (_ : R.toWord.length < (occ ∅ anchor).2.2.length ∧ (occ ∅ anchor).2.2.length ≤
      R.toWord.length + 21 * a.toWord.length),
    let offset : ℕ := (occ ∅ anchor).2.2.length - R.toWord.length
    let inverseQ : ℕ := (offset - 1) / a.toWord.length
    let inversePhase : ℕ := (offset - 1) % a.toWord.length + 1
    ∀ (_ : 0 < inversePhase ∧ inversePhase ≤ a.toWord.length),
    ∀ (_ : inverseQ ≤ 20),
    ∀ (_ : (occ ∅ anchor).2.2.length = R.toWord.length + inverseQ * a.toWord.length +
      inversePhase),
    ∀ (_ : ∀ (D k : ℕ),
      k ≤ D →
        (List.replicate D a.toWord).flatten =
          (List.replicate k a.toWord).flatten ++ (List.replicate (D - k) a.toWord).flatten),
    let common : List (Fin m × Bool) := L.toWord ++ (List.replicate 15 a.toWord).flatten
    let refTail : List (Fin m × Bool) := (List.replicate (step * Nseed - 15) a.toWord).flatten
      ++ R.toWord
    ∀ (_ : A.toWord = common ++ refTail),
    ∀ (_ : (occ ∅ base).1.length + (occ ∅ base).2.1.length < common.length),
    ∀ (N : ℕ),
    ∀ (_ : Nseed ≤ N),
    ∀ (_ : step * Nseed ≤ step * N),
    ∀ (_ : 15 ≤ step * N),
    ∀ (_ : L * a ^ (step * N) * R ∈ canonicalWords n r),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) (L * a ^ (step * N) * R)),
    ∀ (_ : (L * a ^ (step * N) * R).toWord = L.toWord ++ (List.replicate (step * N)
      a.toWord).flatten ++ R.toWord),
    ∃ B,
      IsRankWinnerOutput n (r + 1) (L * a ^ (step * N) * R) B ∧
        B.toWord = P.toWord ++ (List.replicate (step * (N - Nseed)) period.toWord).flatten ++
      Q.toWord

include m n hm hn hbound r hr triangles hprev a L R ha hnot step Nbase u in
private theorem sampled_template_of_winner_output :
    SampledWinnerOutputProgram m n r triangles a L R step Nbase u := by
  unfold SampledWinnerOutputProgram
  classical
  intro Nseed hSeedPower60 A hA hMuA hAword hprev' hCore hCan J lengths cores coreRoots words
    occ roots left right sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
    sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice
    hRun base phase hPhase hPhaseLe hBaseBody hBaseStart hShort hBaseLeft q hQ21 hQ
    hSeedCopies hBaseOffset anchor hAnchorBody hAnchorStart hAnchorBodyLength next hNextBody
    hNextStart T hSelected Praw Qraw Graw hPrefixNext P period Q hPWord hGWord hQWord
    hOriginalRefWord hOriginalWhole hSuffixBounds offset inverseQ inversePhase hInversePhase
    hInverseQ hInverseStart hSplit common refTail hCommonRef hBaseFits N hN hStepTarget hN15
    hB hMuB hBword
  let A' : FreeGroup (Fin m) := L * a ^ (step * N) * R
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
        hOtherRun⟩ :=
    exists_rank_winner_run_succ m n hm hn hbound (r + 1) (by omega) triangles hprev' A' hB hMuB
  let U := Finset.univ.filter (fun i : Fin M => otherChoice i.val = true)
  have hOtherSelected (i : Fin M) : i ∈ U ↔ otherChoice i.val = true := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
  let newTail := (List.replicate (step * N - 15) a.toWord).flatten ++ R.toWord
  have hCommonNew : A'.toWord = common ++ newTail := by
    simpa only [common, newTail, hSplit (step * N) 15 hN15, List.append_assoc] using hBword
  obtain ⟨otherBase, _tail, _hBaseIndex, _hCommon, _hTail, hOtherBase, _hOtherRoot,
      _hOtherLength⟩ :=
    rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hCore
      common refTail newTail hCommonRef hCommonNew base hBaseFits
  have hOtherBaseBody : (otherOcc ∅ otherBase).2.1 = u :=
    (congrArg (fun z => z.2.1) hOtherBase).trans hBaseBody
  have hOtherBaseStart : (otherOcc ∅ otherBase).1.length = L.toWord.length + 6 * a.toWord.length +
      phase := by
    simpa only [hOtherBase] using hBaseStart
  have hOtherBaseOffset : (otherOcc ∅ otherBase).1.length - L.toWord.length = 6 * a.toWord.length
      + phase := by omega
  let count := step * (N - Nseed)
  have hIndexSplit : step * N = step * Nseed + step * (N - Nseed) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hN]
  have hCountCopies : q + count + 21 = step * N := by dsimp only [count]; omega
  have hPositions (i : Fin (count + 2)) : ∃ j : Fin M,
      (otherOcc ∅ j).2.1 = u ∧
      (otherOcc ∅ j).1.length = L.toWord.length + (q + i.val) * a.toWord.length + phase := by
    have hNcopies := Nat.mul_le_mul_right a.toWord.length (show q + i.val + 4 ≤ step *
        N by have := i.isLt; omega)
    simp only [Nat.add_mul] at hNcopies
    obtain ⟨j, hBody, _hRoot, _hLength, hStart⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hCore hOtherRun.family
        a L.toWord R.toWord (step * N) hBword otherBase (by omega) (by
          rw [hOtherBaseBody]
          have hMul := Nat.mul_le_mul_right a.toWord.length (show 15 ≤ step * N by omega)
          omega)
        ((q + i.val) * a.toWord.length + phase) (by omega)
        (by rw [hOtherBaseBody]; simp only [Nat.add_mul]; omega) (by
          rw [hOtherBaseOffset]
          simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod])
    exact ⟨j, hBody.trans hOtherBaseBody, by simpa only [Nat.add_assoc] using hStart⟩
  choose anchors hAnchorBodies hAnchorStarts using hPositions
  obtain ⟨G, hChain⟩ := exists_rank_winner_periodic_final_prefix_chain
    (hm := hm) (hn := hn) (hbound := hbound) (hr := show 2 ≤ r + 1 by omega)
    (triangles := triangles) (hprev := hprev') (hRun := hOtherRun) (hA := hB)
    (a := a) (L := L) (R := R) (Npow := step * N) (hNpow := hN15) (ha := ha) (hnot := hnot)
        (hAword := hBword)
    (q := q) (phase := phase) (count := count) (hQ := hQ) (hRoom := by omega)
    (hPhase := hPhase) (hPhaseLe := hPhaseLe) (j := anchors) (hStart := hAnchorStarts)
    (hShort := fun i => by rw [hAnchorBodies i]; exact hShort) (T := U)
        (hSelected := hOtherSelected)
  obtain ⟨otherAnchor, _hIndex, hOtherAnchorStart, _hBody, _hRoot, _hChoice, hFixedPrefix,
      _hFinalBody, _hFinalRoot⟩ :=
    exists_rank_winner_matching_early_periodic_side
      (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev :=
          hprev)
      (hRun := hRun) (hOtherRun := hOtherRun) (a := a) (L := L) (R := R) (S := R)
      (ha := ha) (hacyc := hCan.cyclicallyReduced) (hnot := hnot) (Npow := step * Nseed)
          (Mpow := step * N)
      (q := q) (phase := phase) (hNpow := by omega) (hMpow := by omega)
      (hAword := hAword) (hBword := hBword) (j := anchor) (hPhase := hPhase) (hPhaseLe :=
          hPhaseLe)
      (hStart := hAnchorStart) (hShort := by rw [hAnchorBody]; exact hShort)
      (T := T) (U := U) (hSelected := hSelected) (hOtherSelected := hOtherSelected)
  have hAnchorZero : otherAnchor = anchors 0 := hOtherRun.family.ordered.injective (by
    rw [hOtherAnchorStart, hAnchorStarts 0, hAnchorStart]
    simp only [Fin.val_zero, Nat.add_zero])
  obtain ⟨otherNext, _hNextIndex, hOtherNextStart, _hNextBody, _hNextRoot, _hNextChoice,
      hFixedNextPrefix,
    _hNextFinalBody, _hNextFinalRoot⟩ := exists_rank_winner_matching_early_periodic_side
      (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev :=
          hprev)
      (hRun := hRun) (hOtherRun := hOtherRun) (a := a) (L := L) (R := R) (S := R)
      (ha := ha) (hacyc := hCan.cyclicallyReduced) (hnot := hnot) (Npow := step * Nseed)
          (Mpow := step * N)
      (q := q + 1) (phase := phase) (hNpow := by omega) (hMpow := by omega)
      (hAword := hAword) (hBword := hBword) (j := next) (hPhase := hPhase) (hPhaseLe := hPhaseLe)
      (hStart := hNextStart) (hShort := by rw [hNextBody]; exact hShort)
      (T := T) (U := U) (hSelected := hSelected) (hOtherSelected := hOtherSelected)
  have hOneVal : (1 : Fin (count + 2)).val = 1 := rfl
  have hAnchorOne : otherNext = anchors 1 := hOtherRun.family.ordered.injective (by
    rw [hOtherNextStart, hAnchorStarts 1, hOneVal, hNextStart])
  have hZeroPrefix : (otherSignedOcc U (anchors 0)).1 = Praw := by
    simpa only [hAnchorZero] using hFixedPrefix.symm
  have hOnePrefix : (otherSignedOcc U (anchors 1)).1 = (signedOcc T next).1 := by
    simpa only [hAnchorOne] using hFixedNextPrefix.symm
  have hGapEq : G = Graw := by
    have hOne := hChain 1
    rw [hOneVal, hZeroPrefix, hOnePrefix, List.replicate_one, List.flatten_singleton] at hOne
    exact List.append_cancel_left (hOne.symm.trans hPrefixNext)
  obtain ⟨otherLate, hLateSuffix, hLateBody, hFinalSuffix, hFinalBody⟩ :=
    exists_rank_winner_matching_late_periodic_side
      (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev :=
          hprev)
      (hRun := hRun) (hOtherRun := hOtherRun) (hA := hA) (hB := hB) (hMuA := hMuA) (hMuB := hMuB)
      (a := a) (L := L) (S := L) (R := R) (ha := ha) (hacyc := hCan.cyclicallyReduced)
          (hnot := hnot)
      (Npow := step * Nseed) (Mpow := step * N) (q := inverseQ) (phase := inversePhase)
      (hNpow := by omega) (hMpow := by omega) (hAword := hAword) (hBword := hBword)
      (j := anchor) (hPhase := hInversePhase.1) (hPhaseLe := hInversePhase.2)
      (hStart := hInverseStart) (hShort := by rw [hAnchorBody]; exact hShort)
      (T := T) (U := U) (hSelected := hSelected) (hOtherSelected := hOtherSelected)
  let last : Fin (count + 2) := ⟨count, by omega⟩
  have hLastIdent : otherLate = anchors last := hOtherRun.family.ordered.injective (by
    have hLateWord := congrArg List.length
      (((isMaximalRankOccurrence_iff n (r + 1) A' _ _ _).mp (hOtherRun.original_mark
          otherLate).1).2.1)
    have hWhole := congrArg List.length hBword
    have hStartLast := hAnchorStarts last
    have hCopies : (q + count) * a.toWord.length + 21 * a.toWord.length = (step * N) *
        a.toWord.length := by
      rw [← Nat.add_mul, hCountCopies]
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLateWord hWhole
    change A'.toWord.length =
      L.toWord.length + (step * N) * a.toWord.length + R.toWord.length at hWhole
    rw [hLateBody, hAnchorBody] at hLateWord
    change (otherOcc ∅ (anchors last)).1.length = L.toWord.length + (q + count) * a.toWord.length
        + phase at hStartLast
    omega)
  have hFinalWord : (otherWords U).toWord = (otherSignedOcc U (anchors last)).1 ++
      (otherSignedOcc U (anchors last)).2.1 ++ (otherSignedOcc U (anchors last)).2.2 :=
    ((isMaximalRankOccurrence_iff n (r + 1) (otherWords U) _ _ _).mp
      (hOtherRun.signed.side U (anchors last)).maximal).2.1
  have hLastPrefix := hChain last
  rw [hZeroPrefix, hGapEq] at hLastPrefix
  rw [hLastIdent] at hFinalSuffix hFinalBody
  have hOutput : IsRankWinnerOutput n (r + 1) A' (otherWords U) := by
    exact (isRankWinnerOutput_iff n (r + 1) A' _).mpr
      ⟨hB, hMuB, M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
        otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
        otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
        otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners,
        otherChoice, hOtherRun, rfl⟩
  refine ⟨otherWords U, hOutput, ?_⟩
  rw [hPWord, hGWord, hQWord, hFinalWord, hLastPrefix, ← hFinalBody, ← hFinalSuffix]
  simp only [Qraw, last, count, List.append_assoc]

end exists_periodic_interior_winner_template_sampled

open exists_periodic_interior_winner_template_sampled

include m n hm hn hbound r hr triangles hprev a L R ha hnot step hStep Nbase hbase hscan
    sourceLeft u sourceRight b K hMax hb hFraction hLong hLeft hRight in
theorem exists_periodic_interior_winner_template_sampled :
    ∃ P period Q : FreeGroup (Fin m), ∃ Nseed : ℕ, Nbase ≤ Nseed ∧
      ∀ N, Nseed ≤ N → ∃ B : FreeGroup (Fin m),
        IsRankWinnerOutput n (r + 1) (L * a ^ (step * N) * R) B ∧
        B.toWord = P.toWord ++ (List.replicate (step * (N - Nseed)) period.toWord).flatten ++
            Q.toWord := by
  classical
  have hStepMul (k : ℕ) : k ≤ step * k := by
    have h := Nat.mul_le_mul_right k (show 1 ≤ step by omega)
    simpa only [Nat.one_mul] using h
  let Nseed := max Nbase 60
  have hSeedBase : Nbase ≤ Nseed := le_max_left _ _
  have hSeed60 : 60 ≤ Nseed := le_max_right _ _
  have hSeedPower60 : 60 ≤ step * Nseed := hSeed60.trans (hStepMul Nseed)
  have hSeed15 : 15 ≤ step * Nseed := (hbase.trans hSeedBase).trans (hStepMul Nseed)
  let A := L * a ^ (step * Nseed) * R
  obtain ⟨hRedA, hA, hMuA⟩ := hscan Nseed hSeedBase
  have hAword := toWord_mul_pow_mul_of_reduced L a R (step * Nseed) hRedA
  have hBaseWord := toWord_mul_pow_mul_of_reduced L a R (step * Nbase) (hscan Nbase le_rfl).1
  have hprev' : ∀ i, i ≤ (r + 1) - 1 → RankConstructionHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hNotOld : a ^ n ∉ (⋃ i ≤ r, relators n i) := by
    rintro hOld
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨hir, hai⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hai⟩⟩)
  have hCan := isCyclicallyCanonical_of_power_occurrence a ha hNotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hSeed15).isInfix.trans ⟨L.toWord, R.toWord,
        hAword.symm⟩⟩
  obtain ⟨J, lengths, cores, coreRoots, words, occ, roots, left, right, sideOcc, sideRoots,
    signedOcc, signedRoots, signedLeft, signedRight, sideCores, sideCoreRoots, cost,
    interacts, allowedLeft, allowedRight, minimum, corners, choice, hRun⟩ :=
    exists_rank_winner_run_succ m n hm hn hbound (r + 1) (by omega) triangles hprev' A hA hMuA
  obtain ⟨base, phase, hPhase, hPhaseLe, hBaseBody, _hBaseRoot, hBaseStart, hShort, hBaseLeft,
      hBaseRight⟩ :=
    exists_rank_certification_interior_label_in_other_power hm hn hbound (by omega) hCore
      hRun.family hA a ha hnot L.toWord R.toWord (step * Nseed) hSeed15 hAword
      (L * a ^ (step * Nbase) * R) b sourceLeft u sourceRight L.toWord R.toWord (step * Nbase) K
      hBaseWord hMax hb hFraction hLong hLeft hRight
  let q := step * Nseed - 21
  have hQ21 : q + 21 = step * Nseed := Nat.sub_add_cancel (by omega)
  have hQ : 9 ≤ q := by omega
  have hSeedCopies : q * a.toWord.length + 21 * a.toWord.length = (step * Nseed) *
      a.toWord.length := by
    rw [← Nat.add_mul, hQ21]
  have hBaseOffset : (occ ∅ base).1.length - L.toWord.length = 6 * a.toWord.length +
      phase := by omega
  have hResidue (t : ℕ) : ((occ ∅ base).1.length - L.toWord.length) % a.toWord.length =
      (t * a.toWord.length + phase) % a.toWord.length := by
    rw [hBaseOffset]
    simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  have hAtRef (t : ℕ) (ht : 0 < t * a.toWord.length + phase)
      (hFit : t * a.toWord.length + phase + u.length < (step * Nseed) * a.toWord.length) :
      ∃ j : Fin J, (occ ∅ j).2.1 = u ∧
        (occ ∅ j).1.length = L.toWord.length + t * a.toWord.length + phase := by
    obtain ⟨j, hBody, _hRoot, _hLength, hStart⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hCore hRun.family
        a L.toWord R.toWord (step * Nseed) hAword base hBaseLeft hBaseRight
        (t * a.toWord.length + phase) ht (by simpa only [hBaseBody] using hFit) (hResidue t)
    exact ⟨j, hBody.trans hBaseBody, by simpa only [Nat.add_assoc] using hStart⟩
  obtain ⟨anchor, hAnchorBody, hAnchorStart⟩ := hAtRef q (by omega) (by omega)
  have hAnchorBodyLength := congrArg List.length hAnchorBody
  obtain ⟨next, hNextBody, hNextStart⟩ := hAtRef (q + 1) (by omega) (by
    simp only [Nat.add_mul, Nat.one_mul]
    omega)
  have hAnchorNext : anchor < next := hRun.family.ordered.lt_iff_lt.mp (by
    simp only [Nat.add_mul, Nat.one_mul] at hNextStart
    omega)
  let T := Finset.univ.filter (fun i : Fin J => choice i.val = true)
  have hSelected (i : Fin J) : i ∈ T ↔ choice i.val = true := by simp only [T, Finset.mem_filter,
      Finset.mem_univ, true_and]
  let Praw := (signedOcc T anchor).1
  let Qraw := (signedOcc T anchor).2.1 ++ (signedOcc T anchor).2.2
  let Graw := (signedOcc T next).1.drop Praw.length
  have hWordRef (i : Fin J) : (words T).toWord =
      (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ (signedOcc T i).2.2 :=
    ((isMaximalRankOccurrence_iff n (r + 1) (words T) _ _ _).mp (hRun.signed.side T i).maximal).2.1
  have hPWordRef : (words T).toWord = Praw ++ Qraw := by
    simpa only [Praw, Qraw, List.append_assoc] using hWordRef anchor
  have hPrefixNext : (signedOcc T next).1 = Praw ++ Graw := by
    obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le
      (show Praw <+: (words T).toWord from ⟨Qraw, hPWordRef.symm⟩)
      (show (signedOcc T next).1 <+: (words T).toWord from
        ⟨(signedOcc T next).2.1 ++ (signedOcc T next).2.2,
          by simpa only [List.append_assoc] using (hWordRef next).symm⟩)
      (hRun.signed.ordered T hAnchorNext).le
    dsimp only [Graw]
    rw [← hG, List.drop_left]
  have hRedPQ : FreeGroup.IsReduced (Praw ++ Qraw) := by
    rw [← hPWordRef]
    exact FreeGroup.isReduced_toWord
  have hRedG : FreeGroup.IsReduced Graw := by
    have hRed := FreeGroup.isReduced_toWord (x := words T)
    rw [hWordRef next] at hRed
    have hPrefixRed := hRed.left_of_append.left_of_append
    rw [hPrefixNext] at hPrefixRed
    exact hPrefixRed.right_of_append
  let P := FreeGroup.mk Praw
  let period := FreeGroup.mk Graw
  let Q := FreeGroup.mk Qraw
  have hRedP : FreeGroup.IsReduced Praw := hRedPQ.left_of_append
  have hRedQ : FreeGroup.IsReduced Qraw := hRedPQ.right_of_append
  have hPWord : P.toWord = Praw := FreeGroup.toWord_mk.trans hRedP.reduce_eq
  have hGWord : period.toWord = Graw := FreeGroup.toWord_mk.trans hRedG.reduce_eq
  have hQWord : Q.toWord = Qraw := FreeGroup.toWord_mk.trans hRedQ.reduce_eq
  have hOriginalRefWord := congrArg List.length
    (((isMaximalRankOccurrence_iff n (r + 1) A _ _ _).mp (hRun.original_mark anchor).1).2.1)
  have hOriginalWhole := congrArg List.length hAword
  simp only [List.length_append,
    PowerRemainder.length_flatten_replicate] at hOriginalRefWord hOriginalWhole
  change A.toWord.length =
    L.toWord.length + (step * Nseed) * a.toWord.length + R.toWord.length at hOriginalWhole
  have hSuffixBounds : R.toWord.length < (occ ∅ anchor).2.2.length ∧
      (occ ∅ anchor).2.2.length ≤ R.toWord.length + 21 * a.toWord.length := by
    rw [hAnchorBody] at hOriginalRefWord
    omega
  let offset := (occ ∅ anchor).2.2.length - R.toWord.length
  have hOffsetPos : 0 < offset := by dsimp only [offset]; omega
  have hOffsetUpper : offset ≤ 21 * a.toWord.length := by dsimp only [offset]; omega
  let inverseQ := (offset - 1) / a.toWord.length
  let inversePhase := (offset - 1) % a.toWord.length + 1
  have hInversePhase : 0 < inversePhase ∧ inversePhase ≤ a.toWord.length := by
    have hMod := Nat.mod_lt (offset - 1) hapos
    dsimp only [inversePhase]
    omega
  have hOffset : offset = inverseQ * a.toWord.length + inversePhase := by
    have hDiv := Nat.mod_add_div (offset - 1) a.toWord.length
    rw [Nat.mul_comm a.toWord.length] at hDiv
    dsimp only [inverseQ, inversePhase]
    omega
  have hInverseQ : inverseQ ≤ 20 := by
    by_contra hLarge
    have hMul := Nat.mul_le_mul_right a.toWord.length (show 21 ≤ inverseQ by omega)
    omega
  have hInverseStart : (occ ∅ anchor).2.2.length =
      R.toWord.length + inverseQ * a.toWord.length + inversePhase := by
    dsimp only [offset] at hOffset
    omega
  have hSplit (D k : ℕ) (hk : k ≤ D) : (List.replicate D a.toWord).flatten =
      (List.replicate k a.toWord).flatten ++ (List.replicate (D - k) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hk]
  let common := L.toWord ++ (List.replicate 15 a.toWord).flatten
  let refTail := (List.replicate (step * Nseed - 15) a.toWord).flatten ++ R.toWord
  have hCommonRef : A.toWord = common ++ refTail := by
    simpa only [common, refTail, hSplit (step * Nseed) 15 hSeed15, List.append_assoc] using hAword
  have hBaseFits : (occ ∅ base).1.length + (occ ∅ base).2.1.length < common.length := by
    rw [hBaseBody, hBaseStart]
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  refine ⟨P, period, Q, Nseed, hSeedBase, ?_⟩
  intro N hN
  have hNB : Nbase ≤ N := hSeedBase.trans hN
  have hStepTarget : step * Nseed ≤ step * N := Nat.mul_le_mul_left step hN
  have hN15 : 15 ≤ step * N := hSeed15.trans hStepTarget
  let A' := L * a ^ (step * N) * R
  obtain ⟨hRedB, hB, hMuB⟩ := hscan N hNB
  have hBword := toWord_mul_pow_mul_of_reduced L a R (step * N) hRedB
  exact sampled_template_of_winner_output
    m n hm hn hbound r hr triangles hprev a L R ha hnot step Nbase u
    hSeedPower60 hA hMuA hAword hprev' hCore hCan J
    lengths cores coreRoots words occ roots left right sideOcc sideRoots signedOcc signedRoots
    signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
    minimum corners choice hRun base phase hPhase hPhaseLe hBaseBody hBaseStart hShort
    hBaseLeft hQ21 hQ hSeedCopies hBaseOffset anchor hAnchorBody hAnchorStart
    hAnchorBodyLength next hNextBody hNextStart hSelected hPrefixNext hPWord hGWord hQWord
    hOriginalRefWord hOriginalWhole hSuffixBounds hInversePhase hInverseQ hInverseStart hSplit
    hCommonRef hBaseFits N hN hStepTarget hN15 hB hMuB hBword

end
end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.MarkerSpanHeldFaces
public import LeanPool.BurnsideX.Proof.Rank.GoodPeriodicMarkerEndpointLosses

/-! # The actual good-phase span yields nine copies at every corner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
  {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
    familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hm hn hbound hs hprev hFamily hSigned in
theorem exists_rank_good_phase_nine_copies_at_every_actual_mask
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ t ≤ s, relators n t)) (hc : c ^ n ∈ relators n s)
    (hCyclic : ∃ phase : ℕ,
      (List.replicate 15 c.toWord).flatten <:+: a.toWord.rotate phase)
    (copies : ℕ) (hCopies : 15 ≤ copies) (P Q : List (Fin m × Bool))
    (hWord : A.toWord = P ++ (List.replicate copies a.toWord).flatten ++ Q)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate copies a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (i j : Fin N) (hij : i ≤ j) (hInitial : (familyOcc ∅ i).1.length ≤ P.length)
    (hTerminal : P.length + (List.replicate copies a.toWord).flatten.length ≤
      (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length) :
    ∃ k l : Fin N, ∃ b a' : FreeGroup (Fin m), ∃ H before after : List (Fin m × Bool),
      k ⋖ l ∧ i ≤ k ∧ l ≤ j ∧ b ^ n ∈ relators n s ∧
      List.IsRotated a'.toWord a.toWord ∧
      IsPrimitive a' ∧ IsCyclicallyCanonical n (s - 1) a' ∧
      a' ^ n ∉ (⋃ t ≤ s, relators n t) ∧
      a'.toWord = (List.replicate 15 b.toWord).flatten ++ H ∧
      (List.replicate 8 a'.toWord).flatten <:+: (List.replicate copies a.toWord).flatten ∧
      P.length ≤ ((familyOcc ∅ k).1 ++ (familyOcc ∅ k).2.1 ++ before).length ∧
      (familyOcc ∅ l).1 = (familyOcc ∅ k).1 ++ (familyOcc ∅ k).2.1 ++ before ++
        (List.replicate 10 a'.toWord).flatten ++ (List.replicate 15 b.toWord).flatten ++ after ∧
      ∀ base : Finset (Fin N), ∃ Pnew Qnew : List (Fin m × Bool),
        (words base).toWord = Pnew ++ (List.replicate 9 a'.toWord).flatten ++ Qnew ∧
        (signedOcc base k).1.length ≤ Pnew.length ∧
        (k ∉ base → (signedOcc base k).1.length + (signedOcc base k).2.1.length ≤ Pnew.length) ∧
        (k ∉ base → Pnew = (signedOcc base k).1 ++ (signedOcc base k).2.1 ++ before) := by
  classical
  obtain ⟨k, l, G, hCover, hik, hlj, hGap, _hZero, hkStart, hlEnd⟩ :=
    exists_rank_consecutive_boundary_gap_with_endpoint_cuts_of_foreign_power
      hm hn hbound hs hprev hFamily a ha hcan hnot 0 copies (by omega)
        P Q hWord hSmall i j hij hInitial hTerminal
  have hStage := hFamily.stage ∅
  have hActive (t : Fin N) : t ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hMax (t : Fin N) : IsMaximalRankOccurrence n s A
      (familyOcc ∅ t).1 (familyOcc ∅ t).2.1 (familyOcc ∅ t).2.2 := by
    simpa only [hFamily.source] using hStage.maximal t (hActive t)
  have hMarkWord (t : Fin N) : A.toWord =
      (familyOcc ∅ t).1 ++ (familyOcc ∅ t).2.1 ++ (familyOcc ∅ t).2.2 :=
    ((isMaximalRankOccurrence_iff n s A _ _ _).mp (hMax t)).2.1
  let L := (familyOcc ∅ k).1
  let u := (familyOcc ∅ k).2.1
  let w := (familyOcc ∅ l).2.1
  let R := (familyOcc ∅ l).2.2
  have hFull : A.toWord = L ++ u ++ G ++ w ++ R := by
    simpa only [hGap, L, u, w, R, List.append_assoc] using hMarkWord l
  have hSuffix : (familyOcc ∅ k).2.2 = G ++ w ++ R := by
    apply List.append_cancel_left (as := L ++ u)
    simpa only [L, u, List.append_assoc] using (hMarkWord k).symm.trans hFull
  have hLprefix : L <+: A.toWord :=
    ⟨u ++ G ++ w ++ R, by simpa only [List.append_assoc] using hFull.symm⟩
  have hPprefix : P <+: A.toWord :=
    ⟨(List.replicate copies a.toWord).flatten ++ Q,
      by simpa only [List.append_assoc] using hWord.symm⟩
  obtain ⟨P₀, hP₀⟩ := List.prefix_of_prefix_length_le hLprefix hPprefix hkStart
  have hPowerEnd : P ++ (List.replicate copies a.toWord).flatten <+: A.toWord := ⟨Q, hWord.symm⟩
  have hBoundaryEnd : L ++ (u ++ G ++ w) <+: A.toWord :=
    ⟨R, by simpa only [List.append_assoc] using hFull.symm⟩
  have hPowerEndLength : (P ++ (List.replicate copies a.toWord).flatten).length ≤
      (L ++ (u ++ G ++ w)).length := by
    have hGapLength := congrArg List.length hGap
    simp only [List.length_append] at hGapLength
    simp only [L, u, w, List.length_append]
    omega
  obtain ⟨Q₀, hQ₀⟩ := List.prefix_of_prefix_length_le hPowerEnd hBoundaryEnd hPowerEndLength
  have hPowerCut : u ++ G ++ w = P₀ ++ (List.replicate copies a.toWord).flatten ++ Q₀ := by
    apply List.append_cancel_left (as := L)
    simpa only [← hP₀, List.append_assoc] using hQ₀.symm
  have hLong (t : Fin N) : ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n s ∧
      (familyOcc ∅ t).2.1 <+: (List.replicate K b.toWord).flatten ∧
        16 * b.toWord.length ≤ (familyOcc ∅ t).2.1.length := by
    obtain ⟨K, hPeriod⟩ := hStage.fractional t (hActive t)
    exact ⟨familyRoots ∅ t, K, hStage.relator t (hActive t), hPeriod,
      hStage.sixteen_periods (hActive t)⟩
  obtain ⟨b, block, H, P', Q', M, hb, _hbRot, hRotate, hBlock, hPower,
      hCropStart, hCropEnd, hM, left, right, hLoss, hInside⟩ :=
    exists_good_periodic_marker_phase_with_endpoint_losses m n hm hn hbound s hs hprev
      A L u G w R (by simpa only [hFamily.source] using hStage.canonical) hFull
      (by simpa only [L, u, hSuffix, List.append_assoc] using hMax k)
      (by simpa only [hGap, L, u, w, R, List.append_assoc] using hMax l)
      (hLong k) (hLong l) a c ha hcan hnot hc 15 (Or.inl rfl) hCyclic
      copies hCopies P₀ Q₀ hPowerCut
  rw [hP₀] at hCropStart hCropEnd
  have hLast : left + 10 + right < M := by omega
  have hFirstInside := (hInside left le_rfl (by omega)).1
  have hLastInside := (hInside (left + 10) (by omega) hLast).2
  have hSpanWord : A.toWord = (P' ++ (List.replicate left block).flatten) ++
      ((List.replicate 10 block).flatten ++ (List.replicate 15 b.toWord).flatten) ++
      (H ++ (List.replicate (M - left - 10 - 1) block).flatten ++ Q') := by
    exact hPower.trans (repeated_marker_cut block (List.replicate 15 b.toWord).flatten
      H P' Q' hBlock M left 10 (by omega))
  let span := (List.replicate 10 block).flatten ++ (List.replicate 15 b.toWord).flatten
  let spanPrefix := P' ++ (List.replicate left block).flatten
  have hSpanPrefix : spanPrefix <+: A.toWord :=
    ⟨span ++ (H ++ (List.replicate (M - left - 10 - 1) block).flatten ++ Q'),
      by simpa only [spanPrefix, span, List.append_assoc] using hSpanWord.symm⟩
  have hGapPrefix : L ++ u <+: A.toWord :=
    ⟨G ++ w ++ R, by simpa only [List.append_assoc] using hFull.symm⟩
  obtain ⟨before, hBefore⟩ := List.prefix_of_prefix_length_le hGapPrefix hSpanPrefix
    (by simpa only [spanPrefix, List.length_append, PowerRemainder.length_flatten_replicate]
      using hFirstInside)
  have hSpanEnd : spanPrefix ++ span <+: A.toWord :=
    ⟨H ++ (List.replicate (M - left - 10 - 1) block).flatten ++ Q', hSpanWord.symm⟩
  have hGapEnd : (L ++ u) ++ G <+: A.toWord :=
    ⟨w ++ R, by simpa only [List.append_assoc] using hFull.symm⟩
  have hSpanEndLength : (spanPrefix ++ span).length ≤ ((L ++ u) ++ G).length := by
    simp only [spanPrefix, span, List.length_append, PowerRemainder.length_flatten_replicate,
        Nat.add_mul]
      at hLastInside ⊢
    omega
  obtain ⟨after, hAfter⟩ := List.prefix_of_prefix_length_le hSpanEnd hGapEnd hSpanEndLength
  have hSpanCut : before ++ span ++ after = G := by
    apply List.append_cancel_left (as := L ++ u)
    simpa only [← hBefore, List.append_assoc] using hAfter
  have hPhaseInTest : (List.replicate M block).flatten <:+:
      (List.replicate copies a.toWord).flatten :=
    isInfix_of_literal_interval_containment A.toWord P'
      (List.replicate M block).flatten Q' P (List.replicate copies a.toWord).flatten Q
      hPower hWord hCropStart (by
        simpa only [PowerRemainder.length_flatten_replicate] using hCropEnd)
  obtain ⟨phase, hPhase⟩ := hRotate.symm
  let a' := FreeGroup.mk block
  have hCyc : FreeGroup.IsCyclicallyReduced block := by
    rw [← hPhase]
    exact cyclicallyReduced_rotate a.toWord hcan.cyclicallyReduced phase
  have hWord' : a'.toWord = block := by
    rw [FreeGroup.toWord_mk, hCyc.isReduced.reduce_eq]
  have hPrim' : IsPrimitive a' := by
    change IsPrimitive (FreeGroup.mk block)
    rw [← hPhase]
    exact ha.rotate phase
  have hCan' : IsCyclicallyCanonical n (s - 1) a' := by
    change IsCyclicallyCanonical n (s - 1) (FreeGroup.mk block)
    rw [← hPhase]
    exact IsCyclicallyCanonical.rotate_of_core m n hm hn hbound (s - 1) hprev hcan phase
  have hNot' : a' ^ n ∉ (⋃ t ≤ s, relators n t) := by
    change (FreeGroup.mk block) ^ n ∉ _
    rw [← hPhase]
    exact rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound s (by omega)
      hprev a hcan.cyclicallyReduced hnot phase
  refine ⟨k, l, b, a', H, before, after, hCover, hik, hlj, hb, ?_, hPrim', hCan', hNot', ?_, ?_,
      ?_, ?_, ?_⟩
  · simpa only [hWord'] using hRotate
  · simpa only [hWord'] using hBlock
  · simpa only [hWord'] using
      (flatten_replicate_prefix block (show 8 ≤ M by omega)).isInfix.trans hPhaseInTest
  · have hStart : P.length ≤ spanPrefix.length := by
      simp only [spanPrefix, List.length_append]
      omega
    simpa only [← hBefore, L, u, List.append_assoc] using hStart
  · simpa only [hWord', ← hSpanCut, span, List.append_assoc] using hGap
  · intro base
    have hSignedGap : (signedOcc ∅ l).1 = (signedOcc ∅ k).1 ++ (signedOcc ∅ k).2.1 ++
        before ++ (List.replicate 10 a'.toWord).flatten ++
          (List.replicate 15 b.toWord).flatten ++ after := by
      simpa only [(hSigned.side ∅ k).unprocessed (Finset.notMem_empty k),
        (hSigned.side ∅ l).unprocessed (Finset.notMem_empty l), hWord',
        ← hSpanCut, span, List.append_assoc] using hGap
    simpa only [show 10 - 1 = 9 by omega] using
      rank_marker_span_retained_at_actual_cut_at_any_mask hm hn hbound hs hprev hFamily hSigned
        k l hCover a' b hb H (by simpa only [hWord'] using hBlock) 10 (by omega)
          before after hSignedGap base

end

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GoodCyclicMarkerCrop
public import LeanPool.BurnsideX.Proof.Semicanonical.GuardedCorrectionRectangle
public import LeanPool.BurnsideX.Proof.Semicanonical.FullRetainedProductPowerBound
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedShortNeighbors
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSingletonSource
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSeamUniqueness

/-! Staged direct current-cyclic-marker product consumer. The private finite
physical scan count below is part of the intended original proof, not an
additional Higher interface. The original wrapper is not activated yet. -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s Ns : ℕ} {C : FreeGroup (Fin m)}
    {E : Fin Ns → Fin Ns → Prop} [DecidableRel E]
    {lengths : Fin Ns → ℕ} {cores : Fin Ns → List (Fin m × Bool)}
    {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s Ns C E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s Ns E lengths words familyOcc
        familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (sequence : ℕ → Bool) (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft allowedRight : Fin Ns → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s Ns sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)

include hFamily hSigned hm hn hbound hs hprev hPolicy

end

section ActualPrefixStop

variable {m n r Ns : ℕ} {C : FreeGroup (Fin m)}
    {lengths : Fin Ns → ℕ}
    {cores : Fin Ns → List (Fin m × Bool)} {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    {cost : Fin Ns → Bool → Bool → Bool → ℚ}
    {interacts : Fin Ns → Fin Ns → Prop}
    {allowedLeft allowedRight : Fin Ns → Bool → Prop}
    {minimum : Fin Ns → Bool → Bool × Bool}
    {corners : Fin Ns → Bool → Finset (Fin Ns)} {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice)

include hRun in
private theorem actual_current_marker_power_false_with_central_source_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (left D z E right : List (Fin m × Bool))
    (hSource : C.toWord = left ++ D ++ z ++ E ++ right)
    (hD : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hE : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: E)
    (hz : z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K b.toWord).flatten)
    (hProcessedLong : ∀ T : Finset (Fin Ns), ∀ k ∈ T,
      47 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (T : Finset (Fin Ns)) (i j : Fin Ns) (hij : i < j)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (hLeftCut : left.length ≤ (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length)
    (hRightCut : (familyOcc ∅ j).1.length ≤ left.length + (D ++ z ++ E).length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarker : IsCyclicPowerSubword c a)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hStart : (signedOcc T i).1.length ≤ P.length)
    (hEnd : P.length + 14 * a.toWord.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length) : False := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hcan' : IsCyclicallyCanonical n ((r + 1) - 1) a := by
    simpa only [Nat.add_sub_cancel] using hcan
  have haPos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hRun.signed.side T i).maximal).2.1
  have hJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hRun.signed.side T j).maximal).2.1
  obtain ⟨I, hPeriodI⟩ := (hRun.signed.side T i).fractional
  obtain ⟨J, hPeriodJ⟩ := (hRun.signed.side T j).fractional
  have hFirstWord : (words T).toWord = P ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate 12 a.toWord).flatten ++ S) := by
    rw [hPower]
    conv_lhs => rw [show 14 = 2 + 12 by rfl, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hLastWord : (words T).toWord = (P ++ (List.replicate 12 a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ S := by
    rw [hPower]
    conv_lhs => rw [show 14 = 12 + 2 by rfl, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hLeftEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span
    m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T i) ha hcan' hnot
      (hRun.signed.side T i).relator 2 I (words T) P (List.replicate 2 a.toWord).flatten
      ((List.replicate 12 a.toWord).flatten ++ S)
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
      hFirstWord hI (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriodI
          hStart
  have hRightStart := rank_fractional_occurrence_starts_after_foreign_periodic_span
    m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T j) ha hcan' hnot
      (hRun.signed.side T j).relator 2 J (words T)
      (P ++ (List.replicate 12 a.toWord).flatten) (List.replicate 2 a.toWord).flatten S
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
      hLastWord hJ (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriodJ
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLeftEnd hRightStart
  have hPrefixI : (signedOcc T i).1 ++ (signedOcc T i).2.1 <+: (words T).toWord :=
    ⟨(signedOcc T i).2.2, hI.symm⟩
  have hPrefixJ : (signedOcc T j).1 <+: (words T).toWord :=
    ⟨(signedOcc T j).2.1 ++ (signedOcc T j).2.2, by simpa only [List.append_assoc] using hJ.symm⟩
  obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hPrefixI hPrefixJ
    (by simp only [List.length_append]; omega)
  have hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G := by
    simpa only [List.append_assoc] using hG.symm
  have hGapWord : (words T).toWord = ((signedOcc T i).1 ++ (signedOcc T i).2.1) ++ G ++
      ((signedOcc T j).2.1 ++ (signedOcc T j).2.2) := by
    simpa only [hGap, List.append_assoc] using hJ
  have hInnerWord : (words T).toWord = (P ++ (List.replicate 2 a.toWord).flatten) ++
      (List.replicate 10 a.toWord).flatten ++ ((List.replicate 2 a.toWord).flatten ++ S) := by
    rw [hPower]
    conv_lhs => rw [show 14 = 2 + (10 + 2) by rfl, List.replicate_add, List.flatten_append,
      List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hInner : (List.replicate 10 a.toWord).flatten <:+: G := by
    apply isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 2 a.toWord).flatten) (List.replicate 10 a.toWord).flatten
      ((List.replicate 2 a.toWord).flatten ++ S)
      ((signedOcc T i).1 ++ (signedOcc T i).2.1) G
      ((signedOcc T j).2.1 ++ (signedOcc T j).2.2) hInnerWord hGapWord
    · simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    · have hGapLength := congrArg List.length hGap
      simp only [List.length_append] at hGapLength ⊢
      simp only [PowerRemainder.length_flatten_replicate]
      omega
  obtain ⟨capL, retained, capR, hGapParts, hCapL, hRetained, hCapR⟩ :=
    rank_signed_gap_has_two_free_caps_and_original_gap_factor hRun.family hRun.signed
      hm hn hbound (by omega) hCore hProcessedLong T i j hij hNoInterior (D ++ z ++ E)
      (by
        intro M hM
        have hOriginalJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
          ((hRun.family.stage ∅).maximal j (by simp))).2.1
        have hOriginalGapWord : C.toWord = ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1) ++ M ++
            ((familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2) := by
          have hUnprocessedI := (hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty i)
          have hUnprocessedJ := (hRun.signed.side ∅ j).unprocessed (Finset.notMem_empty j)
          rw [hUnprocessedI.1, hUnprocessedJ.1] at hM
          simpa only [hRun.family.source, hM, List.append_assoc] using hOriginalJ
        apply isInfix_of_literal_interval_containment C.toWord
          ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1) M
          ((familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2) left (D ++ z ++ E) right
          hOriginalGapWord (by simpa only [List.append_assoc] using hSource)
        · simpa only [List.length_append] using hLeftCut
        · have hOriginalGapLength := congrArg List.length hM
          have hUnprocessedI := (hRun.signed.side ∅ i).unprocessed (Finset.notMem_empty i)
          have hUnprocessedJ := (hRun.signed.side ∅ j).unprocessed (Finset.notMem_empty j)
          rw [hUnprocessedI.1, hUnprocessedJ.1] at hOriginalGapLength
          simp only [List.length_append] at hOriginalGapLength ⊢
          simp only [List.length_append] at hRightCut
          omega) G hGap
  obtain ⟨D', z', E', hRetainedParts, hD', hz', hE'⟩ := exists_infix_three_parts retained D z E
      hRetained
  let blocks := [capL, D', z', E', capR]
  have hBlocks : ∀ B ∈ blocks,
      (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        B <:+: (List.replicate K b.toWord).flatten) ∨
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: B) := by
    intro B hB
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with hB | hB | hB | hB | hB
    · rw [hB]
      exact Or.inr hCapL
    · rw [hB]
      exact Or.inr (fun b hb hSub => hD b hb (hSub.trans hD'))
    · rw [hB]
      left
      rcases hz with hz | ⟨b, K, hb, hPeriod⟩
      · have hNil : z' = [] := List.length_eq_zero_iff.mp (by
          have hLength := hz'.length_le
          simp only [hz, List.length_nil] at hLength
          omega)
        exact ⟨c, 0, hc, by
          simp only [hNil, List.replicate_zero, List.flatten_nil]
          exact List.infix_refl _⟩
      · exact ⟨b, K, hb, hz'.trans hPeriod.isInfix⟩
    · rw [hB]
      exact Or.inr (fun b hb hSub => hE b hb (hSub.trans hE'))
    · rw [hB]
      exact Or.inr hCapR
  have hInnerBlocks : (List.replicate 10 a.toWord).flatten <:+: blocks.flatten := by
    simpa only [blocks, hGapParts, hRetainedParts, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc] using hInner
  have hTooShort := power_exponent_lt_twice_marker_free_block_count
    m n hm hn hbound (r + 1) (by omega) hCore a c ha hcan' hnot hc hMarker 10 blocks
      (List.cons_ne_nil _ _) hBlocks hInnerBlocks
  have hFive : blocks.length = 5 := by simp only [blocks, List.length_cons, List.length_nil]
  rw [hFive] at hTooShort
  omega

include hRun in
private theorem actual_current_marker_power_before_boundary_with_central_source_owner
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (left D z E right : List (Fin m × Bool))
    (hSource : C.toWord = left ++ D ++ z ++ E ++ right)
    (hD : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hE : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: E)
    (hz : z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K b.toWord).flatten)
    (T : Finset (Fin Ns)) (owner : Fin Ns)
    (common cap oldTail : List (Fin m × Bool)) (chosenLength : ℕ)
    (hCommonSource : C.toWord = common ++ oldTail)
    (hCommonOutput : (words T).toWord = common ++ cap ++ (signedOcc T owner).2.1 ++ (signedOcc T
        owner).2.2)
    (hCap : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: cap)
    (hCommonBeforeOwner : common.length ≤ (familyOcc ∅ owner).1.length)
    (hCommonBeforeChosen : common.length ≤ chosenLength)
    (hOwnerCentral : (familyOcc ∅ owner).1.length ≤ left.length + (D ++ z ++ E).length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarkerInfix : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hOuter : left.length ≤ P.length ∨ chosenLength ≤ P.length)
    (hEnd : P.length + 14 * a.toWord.length ≤
      (signedOcc T owner).1.length + (signedOcc T owner).2.1.length) : False := by
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hcan' : IsCyclicallyCanonical n ((r + 1) - 1) a := by
    simpa only [Nat.add_sub_cancel] using hcan
  have haPos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  obtain ⟨markerBefore, H, hMarkerCut⟩ := hMarkerInfix
  have hBlock : a.toWord = (markerBefore ++ (List.replicate 15 c.toWord).flatten) ++ H := by
    simpa only [List.append_assoc] using hMarkerCut.symm
  have hMarkerLength : markerBefore.length + (List.replicate 15 c.toWord).flatten.length ≤
      a.toWord.length := by
    rw [hBlock, List.length_append, List.length_append]
    omega
  simp only [PowerRemainder.length_flatten_replicate] at hMarkerLength
  have hOwnerWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T owner).maximal).2.1
  obtain ⟨J, hPeriod⟩ := (hRun.signed.side T owner).fractional
  have hLastWord : (words T).toWord = (P ++ (List.replicate 12 a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ S := by
    rw [hPower]
    conv_lhs => rw [show 14 = 12 + 2 by rfl, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hOwnerAfter := rank_fractional_occurrence_starts_after_foreign_periodic_span
    m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T owner) ha hcan' hnot
      (hRun.signed.side T owner).relator 2 J (words T)
      (P ++ (List.replicate 12 a.toWord).flatten) (List.replicate 2 a.toWord).flatten S
      (signedOcc T owner).1 (signedOcc T owner).2.1 (signedOcc T owner).2.2
      hLastWord hOwnerWord (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
          hPeriod
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hOwnerAfter
  have hOwnerPrefix : (signedOcc T owner).1 = common ++ cap := by
    apply List.append_cancel_right (bs := (signedOcc T owner).2.1 ++ (signedOcc T owner).2.2)
    simpa only [List.append_assoc] using hOwnerWord.symm.trans hCommonOutput
  have hCapEnd := congrArg List.length hOwnerPrefix
  simp only [List.length_append] at hCapEnd
  have hCommonLong : P.length + 11 * a.toWord.length < common.length := by
    by_contra hNot
    have hMarkerWord : (words T).toWord = (P ++ (List.replicate 11 a.toWord).flatten ++
        markerBefore) ++
        (List.replicate 15 c.toWord).flatten ++ (H ++ (List.replicate 2 a.toWord).flatten ++
            S) := by
      rw [hPower]
      simpa only [show 14 - 11 - 0 - 1 = 2 by omega, List.replicate_zero, List.flatten_nil,
        List.nil_append, Nat.add_zero, List.append_assoc] using
        repeated_marker_cut a.toWord (markerBefore ++ (List.replicate 15 c.toWord).flatten) H P S
            hBlock 14 11 0 (by omega)
    apply hCap c hc
    exact isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 11 a.toWord).flatten ++ markerBefore) (List.replicate 15
          c.toWord).flatten
      (H ++ (List.replicate 2 a.toWord).flatten ++ S) common cap
      ((signedOcc T owner).2.1 ++ (signedOcc T owner).2.2) hMarkerWord
      (by simpa only [List.append_assoc] using hCommonOutput)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hLeftPower : left.length ≤ P.length := hOuter.resolve_right (by omega)
  have hPrefixPower : P ++ (List.replicate 11 a.toWord).flatten <+: common := by
    apply List.prefix_of_prefix_length_le
      (show P ++ (List.replicate 11 a.toWord).flatten <+: (words T).toWord from
        ⟨(List.replicate 3 a.toWord).flatten ++ S, by
          rw [hPower]
          conv_rhs => rw [show 14 = 11 + 3 by rfl, List.replicate_add, List.flatten_append]
          simp only [List.append_assoc]⟩)
      (show common <+: (words T).toWord from
        ⟨cap ++ (signedOcc T owner).2.1 ++ (signedOcc T owner).2.2,
          by simpa only [List.append_assoc] using hCommonOutput.symm⟩)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨tail, hTail⟩ := hPrefixPower
  have hSourcePower : C.toWord = P ++ (List.replicate 11 a.toWord).flatten ++
      (tail ++ oldTail) := by
    rw [hCommonSource, ← hTail]
    simp only [List.append_assoc]
  have hInQ : (List.replicate 11 a.toWord).flatten <:+: D ++ z ++ E :=
    isInfix_of_literal_interval_containment C.toWord P (List.replicate 11 a.toWord).flatten
      (tail ++ oldTail) left (D ++ z ++ E) right hSourcePower
      (by simpa only [List.append_assoc] using hSource) hLeftPower (by
        simp only [PowerRemainder.length_flatten_replicate]
        omega)
  have hMiddle : RankFreePeriodicMiddleHypotheses m n (r + 1) (D ++ z ++ E) D z E := by
    refine ⟨rfl, hD, hE, ?_⟩
    rcases hz with hNil | ⟨b, K, hb, hPeriod⟩
    · exact Or.inl hNil
    · exact Or.inr ⟨b, K, hb, hPeriod.isInfix⟩
  have hMarker : IsCyclicPowerSubword c a := (isCyclicPowerSubword_iff c a).mpr ⟨0, by
    simpa only [List.rotate_zero] using
      (show (List.replicate 15 c.toWord).flatten <:+: a.toWord from
        ⟨markerBefore, H, by simpa only [List.append_assoc] using hBlock.symm⟩)⟩
  have hTooShort := hMiddle.power_exponent_lt_six hm hn hbound (by omega) hCore
    a c ha hcan' hnot hc hMarker 11 hInQ
  omega

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (B : FreeGroup (Fin m)) (hCanonicalB : B ∈ canonicalWords n (r + 1))
    (headB : List (Fin m × Bool))
    (left D z E right : List (Fin m × Bool))
    (hSource : C.toWord = left ++ D ++ z ++ E ++ right)
    (hCompare : B.toWord = headB ++ right)
    (hD : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hE : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: E)
    (hz : z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K b.toWord).flatten)
    (T : Finset (Fin Ns)) (owner : Fin Ns)
    (common cap oldTail : List (Fin m × Bool)) (chosenLength : ℕ)
    (hCommonSource : C.toWord = common ++ oldTail)
    (hCommonOutput : (words T).toWord = common ++ cap ++ (signedOcc T owner).2.1 ++ (signedOcc T
        owner).2.2)
    (hCap : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: cap)
    (hCommonBeforeOwner : common.length ≤ (familyOcc ∅ owner).1.length)
    (hCommonBeforeChosen : common.length ≤ chosenLength)
    (hOwnerProcessed : choice owner.val = true)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarkerInfix : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hOuter : left.length ≤ P.length ∨ chosenLength ≤ P.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hEnd : P.length + 14 * a.toWord.length ≤
      (signedOcc T owner).1.length + (signedOcc T owner).2.1.length)

namespace actual_current_marker_power_before_boundary_with_opposite_source_owner

include hRun hm hn hbound hr hprev hSourceSmall B hCanonicalB headB T owner common cap oldTail
    hCommonBeforeOwner hOwnerProcessed a c ha hcan hnot hc hMarkerInfix P hSmall in
private theorem marker_bound_of_reflected_run
    (hCore : ∀ q ≤ r + 1 - 1, RankCoreHypotheses m n q triangles)
    (markerBefore : List (Fin m × Bool))
    (H : List (Fin m × Bool))
    (_ : (signedOcc T owner).1.length = common.length + cap.length)
    (_ : P.length + 11 * a.toWord.length < common.length)
    (tail : List (Fin m × Bool)) :
    let marker : List (Fin m × Bool) := (List.replicate 15 c.toWord).flatten
    let turnBlock : List (Fin m × Bool) := marker ++ H ++ markerBefore
    ∀ (_ : turnBlock.length = a.toWord.length),
    let P₄ : List (Fin m × Bool) := P ++ (List.replicate 4 a.toWord).flatten
    let tail₇ : List (Fin m × Bool) := tail ++ oldTail
    ∀ (_ : C.toWord = P₄ ++ (List.replicate 7 a.toWord).flatten ++ tail₇),
    ∀ (_ : C.toWord.length = P.length + 4 * a.toWord.length + 7 * a.toWord.length +
      tail₇.length),
    ∀ (Rhead : List (Fin m × Bool)),
    ∀ (_ : B.toWord = headB ++ Rhead ++ (List.replicate 7 a.toWord).flatten ++ tail₇),
    ∀ (_ : ∀ q ≤ r + 1 - 1, RankConstructionHypotheses m n q triangles),
    ∀ (_ : C ∈ canonicalWords n r),
    False := by
  classical
  intro marker turnBlock hRotLength P₄ tail₇ hSourceSeven hSevenSize Rhead hCompareSeven
    hPrevious hSourceCan
  have hRunInv := rank_winner_run_inv_of_previous
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (s := r + 1) (hs := by omega)
    (triangles := triangles) (hprev := hPrevious) (A := C) (hA := hSourceCan)
    (hsmall := hSourceSmall) (hRun := hRun)
  dsimp only at hRunInv
  have hCanonicalInv : B⁻¹ ∈ canonicalWords n (r + 1) :=
    (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).inv B hCanonicalB
  have hNotInv : a⁻¹ ^ n ∉ (⋃ q ≤ r + 1, relators n q) := by
    intro hMem
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨hqr, hRel⟩ := Set.mem_iUnion.mp hq
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n q := by
      by_cases hCurrent : q = r + 1
      · subst q
        exact relators_inv_of_core n (r + 1) (by omega) (by omega) hCore _ hRel
      · exact (hCore q (by omega)).rel_inv _ hRel
    rw [inv_pow, inv_inv] at hBack
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqr, hBack⟩⟩)
  have hcInv : c⁻¹ ^ n ∈ relators n (r + 1) := by
    simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (c ^ n)
        hc
  have hMarkerInv : (List.replicate 15 c⁻¹.toWord).flatten <:+: a⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate] using invRev_isInfix hMarkerInfix
  have hWord7 : (FreeGroup.mk (List.replicate 7 a.toWord).flatten).toWord =
      (List.replicate 7 a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate 7).isReduced.reduce_eq]
  have hWord14 : (FreeGroup.mk (List.replicate 14 a.toWord).flatten).toWord =
      (List.replicate 14 a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate 14).isReduced.reduce_eq]
  have hSmall7 : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 7 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMax, b, J, hb, hPeriod, hLong⟩
    have hSevenWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
    rw [hWord7] at hSevenWord
    have hTarget : (FreeGroup.mk (List.replicate 14 a.toWord).flatten).toWord =
        L ++ u ++ (R ++ (List.replicate 7 a.toWord).flatten) := by
      rw [hWord14, show 14 = 7 + 7 from rfl, List.replicate_add, List.flatten_append, hSevenWord]
      simp only [List.append_assoc]
    have hMax14 := hMax.of_same_neighbors m n hm hn hbound (r + 1) hCore
      (FreeGroup.mk (List.replicate 7 a.toWord).flatten)
      (FreeGroup.mk (List.replicate 14 a.toWord).flatten)
      L u R L (R ++ (List.replicate 7 a.toWord).flatten) hTarget rfl
      (by cases R with
        | nil => exact False.elim (hR rfl)
        | cons x xs => rfl)
    exact hSmall ⟨L, u, R ++ (List.replicate 7 a.toWord).flatten, hL,
      fun h => hR (List.append_eq_nil_iff.mp h).1, hMax14, b, J, hb, hPeriod, hLong⟩
  have hSmallInv : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 7 a⁻¹.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMax, b, J, hb, hPeriod, hLong⟩
    obtain ⟨hbInv, hbLength, ⟨K, hPeriodInv⟩, _⟩ := inverse_rank_fractional_period_properties
      m n hm hn hbound (r + 1) (by omega) hCore b hb u J hPeriod
    have hMaxInv := hMax.inv m n hm hn hbound (r + 1) hCore
    have hInverseWord : (FreeGroup.mk (List.replicate 7 a⁻¹.toWord).flatten)⁻¹ =
        FreeGroup.mk (List.replicate 7 a.toWord).flatten := by
      simp only [FreeGroup.inv_mk, invRev_flatten_replicate,
        FreeGroup.toWord_inv, FreeGroup.invRev_invRev]
    rw [hInverseWord] at hMaxInv
    have hRInv : FreeGroup.invRev R ≠ [] := by
      intro hNil
      have hLength := congrArg List.length hNil
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hR (List.length_eq_zero_iff.mp hLength)
    have hLInv : FreeGroup.invRev L ≠ [] := by
      intro hNil
      have hLength := congrArg List.length hNil
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hL (List.length_eq_zero_iff.mp hLength)
    exact hSmall7 ⟨FreeGroup.invRev R, FreeGroup.invRev u, FreeGroup.invRev L, hRInv, hLInv,
      hMaxInv, (FreeGroup.mk u)⁻¹ * b⁻¹ * FreeGroup.mk u, K, hbInv, hPeriodInv,
      by simpa only [hbLength, FreeGroup.invRev_length] using hLong⟩
  have hSourceInv : C⁻¹.toWord = FreeGroup.invRev tail₇ ++
      (List.replicate 7 a⁻¹.toWord).flatten ++ FreeGroup.invRev P₄ := by
    simp only [FreeGroup.toWord_inv, hSourceSeven, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hCompareInv : B⁻¹.toWord = FreeGroup.invRev tail₇ ++
      (List.replicate 7 a⁻¹.toWord).flatten ++ FreeGroup.invRev (headB ++ Rhead) := by
    simp only [FreeGroup.toWord_inv, hCompareSeven, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hOwnerOriginal := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    ((hRun.family.stage ∅).maximal owner (by simp))).2.1
  have hOwnerOriginalSize := congrArg List.length hOwnerOriginal
  simp only [hRun.family.source, List.length_append] at hOwnerOriginalSize
  have hFalse :=
    rank_winner_choice_false_before_common_seven_foreign_periods_of_canonical_comparison
    (hRun := hRunInv) hm hn hbound hr hprev hCanonicalInv a⁻¹ c⁻¹ ha.inv (hcan.inv_of_core hCore)
    hNotInv hcInv hMarkerInv (FreeGroup.invRev tail₇) (FreeGroup.invRev P₄)
    (FreeGroup.invRev (headB ++ Rhead)) hSourceInv hCompareInv hSmallInv owner.rev
    (by simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length]; omega)
  have hTrue : (if owner.rev.val < Ns then choice (Ns - (owner.rev.val + 1)) else false) =
      true := by
    simpa only [ite_eq_left owner.rev.isLt, ← Fin.val_rev, Fin.rev_rev] using hOwnerProcessed
  exact Bool.noConfusion (hTrue.symm.trans hFalse)

end actual_current_marker_power_before_boundary_with_opposite_source_owner

open actual_current_marker_power_before_boundary_with_opposite_source_owner

include hRun hm hn hbound hr hprev hSourceSmall B hCanonicalB headB left D z E right hSource
    hCompare hD hE hz T owner common cap oldTail chosenLength hCommonSource hCommonOutput hCap
    hCommonBeforeOwner hCommonBeforeChosen hOwnerProcessed a c ha hcan hnot hc hMarkerInfix P S
    hPower hOuter hSmall hEnd in
private theorem actual_current_marker_power_before_boundary_with_opposite_source_owner : False := by
  classical
  by_cases hOwnerCentral : (familyOcc ∅ owner).1.length ≤ left.length + (D ++ z ++ E).length
  · exact actual_current_marker_power_before_boundary_with_central_source_owner hRun
      hm hn hbound hr hprev left D z E right hSource hD hE hz T owner common cap oldTail
          chosenLength
      hCommonSource hCommonOutput hCap hCommonBeforeOwner hCommonBeforeChosen hOwnerCentral
      a c ha hcan hnot hc hMarkerInfix P S hPower hOuter hEnd
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hcan' : IsCyclicallyCanonical n ((r + 1) - 1) a := by
    simpa only [Nat.add_sub_cancel] using hcan
  have haPos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hMarkerCopy := hMarkerInfix
  obtain ⟨markerBefore, H, hMarkerCut⟩ := hMarkerCopy
  have hBlock : a.toWord = (markerBefore ++ (List.replicate 15 c.toWord).flatten) ++ H := by
    simpa only [List.append_assoc] using hMarkerCut.symm
  have hMarkerLength : markerBefore.length + (List.replicate 15 c.toWord).flatten.length ≤
      a.toWord.length := by
    rw [hBlock, List.length_append, List.length_append]
    omega
  simp only [PowerRemainder.length_flatten_replicate] at hMarkerLength
  have hOwnerWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T owner).maximal).2.1
  obtain ⟨J, hPeriod⟩ := (hRun.signed.side T owner).fractional
  have hLastWord : (words T).toWord = (P ++ (List.replicate 12 a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ S := by
    rw [hPower]
    conv_lhs => rw [show 14 = 12 + 2 by rfl, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hOwnerAfter := rank_fractional_occurrence_starts_after_foreign_periodic_span
    m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T owner) ha hcan' hnot
      (hRun.signed.side T owner).relator 2 J (words T)
      (P ++ (List.replicate 12 a.toWord).flatten) (List.replicate 2 a.toWord).flatten S
      (signedOcc T owner).1 (signedOcc T owner).2.1 (signedOcc T owner).2.2
      hLastWord hOwnerWord (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
          hPeriod
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hOwnerAfter
  have hOwnerPrefix : (signedOcc T owner).1 = common ++ cap := by
    apply List.append_cancel_right (bs := (signedOcc T owner).2.1 ++ (signedOcc T owner).2.2)
    simpa only [List.append_assoc] using hOwnerWord.symm.trans hCommonOutput
  have hCapEnd := congrArg List.length hOwnerPrefix
  simp only [List.length_append] at hCapEnd
  have hCommonLong : P.length + 11 * a.toWord.length < common.length := by
    by_contra hNot
    have hMarkerWord : (words T).toWord = (P ++ (List.replicate 11 a.toWord).flatten ++
        markerBefore) ++
        (List.replicate 15 c.toWord).flatten ++ (H ++ (List.replicate 2 a.toWord).flatten ++
            S) := by
      rw [hPower]
      simpa only [show 14 - 11 - 0 - 1 = 2 by omega, List.replicate_zero, List.flatten_nil,
        List.nil_append, Nat.add_zero, List.append_assoc] using
        repeated_marker_cut a.toWord (markerBefore ++ (List.replicate 15 c.toWord).flatten) H P S
            hBlock 14 11 0 (by omega)
    apply hCap c hc
    exact isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 11 a.toWord).flatten ++ markerBefore) (List.replicate 15
          c.toWord).flatten
      (H ++ (List.replicate 2 a.toWord).flatten ++ S) common cap
      ((signedOcc T owner).2.1 ++ (signedOcc T owner).2.2) hMarkerWord
      (by simpa only [List.append_assoc] using hCommonOutput)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hLeftPower : left.length ≤ P.length := hOuter.resolve_right (by omega)
  have hPrefixPower : P ++ (List.replicate 11 a.toWord).flatten <+: common := by
    apply List.prefix_of_prefix_length_le
      (show P ++ (List.replicate 11 a.toWord).flatten <+: (words T).toWord from
        ⟨(List.replicate 3 a.toWord).flatten ++ S, by
          rw [hPower]
          conv_rhs => rw [show 14 = 11 + 3 by rfl, List.replicate_add, List.flatten_append]
          simp only [List.append_assoc]⟩)
      (show common <+: (words T).toWord from
        ⟨cap ++ (signedOcc T owner).2.1 ++ (signedOcc T owner).2.2,
          by simpa only [List.append_assoc] using hCommonOutput.symm⟩)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨tail, hTail⟩ := hPrefixPower
  have hSourcePower : C.toWord = P ++ (List.replicate 11 a.toWord).flatten ++
      (tail ++ oldTail) := by
    rw [hCommonSource, ← hTail]
    simp only [List.append_assoc]
  let marker := (List.replicate 15 c.toWord).flatten
  let turnBlock := marker ++ H ++ markerBefore
  have hCut : a.toWord = markerBefore ++ (marker ++ H) := by
    simpa only [marker, List.append_assoc] using hBlock
  have hRotLength : turnBlock.length = a.toWord.length := by
    have h := congrArg List.length hCut
    simpa only [turnBlock, List.length_append, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        using h.symm
  have hRotPower : (List.replicate 11 a.toWord).flatten =
      markerBefore ++ (List.replicate 10 turnBlock).flatten ++ (marker ++ H) := by
    rw [show 11 = 10 + 1 from rfl, List.replicate_succ, List.flatten_cons, hCut,
      List.append_assoc, append_flatten_replicate_swap]
    simp only [turnBlock, List.append_assoc]
  have hRotSource : C.toWord = (P ++ markerBefore) ++ (List.replicate 10 turnBlock).flatten ++
      (marker ++ H ++ tail ++ oldTail) := by
    rw [hSourcePower, hRotPower]
    simp only [List.append_assoc]
  have hMiddle : RankFreePeriodicMiddleHypotheses m n (r + 1) (D ++ z ++ E) D z E := by
    refine ⟨rfl, hD, hE, ?_⟩
    rcases hz with hNil | ⟨b, K, hb, hPeriod⟩
    · exact Or.inl hNil
    · exact Or.inr ⟨b, K, hb, hPeriod.isInfix⟩
  have hBudget := periodic_marker_count_le_three_in_free_periodic_middle m n hm hn hbound
    (r + 1) (by omega) hCore a c ha hcan' hnot hc turnBlock (H ++ markerBefore) C.toWord
    (P ++ markerBefore) (marker ++ H ++ tail ++ oldTail) left (D ++ z ++ E) right D z E
    (by rw [hCut]; exact List.isRotated_append) (by simp only [turnBlock, marker,
        List.append_assoc])
    10 hRotSource (by simpa only [List.append_assoc] using hSource) hMiddle
  have hQEnd : left.length + (D ++ z ++ E).length < P.length + 4 * a.toWord.length := by
    by_contra hNot
    simp only [List.length_append] at hNot
    have hFour : Finset.range 4 ⊆ (Finset.range 10).filter (fun k =>
        left.length ≤ (P ++ markerBefore).length + k * turnBlock.length ∧
          (P ++ markerBefore).length + k * turnBlock.length + marker.length ≤
            left.length + (D ++ z ++ E).length) := by
      intro k hk
      have hkFour := Finset.mem_range.mp hk
      have hMul := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ 4 by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hMul
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · simp only [List.length_append, hRotLength]
        omega
      · simp only [List.length_append, hRotLength, marker, PowerRemainder.length_flatten_replicate]
        omega
    have hCard := Finset.card_le_card hFour
    rw [Finset.card_range] at hCard
    dsimp only [marker] at hCard
    change _ ≤ 3 at hBudget
    omega
  let P₄ := P ++ (List.replicate 4 a.toWord).flatten
  let tail₇ := tail ++ oldTail
  have hSourceSeven : C.toWord = P₄ ++ (List.replicate 7 a.toWord).flatten ++ tail₇ := by
    rw [hSourcePower, show 11 = 4 + 7 from rfl, List.replicate_add, List.flatten_append]
    simp only [P₄, tail₇, List.append_assoc]
  have hCSize := congrArg List.length hSource
  have hSevenSize := congrArg List.length hSourceSeven
  simp only [List.length_append, PowerRemainder.length_flatten_replicate, P₄] at hCSize hSevenSize
  simp only [List.length_append] at hQEnd
  have hRightSuffix : right <:+ C.toWord := ⟨left ++ D ++ z ++ E, by
    simpa only [List.append_assoc] using hSource.symm⟩
  have hSevenSuffix : (List.replicate 7 a.toWord).flatten ++ tail₇ <:+ C.toWord :=
    ⟨P₄, by simpa only [List.append_assoc] using hSourceSeven.symm⟩
  obtain ⟨Rhead, hRightSeven⟩ := List.suffix_of_suffix_length_le hSevenSuffix hRightSuffix
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hCompareSeven : B.toWord = (headB ++ Rhead) ++ (List.replicate 7 a.toWord).flatten ++
      tail₇ := by
    rw [hCompare, ← hRightSeven]
    simp only [List.append_assoc]
  have hPrevious : ∀ q, q ≤ (r + 1) - 1 → RankConstructionHypotheses m n q triangles :=
    fun q hq => hprev q (by omega)
  have hSourceCan : C ∈ canonicalWords n r := by
    have hStageCan : words ∅ ∈ canonicalWords n r := (hRun.family.stage ∅).canonical
    simpa only [hRun.family.source] using hStageCan
  exact marker_bound_of_reflected_run
    hRun hm hn hbound hr hprev hSourceSmall B hCanonicalB headB T owner common cap oldTail
    hCommonBeforeOwner hOwnerProcessed a c ha hcan hnot hc hMarkerInfix P
    hSmall hCore markerBefore H hCapEnd hCommonLong tail
    hRotLength hSourceSeven hSevenSize Rhead hCompareSeven hPrevious hSourceCan

end
include hRun in
private theorem actual_current_marker_power_after_boundary_with_source_owner
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (A : FreeGroup (Fin m)) (hCanonicalA : A ∈ canonicalWords n (r + 1))
    (tailA : List (Fin m × Bool))
    (left D z E right : List (Fin m × Bool))
    (hSource : C.toWord = left ++ D ++ z ++ E ++ right)
    (hCompare : A.toWord = left ++ tailA)
    (hD : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hE : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: E)
    (hz : z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K b.toWord).flatten)
    (T : Finset (Fin Ns)) (owner : Fin Ns)
    (common cap oldHead : List (Fin m × Bool)) (chosenLength : ℕ)
    (hCommonSource : C.toWord = oldHead ++ common)
    (hCommonOutput : (words T).toWord = (signedOcc T owner).1 ++ (signedOcc T owner).2.1 ++ cap ++
        common)
    (hCap : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: cap)
    (hCommonBeforeOwner : common.length ≤ (familyOcc ∅ owner).2.2.length)
    (hCommonBeforeChosen : common.length ≤ chosenLength)
    (hOwnerProcessed : choice owner.val = true)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarkerInfix : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hOuter : right.length ≤ S.length ∨ chosenLength ≤ S.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hStart : (signedOcc T owner).1.length ≤ P.length) : False := by
  classical
  have hPrevious : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles :=
    fun k hk => hprev k (by omega)
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hPrevious k hk).toRankCoreHypotheses
  have hSourceCan : C ∈ canonicalWords n r := by
    have hStageCan : words ∅ ∈ canonicalWords n r := (hRun.family.stage ∅).canonical
    simpa only [hRun.family.source] using hStageCan
  have hRunInv := rank_winner_run_inv_of_previous
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (s := r + 1) (hs := by omega)
    (triangles := triangles) (hprev := hPrevious) (A := C) (hA := hSourceCan)
    (hsmall := hSourceSmall) (hRun := hRun)
  dsimp only at hRunInv
  have hCanonicalInv : A⁻¹ ∈ canonicalWords n (r + 1) :=
    (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).inv A hCanonicalA
  have hNotInv : a⁻¹ ^ n ∉ (⋃ k ≤ r + 1, relators n k) := by
    intro hMem
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨hkr, hRel⟩ := Set.mem_iUnion.mp hk
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n k := by
      by_cases hCurrent : k = r + 1
      · subst k
        exact relators_inv_of_core n (r + 1) (by omega) (by omega) hCore _ hRel
      · exact (hCore k (by omega)).rel_inv _ hRel
    rw [inv_pow, inv_inv] at hBack
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkr, hBack⟩⟩)
  have hcInv : c⁻¹ ^ n ∈ relators n (r + 1) := by
    simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (c ^ n) hc
  have hMarkerInv : (List.replicate 15 c⁻¹.toWord).flatten <:+: a⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate] using invRev_isInfix hMarkerInfix
  have hSourceSmallInv : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C⁻¹ := by
    intro h
    apply hSourceSmall
    simpa only [inv_inv] using h.inv_of_core n (r + 1) (by omega) (by omega) hCore
  have hFreeInv (F : List (Fin m × Bool))
      (hF : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: F) :
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: FreeGroup.invRev F := by
    intro b hb hSub
    have hbInv : b⁻¹ ^ n ∈ relators n (r + 1) := by
      simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (b ^
          n) hb
    exact hF b⁻¹ hbInv (by simpa only [invRev_flatten_replicate,
      FreeGroup.invRev_invRev, ← FreeGroup.toWord_inv] using invRev_isInfix hSub)
  have hzInv : FreeGroup.invRev z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n (r + 1) ∧ FreeGroup.invRev z <+: (List.replicate K b.toWord).flatten := by
    rcases hz with hNil | ⟨b, K, hb, hPeriod⟩
    · exact Or.inl (by rw [hNil]; rfl)
    · obtain ⟨hbInv, _, ⟨J, hPeriodInv⟩, _⟩ := inverse_rank_fractional_period_properties
        m n hm hn hbound (r + 1) (by omega) hCore b hb z K hPeriod
      exact Or.inr ⟨(FreeGroup.mk z)⁻¹ * b⁻¹ * FreeGroup.mk z, J, hbInv, hPeriodInv⟩
  have hSourceInv : C⁻¹.toWord = FreeGroup.invRev right ++ FreeGroup.invRev E ++
      FreeGroup.invRev z ++ FreeGroup.invRev D ++ FreeGroup.invRev left := by
    simp only [FreeGroup.toWord_inv, hSource, FreeGroup.invRev_append, List.append_assoc]
  have hCompareInv : A⁻¹.toWord = FreeGroup.invRev tailA ++ FreeGroup.invRev left := by
    simp only [FreeGroup.toWord_inv, hCompare, FreeGroup.invRev_append]
  have hCommonSourceInv : C⁻¹.toWord = FreeGroup.invRev common ++ FreeGroup.invRev oldHead := by
    simp only [FreeGroup.toWord_inv, hCommonSource, FreeGroup.invRev_append]
  have hCommonOutputInv : (words T)⁻¹.toWord = FreeGroup.invRev common ++ FreeGroup.invRev cap ++
      FreeGroup.invRev (signedOcc T owner).2.1 ++ FreeGroup.invRev (signedOcc T owner).1 := by
    simp only [FreeGroup.toWord_inv, hCommonOutput, FreeGroup.invRev_append, List.append_assoc]
  have hMirror (U : Finset (Fin Ns)) : (U.image Fin.rev).image Fin.rev = U := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev]
    change Finset.image id U = U
    exact Finset.image_id
  have hPowerInv : (words T)⁻¹.toWord = FreeGroup.invRev S ++
      (List.replicate 14 a⁻¹.toWord).flatten ++ FreeGroup.invRev P := by
    simp only [FreeGroup.toWord_inv, hPower, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hSmallInv : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a⁻¹.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMax, b, K, hb, hPeriod, hLong⟩
    obtain ⟨hbInv, hbLength, ⟨J, hPeriodInv⟩, _⟩ := inverse_rank_fractional_period_properties
      m n hm hn hbound (r + 1) (by omega) hCore b hb u K hPeriod
    have hMaxInv := hMax.inv m n hm hn hbound (r + 1) hCore
    have hInverseWord : (FreeGroup.mk (List.replicate 14 a⁻¹.toWord).flatten)⁻¹ =
        FreeGroup.mk (List.replicate 14 a.toWord).flatten := by
      simp only [FreeGroup.inv_mk, invRev_flatten_replicate,
        FreeGroup.toWord_inv, FreeGroup.invRev_invRev]
    rw [hInverseWord] at hMaxInv
    have hRInv : FreeGroup.invRev R ≠ [] := by
      intro hNil
      have hLength := congrArg List.length hNil
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hR (List.length_eq_zero_iff.mp hLength)
    have hLInv : FreeGroup.invRev L ≠ [] := by
      intro hNil
      have hLength := congrArg List.length hNil
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hL (List.length_eq_zero_iff.mp hLength)
    apply hSmall
    exact ⟨FreeGroup.invRev R, FreeGroup.invRev u, FreeGroup.invRev L, hRInv, hLInv,
      hMaxInv, (FreeGroup.mk u)⁻¹ * b⁻¹ * FreeGroup.mk u, J, hbInv, hPeriodInv,
      by simpa only [hbLength, FreeGroup.invRev_length] using hLong⟩
  have hOwnerLength := congrArg List.length (((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T owner).maximal).2.1.symm.trans hPower)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hOwnerLength
  exact actual_current_marker_power_before_boundary_with_opposite_source_owner (hRun := hRunInv)
    hm hn hbound hr hprev hSourceSmallInv A⁻¹ hCanonicalInv (FreeGroup.invRev tailA)
    (FreeGroup.invRev right) (FreeGroup.invRev E) (FreeGroup.invRev z) (FreeGroup.invRev D)
    (FreeGroup.invRev left) hSourceInv hCompareInv (hFreeInv E hE) (hFreeInv D hD) hzInv
    (T.image Fin.rev) owner.rev (FreeGroup.invRev common) (FreeGroup.invRev cap)
    (FreeGroup.invRev oldHead) chosenLength hCommonSourceInv
    (by simpa only [hMirror, Fin.rev_rev] using hCommonOutputInv)
    (hFreeInv cap hCap)
    (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using
        hCommonBeforeOwner)
    (by simpa only [FreeGroup.invRev_length] using hCommonBeforeChosen)
    (by simpa only [ite_eq_left owner.rev.isLt, ← Fin.val_rev, Fin.rev_rev] using hOwnerProcessed)
    a⁻¹ c⁻¹ ha.inv (hcan.inv_of_core hCore) hNotInv hcInv hMarkerInv
    (FreeGroup.invRev S) (FreeGroup.invRev P)
    (by simpa only [hMirror] using hPowerInv)
    (by simpa only [FreeGroup.invRev_length] using hOuter) hSmallInv
    (by simp only [hMirror, Fin.rev_rev, FreeGroup.toWord_inv, FreeGroup.invRev_length]; omega)

include hRun in
private theorem actual_current_marker_product_power_has_straddling_source_pair
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (A B : FreeGroup (Fin m))
    (hCanonicalA : A ∈ canonicalWords n (r + 1)) (hCanonicalB : B ∈ canonicalWords n (r + 1))
    (left D z E right tailA headB : List (Fin m × Bool))
    (hSource : C.toWord = left ++ D ++ z ++ E ++ right)
    (hCompareA : A.toWord = left ++ tailA) (hCompareB : B.toWord = headB ++ right)
    (hD : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hE : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: E)
    (hz : z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
      b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K b.toWord).flatten)
    (hProcessedLong : ∀ U : Finset (Fin Ns), ∀ k ∈ U,
      47 * (signedRoots U k).toWord.length ≤ (signedOcc U k).2.1.length)
    (T : Finset (Fin Ns)) (hChoices : ∀ k ∈ T, choice k.val = true)
    (hFinalBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hNeighbors : ∀ k ∈ T, (signedOcc T k).2.1.length < 78 * lengths k →
      ∃ i ∈ T, ∃ j ∈ T, i ⋖ k ∧ k ⋖ j ∧ interacts i k ∧ interacts k j ∧
        78 * lengths i ≤ (signedOcc T i).2.1.length ∧
        78 * lengths j ≤ (signedOcc T j).2.1.length)
    (first last : Fin Ns) (hFirst : first ∈ T) (hLast : last ∈ T)
    (hExtremes : ∀ k ∈ T, first ≤ k ∧ k ≤ last)
    (PF QF PG QG : FreeGroup (Fin m))
    (hChosenFirst : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words
        {first})
      (familyOcc ∅ first).1 (familyOcc ∅ first).2.1 (familyOcc ∅ first).2.2 (familyRoots ∅ first)
          PF QF)
    (hChosenLast : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words
        {last})
      (familyOcc ∅ last).1 (familyOcc ∅ last).2.1 (familyOcc ∅ last).2.2 (familyRoots ∅ last) PG QG)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hOuterLeft : left.length ≤ P.length ∨ PF.toWord.length ≤ P.length)
    (hOuterRight : right.length ≤ S.length ∨ QG.toWord.length ≤ S.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length)) :
    ∃ i j : Fin Ns, i ∈ T ∧ j ∈ T ∧ i < j ∧
      78 * lengths i ≤ (signedOcc T i).2.1.length ∧
      78 * lengths j ≤ (signedOcc T j).2.1.length ∧
      (∀ k ∈ T, k ≤ i ∨ j ≤ k) ∧ choice i.val = true ∧ choice j.val = true ∧
      (signedOcc T i).1.length ≤ P.length ∧
      P.length + 14 * a.toWord.length ≤ (signedOcc T j).1.length + (signedOcc T j).2.1.length ∧
      left.length < (familyOcc ∅ j).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < left.length + (D ++ z ++ E).length ∧
      ((familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < left.length ∨
        left.length + (D ++ z ++ E).length < (familyOcc ∅ j).1.length) := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hCyclicMarker : IsCyclicPowerSubword c a :=
    (isCyclicPowerSubword_iff c a).mpr ⟨0, by simpa only [List.rotate_zero] using hMarker⟩
  have hPowerEq : FreeGroup.mk (List.replicate 14 a.toWord).flatten = a ^ 14 := by
    rw [← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hSmall' := hSmall
  rw [hPowerEq] at hSmall'
  have hBoundaries := rank_processed_foreign_power_boundaries_eligible hRun.family hRun.signed
    hm hn hbound (Nat.succ_le_succ hr) hCore rankCertificationSequence interacts
    allowedLeft allowedRight hRun.policy T hFinalBound a c ha
    (by simpa only [Nat.add_sub_cancel] using hcan) hnot hc hCyclicMarker
    P S 14 le_rfl hPower hSmall' hNeighbors
  have hSelection := select_processed_boundaries_of_classification T
    (fun k => (signedOcc T k).1.length ≤ P.length)
    (fun k => P.length + 14 * a.toWord.length ≤
      (signedOcc T k).1.length + (signedOcc T k).2.1.length)
    (fun k => 78 * lengths k ≤ (signedOcc T k).2.1.length)
    hBoundaries.1
    (fun i _ j _ hi hj => rank_left_boundary_lt_right_at_foreign_power hRun.signed hm hn hbound
      (Nat.succ_le_succ hr) hCore T i j a ha (by simpa only [Nat.add_sub_cancel] using hcan)
      hnot P S 14 (Nat.le_add_right 2 12) hPower hi hj)
    hBoundaries.2.1 hBoundaries.2.2
  rcases hSelection with hEmpty | hOnlyLeft | hOnlyRight | hBoth
  · exact False.elim (Finset.notMem_empty first (hEmpty ▸ hFirst))
  · obtain ⟨i, hi, hStart, _, hAll⟩ := hOnlyLeft
    have hILast : i = last := le_antisymm (hExtremes i hi).2 (hAll last hLast)
    subst i
    obtain ⟨common, cap, headC, hCommonC, hCommonOutput, hCap, hSourceBound, hChosenBound⟩ :=
      rank_last_processed_suffix_before_chosen_cap (hRun := hRun)
        hm hn hbound hr hprev T last hLast (fun k hk => (hExtremes k hk).2) PG QG hChosenLast
    exact False.elim (actual_current_marker_power_after_boundary_with_source_owner (hRun := hRun)
      hm hn hbound hr hprev hSourceSmall A hCanonicalA tailA left D z E right hSource hCompareA
      hD hE hz T last common cap headC QG.toWord.length hCommonC hCommonOutput hCap
      hSourceBound hChosenBound (hChoices last hLast) a c ha hcan hnot hc hMarker P S hPower
      hOuterRight hSmall hStart)
  · obtain ⟨i, hi, hEnd, _, hAll⟩ := hOnlyRight
    have hIFirst : i = first := le_antisymm (hAll first hFirst) (hExtremes i hi).1
    subst i
    obtain ⟨common, cap, tailC, hCommonC, hCommonOutput, hCap, hSourceBound, hChosenBound⟩ :=
      rank_first_processed_prefix_before_chosen_cap (hRun := hRun)
        hm hn hbound hr hprev T first hFirst (fun k hk => (hExtremes k hk).1) PF QF hChosenFirst
    exact False.elim (actual_current_marker_power_before_boundary_with_opposite_source_owner
        (hRun := hRun)
      hm hn hbound hr hprev hSourceSmall B hCanonicalB headB left D z E right hSource hCompareB
      hD hE hz T first common cap tailC PF.toWord.length hCommonC hCommonOutput hCap
      hSourceBound hChosenBound (hChoices first hFirst) a c ha hcan hnot hc hMarker P S hPower
      hOuterLeft hSmall (by simpa only [PowerRemainder.length_flatten_replicate] using hEnd))
  · obtain ⟨i, hi, j, hj, hij, hStart, hActualEnd, hEligibleI, hEligibleJ, hNoInterior⟩ := hBoth
    have hJAfter : left.length < (familyOcc ∅ j).1.length := by
      by_contra hNot
      exact current_marker_product_source_prefix_contradiction (hRun := hRun)
        hm hn hbound hr hprev A a c hCanonicalA ha hcan hnot hc hMarker
        left (D ++ z ++ E ++ right) tailA (by simpa only [List.append_assoc] using hSource)
        hCompareA hProcessedLong T i j hij hNoInterior (hChoices i hi) (by omega)
        P S hPower hStart hActualEnd hSmall
    have hIBefore : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
        left.length + (D ++ z ++ E).length := by
      by_contra hNot
      have hOriginalI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
        ((hRun.family.stage ∅).maximal i (by simp))).2.1
      have hSourceSize := congrArg List.length (hOriginalI.symm.trans
        (by simpa only [hRun.family.source] using hSource))
      simp only [List.length_append] at hSourceSize hNot
      exact current_marker_product_source_suffix_contradiction (hRun := hRun)
        hm hn hbound hr hprev hSourceSmall B a c hCanonicalB ha hcan hnot hc hMarker
        right (left ++ D ++ z ++ E) headB (by simpa only [List.append_assoc] using hSource)
        hCompareB hProcessedLong T i j hij hNoInterior (hChoices j hj) (by omega)
        P S hPower hStart hActualEnd hSmall
    have hStraddling : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < left.length ∨
        left.length + (D ++ z ++ E).length < (familyOcc ∅ j).1.length := by
      by_contra hNot
      push Not at hNot
      exact actual_current_marker_power_false_with_central_source_gap (hRun := hRun)
        hm hn hbound hr hprev left D z E right hSource hD hE hz hProcessedLong
        T i j hij hNoInterior hNot.1 (by omega) a c ha hcan hnot hc
        ((isCyclicPowerSubword_iff c a).mpr ⟨0, by simpa only [List.rotate_zero] using hMarker⟩)
        P S hPower hStart hActualEnd
    exact ⟨i, j, hi, hj, hij, hEligibleI, hEligibleJ, hNoInterior, hChoices i hi, hChoices j hj,
      hStart, hActualEnd, hJAfter, hIBefore, hStraddling⟩

include hRun in
private theorem actual_current_marker_straddling_gap_crop_at_original_cuts
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (hProcessedLong : ∀ U : Finset (Fin Ns), ∀ k ∈ U,
      47 * (signedRoots U k).toWord.length ≤ (signedOcc U k).2.1.length)
    (left D z E right : List (Fin m × Bool))
    (hPrepared : C.toWord = left ++ D ++ z ++ E ++ right)
    (T : Finset (Fin Ns)) (i j : Fin Ns) (hi : i ∈ T) (hj : j ∈ T) (hij : i < j)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (hOriginalDisjoint : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
      (familyOcc ∅ j).1.length)
    (G : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G) :
    ∃ M capL Z capR beforeZ afterZ : List (Fin m × Bool),
      (familyOcc ∅ j).1 = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ M ∧
      M = beforeZ ++ Z ++ afterZ ∧ G = capL ++ Z ++ capR ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: capL) ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 b.toWord).flatten <:+: capR) ∧
      C.toWord = ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ beforeZ) ++ Z ++
        (afterZ ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2) ∧
      (Z ≠ [] → (words (T.filter (fun k => k ≤ i))).toWord =
        ((signedOcc T i).1 ++ (signedOcc T i).2.1 ++ capL) ++ Z ++
          (afterZ ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)) ∧
      (left.length ≤ ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ beforeZ).length ∨
        ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ beforeZ).length + Z.length ≤
          left.length + (D ++ z ++ E).length ∨
        ∃ leftTail rightHead : List (Fin m × Bool),
          left = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ beforeZ ++ leftTail ∧
          right = rightHead ++ afterZ ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 ∧
          Z = leftTail ++ D ++ z ++ E ++ rightHead ∧
          (words T).toWord = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
            (capL ++ leftTail) ++ D ++ z ++ E ++ (rightHead ++ capR) ++
              (signedOcc T j).2.1 ++ (signedOcc T j).2.2 ∧
          ∀ newPrefix : List (Fin m × Bool),
            (words (T.filter (fun k => k ≤ i))).toWord = newPrefix ++ D ++ z ++ E ++ right →
              newPrefix = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ capL ++ leftTail) := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hOriginalI : C.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ (familyOcc ∅ i).2.2 := by
    simpa only [hRun.family.source] using ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      ((hRun.family.stage ∅).maximal i (by simp))).2.1
  have hOriginalJ : C.toWord = (familyOcc ∅ j).1 ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 := by
    simpa only [hRun.family.source] using ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      ((hRun.family.stage ∅).maximal j (by simp))).2.1
  obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le
    (show (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 <+: C.toWord from
      ⟨(familyOcc ∅ i).2.2, hOriginalI.symm⟩)
    (show (familyOcc ∅ j).1 <+: C.toWord from
      ⟨(familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2, by
        simpa only [List.append_assoc] using hOriginalJ.symm⟩)
    (by simpa only [List.length_append] using hOriginalDisjoint)
  have hOriginalGap : (familyOcc ∅ j).1 = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ M := by
    simpa only [List.append_assoc] using hM.symm
  have hUnprocessed (k : Fin Ns) := ((hRun.signed.side ∅ k).unprocessed (Finset.notMem_empty k)).1
  have hOriginalLong : 47 * (signedRoots ∅ j).toWord.length ≤ (signedOcc ∅ j).2.1.length := by
    have hOriginal := (hRun.signed.side ∅ j).unprocessed (Finset.notMem_empty j)
    have hLong := (hRun.family.original_bounds j).1
    rw [← (hRun.family.stage ∅).period_length j (by simp)] at hLong
    simpa only [hOriginal.1, hOriginal.2] using
      (Nat.mul_le_mul_right (familyRoots ∅ j).toWord.length (by omega : 47 ≤ 78)).trans hLong
  obtain ⟨capL, Z, capR, beforeZ, afterZ, hMParts, hGParts, hCapL, hCapR, hCoherent⟩ :=
    rank_signed_gap_with_coherent_original_source_position hRun.family hRun.signed
      hm hn hbound (by omega) hCore T i j hi hj hij hNoInterior hOriginalLong
      (hProcessedLong _ i (Finset.mem_filter.mpr ⟨hi, le_rfl⟩)) M G
      (by simpa only [hUnprocessed i, hUnprocessed j] using hOriginalGap) hGap
  have hZParts := hMParts.symm
  have hSourceZ : C.toWord = ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ beforeZ) ++ Z ++
      (afterZ ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2) := by
    simpa only [hOriginalGap, ← hZParts, List.append_assoc] using hOriginalJ
  refine ⟨M, capL, Z, capR, beforeZ, afterZ, hOriginalGap, hZParts.symm, hGParts,
    hCapL, hCapR, hSourceZ,
    (by
       intro hNonempty
       simpa only [hUnprocessed j, List.append_assoc] using hCoherent hNonempty), ?_⟩
  by_cases hAfterLeft : left.length ≤ ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ beforeZ).length
  · exact Or.inl hAfterLeft
  by_cases hBeforeRight : ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ beforeZ).length + Z.length ≤
      left.length + (D ++ z ++ E).length
  · exact Or.inr (Or.inl hBeforeRight)
  obtain ⟨leftTail, rightHead, hLeft, hRight, hMiddle⟩ :=
    exists_pieces_of_literal_interval_containment C.toWord left (D ++ z ++ E) right
      ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ beforeZ) Z
      (afterZ ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
      (by simpa only [List.append_assoc] using hPrepared) hSourceZ (by omega) (by omega)
  refine Or.inr (Or.inr ⟨leftTail, rightHead,
    by simpa only [List.append_assoc] using hLeft,
    by simpa only [List.append_assoc] using hRight,
    by simpa only [List.append_assoc] using hMiddle, ?_, ?_⟩)
  · have hOutputJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side T j).maximal).2.1
    simpa only [hGap, hGParts, hMiddle, List.append_assoc] using hOutputJ
  · have hZNonempty : Z ≠ [] := by
      intro h
      apply hBeforeRight
      simp only [h, List.length_nil, Nat.add_zero]
      omega
    have hLeftOnly : (words (T.filter (fun k => k ≤ i))).toWord =
        ((signedOcc T i).1 ++ (signedOcc T i).2.1 ++ capL ++ leftTail) ++
          (D ++ z ++ E ++ right) := by
      simpa only [hMiddle, hRight, hUnprocessed j, List.append_assoc] using hCoherent hZNonempty
    intro newPrefix hPrefix
    apply List.append_cancel_right (bs := D ++ z ++ E ++ right)
    simpa only [List.append_assoc] using hPrefix.symm.trans hLeftOnly

include hRun in
private theorem actual_crop_pair_brackets_the_original_foreign_power
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (T : Finset (Fin Ns)) (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (N : ℕ) (hN : 3 ≤ N) (P S : List (Fin m × Bool))
    (hWord : (words T).toWord = P ++ (List.replicate N a.toWord).flatten ++ S)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (i j : Fin Ns)
    (hLongI : 78 * (signedRoots T i).toWord.length ≤ (signedOcc T i).2.1.length)
    (hLongJ : 78 * (signedRoots T j).toWord.length ≤ (signedOcc T j).2.1.length)
    (hStart : (signedOcc T i).1.length ≤ P.length + a.toWord.length)
    (hEnd : P.length + 3 * a.toWord.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length) :
    (signedOcc T i).1.length ≤ P.length ∧
      P.length + N * a.toWord.length ≤ (signedOcc T j).1.length + (signedOcc T j).2.1.length := by
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hPos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hLocalWord : (a ^ N).toWord = [] ++ (List.replicate N a.toWord).flatten ++ [] := by
    simp only [word_pow_of_cyclicallyReduced a hcan.cyclicallyReduced N, List.nil_append,
        List.append_nil]
  have hNoInside (k : Fin Ns)
      (hLong : 78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length) :
      ¬(P.length < (signedOcc T k).1.length ∧
        (signedOcc T k).1.length + (signedOcc T k).2.1.length < P.length + N * a.toWord.length)
            := by
    intro hInside
    obtain ⟨L, R, _, hL, hR, _, _, hMax⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
        (hRun.signed.side T k).maximal).in_common_middle
      m n hm hn hbound (r + 1) hCore (words T) (a ^ N)
      (signedOcc T k).1 (signedOcc T k).2.1 (signedOcc T k).2.2 P S [] []
      (List.replicate N a.toWord).flatten hWord hLocalWord hInside.1
      (by simpa only [PowerRemainder.length_flatten_replicate] using hInside.2)
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side T k).fractional
    apply hSmall
    exact ⟨L, (signedOcc T k).2.1, R, hL, hR,
      by simpa only [List.nil_append, List.append_nil] using hMax,
      signedRoots T k, J, (hRun.signed.side T k).relator, hPeriod, hLong⟩
  have hOriginalI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  have hOriginalJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T j).maximal).2.1
  constructor
  · by_contra hNot
    have hIEnd : P.length + N * a.toWord.length ≤
        (signedOcc T i).1.length + (signedOcc T i).2.1.length := by
      have hNo := hNoInside i hLongI
      omega
    have hShiftedWord : (words T).toWord = (P ++ a.toWord) ++
        (List.replicate 2 a.toWord).flatten ++ ((List.replicate (N - 3) a.toWord).flatten ++
            S) := by
      rw [hWord]
      conv_lhs => rw [show N = 1 + (2 + (N - 3)) by omega,
        List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
      simp only [List.replicate_one, List.flatten_singleton, List.append_assoc]
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side T i).fractional
    have hShort := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T i) ha hcan hnot
      (hRun.signed.side T i).relator 2 J (words T) (P ++ a.toWord)
      (List.replicate 2 a.toWord).flatten ((List.replicate (N - 3) a.toWord).flatten ++ S)
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
      hShiftedWord hOriginalI (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
      hPeriod (by simpa only [List.length_append] using hStart)
    have hMul := Nat.mul_le_mul_right a.toWord.length hN
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hShort
    omega
  · by_contra hNot
    have hJStart : (signedOcc T j).1.length ≤ P.length := by
      have hNo := hNoInside j hLongJ
      omega
    have hFirstWord : (words T).toWord = P ++ (List.replicate 2 a.toWord).flatten ++
        ((List.replicate (N - 2) a.toWord).flatten ++ S) := by
      rw [hWord]
      conv_lhs => rw [show N = 2 + (N - 2) by omega, List.replicate_add, List.flatten_append]
      simp only [List.append_assoc]
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side T j).fractional
    have hShort := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T j) ha hcan hnot
      (hRun.signed.side T j).relator 2 J (words T) P (List.replicate 2 a.toWord).flatten
      ((List.replicate (N - 2) a.toWord).flatten ++ S)
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
      hFirstWord hOriginalJ (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
      hPeriod hJStart
    simp only [PowerRemainder.length_flatten_replicate] at hShort
    omega

include hRun in
private theorem current_marker_product_coherent_source_prefix_contradiction
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (A a c : FreeGroup (Fin m)) (hCanonical : A ∈ canonicalWords n (r + 1))
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ k ≤ r + 1, relators n k)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (common tailC tailA : List (Fin m × Bool))
    (hSource : C.toWord = common ++ tailC) (hCompare : A.toWord = common ++ tailA)
    (T : Finset (Fin Ns)) (i j held : Fin Ns) (hi : choice held.val = true)
    (sourceHead Z sourceTail leftCap rightCap : List (Fin m × Bool))
    (hSourceZ : C.toWord = sourceHead ++ Z ++ sourceTail)
    (hZInside : sourceHead.length + Z.length ≤ common.length)
    (hHeldBefore : (familyOcc ∅ held).1.length ≤ sourceHead.length)
    (hFinalGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
      leftCap ++ Z ++ rightCap)
    (hLeftFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: leftCap)
    (hRightFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: rightCap)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hStart : (signedOcc T i).1.length ≤ P.length)
    (hEnd : P.length + 14 * a.toWord.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length)) : False := by
  classical
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  have hPos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hSplit (k l : ℕ) : (List.replicate (k + l) a.toWord).flatten =
      (List.replicate k a.toWord).flatten ++ (List.replicate l a.toWord).flatten := by
    rw [List.replicate_add, List.flatten_append]
  have hFirstWord : (words T).toWord = P ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate 12 a.toWord).flatten ++ S) := by
    rw [hPower, show (List.replicate 14 a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate 12 a.toWord).flatten from hSplit 2 12]
    simp only [List.append_assoc]
  have hLastWord : (words T).toWord = (P ++ (List.replicate 12 a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ S := by
    rw [hPower, show (List.replicate 14 a.toWord).flatten =
      (List.replicate 12 a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten from hSplit 12 2]
    simp only [List.append_assoc]
  have hI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  have hJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T j).maximal).2.1
  obtain ⟨Ki, hPeriodI⟩ := (hRun.signed.side T i).fractional
  obtain ⟨Kj, hPeriodJ⟩ := (hRun.signed.side T j).fractional
  have hBeforeTwo := rank_fractional_occurrence_ends_before_foreign_periodic_span m n hm hn hbound
    (r + 1) (by omega) hCore a (signedRoots T i) ha hcan hnot (hRun.signed.side T i).relator
    2 Ki (words T) P (List.replicate 2 a.toWord).flatten ((List.replicate 12 a.toWord).flatten ++ S)
    (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2 hFirstWord hI
    (List.infix_refl _) (by simpa only [PowerRemainder.length_flatten_replicate] using
      (le_refl (2 * a.toWord.length))) hPeriodI hStart
  have hAfterTwelve := rank_fractional_occurrence_starts_after_foreign_periodic_span m n hm hn
      hbound
    (r + 1) (by omega) hCore a (signedRoots T j) ha hcan hnot (hRun.signed.side T j).relator
    2 Kj (words T) (P ++ (List.replicate 12 a.toWord).flatten) (List.replicate 2 a.toWord).flatten S
    (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2 hLastWord hJ
    (List.infix_refl _) (by simpa only [PowerRemainder.length_flatten_replicate] using
      (le_refl (2 * a.toWord.length))) hPeriodJ
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hBeforeTwo hAfterTwelve
  have hSpan : (words T).toWord = ((signedOcc T i).1 ++ (signedOcc T i).2.1) ++
      leftCap ++ Z ++ rightCap ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    simpa only [hFinalGap, List.append_assoc] using hJ
  have hGapLength := congrArg List.length hFinalGap
  simp only [List.length_append] at hGapLength
  have hAt (k : ℕ) (hk : k < 14) : (words T).toWord =
      (P ++ (List.replicate k a.toWord).flatten) ++ a.toWord ++
        ((List.replicate (14 - k - 1) a.toWord).flatten ++ S) := by
    rw [hPower]
    simpa only [List.nil_append, List.append_nil, List.replicate_zero, List.flatten_nil,
      Nat.sub_zero, Nat.add_zero] using
      repeated_marker_cut a.toWord a.toWord [] P S (by simp) 14 k 0 (by omega)
  have hZStart : (signedOcc T i).1.length + (signedOcc T i).2.1.length + leftCap.length ≤
      P.length + 3 * a.toWord.length := by
    by_contra hNot
    apply hLeftFree c hc
    apply hMarker.trans
    exact isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 2 a.toWord).flatten) a.toWord
      ((List.replicate (14 - 2 - 1) a.toWord).flatten ++ S)
      ((signedOcc T i).1 ++ (signedOcc T i).2.1) leftCap
      (Z ++ rightCap ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2)
      (hAt 2 (by omega)) (by simpa only [List.append_assoc] using hSpan)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hZEnd : P.length + 11 * a.toWord.length ≤
      (signedOcc T i).1.length + (signedOcc T i).2.1.length + leftCap.length + Z.length := by
    by_contra hNot
    apply hRightFree c hc
    apply hMarker.trans
    exact isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 11 a.toWord).flatten) a.toWord
      ((List.replicate (14 - 11 - 1) a.toWord).flatten ++ S)
      ((signedOcc T i).1 ++ (signedOcc T i).2.1 ++ leftCap ++ Z) rightCap
      ((signedOcc T j).2.1 ++ (signedOcc T j).2.2)
      (hAt 11 (by omega)) (by simpa only [List.append_assoc] using hSpan)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hThreeEightThree : (List.replicate 14 a.toWord).flatten =
      (List.replicate 3 a.toWord).flatten ++ (List.replicate 8 a.toWord).flatten ++
        (List.replicate 3 a.toWord).flatten := by
    simpa only [List.append_assoc] using (hSplit 3 11).trans (congrArg
      (fun Z => (List.replicate 3 a.toWord).flatten ++ Z) (hSplit 8 3))
  have hEightZ : (List.replicate 8 a.toWord).flatten <:+: Z :=
    isInfix_of_literal_interval_containment (words T).toWord
      (P ++ (List.replicate 3 a.toWord).flatten) (List.replicate 8 a.toWord).flatten
      ((List.replicate 3 a.toWord).flatten ++ S)
      ((signedOcc T i).1 ++ (signedOcc T i).2.1 ++ leftCap) Z
      (rightCap ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2)
      (by simpa only [hThreeEightThree, List.append_assoc] using hPower)
      (by simpa only [List.append_assoc] using hSpan)
      (by simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using hZStart)
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  obtain ⟨before, after, hEightCut⟩ := hEightZ
  let sourcePrefix := sourceHead ++ before
  have hSourceEight : C.toWord = sourcePrefix ++ (List.replicate 8 a.toWord).flatten ++
      (after ++ sourceTail) := by
    simpa only [sourcePrefix, ← hEightCut, List.append_assoc] using hSourceZ
  have hCommonPrefix : common <+: C.toWord := ⟨tailC, hSource.symm⟩
  have hEightPrefix : sourcePrefix ++ (List.replicate 8 a.toWord).flatten <+: C.toWord :=
    ⟨after ++ sourceTail, hSourceEight.symm⟩
  have hCropLength := congrArg List.length hEightCut
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hCropLength
  obtain ⟨rest, hRest⟩ := List.prefix_of_prefix_length_le hEightPrefix hCommonPrefix
    (by simp only [sourcePrefix, List.length_append, PowerRemainder.length_flatten_replicate];
        omega)
  have hCompareEight : A.toWord = sourcePrefix ++ (List.replicate 8 a.toWord).flatten ++
      (rest ++ tailA) := by
    rw [hCompare, ← hRest]
    simp only [List.append_assoc]
  have hWord8 : (FreeGroup.mk (List.replicate 8 a.toWord).flatten).toWord =
      (List.replicate 8 a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate 8).isReduced.reduce_eq]
  have hWord14 : (FreeGroup.mk (List.replicate 14 a.toWord).flatten).toWord =
      (List.replicate 14 a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate 14).isReduced.reduce_eq]
  have hSmall8 : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 8 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMax, b, K, hb, hPeriod, hLong⟩
    have hEightWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
    rw [hWord8] at hEightWord
    have hTarget : (FreeGroup.mk (List.replicate 14 a.toWord).flatten).toWord =
        L ++ u ++ (R ++ (List.replicate 6 a.toWord).flatten) := by
      rw [hWord14, show (List.replicate 14 a.toWord).flatten =
        (List.replicate 8 a.toWord).flatten ++ (List.replicate 6 a.toWord).flatten from hSplit 8 6,
        hEightWord]
      simp only [List.append_assoc]
    have hMax14 := hMax.of_same_neighbors m n hm hn hbound (r + 1) hCore
      (FreeGroup.mk (List.replicate 8 a.toWord).flatten)
      (FreeGroup.mk (List.replicate 14 a.toWord).flatten)
      L u R L (R ++ (List.replicate 6 a.toWord).flatten) hTarget rfl
      (by cases R with
        | nil => exact False.elim (hR rfl)
        | cons x xs => rfl)
    apply hSmall
    exact ⟨L, u, R ++ (List.replicate 6 a.toWord).flatten, hL,
      fun h => hR (List.append_eq_nil_iff.mp h).1, hMax14, b, K, hb, hPeriod, hLong⟩
  have hFalse :=
    rank_winner_choice_false_before_common_eight_foreign_periods_of_canonical_comparison
    (hRun := hRun) hm hn hbound hr hprev hCanonical a c ha hcan hnot hc hMarker
    sourcePrefix (after ++ sourceTail) (rest ++ tailA)
    hSourceEight hCompareEight hSmall8 held
    (by simp only [sourcePrefix, List.length_append]; omega)
  cases hi.symm.trans hFalse

include hRun in
private theorem current_marker_product_coherent_source_suffix_contradiction
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (A a c : FreeGroup (Fin m)) (hCanonical : A ∈ canonicalWords n (r + 1))
    (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ k ≤ r + 1, relators n k)) (hc : c ^ n ∈ relators n (r + 1))
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (common tailC tailA : List (Fin m × Bool))
    (hSource : C.toWord = tailC ++ common) (hCompare : A.toWord = tailA ++ common)
    (T : Finset (Fin Ns)) (i j held : Fin Ns)
    (hj : choice held.val = true)
    (sourceHead Z sourceTail leftCap rightCap : List (Fin m × Bool))
    (hSourceZ : C.toWord = sourceHead ++ Z ++ sourceTail)
    (hZInside : Z.length + sourceTail.length ≤ common.length)
    (hHeldAfter : (familyOcc ∅ held).2.2.length ≤ sourceTail.length)
    (hFinalGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
      leftCap ++ Z ++ rightCap)
    (hLeftFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: leftCap)
    (hRightFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: rightCap)
    (P S : List (Fin m × Bool))
    (hPower : (words T).toWord = P ++ (List.replicate 14 a.toWord).flatten ++ S)
    (hStart : (signedOcc T i).1.length ≤ P.length)
    (hEnd : P.length + 14 * a.toWord.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length)) : False  := by
  classical
  have hPrevious : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles :=
    fun k hk => hprev k (by omega)
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hPrevious k hk).toRankCoreHypotheses
  have hSourceCan : C ∈ canonicalWords n r := by
    have hStageCan : words ∅ ∈ canonicalWords n r := (hRun.family.stage ∅).canonical
    simpa only [hRun.family.source] using hStageCan
  have hRunInv := rank_winner_run_inv_of_previous
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (s := r + 1) (hs := by omega)
    (triangles := triangles) (hprev := hPrevious) (A := C) (hA := hSourceCan)
    (hsmall := hSourceSmall) (hRun := hRun)
  dsimp only at hRunInv
  have hCanonicalInv : A⁻¹ ∈ canonicalWords n (r + 1) :=
    (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).inv A hCanonical
  have hNotInv : a⁻¹ ^ n ∉ (⋃ k ≤ r + 1, relators n k) := by
    intro hMem
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨hkr, hRel⟩ := Set.mem_iUnion.mp hk
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n k := by
      by_cases hCurrent : k = r + 1
      · subst k
        exact relators_inv_of_core n (r + 1) (by omega) (by omega) hCore _ hRel
      · exact (hCore k (by omega)).rel_inv _ hRel
    rw [inv_pow, inv_inv] at hBack
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkr, hBack⟩⟩)
  have hcInv : c⁻¹ ^ n ∈ relators n (r + 1) := by
    simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (c ^ n) hc
  have hMarkerInv : (List.replicate 15 c⁻¹.toWord).flatten <:+: a⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate] using invRev_isInfix hMarker
  have hMirror (U : Finset (Fin Ns)) : (U.image Fin.rev).image Fin.rev = U := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev]
    change Finset.image id U = U
    exact Finset.image_id
  have hSourceInv : C⁻¹.toWord = FreeGroup.invRev common ++ FreeGroup.invRev tailC := by
    simp only [FreeGroup.toWord_inv, hSource, FreeGroup.invRev_append]
  have hCompareInv : A⁻¹.toWord = FreeGroup.invRev common ++ FreeGroup.invRev tailA := by
    simp only [FreeGroup.toWord_inv, hCompare, FreeGroup.invRev_append]
  have hPowerInv : (words T)⁻¹.toWord = FreeGroup.invRev S ++
      (List.replicate 14 a⁻¹.toWord).flatten ++ FreeGroup.invRev P := by
    simp only [FreeGroup.toWord_inv, hPower, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hSmallInv : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 a⁻¹.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L, u, R, hL, hR, hMax, b, K, hb, hPeriod, hLong⟩
    obtain ⟨hbInv, hbLength, ⟨J, hPeriodInv⟩, _⟩ := inverse_rank_fractional_period_properties
      m n hm hn hbound (r + 1) (by omega) hCore b hb u K hPeriod
    have hMaxInv := hMax.inv m n hm hn hbound (r + 1) hCore
    have hInverseWord : (FreeGroup.mk (List.replicate 14 a⁻¹.toWord).flatten)⁻¹ =
        FreeGroup.mk (List.replicate 14 a.toWord).flatten := by
      simp only [FreeGroup.inv_mk, invRev_flatten_replicate,
        FreeGroup.toWord_inv, FreeGroup.invRev_invRev]
    rw [hInverseWord] at hMaxInv
    have hRInv : FreeGroup.invRev R ≠ [] := by
      intro hNil
      have hLength := congrArg List.length hNil
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hR (List.length_eq_zero_iff.mp hLength)
    have hLInv : FreeGroup.invRev L ≠ [] := by
      intro hNil
      have hLength := congrArg List.length hNil
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hL (List.length_eq_zero_iff.mp hLength)
    apply hSmall
    exact ⟨FreeGroup.invRev R, FreeGroup.invRev u, FreeGroup.invRev L, hRInv, hLInv,
      hMaxInv, (FreeGroup.mk u)⁻¹ * b⁻¹ * FreeGroup.mk u, J, hbInv, hPeriodInv,
      by simpa only [hbLength, FreeGroup.invRev_length] using hLong⟩
  have hILength := congrArg List.length (((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1.symm.trans hPower)
  have hJLength := congrArg List.length (((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T j).maximal).2.1.symm.trans hPower)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hILength hJLength
  have hSourceZInv : C⁻¹.toWord = FreeGroup.invRev sourceTail ++ FreeGroup.invRev Z ++
      FreeGroup.invRev sourceHead := by
    simp only [FreeGroup.toWord_inv, hSourceZ, FreeGroup.invRev_append, List.append_assoc]
  have hOriginalTail : (signedOcc T i).2.2 = leftCap ++ Z ++ rightCap ++
      (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    have hI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side T i).maximal).2.1
    have hJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side T j).maximal).2.1
    apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
    simpa only [hFinalGap, List.append_assoc] using hI.symm.trans hJ
  have hLeftFreeInv : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: FreeGroup.invRev rightCap := by
    intro b hb hSub
    have hbInv : b⁻¹ ^ n ∈ relators n (r + 1) := by
      simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (b ^
          n) hb
    apply hRightFree b⁻¹ hbInv
    simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate, FreeGroup.invRev_invRev] using
      invRev_isInfix hSub
  have hRightFreeInv : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: FreeGroup.invRev leftCap := by
    intro b hb hSub
    have hbInv : b⁻¹ ^ n ∈ relators n (r + 1) := by
      simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (b ^
          n) hb
    apply hLeftFree b⁻¹ hbInv
    simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate, FreeGroup.invRev_invRev] using
      invRev_isInfix hSub
  exact current_marker_product_coherent_source_prefix_contradiction (hRun := hRunInv)
    hm hn hbound hr hprev A⁻¹ a⁻¹ c⁻¹ hCanonicalInv ha.inv (hcan.inv_of_core hCore)
    hNotInv hcInv hMarkerInv (FreeGroup.invRev common) (FreeGroup.invRev tailC)
    (FreeGroup.invRev tailA) hSourceInv hCompareInv (T.image Fin.rev) j.rev i.rev held.rev
    (by simpa only [ite_eq_left held.rev.isLt, ← Fin.val_rev, Fin.rev_rev] using hj)
    (FreeGroup.invRev sourceTail) (FreeGroup.invRev Z) (FreeGroup.invRev sourceHead)
    (FreeGroup.invRev rightCap) (FreeGroup.invRev leftCap) hSourceZInv
    (by simpa only [FreeGroup.invRev_length, Nat.add_comm] using hZInside)
    (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using hHeldAfter)
    (by simpa only [hMirror, Fin.rev_rev, FreeGroup.invRev_append, List.append_assoc] using
      congrArg FreeGroup.invRev hOriginalTail)
    hLeftFreeInv hRightFreeInv
    (FreeGroup.invRev S) (FreeGroup.invRev P)
    (by simpa only [hMirror] using hPowerInv)
    (by simp only [hMirror, Fin.rev_rev, FreeGroup.invRev_length]; omega)
    (by simp only [hMirror, Fin.rev_rev, FreeGroup.toWord_inv, FreeGroup.invRev_length]; omega)
    hSmallInv

end ActualPrefixStop

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

section

namespace rank_product_winner_small_interior_power_bound_via_actual_marker

variable
    (_hnormal : RankNormalizationHypotheses m n (r + 1))
    (_hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hwinner : IsRankWinnerOutput n (r + 1) C W)
    (hframe : RankAffectedProductFrameHypotheses (triangles := triangles) m n (r + 1) A B p₀ q₀ X
        C L R W p q M₁ M₂ M₃)
    (_hselected_old : ∃ e₁ e₂ e₃ : FreeGroup (Fin m),
      triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i)) (N : ℕ)
    (hpower : (List.replicate N a.toWord).flatten <:+: M₃.toWord)
    (hcyclic : IsCyclicallyCanonical n r a) (hN : 15 ≤ N)
    (hinterior : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (c : FreeGroup (Fin m)) (_hc : IsPrimitive c)
    (_hccyc : FreeGroup.IsCyclicallyReduced c.toWord)
    (hrel : c ^ n ∈ relators n (r + 1)) (hmarker : IsCyclicPowerSubword c a)

section

variable
    (originalPre : List (Fin m × Bool)) (_ : List (Fin m × Bool)) (_ : FreeGroup (Fin m))
    (_ : List (Fin m × Bool))
    (_ : FreeGroup (Fin m)) (_ : FreeGroup (Fin m)) (_ : List (Fin m × Bool)) (Ns : ℕ)
    (lengths : Fin Ns → ℕ)
    (cores : Fin Ns → List (Fin m × Bool)) (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev RightPartialCorridorConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (I : ℕ),
    ∀ (_ : (signedOcc mask i).2.1 <+: (List.replicate I (signedRoots mask i).toWord).flatten),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    ∀ (_ : List (Fin m × Bool)),
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phaseH : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phasePost : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
    ∀ (_ : phaseBlock ~r a.toWord),
    ∀ (_ : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
      phasePost),
    ∀ (_ : phaseCount = N - 1),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (leftLoss : ℕ),
    ∀ (rightLoss : ℕ),
    ∀ (_ : N + leftLoss + rightLoss ≤ phaseCount + 4),
    ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
    ∀ (_ : ∀ (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool)),
      (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight →
        cutLeft.length ≤ outsideOriginalLeft.length →
          outsideOriginalLeft.length + N * a.toWord.length ≤ (cutLeft ++ bodyLeft ++ central
      ++ bodyRight).length →
            (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J
      b.toWord).flatten) →
              (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J
      b.toWord).flatten) →
                N - 4 ≤
                  {k ∈ Finset.range phaseCount |
                      (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
                        phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
                          (cutLeft ++ bodyLeft ++ central).length}.card),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length),
    ∀ (_ : retainedSourceHead.length < L.toWord.length ∧
        retainedSourceHead.length + retained.length ≤ L.toWord.length + Q.toWord.length →
      N < 15),
    ∀ (_ : ∀ owner ≤ j,
      (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ R.toWord.length →
        (∀ (k : Fin Ns), (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤
      R.toWord.length → owner ≤ k) →
          ∀ (rightHead F : List (Fin m × Bool)),
            R.toWord = rightHead ++ retainedSourceTail →
              retained = F ++ rightHead →
                ∀ (period markRoot : FreeGroup (Fin m)),
                  IsPrimitive period →
                    IsCyclicallyCanonical n r period →
                      period ^ n ∉ ⋃ q, ⋃ (_ : q ≤ r + 1), relators n q →
                        markRoot ^ n ∈ relators n (r + 1) →
                          ∀ (d : ℕ),
                            d = 15 ∨ d = 30 →
                              ∀ (block gap pre post : List (Fin m × Bool)),
                                block ~r period.toWord →
                                  block = (List.replicate d markRoot.toWord).flatten ++ gap →
                                    ∀ (M : ℕ),
                                      1 ≤ M →
                                        (words mask).toWord = pre ++ (List.replicate M
      block).flatten ++ post →
                                          outsideOriginalLeft.length ≤ pre.length →
                                            (if d = 15 then 4 else 3) + 2 ≤
                                                {k ∈ Finset.range M |
                                                    (signedOcc mask i).1.length + (signedOcc
      mask i).2.1.length ≤
                                                        pre.length + k * block.length ∧
                                                      pre.length + k * block.length +
                                                          (List.replicate d
      markRoot.toWord).flatten.length ≤
                                                        (signedOcc mask owner).1.length}.card
      →
                                              {k ∈ Finset.range M |
                                                    (words mask).toWord.length - (rightHead ++
      retainedOutputTail).length ≤
                                                        pre.length + k * block.length ∧
                                                      pre.length + k * block.length +
                                                          (List.replicate d
      markRoot.toWord).flatten.length ≤
                                                        (signedOcc mask owner).1.length}.card
      ≤
                                                if d = 15 then 4 else 3),
    ∀ (rightHead : List (Fin m × Bool)),
    ∀ (_ : R.toWord = rightHead ++ retainedSourceTail),
    ∀ (F : List (Fin m × Bool)),
    ∀ (_ : retained = F ++ rightHead),
    let newCut : List (Fin m × Bool) := retainedOutputHead ++ F
    ∀ (_ : (words mask).toWord = newCut ++ (rightHead ++ retainedOutputTail)),
    ∀ (_ : {k ∈ Finset.range phaseCount |
          retainedOutputHead.length ≤ phasePre.length + k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              retainedOutputHead.length + F.length}.card ≤
      3),
    ∀ (_ : {k ∈ Finset.range phaseCount |
          ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
      phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + capLeft.length}.card ≤
      0),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length),
    ∀ (owner : Fin Ns),
    ∀ (_ : owner ≤ j),
    ∀ (_ : (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ R.toWord.length),
    ∀ (_ : ∀ (k : Fin Ns), (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤
      R.toWord.length → owner ≤ k),
    ∀ (_ : outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask owner).1.length
      + (signedOcc mask owner).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask owner).1 ++ (signedOcc mask owner).2.1 ++
      (signedOcc mask owner).2.2),
    ∀ (ownerCopies : ℕ),
    ∀ (_ : (signedOcc mask owner).2.1 <+: (List.replicate ownerCopies (signedRoots mask
      owner).toWord).flatten),
    ∀ (newGap : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ newGap = (signedOcc mask
      owner).1),
    N < 15

end

include m n r C L Q R p a ha hnot N hcyclic hN in
private theorem compare_the_right_partial_corridors
    (originalPre : List (Fin m × Bool)) (_ : List (Fin m × Bool)) (_ : FreeGroup (Fin m))
    (_ : List (Fin m × Bool))
    (_ : FreeGroup (Fin m)) (_ : FreeGroup (Fin m)) (_ : List (Fin m × Bool)) (Ns : ℕ)
    (lengths : Fin Ns → ℕ)
    (cores : Fin Ns → List (Fin m × Bool)) (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice) :
    RightPartialCorridorConstraints m n r L Q R p a N originalPre Ns words familyOcc signedOcc
      signedRoots choice := by
  unfold RightPartialCorridorConstraints
  classical
  intro mask outsideOriginalLeft i j hOriginalBrackets I hPeriodI G capLeft retained capRight
    lostLeft lostRight retainedSourceHead retainedSourceTail retainedOutputHead
    retainedOutputTail localPre phaseRoot phaseBlock phaseH phasePre phasePost phaseCount
    hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount goodU goodV longMarker
    endRoot leftLoss rightLoss hPhaseBudget hPhaseStart hFixedPhaseLower hMarkerLength
    hLeftPartialCase hRightMarkerBudget rightHead hCut F hRetained newCut hFinalAtNewCut
    hFCount hLeftCapCount hMarkerLength owner hOwnerJ hWhole hFirstWhole hOwnerEnd hOwnerWord
    ownerCopies hOwnerPeriod newGap hNewGap
  have hNewGapCut : (signedOcc mask owner).1 =
      (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ newGap := by
    simpa only [List.append_assoc] using hNewGap.symm
  have hNewWord : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++
      newGap ++ (signedOcc mask owner).2.1 ++ (signedOcc mask owner).2.2 := by
    simpa only [hNewGapCut, List.append_assoc] using hOwnerWord
  have hNewLower := hFixedPhaseLower (signedOcc mask i).1 (signedOcc mask i).2.1 newGap
    (signedOcc mask owner).2.1 (signedOcc mask owner).2.2 hNewWord hOriginalBrackets.1
    (by simpa only [hNewGapCut, List.length_append, Nat.add_assoc] using hOwnerEnd)
    ⟨signedRoots mask i, I, (hRun.signed.side mask i).relator, hPeriodI⟩
    ⟨signedRoots mask owner, ownerCopies, (hRun.signed.side mask owner).relator,
        hOwnerPeriod⟩
  have hGlobalBudget : 4 + 2 ≤ ((Finset.range phaseCount).filter (fun k =>
      (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤
        phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate 15
          phaseRoot.toWord).flatten.length ≤
        (signedOcc mask owner).1.length)).card := by
    have hLength := congrArg List.length hNewGapCut
    simp only [List.length_append, Nat.add_assoc] at hLength hNewLower
    rw [← hLength] at hNewLower
    simp only [Nat.add_assoc] at hNewLower ⊢
    omega
  have hBudget := hRightMarkerBudget owner hOwnerJ hWhole hFirstWhole rightHead F hCut
      hRetained
    a phaseRoot ha hcyclic hnot hPhaseRoot 15 (Or.inl rfl) phaseBlock phaseH phasePre
        phasePost
    hPhaseRotation hPhaseBlock phaseCount (by rw [hPhaseCount]; omega) hPhaseWord
        hPhaseStart
    (by simpa using hGlobalBudget)
  have hNewCutLength : (words mask).toWord.length -
      (rightHead ++ retainedOutputTail).length = newCut.length := by
    have hLength := congrArg List.length hFinalAtNewCut
    simp only [newCut, List.length_append] at hLength ⊢
    omega
  simp only [ite_true] at hBudget
  rw [hNewCutLength] at hBudget
  have hParts := periodic_marker_count_three_parts_le phaseCount phasePre.length
      phaseBlock.length
    (List.replicate 15 phaseRoot.toWord).flatten.length
    ((signedOcc mask i).1.length + (signedOcc mask i).2.1.length)
    retainedOutputHead.length newCut.length (signedOcc mask owner).1.length hMarkerLength
  have hLength := congrArg List.length hNewGapCut
  simp only [List.length_append, Nat.add_assoc] at hLength hNewLower
  rw [← hLength] at hNewLower
  simp only [newCut, retainedOutputHead, List.length_append, Nat.add_assoc]
    at hNewLower hParts hFCount hLeftCapCount hBudget
  omega

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (_ : FreeGroup (Fin m))
    (_ : List (Fin m × Bool)) (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m))
    (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev PreparedCutProductConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (_ : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N a.toWord).flatten ++
      outsideOriginalRight),
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : i ∈ mask),
    ∀ (_ : j ∈ mask),
    ∀ (_ : i < j),
    ∀ (_ : 78 * lengths i ≤ (signedOcc mask i).2.1.length),
    ∀ (_ : 78 * lengths j ≤ (signedOcc mask j).2.1.length),
    ∀ (_ : ∀ k ∈ mask, k ≤ i ∨ j ≤ k),
    ∀ (_ : choice (↑i : ℕ) = true),
    ∀ (_ : choice (↑j : ℕ) = true),
    ∀ (_ : L.toWord.length < (familyOcc ∅ j).1.length),
    ∀ (_ : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + (D.toWord
      ++ z ++ E.toWord).length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capRight),
    ∀ (_ : L.toWord.length ≤ ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length ∨
      ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length + retained.length ≤
          L.toWord.length + (D.toWord ++ z ++ E.toWord).length ∨
        ∃ leftTail rightHead,
          L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail ∧
            R.toWord = rightHead ++ lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 ∧
              retained = leftTail ++ D.toWord ++ z ++ E.toWord ++ rightHead ∧
                (words mask).toWord =
                    (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (capLeft ++ leftTail) ++
      D.toWord ++ z ++ E.toWord ++
                          (rightHead ++ capRight) ++
                        (signedOcc mask j).2.1 ++
                      (signedOcc mask j).2.2 ∧
                  ∀ (newPrefix : List (Fin m × Bool)),
                    (words ({k ∈ mask | k ≤ i})).toWord = newPrefix ++ D.toWord ++ z ++
      E.toWord ++ R.toWord →
                      newPrefix = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      leftTail),
    ∀ (_ : ¬retained <:+: Q.toWord),
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      retained ++ capRight),
    ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
      retainedSourceTail),
    ∀ (_ : ¬retainedSourceHead.length + retained.length ≤ L.toWord.length),
    ∀ (_ : ¬retained.length + retainedSourceTail.length ≤ R.toWord.length),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : ℕ),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : ℕ),
    ∀ (_ : ℕ),
    ∀ (_ : (words ({k ∈ mask | j ≤ k})).toWord = retainedSourceHead ++ retained ++
      retainedOutputTail),
    ∀ (_ : retainedSourceHead.length < L.toWord.length ∧
        retainedSourceHead.length + retained.length ≤ L.toWord.length + Q.toWord.length →
      N < 15),
    ∀ (_ : retainedSourceTail.length < R.toWord.length ∧
        retained.length + retainedSourceTail.length ≤ Q.toWord.length + R.toWord.length →
      N < 15),
    N < 15

end

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker in
private theorem product_bound_of_prepared_cut_cases
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (_ : FreeGroup (Fin m))
    (_ : List (Fin m × Bool)) (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m))
    (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice) :
    PreparedCutProductConstraints m n r C L Q R p q a N originalPre originalPost D E z Ns lengths
      words familyOcc signedOcc choice := by
  unfold PreparedCutProductConstraints
  classical
  intro mask hFinalBound outsideOriginalLeft outsideOriginalRight hOriginalWord i j hi hj hij
    hEligibleI hEligibleJ hNoInterior hIChoice hJChoice hJAfterL hIBeforeR hOriginalBrackets G
    capLeft retained capRight lostLeft lostRight hCapLeft hCapRight hRetainedPosition
    hRetainedInside retainedSourceHead retainedSourceTail retainedOutputHead
    retainedOutputTail hCoherentSource hCoherentGap hCoherentOutput hCoherentLeftOutput
    hNotWhollyLeft hNotWhollyRight localPre phaseRoot phaseBlock phasePre phaseCount goodU
    goodV longMarker endRoot leftLoss rightLoss hCoherentRightOutput hLeftPartialCase
    hRightPartialCase
  by_cases hOnlyLeft : retainedSourceHead.length < L.toWord.length ∧
      retainedSourceHead.length + retained.length ≤ L.toWord.length + Q.toWord.length
  · exact hLeftPartialCase hOnlyLeft
  · by_cases hOnlyRight : retainedSourceTail.length < R.toWord.length ∧
        retained.length + retainedSourceTail.length ≤ Q.toWord.length + R.toWord.length
    · exact hRightPartialCase hOnlyRight
    · have hSourceLengths := congrArg List.length (hCoherentSource.symm.trans hprepared.word)
      simp only [List.length_append] at hSourceLengths
      rcases hRetainedPosition with hStartsAfter | hEndsBefore |
          ⟨leftTail, rightHead, hLeft, hRight, hRetained, hFullOldWord, hFullCutUnique⟩
      · have hStartInside : L.toWord.length ≤ retainedSourceHead.length := by
          simpa only [retainedSourceHead, List.length_append] using hStartsAfter
        by_cases hTailBefore : retainedSourceTail.length < R.toWord.length
        · exact hRightPartialCase ⟨hTailBefore, by omega⟩
        · apply False.elim
          apply hRetainedInside
          exact isInfix_of_literal_interval_containment C.toWord
            retainedSourceHead retained retainedSourceTail L.toWord Q.toWord R.toWord
            hCoherentSource hprepared.word hStartInside (by omega)
      · have hEndInside : retainedSourceHead.length + retained.length ≤
            L.toWord.length + Q.toWord.length := by
          simpa only [retainedSourceHead, ← hQ, List.length_append] using hEndsBefore
        by_cases hHeadBefore : retainedSourceHead.length < L.toWord.length
        · exact hLeftPartialCase ⟨hHeadBefore, hEndInside⟩
        · apply False.elim
          apply hRetainedInside
          exact isInfix_of_literal_interval_containment C.toWord
            retainedSourceHead retained retainedSourceTail L.toWord Q.toWord R.toWord
            hCoherentSource hprepared.word (by omega) hEndInside
      · have hFullSourceLeft : L.toWord = retainedSourceHead ++ leftTail := by
          simpa only [retainedSourceHead, List.append_assoc] using hLeft
        have hFullSourceRight : R.toWord = rightHead ++ retainedSourceTail := by
          simpa only [retainedSourceTail, List.append_assoc] using hRight
        have hFullRetained : retained = leftTail ++ Q.toWord ++ rightHead := by
          simpa only [hQ, List.append_assoc] using hRetained
        let fullNewLeft := retainedOutputHead ++ leftTail
        let fullNewRight := rightHead ++ retainedOutputTail
        have hFullWord : (words mask).toWord = fullNewLeft ++ Q.toWord ++ fullNewRight := by
          simpa only [fullNewLeft, fullNewRight, hFullRetained, List.append_assoc] using
              hCoherentOutput
        have hFullLeftOnly : (words (mask.filter (fun k => k ≤ i))).toWord =
            fullNewLeft ++ Q.toWord ++ R.toWord := by
          simpa only [fullNewLeft, hFullRetained, hFullSourceRight, List.append_assoc] using
              hCoherentLeftOutput
        have hFullRightOnly : (words (mask.filter (fun k => j ≤ k))).toWord =
            L.toWord ++ Q.toWord ++ fullNewRight := by
          simpa only [fullNewRight, hFullRetained, hFullSourceLeft, List.append_assoc] using
              hCoherentRightOutput
        have hFullLeftAfterCut : Q.toWord ++ rightHead ≠ [] := by
          intro hEmpty
          have hEmptyLength := congrArg List.length hEmpty
          have hCutLength := congrArg List.length hFullSourceLeft
          have hRetainedLength := congrArg List.length hFullRetained
          simp only [List.length_append,
            List.length_nil] at hEmptyLength hCutLength hRetainedLength
          exact hNotWhollyLeft (by omega)
        have hFullRightAfterCut : leftTail ++ Q.toWord ≠ [] := by
          intro hEmpty
          have hEmptyLength := congrArg List.length hEmpty
          have hCutLength := congrArg List.length hFullSourceRight
          have hRetainedLength := congrArg List.length hFullRetained
          simp only [List.length_append,
            List.length_nil] at hEmptyLength hCutLength hRetainedLength
          exact hNotWhollyRight (by omega)
        exact False.elim (rank_full_retained_middle_product_power_impossible (hRun := hRun)
          hm hn hbound hr hprev A B L Q R (U.toWord ++ X.toWord) (X⁻¹.toWord ++ V.toWord)
          hA hB (by simpa only [List.append_assoc] using hprepared.word)
          (by simpa only [List.append_assoc] using hprepared.left)
          (by simpa only [List.append_assoc] using hprepared.right)
          hSourceSmall mask i j hi hj hij hIChoice hJChoice hNoInterior hEligibleI hEligibleJ
              hFinalBound
          lostLeft capLeft lostRight capRight leftTail rightHead hLeft hRight
          (by simpa only [hFullRetained, List.append_assoc] using hCoherentGap)
          (by simpa only [fullNewLeft, retainedOutputHead, List.append_assoc] using
              hFullLeftOnly)
          (by simpa only [fullNewRight, retainedOutputTail, List.append_assoc] using
              hFullRightOnly)
          hFullLeftAfterCut hFullRightAfterCut hCapLeft hCapRight hJAfterL
          (by simpa only [hQ] using hIBeforeR)
          a ha hcyclic hnot N hN outsideOriginalLeft outsideOriginalRight
          hOriginalWord hinterior hOriginalBrackets p₀ q₀ X U V hprepared c hrel
          ((isCyclicPowerSubword_iff c a).mp hmarker))

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p hA hprepared a ha hnot N
    hcyclic hN in
private theorem compare_the_left_partial_corridors
    (originalPre : List (Fin m × Bool)) (_ : List (Fin m × Bool)) (_ : FreeGroup (Fin m))
    (_ : List (Fin m × Bool))
    (_ : FreeGroup (Fin m)) (_ : FreeGroup (Fin m)) (_ : List (Fin m × Bool)) (Ns : ℕ)
    (lengths : Fin Ns → ℕ)
    (cores : Fin Ns → List (Fin m × Bool)) (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice) :
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : ∀ k ∈ mask, k ≤ i ∨ j ≤ k),
    ∀ (_ : choice (↑i : ℕ) = true),
    ∀ (_ : L.toWord.length < (familyOcc ∅ j).1.length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    ∀ (_ : List (Fin m × Bool)),
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phaseH : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phasePost : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
    ∀ (_ : phaseBlock ~r a.toWord),
    ∀ (_ : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
      phasePost),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : ℕ),
    ∀ (_ : ℕ),
    ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
      a.toWord.length),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length),
    ∀ (leftTail : List (Fin m × Bool)),
    ∀ (F : List (Fin m × Bool)),
    let newCut : List (Fin m × Bool) := retainedOutputHead ++ leftTail
    ∀ (_ : newCut = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = newCut ++ (Q.toWord ++ R.toWord)),
    ∀ (_ : newCut <+: (words mask).toWord),
    ∀ (_ : L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail),
    ∀ (_ : (signedOcc mask j).1 = newCut ++ F ++ capRight),
    ∀ (_ : {k ∈ Finset.range phaseCount |
          newCut.length ≤ phasePre.length + k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              newCut.length + F.length}.card ≤
      3),
    ∀ (_ : {k ∈ Finset.range phaseCount |
          (newCut ++ F).length ≤ phasePre.length + k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              (newCut ++ F).length + capRight.length}.card ≤
      0),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length),
    ∀ (owner : Fin Ns),
    ∀ (_ : i ≤ owner),
    ∀ (_ : owner < j),
    ∀ (_ : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length ≤ L.toWord.length),
    ∀ (_ : ∀ (k : Fin Ns), (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤
      L.toWord.length → k ≤ owner),
    ∀ (_ : 78 * (signedRoots mask owner).toWord.length ≤ (signedOcc mask owner).2.1.length),
    ∀ (_ : (signedOcc mask owner).1.length ≤ phasePre.length),
    ∀ (_ : (signedOcc mask owner).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask owner).1 ++ (signedOcc mask owner).2.1 ++
      (signedOcc mask owner).2.2),
    ∀ (ownerCopies : ℕ),
    ∀ (_ : (signedOcc mask owner).2.1 <+: (List.replicate ownerCopies (signedRoots mask
      owner).toWord).flatten),
    ∀ (_ : (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length <
      outsideOriginalLeft.length + 2 * a.toWord.length),
    ∀ (_ : (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length ≤ (signedOcc
      mask j).1.length),
    ∀ (newGap : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask owner).1 ++ (signedOcc mask owner).2.1 ++ newGap = (signedOcc mask
      j).1),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask owner).1 ++ (signedOcc mask owner).2.1 ++
      newGap),
    ∀ (_ : (words mask).toWord =
      (signedOcc mask owner).1 ++ (signedOcc mask owner).2.1 ++ newGap ++ (signedOcc mask
      j).2.1 ++ (signedOcc mask j).2.2),
    ∀ (_ : N - 4 ≤
      {k ∈ Finset.range phaseCount |
          ((signedOcc mask owner).1 ++ (signedOcc mask owner).2.1).length ≤ phasePre.length +
      k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              ((signedOcc mask owner).1 ++ (signedOcc mask owner).2.1 ++
      newGap).length}.card),
    N < 15 := by
  classical
  intro mask hFinalBound outsideOriginalLeft i j hNoInterior hIChoice hJAfterL
    hOriginalBrackets G capLeft retained capRight lostLeft lostRight hCapLeft
    retainedOutputHead localPre phaseRoot phaseBlock phaseH phasePre phasePost phaseCount
    hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord goodU goodV longMarker endRoot leftLoss
    rightLoss hPhaseEnd hMarkerLength leftTail F newCut hNewCut hLeftAtCut hCutRetained
    hOriginalCut hNewJ hFCount hRightCapCount hMarkerLength owner hIOwner hOwnerJ hWhole
    hLastWhole hOwnerLong hFoldStart hOwnerOriginal hOwnerWord ownerCopies hOwnerPeriod
    hOwnerEnd hNewDisjoint newGap hNewGap hNewGapCut hNewWord hNewLower
  have hOwnerBudget : ((Finset.range phaseCount).filter (fun k =>
      (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length ≤
        phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate 15
          phaseRoot.toWord).flatten.length ≤
        newCut.length)).card ≤ 4 := by
    by_cases hSame : owner = i
    · subst owner
      exact rank_capped_post_owner_corridor_marker_count_le_four_of_changed_prefix
          (hRun := hRun)
        hm hn hbound hr hprev A hA L.toWord newCut (Q.toWord ++ R.toWord)
        (U.toWord ++ X.toWord) lostLeft capLeft leftTail
        (by simpa only [List.append_assoc] using hprepared.word)
        (by simpa only [List.append_assoc] using hprepared.left)
        mask i j hNoInterior hJAfterL hLastWhole hOriginalCut hNewCut hLeftAtCut
            hCutRetained
        hFinalBound hIChoice (outsideOriginalLeft.length + N * a.toWord.length)
            hOriginalBrackets.2
        a phaseRoot ha hcyclic hnot hPhaseRoot (hCapLeft phaseRoot hPhaseRoot)
        phaseBlock phaseH phasePre phasePost hPhaseRotation hPhaseBlock phaseCount
            hPhaseWord hPhaseEnd
    · have hStrict : i < owner := by omega
      have hBudget := rank_post_whole_prepared_owner_selected_marker_budget (hRun := hRun)
        hm hn hbound hr hprev A hA L.toWord newCut (Q.toWord ++ R.toWord)
        (U.toWord ++ X.toWord)
        (by simpa only [List.append_assoc] using hprepared.word)
        (by simpa only [List.append_assoc] using hprepared.left)
        mask i owner j hStrict hNoInterior hJAfterL hWhole hLastWhole hLeftAtCut
            hCutRetained
        hFinalBound hIChoice (outsideOriginalLeft.length + N * a.toWord.length)
            hOriginalBrackets.2
        a phaseRoot ha hcyclic hnot hPhaseRoot 15 (Or.inl rfl)
        phaseBlock phaseH phasePre phasePost hPhaseRotation hPhaseBlock phaseCount
            hPhaseWord hPhaseEnd
      simpa using hBudget
  have hParts := periodic_marker_count_three_parts_le phaseCount phasePre.length
      phaseBlock.length
    (List.replicate 15 phaseRoot.toWord).flatten.length
    ((signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length)
    newCut.length (newCut ++ F).length (signedOcc mask j).1.length hMarkerLength
  have hNewGapLength : (signedOcc mask j).1.length =
      (signedOcc mask owner).1.length + ((signedOcc mask owner).2.1.length +
          newGap.length) := by
    simpa only [List.length_append, Nat.add_assoc] using congrArg List.length hNewGapCut
  simp only [List.length_append, Nat.add_assoc] at hNewLower
  rw [← hNewGapLength] at hNewLower
  rw [hNewJ] at hParts hNewLower
  simp only [List.length_append,
    Nat.add_assoc] at hNewLower hParts hFCount hRightCapCount hOwnerBudget
  omega

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool)) (D : FreeGroup (Fin m))
    (E : FreeGroup (Fin m))
    (z : List (Fin m × Bool)) (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev RightPartialPhaseConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : rotated.toWord.length = a.toWord.length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (signedOcc
      mask i).2.2),
    ∀ (I : ℕ),
    ∀ (_ : (signedOcc mask i).2.1 <+: (List.replicate I (signedRoots mask i).toWord).flatten),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
      a.toWord).flatten ++
        outsideOriginalRight),
    ∀ (_ : (signedOcc mask i).1.length + (signedOcc mask i).2.1.length <
      outsideOriginalLeft.length + 2 * a.toWord.length),
    ∀ (G : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ G),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      retained ++ capRight),
    ∀ (localPre : List (Fin m × Bool)),
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phaseH : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phasePost : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
    ∀ (_ : phaseBlock ~r a.toWord),
    ∀ (_ : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
      phasePost),
    ∀ (_ : phaseCount = N - 1),
    ∀ (goodU : List (Fin m × Bool)),
    ∀ (goodV : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (leftLoss : ℕ),
    ∀ (rightLoss : ℕ),
    ∀ (_ : N + leftLoss + rightLoss ≤ phaseCount + 4),
    ∀ (_ : ((signedOcc mask i).1 ++ localPre).length = outsideOriginalLeft.length),
    ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
    ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
      a.toWord.length),
    ∀ (_ : N - 4 ≤
      {k ∈ Finset.range phaseCount |
          ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
      phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length}.card),
    ∀ (_ : phaseBlock.length = a.toWord.length),
    ∀ (_ : (outsideOriginalLeft ++ goodU ++ (List.replicate phaseCount phaseBlock).flatten ++
      goodV).length =
      outsideOriginalLeft.length + N * a.toWord.length),
    ∀ (_ : ∀ (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool)),
      (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight →
        cutLeft.length ≤ outsideOriginalLeft.length →
          outsideOriginalLeft.length + N * a.toWord.length ≤ (cutLeft ++ bodyLeft ++ central
      ++ bodyRight).length →
            (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J
      b.toWord).flatten) →
              (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J
      b.toWord).flatten) →
                N - 4 ≤
                  {k ∈ Finset.range phaseCount |
                      (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
                        phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
                          (cutLeft ++ bodyLeft ++ central).length}.card),
    ∀ (_ : (List.replicate N a.toWord).flatten = goodU ++ (List.replicate phaseCount
      phaseBlock).flatten ++ goodV),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length),
    ∀ (_ : retainedSourceHead.length < L.toWord.length ∧
        retainedSourceHead.length + retained.length ≤ L.toWord.length + Q.toWord.length →
      N < 15),
    ∀ (_ : ∀ owner ≤ j,
      (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ R.toWord.length →
        (∀ (k : Fin Ns), (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤
      R.toWord.length → owner ≤ k) →
          ∀ (rightHead F : List (Fin m × Bool)),
            R.toWord = rightHead ++ retainedSourceTail →
              retained = F ++ rightHead →
                ∀ (period markRoot : FreeGroup (Fin m)),
                  IsPrimitive period →
                    IsCyclicallyCanonical n r period →
                      period ^ n ∉ ⋃ q, ⋃ (_ : q ≤ r + 1), relators n q →
                        markRoot ^ n ∈ relators n (r + 1) →
                          ∀ (d : ℕ),
                            d = 15 ∨ d = 30 →
                              ∀ (block gap pre post : List (Fin m × Bool)),
                                block ~r period.toWord →
                                  block = (List.replicate d markRoot.toWord).flatten ++ gap →
                                    ∀ (M : ℕ),
                                      1 ≤ M →
                                        (words mask).toWord = pre ++ (List.replicate M
      block).flatten ++ post →
                                          outsideOriginalLeft.length ≤ pre.length →
                                            (if d = 15 then 4 else 3) + 2 ≤
                                                {k ∈ Finset.range M |
                                                    (signedOcc mask i).1.length + (signedOcc
      mask i).2.1.length ≤
                                                        pre.length + k * block.length ∧
                                                      pre.length + k * block.length +
                                                          (List.replicate d
      markRoot.toWord).flatten.length ≤
                                                        (signedOcc mask owner).1.length}.card
      →
                                              {k ∈ Finset.range M |
                                                    (words mask).toWord.length - (rightHead ++
      retainedOutputTail).length ≤
                                                        pre.length + k * block.length ∧
                                                      pre.length + k * block.length +
                                                          (List.replicate d
      markRoot.toWord).flatten.length ≤
                                                        (signedOcc mask owner).1.length}.card
      ≤
                                                if d = 15 then 4 else 3),
    ∀ (_ : ∀ (rightHead F : List (Fin m × Bool)),
      R.toWord = rightHead ++ retainedSourceTail →
        retained = F ++ rightHead →
          F ≠ [] →
            ∀ (markRootR : FreeGroup (Fin m)),
              markRootR ^ n ∈ relators n (r + 1) →
                ∀ (dR : ℕ),
                  dR = 15 ∨ dR = 30 →
                    ∀ (blockR gapR preR postR cropBeforeR cropAfterR : List (Fin m × Bool)),
                      blockR ~r a.toWord →
                        blockR = (List.replicate dR markRootR.toWord).flatten ++ gapR →
                          ∀ (countR : ℕ),
                            countR = N - 1 →
                              (words mask).toWord = preR ++ (List.replicate countR
      blockR).flatten ++ postR →
                                outsideOriginalLeft.length ≤ preR.length →
                                  preR.length + countR * blockR.length ≤
      outsideOriginalLeft.length + N * a.toWord.length →
                                    (List.replicate N a.toWord).flatten =
                                        cropBeforeR ++ (List.replicate countR blockR).flatten
      ++ cropAfterR →
                                      (List.replicate 2 blockR).flatten ++ (List.replicate dR
      markRootR.toWord).flatten <:+:
                                          rightHead ++ capRight →
                                        ∃ owner,
                                          i < owner ∧
                                            owner ≤ j ∧
                                              (familyOcc ∅ owner).2.1.length + (familyOcc ∅
      owner).2.2.length ≤
                                                  R.toWord.length ∧
                                                (∀ (k : Fin Ns),
                                                    (familyOcc ∅ k).2.1.length + (familyOcc ∅
      k).2.2.length ≤
                                                        R.toWord.length →
                                                      owner ≤ k) ∧
                                                  78 * (signedRoots mask owner).toWord.length
      ≤
                                                      (signedOcc mask owner).2.1.length ∧
                                                    outsideOriginalLeft.length + N *
      a.toWord.length ≤
                                                      (signedOcc mask owner).1.length +
      (signedOcc mask owner).2.1.length),
    ∀ (rightHead : List (Fin m × Bool)),
    ∀ (_ : R.toWord = rightHead ++ retainedSourceTail),
    ∀ (F : List (Fin m × Bool)),
    ∀ (_ : retained = F ++ rightHead),
    ∀ (_ : F ≠ []),
    ∀ (_ : F <:+ Q.toWord),
    ∀ (_ : (words mask).toWord = retainedOutputHead ++ F ++ (rightHead ++
      retainedOutputTail)),
    N < 15

end

include m n hm hn hbound r hr triangles C L Q R p q a ha hnot N hcyclic hN in
private theorem bound_the_right_partial_phase
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool)) (D : FreeGroup (Fin m))
    (E : FreeGroup (Fin m))
    (z : List (Fin m × Bool)) (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice) :
    RightPartialPhaseConstraints m n r L Q R p q a N originalPre originalPost rotated Ns words
      familyOcc signedOcc signedRoots choice := by
  unfold RightPartialPhaseConstraints
  classical
  intro mask outsideOriginalLeft outsideOriginalRight i j hPeriodLength hOriginalBrackets
    hWordI I hPeriodI hLastTwo hActualIEnd G hGap capLeft retained capRight lostLeft lostRight
    hCapLeft retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail
    hCoherentGap localPre phaseRoot phaseBlock phaseH phasePre phasePost phaseCount hPhaseRoot
    hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount goodU goodV longMarker endRoot leftLoss
    rightLoss hPhaseBudget hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower
    hPhaseBlockLength hCropEnd hFixedPhaseLower hOriginalPhaseCrop hMarkerLength
    hLeftPartialCase hRightMarkerBudget hRightFoldedOwner rightHead hCut F hRetained
    hFNonempty hFSuffix hFinalAtCut
  let newCut : List (Fin m × Bool) := retainedOutputHead ++ F
  have hFinalAtNewCut : (words mask).toWord = newCut ++ (rightHead ++ retainedOutputTail)
      := by
    simpa only [newCut, List.append_assoc] using hFinalAtCut
  have hNewJ : (signedOcc mask j).1 = newCut ++ rightHead ++ capRight := by
    simpa only [newCut, retainedOutputHead, hRetained, List.append_assoc] using hCoherentGap
  have hInitialLower : N - 4 ≤ ((Finset.range phaseCount).filter (fun k =>
      (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤
        phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate 15
          phaseRoot.toWord).flatten.length ≤
        (signedOcc mask j).1.length)).card := by
    simpa only [hGap, List.length_append, Nat.add_assoc] using hInitialMarkerLower
  obtain ⟨D', z', E', hFParts, hD', hz', hE'⟩ :=
    exists_infix_three_parts F D.toWord z E.toWord (by simpa only [hQ] using hFSuffix.isInfix)
  have hFMiddle : RankFreePeriodicMiddleHypotheses m n (r + 1) F D' z' E' := by
    refine ⟨hFParts, (fun d hd hSub => hD d hd (hSub.trans hD')),
      (fun d hd hSub => hE d hd (hSub.trans hE')), ?_⟩
    rcases hz with hZero | ⟨d, K, hd, hPeriod⟩
    · exact Or.inl (List.length_eq_zero_iff.mp (by
        have hLength := hz'.length_le
        simp only [hZero, List.length_nil] at hLength
        omega))
    · exact Or.inr ⟨d, K, hd, hz'.trans hPeriod.isInfix⟩
  have hFCount := periodic_marker_count_le_three_in_free_periodic_middle
    m n hm hn hbound (r + 1) (by omega) hCore a phaseRoot ha hcyclic hnot hPhaseRoot
    phaseBlock phaseH (words mask).toWord phasePre phasePost retainedOutputHead F
    (rightHead ++ retainedOutputTail) D' z' E' hPhaseRotation hPhaseBlock phaseCount
    hPhaseWord hFinalAtCut hFMiddle
  have hLeftCapWord : (words mask).toWord =
      ((signedOcc mask i).1 ++ (signedOcc mask i).2.1) ++ capLeft ++
        (F ++ rightHead ++ retainedOutputTail) := by
    simpa only [retainedOutputHead, List.append_assoc] using hFinalAtCut
  have hLeftCapCount := periodic_marker_corridor_count_le_zero_of_free
    phaseBlock (List.replicate 15 phaseRoot.toWord).flatten phaseH (words mask).toWord
    phasePre phasePost ((signedOcc mask i).1 ++ (signedOcc mask i).2.1) capLeft
    (F ++ rightHead ++ retainedOutputTail) hPhaseBlock phaseCount hPhaseWord hLeftCapWord
    (hCapLeft phaseRoot hPhaseRoot)
  have hMarkerLength : (List.replicate 15 phaseRoot.toWord).flatten.length ≤
      phaseBlock.length := by
    rw [hPhaseBlock, List.length_append]
    omega
  let rightSlots := (Finset.range phaseCount).filter (fun k =>
    newCut.length ≤ phasePre.length + k * phaseBlock.length ∧
    phasePre.length + k * phaseBlock.length + (List.replicate 15
        phaseRoot.toWord).flatten.length ≤
      (signedOcc mask j).1.length)
  by_cases hFew : rightSlots.card ≤ 2
  · have hParts := periodic_marker_count_three_parts_le phaseCount phasePre.length
      phaseBlock.length
      (List.replicate 15 phaseRoot.toWord).flatten.length
      ((signedOcc mask i).1.length + (signedOcc mask i).2.1.length)
      retainedOutputHead.length newCut.length (signedOcc mask j).1.length hMarkerLength
    dsimp only [rightSlots] at hFew
    simp only [newCut, retainedOutputHead, List.length_append, Nat.add_assoc]
      at hFCount hLeftCapCount hParts hInitialLower hFew
    omega
  · have hCorridorWord : (words mask).toWord = newCut ++ (rightHead ++ capRight) ++
        ((signedOcc mask j).2.1 ++ (signedOcc mask j).2.2) := by
      simpa only [retainedOutputTail, List.append_assoc] using hFinalAtNewCut
    have hSpan : (List.replicate 2 phaseBlock).flatten ++
        (List.replicate 15 phaseRoot.toWord).flatten <:+: rightHead ++ capRight := by
      by_contra hNoSpan
      have hCount := periodic_marker_count_le_of_forbidden_span phaseBlock
        (List.replicate 15 phaseRoot.toWord).flatten phaseH (words mask).toWord phasePre
            phasePost
        newCut (rightHead ++ capRight) ((signedOcc mask j).2.1 ++ (signedOcc mask j).2.2)
        hPhaseBlock phaseCount 2 hPhaseWord hCorridorWord hNoSpan
      apply hFew
      simpa only [rightSlots, hNewJ, List.length_append, Nat.add_assoc] using hCount
    obtain ⟨owner, hIOwner, hOwnerJ, hWhole, hFirstWhole, hOwnerLong, hOwnerEnd⟩ :=
      hRightFoldedOwner rightHead F hCut hRetained hFNonempty
        phaseRoot hPhaseRoot 15 (Or.inl rfl) phaseBlock phaseH phasePre phasePost goodU goodV
        hPhaseRotation hPhaseBlock phaseCount hPhaseCount hPhaseWord hPhaseStart hPhaseEnd
        hOriginalPhaseCrop hSpan
    have hOwnerWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side mask owner).maximal).2.1
    obtain ⟨ownerCopies, hOwnerPeriod⟩ := (hRun.signed.side mask owner).fractional
    have hOwnerStart := rank_fractional_occurrence_starts_after_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots mask owner) ha hcyclic hnot
      (hRun.signed.side mask owner).relator 2 ownerCopies (words mask)
      (outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten)
      (List.replicate 2 a.toWord).flatten outsideOriginalRight
      (signedOcc mask owner).1 (signedOcc mask owner).2.1 (signedOcc mask owner).2.2
      hLastTwo hOwnerWord (List.infix_refl _) (by rw
          [PowerRemainder.length_flatten_replicate])
      hOwnerPeriod (by
        simp only [List.length_append, PowerRemainder.length_flatten_replicate]
        have hSplit : N * a.toWord.length = (N - 2) * a.toWord.length + 2 *
            a.toWord.length := by
          rw [← Nat.add_mul, show N - 2 + 2 = N by omega]
        omega)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hOwnerStart
    have hDisjoint : (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤
        (signedOcc mask owner).1.length := by
      have hMultiply := Nat.mul_le_mul_right a.toWord.length (show 2 ≤ N - 2 by omega)
      omega
    obtain ⟨newGap, hNewGap⟩ := List.prefix_of_prefix_length_le
      (show (signedOcc mask i).1 ++ (signedOcc mask i).2.1 <+: (words mask).toWord from
        ⟨(signedOcc mask i).2.2, hWordI.symm⟩)
      (show (signedOcc mask owner).1 <+: (words mask).toWord from
        ⟨(signedOcc mask owner).2.1 ++ (signedOcc mask owner).2.2,
          by simpa only [List.append_assoc] using hOwnerWord.symm⟩)
      (by simpa only [List.length_append] using hDisjoint)
    exact compare_the_right_partial_corridors
      m n r C L Q R p a ha hnot N hcyclic hN originalPre originalPost rotated cropLeft
      D E z Ns lengths cores coreRoots words familyOcc familyRoots familyLeft
      familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
      choice hRun i j hOriginalBrackets I hPeriodI G capLeft retained capRight lostLeft
      lostRight localPre phaseRoot phaseBlock phaseH phasePre phasePost phaseCount
      hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount goodU goodV
      longMarker endRoot leftLoss rightLoss hPhaseBudget hPhaseStart hFixedPhaseLower
      hMarkerLength hLeftPartialCase hRightMarkerBudget rightHead hCut F hRetained
      hFinalAtNewCut hFCount hLeftCapCount hMarkerLength owner hOwnerJ hWhole
      hFirstWhole hOwnerEnd hOwnerWord ownerCopies hOwnerPeriod newGap hNewGap

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool)) (D : FreeGroup (Fin m))
    (E : FreeGroup (Fin m))
    (z : List (Fin m × Bool)) (Ns : ℕ) (lengths : Fin Ns → ℕ)
    (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m)) (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev LeftPartialPhaseConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (_ : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N a.toWord).flatten ++
      outsideOriginalRight),
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : i ∈ mask),
    ∀ (_ : 78 * lengths i ≤ (signedOcc mask i).2.1.length),
    ∀ (_ : 78 * lengths j ≤ (signedOcc mask j).2.1.length),
    ∀ (_ : ∀ k ∈ mask, k ≤ i ∨ j ≤ k),
    ∀ (_ : choice (↑i : ℕ) = true),
    ∀ (_ : L.toWord.length < (familyOcc ∅ j).1.length),
    ∀ (_ : rotated.toWord.length = a.toWord.length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask j).1 ++ (signedOcc mask j).2.1 ++ (signedOcc
      mask j).2.2),
    ∀ (J : ℕ),
    ∀ (_ : (signedOcc mask j).2.1 <+: (List.replicate J (signedRoots mask j).toWord).flatten),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate 2 a.toWord).flatten ++
        ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)),
    ∀ (_ : outsideOriginalLeft.length + (N - 2) * a.toWord.length < (signedOcc mask
      j).1.length),
    ∀ (G : List (Fin m × Bool)),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
    ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
      retainedSourceTail),
    ∀ (localPre : List (Fin m × Bool)),
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phaseH : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phasePost : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
    ∀ (_ : phaseBlock ~r a.toWord),
    ∀ (_ : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
      phasePost),
    ∀ (_ : phaseCount = N - 1),
    ∀ (goodU : List (Fin m × Bool)),
    ∀ (goodV : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : a.toWord = goodU ++ goodV),
    ∀ (leftLoss : ℕ),
    ∀ (rightLoss : ℕ),
    ∀ (_ : N + leftLoss + rightLoss ≤ phaseCount + 4),
    ∀ (_ : ((signedOcc mask i).1 ++ localPre).length = outsideOriginalLeft.length),
    ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
    ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
      a.toWord.length),
    ∀ (_ : phasePre.length = (outsideOriginalLeft ++ goodU).length),
    ∀ (_ : phaseBlock.length = a.toWord.length),
    ∀ (_ : (outsideOriginalLeft ++ goodU ++ (List.replicate phaseCount phaseBlock).flatten ++
      goodV).length =
      outsideOriginalLeft.length + N * a.toWord.length),
    ∀ (_ : ∀ (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool)),
      (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight →
        cutLeft.length ≤ outsideOriginalLeft.length →
          outsideOriginalLeft.length + N * a.toWord.length ≤ (cutLeft ++ bodyLeft ++ central
      ++ bodyRight).length →
            (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J
      b.toWord).flatten) →
              (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J
      b.toWord).flatten) →
                N - 4 ≤
                  {k ∈ Finset.range phaseCount |
                      (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
                        phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
                          (cutLeft ++ bodyLeft ++ central).length}.card),
    let phasePeriod : FreeGroup (Fin m) := FreeGroup.mk phaseBlock
    ∀ (_ : phasePeriod.toWord = phaseBlock),
    ∀ (_ : IsPrimitive phasePeriod),
    ∀ (_ : IsCyclicallyCanonical n r phasePeriod),
    ∀ (_ : phasePeriod ^ n ∉ ⋃ k, ⋃ (_ : k ≤ r + 1), relators n k),
    ∀ (_ : ¬∃ L' u R',
        L' ≠ [] ∧
          R' ≠ [] ∧
            IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate phaseCount
      phasePeriod.toWord).flatten) L' u
                R' ∧
              ∃ d J,
                d ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J d.toWord).flatten ∧ 78 *
      d.toWord.length ≤ u.length),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount
      phasePeriod.toWord).flatten ++ phasePost),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length),
    ∀ (leftTail : List (Fin m × Bool)),
    ∀ (_ : L.toWord = retainedSourceHead ++ leftTail),
    ∀ (F : List (Fin m × Bool)),
    ∀ (_ : retained = leftTail ++ F),
    ∀ (_ : F ≠ []),
    let newCut : List (Fin m × Bool) := retainedOutputHead ++ leftTail
    ∀ (_ : newCut = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ leftTail),
    ∀ (_ : (words mask).toWord = newCut ++ F ++ retainedOutputTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = newCut ++ (Q.toWord ++ R.toWord)),
    ∀ (_ : newCut <+: (words mask).toWord),
    ∀ (_ : L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail),
    ∀ (_ : (signedOcc mask j).1 = newCut ++ F ++ capRight),
    ∀ (_ : (signedOcc mask j).1.length = (newCut ++ F ++ capRight).length),
    ∀ (_ : (signedOcc mask j).1.length = ((signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++
      G).length),
    ∀ (_ : N - 4 ≤
      {k ∈ Finset.range phaseCount |
          (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤ phasePre.length + k *
      phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              (signedOcc mask j).1.length}.card),
    ∀ (_ : {k ∈ Finset.range phaseCount |
          newCut.length ≤ phasePre.length + k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              newCut.length + F.length}.card ≤
      3),
    ∀ (_ : {k ∈ Finset.range phaseCount |
          (newCut ++ F).length ≤ phasePre.length + k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              (newCut ++ F).length + capRight.length}.card ≤
      0),
    N < 15

end

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hprepared a ha hnot
    N hcyclic hN hinterior in
private theorem bound_the_left_partial_phase
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool)) (D : FreeGroup (Fin m))
    (E : FreeGroup (Fin m))
    (z : List (Fin m × Bool)) (Ns : ℕ) (lengths : Fin Ns → ℕ)
    (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m)) (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice) :
    LeftPartialPhaseConstraints m n r C L Q R p q a N originalPre originalPost rotated Ns lengths
      words familyOcc signedOcc signedRoots choice := by
  unfold LeftPartialPhaseConstraints
  classical
  intro mask hFinalBound outsideOriginalLeft outsideOriginalRight hOriginalWord i j hi
    hEligibleI hEligibleJ hNoInterior hIChoice hJAfterL hPeriodLength hOriginalBrackets hWordJ
    J hPeriodJ hFirstTwo hActualJStart G capLeft retained capRight lostLeft lostRight hCapLeft
    retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail
    hCoherentSource hCoherentOutput hCoherentLeftOutput localPre phaseRoot phaseBlock phaseH
    phasePre phasePost phaseCount hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount
    goodU goodV longMarker endRoot hGoodUV leftLoss rightLoss hPhaseBudget hLocalPreLength
    hPhaseStart hPhaseEnd hPhasePrefixLength hPhaseBlockLength hCropEnd hFixedPhaseLower
    phasePeriod hPhasePeriodWord hPhasePeriodPrimitive hPhasePeriodCanonical
    hPhasePeriodAbsent hPhaseSmall hPhaseFoldWord hMarkerLength leftTail hCut F hRetained
    hAfterCut newCut hNewCut hFinalAtCut hLeftAtCut hCutRetained hOriginalCut hNewJ
    hNewJLength hGapLength hInitialLower hFCount hRightCapCount
  have hMarkerLength : (List.replicate 15 phaseRoot.toWord).flatten.length ≤
      phaseBlock.length := by
    rw [hPhaseBlock, List.length_append]
    omega
  let leftSlots := (Finset.range phaseCount).filter (fun k =>
    (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤
      phasePre.length + k * phaseBlock.length ∧
    phasePre.length + k * phaseBlock.length + (List.replicate 15
        phaseRoot.toWord).flatten.length ≤
      newCut.length)
  by_cases hFew : leftSlots.card ≤ 2
  · have hParts := periodic_marker_count_three_parts_le phaseCount phasePre.length
      phaseBlock.length
      (List.replicate 15 phaseRoot.toWord).flatten.length
      ((signedOcc mask i).1.length + (signedOcc mask i).2.1.length)
      newCut.length (newCut ++ F).length (signedOcc mask j).1.length hMarkerLength
    dsimp only [leftSlots] at hFew
    rw [hNewJ] at hParts hInitialLower
    simp only [List.length_append,
      Nat.add_assoc] at hFCount hRightCapCount hParts hInitialLower hFew
    omega
  · have hCorridorWord : (words mask).toWord =
        ((signedOcc mask i).1 ++ (signedOcc mask i).2.1) ++ (capLeft ++ leftTail) ++
          (F ++ retainedOutputTail) := by
      simpa only [hNewCut, List.append_assoc] using hFinalAtCut
    have hSpan : (List.replicate 2 phaseBlock).flatten ++
        (List.replicate 15 phaseRoot.toWord).flatten <:+: capLeft ++ leftTail := by
      by_contra hNoSpan
      have hCount := periodic_marker_count_le_of_forbidden_span phaseBlock
        (List.replicate 15 phaseRoot.toWord).flatten phaseH (words mask).toWord phasePre
            phasePost
        ((signedOcc mask i).1 ++ (signedOcc mask i).2.1) (capLeft ++ leftTail)
        (F ++ retainedOutputTail) hPhaseBlock phaseCount 2 hPhaseWord hCorridorWord hNoSpan
      apply hFew
      simpa only [leftSlots, hNewCut, List.length_append, Nat.add_assoc] using hCount
    have hThree : (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH ++
        (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH ++
        (List.replicate 15 phaseRoot.toWord).flatten <:+: capLeft ++ leftTail := by
      simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil,
        List.append_nil, hPhaseBlock, List.append_assoc] using hSpan
    have hFoldCount : 9 ≤ phaseCount := by rw [hPhaseCount]; omega
    have hOrigin : (signedOcc mask i).1.length ≤ phasePre.length :=
      hOriginalBrackets.1.trans hPhaseStart
    obtain ⟨owner, hIOwner, hOwnerJ, hWhole, hLastWhole, hOwnerLong, hFoldStart⟩ :=
      exists_rank_left_prepared_last_whole_owner_with_eligible_folded_start (hRun := hRun)
        hm hn hbound hr hprev A hA mask i j hi hIChoice hNoInterior
        (by simpa only [(hRun.signed.side mask i).period_length] using hEligibleI)
        hFinalBound retainedSourceHead retainedOutputHead retained retainedSourceTail
            retainedOutputTail
        L.toWord (U.toWord ++ X.toWord) lostLeft capLeft leftTail F
        hCoherentSource hCoherentLeftOutput hCoherentOutput rfl rfl hCut hRetained hAfterCut
        (by simpa only [List.append_assoc] using hprepared.left) hJAfterL
        phasePeriod phaseRoot hPhasePeriodPrimitive hPhasePeriodCanonical hPhasePeriodAbsent
            hPhaseRoot
        phaseH phasePre phasePost (by simpa only [hPhasePeriodWord] using hPhaseBlock)
        (hCapLeft phaseRoot hPhaseRoot) hThree phaseCount hFoldCount hPhaseFoldWord
            hPhaseSmall hOrigin
    have hGoodULength : goodU.length ≤ a.toWord.length := by
      have hLength := congrArg List.length hGoodUV
      simp only [List.length_append] at hLength
      omega
    have hOwnerOriginal := actual_crop_pair_brackets_the_original_foreign_power (hRun := hRun)
      hm hn hbound hr hprev mask a ha hcyclic hnot N (by omega)
      outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior owner j hOwnerLong
      (by simpa only [(hRun.signed.side mask j).period_length] using hEligibleJ)
      (by simp only [List.length_append] at hPhasePrefixLength; omega)
      (by have hMul := Nat.mul_le_mul_right a.toWord.length (show 3 ≤ N by omega); omega)
    have hOwnerWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side mask owner).maximal).2.1
    obtain ⟨ownerCopies, hOwnerPeriod⟩ := (hRun.signed.side mask owner).fractional
    have hOwnerEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots mask owner) ha hcyclic hnot
      (hRun.signed.side mask owner).relator 2 ownerCopies (words mask) outsideOriginalLeft
      (List.replicate 2 a.toWord).flatten
      ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)
      (signedOcc mask owner).1 (signedOcc mask owner).2.1 (signedOcc mask owner).2.2
      hFirstTwo hOwnerWord (List.infix_refl _) (by rw
          [PowerRemainder.length_flatten_replicate])
      hOwnerPeriod hOwnerOriginal.1
    simp only [PowerRemainder.length_flatten_replicate] at hOwnerEnd
    have hNewDisjoint : (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length ≤
        (signedOcc mask j).1.length := by
      have hMul := Nat.mul_le_mul_right a.toWord.length (show 2 ≤ N - 2 by omega)
      omega
    obtain ⟨newGap, hNewGap⟩ := List.prefix_of_prefix_length_le
      (show (signedOcc mask owner).1 ++ (signedOcc mask owner).2.1 <+: (words mask).toWord
          from
        ⟨(signedOcc mask owner).2.2, hOwnerWord.symm⟩)
      (show (signedOcc mask j).1 <+: (words mask).toWord from
        ⟨(signedOcc mask j).2.1 ++ (signedOcc mask j).2.2,
          by simpa only [List.append_assoc] using hWordJ.symm⟩)
      (by simpa only [List.length_append] using hNewDisjoint)
    have hNewGapCut : (signedOcc mask j).1 =
        (signedOcc mask owner).1 ++ (signedOcc mask owner).2.1 ++ newGap := by
      simpa only [List.append_assoc] using hNewGap.symm
    have hNewWord : (words mask).toWord = (signedOcc mask owner).1 ++
        (signedOcc mask owner).2.1 ++ newGap ++ (signedOcc mask j).2.1 ++ (signedOcc mask
            j).2.2 := by
      simpa only [hNewGapCut, List.append_assoc] using hWordJ
    have hNewLower := hFixedPhaseLower
      (signedOcc mask owner).1 (signedOcc mask owner).2.1 newGap
      (signedOcc mask j).2.1 (signedOcc mask j).2.2 hNewWord hOwnerOriginal.1
      (by simpa only [hNewGapCut, List.length_append, Nat.add_assoc] using
          hOriginalBrackets.2)
      ⟨signedRoots mask owner, ownerCopies, (hRun.signed.side mask owner).relator,
          hOwnerPeriod⟩
      ⟨signedRoots mask j, J, (hRun.signed.side mask j).relator, hPeriodJ⟩
    exact compare_the_left_partial_corridors
      m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p hA hprepared a ha hnot
      N hcyclic hN originalPre originalPost rotated cropLeft D
      E z Ns lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores
      sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice hRun
      hFinalBound i j hNoInterior hIChoice hJAfterL hOriginalBrackets G capLeft retained
      capRight lostLeft lostRight hCapLeft localPre phaseRoot phaseBlock phaseH phasePre
      phasePost phaseCount hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord goodU goodV
      longMarker endRoot leftLoss rightLoss hPhaseEnd hMarkerLength leftTail F hNewCut
      hLeftAtCut hCutRetained hOriginalCut hNewJ hFCount hRightCapCount hMarkerLength
      owner hIOwner hOwnerJ hWhole hLastWhole hOwnerLong hFoldStart hOwnerOriginal
      hOwnerWord ownerCopies hOwnerPeriod hOwnerEnd hNewDisjoint newGap hNewGap
      hNewGapCut hNewWord hNewLower

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev ReflectedOwnerProductConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (_ : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N a.toWord).flatten ++
      outsideOriginalRight),
    let outsideLeft : List (Fin m × Bool) := outsideOriginalLeft ++ cropLeft
    let outsideRight : List (Fin m × Bool) := (List.replicate (N - 15) rotated.toWord).flatten
      ++ cropRight ++ outsideOriginalRight
    ∀ (_ : (words mask).toWord = outsideLeft ++ (List.replicate 14 rotated.toWord).flatten ++
      outsideRight),
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : i ∈ mask),
    ∀ (_ : j ∈ mask),
    ∀ (_ : i < j),
    ∀ (_ : 78 * lengths i ≤ (signedOcc mask i).2.1.length),
    ∀ (_ : 78 * lengths j ≤ (signedOcc mask j).2.1.length),
    ∀ (_ : ∀ k ∈ mask, k ≤ i ∨ j ≤ k),
    ∀ (_ : choice (↑i : ℕ) = true),
    ∀ (_ : choice (↑j : ℕ) = true),
    ∀ (_ : L.toWord.length < (familyOcc ∅ j).1.length),
    ∀ (_ : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + (D.toWord
      ++ z ++ E.toWord).length),
    ∀ (_ : rotated.toWord.length = a.toWord.length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (signedOcc
      mask i).2.2),
    ∀ (I : ℕ),
    ∀ (_ : (signedOcc mask i).2.1 <+: (List.replicate I (signedRoots mask i).toWord).flatten),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
      a.toWord).flatten ++
        outsideOriginalRight),
    ∀ (_ : (signedOcc mask i).1.length + (signedOcc mask i).2.1.length <
      outsideOriginalLeft.length + 2 * a.toWord.length),
    ∀ (G : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ G),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capRight),
    ∀ (_ : L.toWord.length ≤ ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length ∨
      ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length + retained.length ≤
          L.toWord.length + (D.toWord ++ z ++ E.toWord).length ∨
        ∃ leftTail rightHead,
          L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail ∧
            R.toWord = rightHead ++ lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 ∧
              retained = leftTail ++ D.toWord ++ z ++ E.toWord ++ rightHead ∧
                (words mask).toWord =
                    (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (capLeft ++ leftTail) ++
      D.toWord ++ z ++ E.toWord ++
                          (rightHead ++ capRight) ++
                        (signedOcc mask j).2.1 ++
                      (signedOcc mask j).2.2 ∧
                  ∀ (newPrefix : List (Fin m × Bool)),
                    (words ({k ∈ mask | k ≤ i})).toWord = newPrefix ++ D.toWord ++ z ++
      E.toWord ++ R.toWord →
                      newPrefix = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      leftTail),
    ∀ (_ : ¬retained <:+: Q.toWord),
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      retained ++ capRight),
    ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
      retainedSourceTail),
    ∀ (_ : ¬retainedSourceHead.length + retained.length ≤ L.toWord.length),
    ∀ (_ : ¬retained.length + retainedSourceTail.length ≤ R.toWord.length),
    ∀ (localPre : List (Fin m × Bool)),
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phaseH : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phasePost : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
    ∀ (_ : phaseBlock ~r a.toWord),
    ∀ (_ : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
      phasePost),
    ∀ (_ : phaseCount = N - 1),
    ∀ (goodU : List (Fin m × Bool)),
    ∀ (goodV : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (leftLoss : ℕ),
    ∀ (rightLoss : ℕ),
    ∀ (_ : N + leftLoss + rightLoss ≤ phaseCount + 4),
    ∀ (_ : ((signedOcc mask i).1 ++ localPre).length = outsideOriginalLeft.length),
    ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
    ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
      a.toWord.length),
    ∀ (_ : N - 4 ≤
      {k ∈ Finset.range phaseCount |
          ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
      phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length}.card),
    ∀ (_ : phaseBlock.length = a.toWord.length),
    ∀ (_ : (outsideOriginalLeft ++ goodU ++ (List.replicate phaseCount phaseBlock).flatten ++
      goodV).length =
      outsideOriginalLeft.length + N * a.toWord.length),
    ∀ (_ : ∀ (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool)),
      (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight →
        cutLeft.length ≤ outsideOriginalLeft.length →
          outsideOriginalLeft.length + N * a.toWord.length ≤ (cutLeft ++ bodyLeft ++ central
      ++ bodyRight).length →
            (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J
      b.toWord).flatten) →
              (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J
      b.toWord).flatten) →
                N - 4 ≤
                  {k ∈ Finset.range phaseCount |
                      (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
                        phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
                          (cutLeft ++ bodyLeft ++ central).length}.card),
    ∀ (_ : (List.replicate N a.toWord).flatten = goodU ++ (List.replicate phaseCount
      phaseBlock).flatten ++ goodV),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length),
    ∀ (_ : (words ({k ∈ mask | j ≤ k})).toWord = retainedSourceHead ++ retained ++
      retainedOutputTail),
    ∀ (_ : retainedSourceHead.length < L.toWord.length ∧
        retainedSourceHead.length + retained.length ≤ L.toWord.length + Q.toWord.length →
      N < 15),
    N < 15

end

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost hCore rotated cropLeft
    cropRight D E z hQ hD hE hz hSource hSourceSmall Ns lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    choice hRun in
private theorem bound_the_reflected_owner :
    ReflectedOwnerProductConstraints m n r C L Q R p q a N originalPre originalPost rotated
      cropLeft cropRight D E z Ns lengths words familyOcc signedOcc signedRoots choice := by
  unfold ReflectedOwnerProductConstraints
  classical
  intro mask hFinalBound outsideOriginalLeft outsideOriginalRight hOriginalWord outsideLeft
    outsideRight hWord i j hi hj hij hEligibleI hEligibleJ hNoInterior hIChoice hJChoice
    hJAfterL hIBeforeR hPeriodLength hOriginalBrackets hWordI I hPeriodI hLastTwo hActualIEnd
    G hGap capLeft retained capRight lostLeft lostRight hCapLeft hCapRight hRetainedPosition
    hRetainedInside retainedSourceHead retainedSourceTail retainedOutputHead
    retainedOutputTail hCoherentSource hCoherentGap hCoherentOutput hCoherentLeftOutput
    hNotWhollyLeft hNotWhollyRight localPre phaseRoot phaseBlock phaseH phasePre phasePost
    phaseCount hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount goodU goodV
    longMarker endRoot leftLoss rightLoss hPhaseBudget hLocalPreLength hPhaseStart hPhaseEnd
    hInitialMarkerLower hPhaseBlockLength hCropEnd hFixedPhaseLower hOriginalPhaseCrop
    hMarkerLength hCoherentRightOutput hLeftPartialCase
  have hChoiceRight : (if j.rev.val < Ns then choice (Ns - (j.rev.val + 1)) else false) =
      true := by
    simpa only [ite_eq_left j.rev.isLt, ← Fin.val_rev, Fin.rev_rev] using hJChoice
  have hSourceWholeRight : R.toWord.length < (familyOcc ∅ i).2.2.length := by
    have hOldWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      ((hRun.family.stage ∅).maximal i (by simp))).2.1
    rw [hRun.family.source] at hOldWord
    have hLength := congrArg List.length (hOldWord.symm.trans hSource)
    have hBefore := hIBeforeR
    simp only [List.length_append] at hLength hBefore
    omega
  have hInputRight : B⁻¹.toWord = FreeGroup.invRev R.toWord ++
      FreeGroup.invRev (X⁻¹.toWord ++ V.toWord) := by
    simp only [FreeGroup.toWord_inv, hprepared.right, FreeGroup.invRev_append,
        List.append_assoc]
  have hRightMarkerBudget
      (owner : Fin Ns) (hOwnerBefore : owner ≤ j)
      (hWholeRight : (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤
          R.toWord.length)
      (hFirstWholeRight : ∀ k : Fin Ns,
        (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ R.toWord.length → owner ≤ k)
      (rightHead F : List (Fin m × Bool))
      (hSourceCutRight : R.toWord = rightHead ++ retainedSourceTail)
      (hRetainedCutRight : retained = F ++ rightHead)
      (period markRoot : FreeGroup (Fin m)) (hPeriodPrimitive : IsPrimitive period)
      (hPeriodCanonical : IsCyclicallyCanonical n r period)
      (hPeriodAbsent : period ^ n ∉ (⋃ q ≤ r + 1, relators n q))
      (hMarkRoot : markRoot ^ n ∈ relators n (r + 1))
      (d : ℕ) (hd : d = 15 ∨ d = 30)
      (block gap pre post : List (Fin m × Bool))
      (hRotation : List.IsRotated block period.toWord)
      (hBlock : block = (List.replicate d markRoot.toWord).flatten ++ gap)
      (M : ℕ) (hM : 1 ≤ M)
      (hWord : (words mask).toWord = pre ++ (List.replicate M block).flatten ++ post)
      (hInside : outsideOriginalLeft.length ≤ pre.length)
      (hGlobal : (if d = 15 then 4 else 3) + 2 ≤
        ((Finset.range M).filter (fun k =>
          (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤ pre.length + k *
              block.length ∧
          pre.length + k * block.length + (List.replicate d markRoot.toWord).flatten.length ≤
            (signedOcc mask owner).1.length)).card) :
      ((Finset.range M).filter (fun k =>
        (words mask).toWord.length - (rightHead ++ retainedOutputTail).length ≤
          pre.length + k * block.length ∧
        pre.length + k * block.length + (List.replicate d markRoot.toWord).flatten.length ≤
          (signedOcc mask owner).1.length)).card ≤ if d = 15 then 4 else 3 := by
    exact rank_right_prepared_owner_selected_marker_budget (hRun := hRun)
      hm hn hbound hr hprev B hB hSourceSmall mask i j hNoInterior hFinalBound hJChoice
      R.toWord (L.toWord ++ Q.toWord) (X⁻¹.toWord ++ V.toWord)
      retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail retained
          lostRight capRight
      (by simpa only [List.append_assoc] using hprepared.word)
      (by simpa only [List.append_assoc] using hprepared.right)
      hCoherentSource hCoherentOutput hCoherentRightOutput rfl rfl hCapRight hSourceWholeRight
      outsideOriginalLeft.length hOriginalBrackets.1 owner hOwnerBefore hWholeRight
          hFirstWholeRight
      rightHead F hSourceCutRight hRetainedCutRight period markRoot hPeriodPrimitive
          hPeriodCanonical
      hPeriodAbsent hMarkRoot d hd block gap pre post hRotation hBlock M hM hWord hInside
          hGlobal
  have hRightFoldedOwner
      (rightHead F : List (Fin m × Bool))
      (hSourceCutRight : R.toWord = rightHead ++ retainedSourceTail)
      (hRetainedCutRight : retained = F ++ rightHead)
      (hFNonempty : F ≠ [])
      (markRootR : FreeGroup (Fin m)) (hRootR : markRootR ^ n ∈ relators n (r + 1))
      (dR : ℕ) (hdR : dR = 15 ∨ dR = 30)
      (blockR gapR preR postR cropBeforeR cropAfterR : List (Fin m × Bool))
      (hRotationR : List.IsRotated blockR a.toWord)
      (hBlockR : blockR = (List.replicate dR markRootR.toWord).flatten ++ gapR)
      (countR : ℕ) (hCountR : countR = N - 1)
      (hWordR : (words mask).toWord = preR ++ (List.replicate countR blockR).flatten ++ postR)
      (hStartR : outsideOriginalLeft.length ≤ preR.length)
      (hEndR : preR.length + countR * blockR.length ≤ outsideOriginalLeft.length + N *
          a.toWord.length)
      (hCropR : (List.replicate N a.toWord).flatten =
        cropBeforeR ++ (List.replicate countR blockR).flatten ++ cropAfterR)
      (hThreeRight : (List.replicate 2 blockR).flatten ++
        (List.replicate dR markRootR.toWord).flatten <:+: rightHead ++ capRight) :
      ∃ owner : Fin Ns, i < owner ∧ owner ≤ j ∧
        (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ R.toWord.length ∧
        (∀ k : Fin Ns,
          (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ R.toWord.length → owner ≤
              k) ∧
        78 * (signedRoots mask owner).toWord.length ≤ (signedOcc mask owner).2.1.length ∧
        outsideOriginalLeft.length + N * a.toWord.length ≤
          (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length := by
    exact rank_right_selected_phase_owner (hRun := hRun)
      hm hn hbound hr hprev B hB hSourceSmall mask i j hNoInterior hFinalBound hJChoice
      R.toWord (X⁻¹.toWord ++ V.toWord)
      retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail retained
          lostRight capRight
      (by simpa only [List.append_assoc] using hprepared.right)
      hCoherentSource hCoherentOutput hCoherentRightOutput rfl rfl hCapRight hSourceWholeRight
      hj hEligibleI hEligibleJ a ha hcyclic hnot N hN outsideOriginalLeft outsideOriginalRight
          hOriginalWord
      hinterior hi hOriginalBrackets.1 hOriginalBrackets.2 rightHead F hSourceCutRight
          hRetainedCutRight hFNonempty
      markRootR hRootR dR hdR blockR gapR preR postR cropBeforeR cropAfterR hRotationR hBlockR
      countR hCountR hWordR hStartR hEndR hCropR hThreeRight
  have hRightPartialCase
      (hOnlyRight : retainedSourceTail.length < R.toWord.length ∧
        retained.length + retainedSourceTail.length ≤ Q.toWord.length + R.toWord.length) :
      N < 15 := by
    obtain ⟨rightHead, hRightHead⟩ := List.suffix_of_suffix_length_le
      (show retainedSourceTail <:+ C.toWord from ⟨retainedSourceHead ++ retained,
        by simpa only [List.append_assoc] using hCoherentSource.symm⟩)
      (show R.toWord <:+ C.toWord from ⟨L.toWord ++ Q.toWord,
        by simpa only [List.append_assoc] using hprepared.word.symm⟩) hOnlyRight.1.le
    have hCut : R.toWord = rightHead ++ retainedSourceTail := hRightHead.symm
    have hHeadWords : retainedSourceHead ++ retained = L.toWord ++ Q.toWord ++ rightHead := by
      apply List.append_cancel_right (bs := retainedSourceTail)
      simpa only [hCut, List.append_assoc] using hCoherentSource.symm.trans hprepared.word
    have hCutLength := congrArg List.length hCut
    have hHeadLength := congrArg List.length hHeadWords
    simp only [List.length_append] at hCutLength hHeadLength
    have hHeadStrict : rightHead.length < retained.length := by omega
    obtain ⟨F, hF⟩ := List.suffix_of_suffix_length_le
      (show rightHead <:+ retainedSourceHead ++ retained from
        ⟨L.toWord ++ Q.toWord, by simpa only [List.append_assoc] using hHeadWords.symm⟩)
      (List.suffix_append retainedSourceHead retained) hHeadStrict.le
    have hRetained : retained = F ++ rightHead := hF.symm
    have hFNonempty : F ≠ [] := by
      intro hEmpty
      have hLength := congrArg List.length hRetained
      simp only [hEmpty, List.length_append, List.length_nil] at hLength
      omega
    have hFWord : retainedSourceHead ++ F = L.toWord ++ Q.toWord := by
      apply List.append_cancel_right (bs := rightHead)
      simpa only [hRetained, List.append_assoc] using hHeadWords
    have hFLength : F.length ≤ Q.toWord.length := by
      have hLength := congrArg List.length hRetained
      simp only [List.length_append] at hLength
      omega
    have hFSuffix : F <:+ Q.toWord := List.suffix_of_suffix_length_le
      (show F <:+ L.toWord ++ Q.toWord from ⟨retainedSourceHead, hFWord⟩)
      (List.suffix_append _ _) hFLength
    let newCut := retainedOutputHead ++ F
    have hFinalAtCut : (words mask).toWord =
        retainedOutputHead ++ F ++ (rightHead ++ retainedOutputTail) := by
      simpa only [hRetained, List.append_assoc] using hCoherentOutput
    exact bound_the_right_partial_phase
      m n hm hn hbound r hr triangles C L Q R p q a ha hnot N hcyclic hN
      originalPre originalPost hCore rotated cropLeft D
      E z hQ hD hE hz Ns lengths cores coreRoots words familyOcc familyRoots familyLeft
      familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores
      sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice hRun i
      j hPeriodLength hOriginalBrackets hWordI I hPeriodI hLastTwo hActualIEnd G hGap
      capLeft retained capRight lostLeft lostRight hCapLeft hCoherentGap localPre
      phaseRoot phaseBlock phaseH phasePre phasePost phaseCount hPhaseRoot hPhaseRotation
      hPhaseBlock hPhaseWord hPhaseCount goodU goodV longMarker endRoot leftLoss rightLoss
      hPhaseBudget hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower
      hPhaseBlockLength hCropEnd hFixedPhaseLower hOriginalPhaseCrop hMarkerLength
      hLeftPartialCase hRightMarkerBudget hRightFoldedOwner rightHead hCut F hRetained
      hFNonempty hFSuffix hFinalAtCut
  exact product_bound_of_prepared_cut_cases
    m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost rotated cropLeft D E z
    hQ hSourceSmall Ns lengths cores coreRoots words familyOcc familyRoots familyLeft
    familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores
    sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice hRun
    hFinalBound hOriginalWord i j hi hj hij hEligibleI hEligibleJ hNoInterior hIChoice
    hJChoice hJAfterL hIBeforeR hOriginalBrackets G capLeft retained capRight lostLeft
    lostRight hCapLeft hCapRight hRetainedPosition hRetainedInside hCoherentSource
    hCoherentGap hCoherentOutput hCoherentLeftOutput hNotWhollyLeft hNotWhollyRight localPre
    phaseRoot phaseBlock phasePre phaseCount goodU goodV longMarker endRoot leftLoss
    rightLoss hCoherentRightOutput hLeftPartialCase hRightPartialCase

end

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev PhaseOwnerProductConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (_ : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N a.toWord).flatten ++
      outsideOriginalRight),
    let outsideLeft : List (Fin m × Bool) := outsideOriginalLeft ++ cropLeft
    let outsideRight : List (Fin m × Bool) := (List.replicate (N - 15) rotated.toWord).flatten
      ++ cropRight ++ outsideOriginalRight
    ∀ (_ : (words mask).toWord = outsideLeft ++ (List.replicate 14 rotated.toWord).flatten ++
      outsideRight),
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : i ∈ mask),
    ∀ (_ : j ∈ mask),
    ∀ (_ : i < j),
    ∀ (_ : 78 * lengths i ≤ (signedOcc mask i).2.1.length),
    ∀ (_ : 78 * lengths j ≤ (signedOcc mask j).2.1.length),
    ∀ (_ : ∀ k ∈ mask, k ≤ i ∨ j ≤ k),
    ∀ (_ : choice (↑i : ℕ) = true),
    ∀ (_ : choice (↑j : ℕ) = true),
    ∀ (_ : L.toWord.length < (familyOcc ∅ j).1.length),
    ∀ (_ : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + (D.toWord
      ++ z ++ E.toWord).length),
    ∀ (_ : rotated.toWord.length = a.toWord.length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (signedOcc
      mask i).2.2),
    ∀ (_ : (words mask).toWord = (signedOcc mask j).1 ++ (signedOcc mask j).2.1 ++ (signedOcc
      mask j).2.2),
    ∀ (I : ℕ),
    ∀ (_ : (signedOcc mask i).2.1 <+: (List.replicate I (signedRoots mask i).toWord).flatten),
    ∀ (J : ℕ),
    ∀ (_ : (signedOcc mask j).2.1 <+: (List.replicate J (signedRoots mask j).toWord).flatten),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate 2 a.toWord).flatten ++
        ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
      a.toWord).flatten ++
        outsideOriginalRight),
    ∀ (_ : (signedOcc mask i).1.length + (signedOcc mask i).2.1.length <
      outsideOriginalLeft.length + 2 * a.toWord.length),
    ∀ (_ : outsideOriginalLeft.length + (N - 2) * a.toWord.length < (signedOcc mask
      j).1.length),
    ∀ (G : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ G),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capRight),
    ∀ (_ : L.toWord.length ≤ ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length ∨
      ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length + retained.length ≤
          L.toWord.length + (D.toWord ++ z ++ E.toWord).length ∨
        ∃ leftTail rightHead,
          L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail ∧
            R.toWord = rightHead ++ lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 ∧
              retained = leftTail ++ D.toWord ++ z ++ E.toWord ++ rightHead ∧
                (words mask).toWord =
                    (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (capLeft ++ leftTail) ++
      D.toWord ++ z ++ E.toWord ++
                          (rightHead ++ capRight) ++
                        (signedOcc mask j).2.1 ++
                      (signedOcc mask j).2.2 ∧
                  ∀ (newPrefix : List (Fin m × Bool)),
                    (words ({k ∈ mask | k ≤ i})).toWord = newPrefix ++ D.toWord ++ z ++
      E.toWord ++ R.toWord →
                      newPrefix = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      leftTail),
    ∀ (_ : ¬retained <:+: Q.toWord),
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      retained ++ capRight),
    ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
      retainedSourceTail),
    ∀ (_ : ¬retainedSourceHead.length + retained.length ≤ L.toWord.length),
    ∀ (_ : ¬retained.length + retainedSourceTail.length ≤ R.toWord.length),
    ∀ (localPre : List (Fin m × Bool)),
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phaseH : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phasePost : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
    ∀ (_ : phaseBlock ~r a.toWord),
    ∀ (_ : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
      phasePost),
    ∀ (_ : phaseCount = N - 1),
    ∀ (goodU : List (Fin m × Bool)),
    ∀ (goodV : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : a.toWord = goodU ++ goodV),
    ∀ (leftLoss : ℕ),
    ∀ (rightLoss : ℕ),
    ∀ (_ : N + leftLoss + rightLoss ≤ phaseCount + 4),
    ∀ (_ : ((signedOcc mask i).1 ++ localPre).length = outsideOriginalLeft.length),
    ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
    ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
      a.toWord.length),
    ∀ (_ : N - 4 ≤
      {k ∈ Finset.range phaseCount |
          ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
      phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length}.card),
    ∀ (_ : phasePre.length = (outsideOriginalLeft ++ goodU).length),
    ∀ (_ : phaseBlock.length = a.toWord.length),
    ∀ (_ : (outsideOriginalLeft ++ goodU ++ (List.replicate phaseCount phaseBlock).flatten ++
      goodV).length =
      outsideOriginalLeft.length + N * a.toWord.length),
    ∀ (_ : ∀ (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool)),
      (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight →
        cutLeft.length ≤ outsideOriginalLeft.length →
          outsideOriginalLeft.length + N * a.toWord.length ≤ (cutLeft ++ bodyLeft ++ central
      ++ bodyRight).length →
            (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J
      b.toWord).flatten) →
              (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J
      b.toWord).flatten) →
                N - 4 ≤
                  {k ∈ Finset.range phaseCount |
                      (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
                        phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
                          (cutLeft ++ bodyLeft ++ central).length}.card),
    let phasePeriod : FreeGroup (Fin m) := FreeGroup.mk phaseBlock
    ∀ (_ : phasePeriod.toWord = phaseBlock),
    ∀ (_ : IsPrimitive phasePeriod),
    ∀ (_ : IsCyclicallyCanonical n r phasePeriod),
    ∀ (_ : phasePeriod ^ n ∉ ⋃ k, ⋃ (_ : k ≤ r + 1), relators n k),
    ∀ (_ : (List.replicate N a.toWord).flatten = goodU ++ (List.replicate phaseCount
      phaseBlock).flatten ++ goodV),
    ∀ (_ : ¬∃ L' u R',
        L' ≠ [] ∧
          R' ≠ [] ∧
            IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate phaseCount
      phasePeriod.toWord).flatten) L' u
                R' ∧
              ∃ d J,
                d ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J d.toWord).flatten ∧ 78 *
      d.toWord.length ≤ u.length),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount
      phasePeriod.toWord).flatten ++ phasePost),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length),
    ∀ (_ : (List.replicate 15 phaseRoot.toWord).flatten <:+: retained),
    N < 15

end

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost hCore rotated cropLeft
    cropRight D E z hQ hD hE hz hSource hSourceSmall Ns lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    choice hRun in
private theorem bound_the_phase_at_the_owners :
    PhaseOwnerProductConstraints m n r C L Q R p q a N originalPre originalPost rotated cropLeft
      cropRight D E z Ns lengths words familyOcc signedOcc signedRoots choice := by
  unfold PhaseOwnerProductConstraints
  classical
  intro mask hFinalBound outsideOriginalLeft outsideOriginalRight hOriginalWord outsideLeft
    outsideRight hWord i j hi hj hij hEligibleI hEligibleJ hNoInterior hIChoice hJChoice
    hJAfterL hIBeforeR hPeriodLength hOriginalBrackets hWordI hWordJ I hPeriodI J hPeriodJ
    hFirstTwo hLastTwo hActualIEnd hActualJStart G hGap capLeft retained capRight lostLeft
    lostRight hCapLeft hCapRight hRetainedPosition hRetainedInside retainedSourceHead
    retainedSourceTail retainedOutputHead retainedOutputTail hCoherentSource hCoherentGap
    hCoherentOutput hCoherentLeftOutput hNotWhollyLeft hNotWhollyRight localPre phaseRoot
    phaseBlock phaseH phasePre phasePost phaseCount hPhaseRoot hPhaseRotation hPhaseBlock
    hPhaseWord hPhaseCount goodU goodV longMarker endRoot hGoodUV leftLoss rightLoss
    hPhaseBudget hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower hPhasePrefixLength
    hPhaseBlockLength hCropEnd hFixedPhaseLower phasePeriod hPhasePeriodWord
    hPhasePeriodPrimitive hPhasePeriodCanonical hPhasePeriodAbsent hOriginalPhaseCrop
    hPhaseSmall hPhaseFoldWord hMarkerLength hGuardInRetained
  have hCoherentRightOutput : (words (mask.filter (fun k => j ≤ k))).toWord =
      retainedSourceHead ++ retained ++ retainedOutputTail :=
    rank_signed_right_mask_word_of_guarded_three_corners hRun.family hRun.signed
      (hprev r le_rfl).toRankCoreHypotheses (by omega) (by omega) mask i j hij hNoInterior
      retainedSourceHead retainedOutputHead retained retainedSourceTail retainedOutputTail
      hCoherentSource hCoherentLeftOutput hCoherentOutput phaseRoot
      (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) phaseRoot
          hPhaseRoot).1
      (relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega)
        (phaseRoot ^ n) hPhaseRoot) hGuardInRetained
  have hLeftPartialCase
      (hOnlyLeft : retainedSourceHead.length < L.toWord.length ∧
        retainedSourceHead.length + retained.length ≤ L.toWord.length + Q.toWord.length) :
      N < 15 := by
    obtain ⟨leftTail, hLeftTail⟩ := List.prefix_of_prefix_length_le
      (show retainedSourceHead <+: C.toWord from ⟨retained ++ retainedSourceTail,
        by simpa only [List.append_assoc] using hCoherentSource.symm⟩)
      (show L.toWord <+: C.toWord from ⟨Q.toWord ++ R.toWord,
        by simpa only [List.append_assoc] using hprepared.word.symm⟩) hOnlyLeft.1.le
    have hCut : L.toWord = retainedSourceHead ++ leftTail := hLeftTail.symm
    have hTailWords : retained ++ retainedSourceTail = leftTail ++ Q.toWord ++ R.toWord := by
      apply List.append_cancel_left (as := retainedSourceHead)
      simpa only [hCut, List.append_assoc] using hCoherentSource.symm.trans hprepared.word
    have hCutLength := congrArg List.length hCut
    have hTailLength := congrArg List.length hTailWords
    simp only [List.length_append] at hCutLength hTailLength
    have hTailStrict : leftTail.length < retained.length := by omega
    obtain ⟨F, hF⟩ := List.prefix_of_prefix_length_le
      (show leftTail <+: retained ++ retainedSourceTail from
        ⟨Q.toWord ++ R.toWord, by simpa only [List.append_assoc] using hTailWords.symm⟩)
      (List.prefix_append retained retainedSourceTail) hTailStrict.le
    have hRetained : retained = leftTail ++ F := hF.symm
    have hAfterCut : F ≠ [] := by
      intro hEmpty
      have hLength := congrArg List.length hRetained
      simp only [hEmpty, List.length_append, List.length_nil] at hLength
      omega
    have hAfterWord : F ++ retainedSourceTail = Q.toWord ++ R.toWord := by
      apply List.append_cancel_left (as := leftTail)
      simpa only [hRetained, List.append_assoc] using hTailWords
    have hFLength : F.length ≤ Q.toWord.length := by
      have hLength := congrArg List.length hRetained
      simp only [List.length_append] at hLength
      omega
    have hFPrefix : F <+: Q.toWord := List.prefix_of_prefix_length_le
      (show F <+: Q.toWord ++ R.toWord from ⟨retainedSourceTail, hAfterWord⟩)
      (List.prefix_append _ _) hFLength
    let newCut := retainedOutputHead ++ leftTail
    have hNewCut : newCut = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
        leftTail := by
      simp only [newCut, retainedOutputHead, List.append_assoc]
    have hFinalAtCut : (words mask).toWord = newCut ++ F ++ retainedOutputTail := by
      simpa only [newCut, hRetained, List.append_assoc] using hCoherentOutput
    have hLeftAtCut : (words (mask.filter (fun k => k ≤ i))).toWord =
        newCut ++ (Q.toWord ++ R.toWord) := by
      simpa only [newCut, hRetained, hAfterWord, List.append_assoc] using hCoherentLeftOutput
    have hCutRetained : newCut <+: (words mask).toWord :=
      ⟨F ++ retainedOutputTail, by simpa only [List.append_assoc] using hFinalAtCut.symm⟩
    have hOriginalCut : L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++
        leftTail := by
      simpa only [retainedSourceHead, List.append_assoc] using hCut
    have hNewJ : (signedOcc mask j).1 = newCut ++ F ++ capRight := by
      simpa only [newCut, retainedOutputHead, hRetained, List.append_assoc] using hCoherentGap
    have hNewJLength := congrArg List.length hNewJ
    have hGapLength := congrArg List.length hGap
    have hInitialLower : N - 4 ≤ ((Finset.range phaseCount).filter (fun k =>
        (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤
          phasePre.length + k * phaseBlock.length ∧
        phasePre.length + k * phaseBlock.length + (List.replicate 15
            phaseRoot.toWord).flatten.length ≤
          (signedOcc mask j).1.length)).card := by
      simpa only [hGap, List.length_append, Nat.add_assoc] using hInitialMarkerLower
    obtain ⟨D', z', E', hFParts, hD', hz', hE'⟩ :=
      exists_infix_three_parts F D.toWord z E.toWord (by simpa only [hQ] using hFPrefix.isInfix)
    have hFMiddle : RankFreePeriodicMiddleHypotheses m n (r + 1) F D' z' E' := by
      refine ⟨hFParts, (fun d hd hSub => hD d hd (hSub.trans hD')),
        (fun d hd hSub => hE d hd (hSub.trans hE')), ?_⟩
      rcases hz with hZero | ⟨d, K, hd, hPeriod⟩
      · exact Or.inl (List.length_eq_zero_iff.mp (by
          have hLength := hz'.length_le
          simp only [hZero, List.length_nil] at hLength
          omega))
      · exact Or.inr ⟨d, K, hd, hz'.trans hPeriod.isInfix⟩
    have hFCount := periodic_marker_count_le_three_in_free_periodic_middle
      m n hm hn hbound (r + 1) (by omega) hCore a phaseRoot ha hcyclic hnot hPhaseRoot
      phaseBlock phaseH (words mask).toWord phasePre phasePost newCut F retainedOutputTail D'
          z' E'
      hPhaseRotation hPhaseBlock phaseCount hPhaseWord hFinalAtCut hFMiddle
    have hRightCapWord : (words mask).toWord = (newCut ++ F) ++ capRight ++
        ((signedOcc mask j).2.1 ++ (signedOcc mask j).2.2) := by
      simpa only [retainedOutputTail, List.append_assoc] using hFinalAtCut
    have hRightCapCount := periodic_marker_corridor_count_le_zero_of_free
      phaseBlock (List.replicate 15 phaseRoot.toWord).flatten phaseH (words mask).toWord
      phasePre phasePost (newCut ++ F) capRight
      ((signedOcc mask j).2.1 ++ (signedOcc mask j).2.2)
      hPhaseBlock phaseCount hPhaseWord hRightCapWord (hCapRight phaseRoot hPhaseRoot)
    exact bound_the_left_partial_phase
      m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hprepared a ha
      hnot N hcyclic hN hinterior originalPre originalPost hCore rotated cropLeft D E
      z Ns lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores
      sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice hRun
      hFinalBound hOriginalWord i j hi hEligibleI hEligibleJ hNoInterior hIChoice hJAfterL
      hPeriodLength hOriginalBrackets hWordJ J hPeriodJ hFirstTwo hActualJStart G capLeft
      retained capRight lostLeft lostRight hCapLeft hCoherentSource hCoherentOutput
      hCoherentLeftOutput localPre phaseRoot phaseBlock phaseH phasePre phasePost
      phaseCount hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount goodU goodV
      longMarker endRoot hGoodUV leftLoss rightLoss hPhaseBudget hLocalPreLength
      hPhaseStart hPhaseEnd hPhasePrefixLength hPhaseBlockLength hCropEnd hFixedPhaseLower
      hPhasePeriodWord hPhasePeriodPrimitive hPhasePeriodCanonical hPhasePeriodAbsent
      hPhaseSmall hPhaseFoldWord hMarkerLength leftTail hCut F hRetained hAfterCut hNewCut
      hFinalAtCut hLeftAtCut hCutRetained hOriginalCut hNewJ hNewJLength hGapLength
      hInitialLower hFCount hRightCapCount
  have hPreviousRight : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles :=
    fun k hk => hprev k (by omega)
  have hSourceCanonicalRight : C ∈ canonicalWords n r := by
    have hStageCan : words ∅ ∈ canonicalWords n r := (hRun.family.stage ∅).canonical
    simpa only [hRun.family.source] using hStageCan
  have hRunRight := rank_winner_run_inv_of_previous
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (s := r + 1) (hs := by omega)
    (triangles := triangles) (hprev := hPreviousRight) (A := C) (hA := hSourceCanonicalRight)
    (hsmall := hSourceSmall) (hRun := hRun)
  dsimp only at hRunRight
  have hCanonicalRight : B⁻¹ ∈ canonicalWords n (r + 1) :=
    (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).inv B hB
  have hMirrorRight (T : Finset (Fin Ns)) : (T.image Fin.rev).image Fin.rev = T := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev]
    change Finset.image id T = T
    exact Finset.image_id
  have hMirrorRightFilter :
      (((mask.image Fin.rev).filter (fun k => k ≤ j.rev)).image Fin.rev) =
        mask.filter (fun k => j ≤ k) := by
    ext k
    constructor
    · intro hk
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨old, hold, hOld⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · simpa only [← hOld, Fin.rev_rev] using hold
      · exact Fin.rev_le_rev.mp (show v.rev.rev ≤ j.rev by
          simpa only [Fin.rev_rev] using (Finset.mem_filter.mp hv).2)
    · intro hk
      refine Finset.mem_image.mpr ⟨k.rev, Finset.mem_filter.mpr ⟨?_, ?_⟩, Fin.rev_rev k⟩
      · exact Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, rfl⟩
      · exact Fin.rev_le_rev.mpr (Finset.mem_filter.mp hk).2
  have hNoInteriorRight : ∀ k ∈ mask.image Fin.rev, k ≤ j.rev ∨ i.rev ≤ k := by
    intro k hk
    obtain ⟨old, hold, rfl⟩ := Finset.mem_image.mp hk
    rcases hNoInterior old hold with hLeft | hRight
    · exact Or.inr (Fin.rev_le_rev.mpr hLeft)
    · exact Or.inl (Fin.rev_le_rev.mpr hRight)
  have hFinalBoundRight (k : Fin Ns) :
      ((FreeGroup.invRev (signedOcc ((mask.image Fin.rev).image Fin.rev) k.rev).2.1).length :
          ℚ) ≤
        ((n : ℚ) / 2 + 46) * (lengths k.rev : ℚ) := by
    simpa only [hMirrorRight, FreeGroup.invRev_length] using hFinalBound k.rev
  exact bound_the_reflected_owner
    m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost hCore rotated cropLeft
    cropRight D E z hQ hD hE hz hSource hSourceSmall Ns lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc
    signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft
    allowedRight minimum corners choice hRun hFinalBound hOriginalWord hWord i j hi hj hij
    hEligibleI hEligibleJ hNoInterior hIChoice hJChoice hJAfterL hIBeforeR hPeriodLength
    hOriginalBrackets hWordI I hPeriodI hLastTwo hActualIEnd G hGap capLeft retained
    capRight lostLeft lostRight hCapLeft hCapRight hRetainedPosition hRetainedInside
    hCoherentSource hCoherentGap hCoherentOutput hCoherentLeftOutput hNotWhollyLeft
    hNotWhollyRight localPre phaseRoot phaseBlock phaseH phasePre phasePost phaseCount
    hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord hPhaseCount goodU goodV longMarker
    endRoot leftLoss rightLoss hPhaseBudget hLocalPreLength hPhaseStart hPhaseEnd
    hInitialMarkerLower hPhaseBlockLength hCropEnd hFixedPhaseLower hOriginalPhaseCrop
    hMarkerLength hCoherentRightOutput hLeftPartialCase

end

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev RetainedPhaseAlignmentConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (_ : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N a.toWord).flatten ++
      outsideOriginalRight),
    let outsideLeft : List (Fin m × Bool) := outsideOriginalLeft ++ cropLeft
    let outsideRight : List (Fin m × Bool) := (List.replicate (N - 15) rotated.toWord).flatten
      ++ cropRight ++ outsideOriginalRight
    ∀ (_ : (words mask).toWord = outsideLeft ++ (List.replicate 14 rotated.toWord).flatten ++
      outsideRight),
    ∀ (first : Fin Ns),
    ∀ (_ : first ∈ Finset.univ.filter (fun i : Fin Ns => choice i.val = true)),
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : i ∈ mask),
    ∀ (_ : j ∈ mask),
    ∀ (_ : i < j),
    ∀ (_ : 78 * lengths i ≤ (signedOcc mask i).2.1.length),
    ∀ (_ : 78 * lengths j ≤ (signedOcc mask j).2.1.length),
    ∀ (_ : ∀ k ∈ mask, k ≤ i ∨ j ≤ k),
    ∀ (_ : choice (↑i : ℕ) = true),
    ∀ (_ : choice (↑j : ℕ) = true),
    ∀ (_ : L.toWord.length < (familyOcc ∅ j).1.length),
    ∀ (_ : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + (D.toWord
      ++ z ++ E.toWord).length),
    ∀ (_ : rotated.toWord.length = a.toWord.length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (signedOcc
      mask i).2.2),
    ∀ (_ : (words mask).toWord = (signedOcc mask j).1 ++ (signedOcc mask j).2.1 ++ (signedOcc
      mask j).2.2),
    ∀ (I : ℕ),
    ∀ (_ : (signedOcc mask i).2.1 <+: (List.replicate I (signedRoots mask i).toWord).flatten),
    ∀ (J : ℕ),
    ∀ (_ : (signedOcc mask j).2.1 <+: (List.replicate J (signedRoots mask j).toWord).flatten),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate 2 a.toWord).flatten ++
        ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
      a.toWord).flatten ++
        outsideOriginalRight),
    ∀ (_ : (signedOcc mask i).1.length + (signedOcc mask i).2.1.length <
      outsideOriginalLeft.length + 2 * a.toWord.length),
    ∀ (_ : outsideOriginalLeft.length + (N - 2) * a.toWord.length < (signedOcc mask
      j).1.length),
    ∀ (G : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ G),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capRight),
    ∀ (_ : L.toWord.length ≤ ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length ∨
      ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length + retained.length ≤
          L.toWord.length + (D.toWord ++ z ++ E.toWord).length ∨
        ∃ leftTail rightHead,
          L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail ∧
            R.toWord = rightHead ++ lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 ∧
              retained = leftTail ++ D.toWord ++ z ++ E.toWord ++ rightHead ∧
                (words mask).toWord =
                    (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (capLeft ++ leftTail) ++
      D.toWord ++ z ++ E.toWord ++
                          (rightHead ++ capRight) ++
                        (signedOcc mask j).2.1 ++
                      (signedOcc mask j).2.2 ∧
                  ∀ (newPrefix : List (Fin m × Bool)),
                    (words ({k ∈ mask | k ≤ i})).toWord = newPrefix ++ D.toWord ++ z ++
      E.toWord ++ R.toWord →
                      newPrefix = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      leftTail),
    ∀ (_ : ¬retained <:+: Q.toWord),
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      retained ++ capRight),
    ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
      retainedSourceTail),
    ∀ (_ : ¬retainedSourceHead.length + retained.length ≤ L.toWord.length),
    ∀ (_ : ¬retained.length + retainedSourceTail.length ≤ R.toWord.length),
    ∀ (localPre : List (Fin m × Bool)),
    ∀ (phaseRoot : FreeGroup (Fin m)),
    ∀ (phaseBlock : List (Fin m × Bool)),
    ∀ (phaseH : List (Fin m × Bool)),
    ∀ (phasePre : List (Fin m × Bool)),
    ∀ (phasePost : List (Fin m × Bool)),
    ∀ (phaseCount : ℕ),
    ∀ (_ : phaseRoot ^ n ∈ relators n (r + 1)),
    ∀ (_ : phaseBlock ~r a.toWord),
    ∀ (_ : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH),
    ∀ (_ : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten ++
      phasePost),
    ∀ (_ : phaseCount = N - 1),
    ∀ (goodU : List (Fin m × Bool)),
    ∀ (goodV : List (Fin m × Bool)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : a.toWord = goodU ++ goodV),
    ∀ (_ : phaseBlock = goodV ++ goodU),
    ∀ (leftLoss : ℕ),
    ∀ (rightLoss : ℕ),
    ∀ (_ : N + leftLoss + rightLoss ≤ phaseCount + 4),
    ∀ (_ : ((signedOcc mask i).1 ++ localPre).length = outsideOriginalLeft.length),
    ∀ (_ : outsideOriginalLeft.length ≤ phasePre.length),
    ∀ (_ : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length + N *
      a.toWord.length),
    ∀ (_ : N - 4 ≤
      {k ∈ Finset.range phaseCount |
          ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤ phasePre.length + k *
      phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
              ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length}.card),
    ∀ (_ : phasePre.length = (outsideOriginalLeft ++ goodU).length),
    ∀ (_ : phaseBlock.length = a.toWord.length),
    ∀ (_ : (outsideOriginalLeft ++ goodU ++ (List.replicate phaseCount phaseBlock).flatten ++
      goodV).length =
      outsideOriginalLeft.length + N * a.toWord.length),
    ∀ (_ : ∀ (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool)),
      (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight →
        cutLeft.length ≤ outsideOriginalLeft.length →
          outsideOriginalLeft.length + N * a.toWord.length ≤ (cutLeft ++ bodyLeft ++ central
      ++ bodyRight).length →
            (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J
      b.toWord).flatten) →
              (∃ b J, b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J
      b.toWord).flatten) →
                N - 4 ≤
                  {k ∈ Finset.range phaseCount |
                      (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
                        phasePre.length + k * phaseBlock.length + (List.replicate 15
      phaseRoot.toWord).flatten.length ≤
                          (cutLeft ++ bodyLeft ++ central).length}.card),
    let phasePeriod : FreeGroup (Fin m) := FreeGroup.mk phaseBlock
    ∀ (_ : phasePeriod.toWord = phaseBlock),
    ∀ (_ : IsPrimitive phasePeriod),
    ∀ (_ : IsCyclicallyCanonical n r phasePeriod),
    ∀ (_ : phasePeriod ^ n ∉ ⋃ k, ⋃ (_ : k ≤ r + 1), relators n k),
    N < 15

end

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker in
private theorem align_the_retained_phase
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice) :
    RetainedPhaseAlignmentConstraints m n r C L Q R p q a N originalPre originalPost rotated
      cropLeft cropRight D E z Ns lengths words familyOcc signedOcc signedRoots choice := by
  unfold RetainedPhaseAlignmentConstraints
  classical
  intro mask hFinalBound outsideOriginalLeft outsideOriginalRight hOriginalWord outsideLeft
    outsideRight hWord first hFirst i j hi hj hij hEligibleI hEligibleJ hNoInterior hIChoice
    hJChoice hJAfterL hIBeforeR hPeriodLength hOriginalBrackets hWordI hWordJ I hPeriodI J
    hPeriodJ hFirstTwo hLastTwo hActualIEnd hActualJStart G hGap capLeft retained capRight
    lostLeft lostRight hCapLeft hCapRight hRetainedPosition hRetainedInside retainedSourceHead
    retainedSourceTail retainedOutputHead retainedOutputTail hCoherentSource hCoherentGap
    hCoherentOutput hCoherentLeftOutput hNotWhollyLeft hNotWhollyRight localPre phaseRoot
    phaseBlock phaseH phasePre phasePost phaseCount hPhaseRoot hPhaseRotation hPhaseBlock
    hPhaseWord hPhaseCount goodU goodV longMarker endRoot hGoodUV hGoodVU leftLoss rightLoss
    hPhaseBudget hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower hPhasePrefixLength
    hPhaseBlockLength hCropEnd hFixedPhaseLower phasePeriod hPhasePeriodWord
    hPhasePeriodPrimitive hPhasePeriodCanonical hPhasePeriodAbsent
  have hOriginalPhaseCrop : (List.replicate N a.toWord).flatten =
      goodU ++ (List.replicate phaseCount phaseBlock).flatten ++ goodV := by
    rw [hPhaseCount]
    have hFirst : (List.replicate N a.toWord).flatten =
        a.toWord ++ (List.replicate (N - 1) a.toWord).flatten := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [List.replicate_succ, List.flatten_cons]
    rw [hFirst, hGoodUV, List.append_assoc, append_flatten_replicate_swap, ← hGoodVU]
    simp only [List.append_assoc]
  have hPhasePowerWord : (FreeGroup.mk (List.replicate phaseCount
      phasePeriod.toWord).flatten).toWord =
      (List.replicate phaseCount phasePeriod.toWord).flatten := by
    rw [FreeGroup.toWord_mk,
      (hPhasePeriodCanonical.cyclicallyReduced.flatten_replicate
          phaseCount).isReduced.reduce_eq]
  have hPhaseSmall : ¬(∃ L' u R' : List (Fin m × Bool), L' ≠ [] ∧ R' ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1)
        (FreeGroup.mk (List.replicate phaseCount phasePeriod.toWord).flatten) L' u R' ∧
      ∃ d : FreeGroup (Fin m), ∃ J : ℕ, d ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length) := by
    rintro ⟨L', u, R', hL, hR, hMax, d, J, hd, hPeriod, hLong⟩
    have hLocalWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
    rw [hPhasePowerWord, hPhasePeriodWord] at hLocalWord
    have hTarget : (a ^ N).toWord = (goodU ++ L') ++ u ++ (R' ++ goodV) := by
      rw [word_pow_of_cyclicallyReduced a hcyclic.cyclicallyReduced N,
        hOriginalPhaseCrop, hLocalWord]
      simp only [List.append_assoc]
    have hMaxOriginal := hMax.of_same_neighbors m n hm hn hbound (r + 1) hCore
      (FreeGroup.mk (List.replicate phaseCount phasePeriod.toWord).flatten) (a ^ N)
      L' u R' (goodU ++ L') (R' ++ goodV) hTarget
      (by simp only [List.getLast?_append_of_ne_nil goodU hL])
      (by simp only [List.head?_append_of_ne_nil R' hR])
    apply hinterior
    exact ⟨goodU ++ L', u, R' ++ goodV,
      fun h => hL (List.append_eq_nil_iff.mp h).2,
      fun h => hR (List.append_eq_nil_iff.mp h).1,
      hMaxOriginal, d, J, hd, hPeriod, hLong⟩
  have hPhaseFoldWord : (words mask).toWord = phasePre ++
      (List.replicate phaseCount phasePeriod.toWord).flatten ++ phasePost := by
    simpa only [hPhasePeriodWord] using hPhaseWord
  -- Use the retained phase at the source stopping owners for the closing counts.
  have hMarkerLength : (List.replicate 15 phaseRoot.toWord).flatten.length ≤ phaseBlock.length
      := by
    rw [hPhaseBlock, List.length_append]
    omega
  have hGuardInRetained : (List.replicate 15 phaseRoot.toWord).flatten <:+: retained := by
    by_contra hAvoid
    have hLeftCapWord : (words mask).toWord =
        ((signedOcc mask i).1 ++ (signedOcc mask i).2.1) ++ capLeft ++
          (retained ++ retainedOutputTail) := by
      simpa only [retainedOutputHead, List.append_assoc] using hCoherentOutput
    have hRetainedWord : (words mask).toWord = retainedOutputHead ++ retained ++
        retainedOutputTail :=
      hCoherentOutput
    have hRightCapWord : (words mask).toWord = (retainedOutputHead ++ retained) ++ capRight ++
        ((signedOcc mask j).2.1 ++ (signedOcc mask j).2.2) := by
      simpa only [retainedOutputTail, List.append_assoc] using hCoherentOutput
    have hLeftCount := periodic_marker_corridor_count_le_zero_of_free
      phaseBlock (List.replicate 15 phaseRoot.toWord).flatten phaseH (words mask).toWord
      phasePre phasePost ((signedOcc mask i).1 ++ (signedOcc mask i).2.1) capLeft
      (retained ++ retainedOutputTail) hPhaseBlock phaseCount hPhaseWord hLeftCapWord
      (hCapLeft phaseRoot hPhaseRoot)
    have hRetainedCount := periodic_marker_corridor_count_le_zero_of_free
      phaseBlock (List.replicate 15 phaseRoot.toWord).flatten phaseH (words mask).toWord
      phasePre phasePost retainedOutputHead retained retainedOutputTail hPhaseBlock phaseCount
      hPhaseWord hRetainedWord hAvoid
    have hRightCount := periodic_marker_corridor_count_le_zero_of_free
      phaseBlock (List.replicate 15 phaseRoot.toWord).flatten phaseH (words mask).toWord
      phasePre phasePost (retainedOutputHead ++ retained) capRight
      ((signedOcc mask j).2.1 ++ (signedOcc mask j).2.2) hPhaseBlock phaseCount hPhaseWord
      hRightCapWord (hCapRight phaseRoot hPhaseRoot)
    have hParts := periodic_marker_count_three_parts_le phaseCount phasePre.length
        phaseBlock.length
      (List.replicate 15 phaseRoot.toWord).flatten.length
      ((signedOcc mask i).1.length + (signedOcc mask i).2.1.length)
      retainedOutputHead.length (retainedOutputHead ++ retained).length
      (signedOcc mask j).1.length hMarkerLength
    have hLower : N - 4 ≤ ((Finset.range phaseCount).filter (fun k =>
        (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤
          phasePre.length + k * phaseBlock.length ∧
        phasePre.length + k * phaseBlock.length + (List.replicate 15
            phaseRoot.toWord).flatten.length ≤
          (signedOcc mask j).1.length)).card := by
      simpa only [hGap, List.length_append, Nat.add_assoc] using hInitialMarkerLower
    rw [hCoherentGap] at hParts hLower
    simp only [retainedOutputHead, List.length_append, Nat.add_assoc]
      at hLeftCount hRetainedCount hRightCount hParts hLower
    omega
  exact bound_the_phase_at_the_owners
    m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost hCore rotated cropLeft
    cropRight D E z hQ hD hE hz hSource hSourceSmall Ns lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc
    signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft
    allowedRight minimum corners choice hRun hFinalBound hOriginalWord hWord i j hi hj hij
    hEligibleI hEligibleJ hNoInterior hIChoice hJChoice hJAfterL hIBeforeR hPeriodLength
    hOriginalBrackets hWordI hWordJ I hPeriodI J hPeriodJ hFirstTwo hLastTwo hActualIEnd
    hActualJStart G hGap capLeft retained capRight lostLeft lostRight hCapLeft hCapRight
    hRetainedPosition hRetainedInside hCoherentSource hCoherentGap hCoherentOutput
    hCoherentLeftOutput hNotWhollyLeft hNotWhollyRight localPre phaseRoot phaseBlock
    phaseH phasePre phasePost phaseCount hPhaseRoot hPhaseRotation hPhaseBlock hPhaseWord
    hPhaseCount goodU goodV longMarker endRoot hGoodUV leftLoss rightLoss hPhaseBudget
    hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower hPhasePrefixLength
    hPhaseBlockLength hCropEnd hFixedPhaseLower hPhasePeriodWord hPhasePeriodPrimitive
    hPhasePeriodCanonical hPhasePeriodAbsent hOriginalPhaseCrop hPhaseSmall hPhaseFoldWord
    hMarkerLength hGuardInRetained

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev RetainedPhaseChoiceConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (_ : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N a.toWord).flatten ++
      outsideOriginalRight),
    let outsideLeft : List (Fin m × Bool) := outsideOriginalLeft ++ cropLeft
    let outsideRight : List (Fin m × Bool) := (List.replicate (N - 15) rotated.toWord).flatten
      ++ cropRight ++ outsideOriginalRight
    ∀ (_ : (words mask).toWord = outsideLeft ++ (List.replicate 14 rotated.toWord).flatten ++
      outsideRight),
    ∀ (first : Fin Ns),
    ∀ (_ : first ∈ Finset.univ.filter (fun i : Fin Ns => choice i.val = true)),
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : i ∈ mask),
    ∀ (_ : j ∈ mask),
    ∀ (_ : i < j),
    ∀ (_ : 78 * lengths i ≤ (signedOcc mask i).2.1.length),
    ∀ (_ : 78 * lengths j ≤ (signedOcc mask j).2.1.length),
    ∀ (_ : ∀ k ∈ mask, k ≤ i ∨ j ≤ k),
    ∀ (_ : choice (↑i : ℕ) = true),
    ∀ (_ : choice (↑j : ℕ) = true),
    ∀ (_ : L.toWord.length < (familyOcc ∅ j).1.length),
    ∀ (_ : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + (D.toWord
      ++ z ++ E.toWord).length),
    ∀ (_ : rotated.toWord.length = a.toWord.length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (signedOcc
      mask i).2.2),
    ∀ (_ : (words mask).toWord = (signedOcc mask j).1 ++ (signedOcc mask j).2.1 ++ (signedOcc
      mask j).2.2),
    ∀ (I : ℕ),
    ∀ (_ : (signedOcc mask i).2.1 <+: (List.replicate I (signedRoots mask i).toWord).flatten),
    ∀ (J : ℕ),
    ∀ (_ : (signedOcc mask j).2.1 <+: (List.replicate J (signedRoots mask j).toWord).flatten),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate 2 a.toWord).flatten ++
        ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
      a.toWord).flatten ++
        outsideOriginalRight),
    ∀ (_ : (signedOcc mask i).1.length + (signedOcc mask i).2.1.length <
      outsideOriginalLeft.length + 2 * a.toWord.length),
    ∀ (_ : outsideOriginalLeft.length + (N - 2) * a.toWord.length < (signedOcc mask
      j).1.length),
    ∀ (G : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ G),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capRight),
    ∀ (_ : L.toWord.length ≤ ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length ∨
      ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length + retained.length ≤
          L.toWord.length + (D.toWord ++ z ++ E.toWord).length ∨
        ∃ leftTail rightHead,
          L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail ∧
            R.toWord = rightHead ++ lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 ∧
              retained = leftTail ++ D.toWord ++ z ++ E.toWord ++ rightHead ∧
                (words mask).toWord =
                    (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (capLeft ++ leftTail) ++
      D.toWord ++ z ++ E.toWord ++
                          (rightHead ++ capRight) ++
                        (signedOcc mask j).2.1 ++
                      (signedOcc mask j).2.2 ∧
                  ∀ (newPrefix : List (Fin m × Bool)),
                    (words ({k ∈ mask | k ≤ i})).toWord = newPrefix ++ D.toWord ++ z ++
      E.toWord ++ R.toWord →
                      newPrefix = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      leftTail),
    ∀ (_ : (words mask).toWord =
      (signedOcc mask i).1 ++ ((signedOcc mask i).2.1 ++ G ++ (signedOcc mask j).2.1) ++
      (signedOcc mask j).2.2),
    ∀ (_ : ¬retained <:+: Q.toWord),
    let retainedSourceHead : List (Fin m × Bool) := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1
      ++ lostLeft
    let retainedSourceTail : List (Fin m × Bool) := lostRight ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2
    let retainedOutputHead : List (Fin m × Bool) := (signedOcc mask i).1 ++ (signedOcc mask
      i).2.1 ++ capLeft
    let retainedOutputTail : List (Fin m × Bool) := capRight ++ (signedOcc mask j).2.1 ++
      (signedOcc mask j).2.2
    ∀ (_ : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      retained ++ capRight),
    ∀ (_ : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail),
    ∀ (_ : (words ({k ∈ mask | k ≤ i})).toWord = retainedOutputHead ++ retained ++
      retainedSourceTail),
    ∀ (_ : ¬retainedSourceHead.length + retained.length ≤ L.toWord.length),
    ∀ (_ : ¬retained.length + retainedSourceTail.length ≤ R.toWord.length),
    ∀ (localPre : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask i).1 ++ localPre = outsideOriginalLeft),
    ∀ (localPost : List (Fin m × Bool)),
    ∀ (_ : localPost ++ (signedOcc mask j).2.2 = outsideOriginalRight),
    ∀ (_ : (signedOcc mask i).2.1 ++ G ++ (signedOcc mask j).2.1 = localPre ++ (List.replicate
      N a.toWord).flatten ++ localPost),
    ∀ (_ : (signedOcc mask i).2.2 = G ++ (signedOcc mask j).2.1 ++ (signedOcc mask j).2.2),
    N < 15

end

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost hCore rotated cropLeft
    cropRight D E z hQ hD hE hz hSource hSourceSmall Ns lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    choice hRun in
private theorem choose_the_retained_phase :
    RetainedPhaseChoiceConstraints m n r C L Q R p q a N originalPre originalPost rotated cropLeft
      cropRight D E z Ns lengths words familyOcc signedOcc signedRoots choice := by
  unfold RetainedPhaseChoiceConstraints
  classical
  intro mask hFinalBound outsideOriginalLeft outsideOriginalRight hOriginalWord outsideLeft
    outsideRight hWord first hFirst i j hi hj hij hEligibleI hEligibleJ hNoInterior hIChoice
    hJChoice hJAfterL hIBeforeR hPeriodLength hOriginalBrackets hWordI hWordJ I hPeriodI J
    hPeriodJ hFirstTwo hLastTwo hActualIEnd hActualJStart G hGap capLeft retained capRight
    lostLeft lostRight hCapLeft hCapRight hRetainedPosition hActualSpanWord hRetainedInside
    retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail
    hCoherentSource hCoherentGap hCoherentOutput hCoherentLeftOutput hNotWhollyLeft
    hNotWhollyRight localPre hLocalPre localPost hLocalPost hLiteralPowerCut
    hActualRightContext
  obtain ⟨phaseRoot, phaseBlock, phaseH, phasePre, phasePost, phaseCount,
      hPhaseRoot, hPhaseRootRotation, hPhaseRotation, hPhaseBlock, hPhaseWord,
      hPhaseStartLocal, hPhaseEndLocal, hPhaseCount,
      goodU, goodV, longMarker, markerTail, markerCopies, endRoot,
      hGoodUV, hGoodVU, hGoodPrefix, hGoodSuffix, hLongMarkerWord,
      hLongMarkerFraction, hLongMarkerLength, hEndRoot, hEndRootLength,
      hEndRootSuffix, hGoodExclusions,
      leftLoss, rightLoss, hPhaseBudget, hPhaseInside⟩ :=
    exists_good_periodic_marker_phase_with_endpoint_losses_and_fractional_prefix
      m n hm hn hbound (r + 1) (by omega) hCore (words mask)
      (signedOcc mask i).1 (signedOcc mask i).2.1 G
      (signedOcc mask j).2.1 (signedOcc mask j).2.2
      (hRun.family.stage mask).canonical
      (by simpa only [List.append_assoc] using hActualSpanWord)
      (by simpa only [hActualRightContext, List.append_assoc] using (hRun.signed.side mask
          i).maximal)
      (by simpa only [hGap, List.append_assoc] using (hRun.signed.side mask j).maximal)
      ⟨signedRoots mask i, I, (hRun.signed.side mask i).relator, hPeriodI,
        (Nat.mul_le_mul_right _ (show 16 ≤ 78 by omega)).trans
          (by simpa only [(hRun.signed.side mask i).period_length] using hEligibleI)⟩
      ⟨signedRoots mask j, J, (hRun.signed.side mask j).relator, hPeriodJ,
        (Nat.mul_le_mul_right _ (show 16 ≤ 78 by omega)).trans
          (by simpa only [(hRun.signed.side mask j).period_length] using hEligibleJ)⟩
      a c ha hcyclic hnot hrel 15 (Or.inl rfl)
      ((isCyclicPowerSubword_iff c a).mp hmarker) N hN localPre localPost hLiteralPowerCut
  have hLocalPreLength := congrArg List.length hLocalPre
  have hPhaseStart : outsideOriginalLeft.length ≤ phasePre.length := by
    simp only [List.length_append] at hLocalPreLength hPhaseStartLocal
    omega
  have hPhaseEnd : phasePre.length + phaseCount * phaseBlock.length ≤
      outsideOriginalLeft.length + N * a.toWord.length := by
    simp only [List.length_append] at hLocalPreLength hPhaseEndLocal
    omega
  have hInitialMarkerLower : N - 4 ≤ ((Finset.range phaseCount).filter (fun k =>
      ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length ≤
        phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate 15
          phaseRoot.toWord).flatten.length ≤
        ((signedOcc mask i).1 ++ (signedOcc mask i).2.1).length + G.length)).card :=
    range_filter_card_lower_bound_of_endpoint_losses N phaseCount 4 leftLoss rightLoss _
      hPhaseBudget hPhaseInside
  have hGlobalPhase : (words mask).toWord = outsideOriginalLeft ++ goodU ++
      (List.replicate phaseCount phaseBlock).flatten ++ goodV ++ outsideOriginalRight := by
    calc
      (words mask).toWord = ((signedOcc mask i).1 ++ localPre) ++ goodU ++
          (List.replicate phaseCount phaseBlock).flatten ++ goodV ++
            (localPost ++ (signedOcc mask j).2.2) := by
        simpa only [hGoodPrefix, hGoodSuffix, List.append_assoc] using hPhaseWord
      _ = _ := by rw [hLocalPre, hLocalPost]
  have hPhasePrefixLength : phasePre.length = (outsideOriginalLeft ++ goodU).length := by
    have hLength := congrArg List.length hGoodPrefix
    simp only [List.length_append] at hLength hLocalPreLength ⊢
    omega
  have hShortMarkerPrefix : (List.replicate 15 phaseRoot.toWord).flatten <+: longMarker := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix phaseRoot.toWord (le_max_left 15 markerCopies))
      (hLongMarkerFraction.trans
        (flatten_replicate_prefix phaseRoot.toWord (le_max_right 15 markerCopies)))
    simpa only [PowerRemainder.length_flatten_replicate] using hLongMarkerLength
  have hTwoPrefix : (List.replicate 2 phaseRoot.toWord).flatten <+: longMarker :=
    (flatten_replicate_prefix phaseRoot.toWord (show 2 ≤ 15 by omega)).trans hShortMarkerPrefix
  have hTwoLength : (List.replicate 2 phaseRoot.toWord).flatten.length +
      (List.replicate 2 endRoot.toWord).flatten.length ≤ longMarker.length := by
    simp only [PowerRemainder.length_flatten_replicate, hEndRootLength]
    have hMul := Nat.mul_le_mul_right phaseRoot.toWord.length (show 4 ≤ 15 by omega)
    omega
  have hPhaseBlockLength : phaseBlock.length = a.toWord.length := hPhaseRotation.perm.length_eq
  have hCropEnd : (outsideOriginalLeft ++ goodU ++
      (List.replicate phaseCount phaseBlock).flatten ++ goodV).length =
      outsideOriginalLeft.length + N * a.toWord.length := by
    have hLength := congrArg List.length hGoodUV
    have hMul : N * a.toWord.length = (N - 1) * a.toWord.length + a.toWord.length := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    simp only [List.length_append] at hLength
    simp only [List.length_append, PowerRemainder.length_flatten_replicate,
      hPhaseBlockLength, hPhaseCount]
    omega
  have hFixedPhaseLower
      (cutLeft bodyLeft central bodyRight cutRight : List (Fin m × Bool))
      (hNewWord : (words mask).toWord = cutLeft ++ bodyLeft ++ central ++ bodyRight ++ cutRight)
      (hNewBefore : cutLeft.length ≤ outsideOriginalLeft.length)
      (hNewAfter : outsideOriginalLeft.length + N * a.toWord.length ≤
        (cutLeft ++ bodyLeft ++ central ++ bodyRight).length)
      (hLeftFraction : ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
        b ^ n ∈ relators n (r + 1) ∧ bodyLeft <+: (List.replicate J b.toWord).flatten)
      (hRightFraction : ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
        b ^ n ∈ relators n (r + 1) ∧ bodyRight <+: (List.replicate J b.toWord).flatten) :
      N - 4 ≤ ((Finset.range phaseCount).filter (fun k =>
        (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
          phasePre.length + k * phaseBlock.length + (List.replicate 15
              phaseRoot.toWord).flatten.length ≤
            (cutLeft ++ bodyLeft ++ central).length)).card := by
    obtain ⟨leftRoot, leftCopies, hLeftRoot, hLeftPeriod⟩ := hLeftFraction
    obtain ⟨rightRoot, rightCopies, hRightRoot, hRightPeriod⟩ := hRightFraction
    have hSpan (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1))
        (J : ℕ) (x : List (Fin m × Bool))
        (hx : x <+: (List.replicate J b.toWord).flatten) : ¬phaseBlock ++ longMarker <:+:
            x := by
      intro hSub
      have hPrefix : phaseBlock ++ (List.replicate 2 phaseRoot.toWord).flatten <+:
          phaseBlock ++ longMarker := (List.prefix_append_right_inj _).mpr hTwoPrefix
      exact (hGoodExclusions b hb J).1 (hPrefix.isInfix.trans (hSub.trans hx.isInfix))
    have hLongLower := periodic_marker_global_endpoint_count_lower_bound
      (words mask).toWord outsideOriginalLeft outsideOriginalRight
      cutLeft bodyLeft central bodyRight cutRight goodU goodV phaseBlock longMarker markerTail
      (List.replicate 2 phaseRoot.toWord).flatten (List.replicate 2 endRoot.toWord).flatten
      phaseCount (by rw [hPhaseCount]; omega) hGlobalPhase hNewWord hNewBefore
      (by rw [hCropEnd]; exact hNewAfter) hLongMarkerWord hGoodVU
      hTwoPrefix hEndRootSuffix hTwoLength
      (hSpan leftRoot hLeftRoot leftCopies bodyLeft hLeftPeriod)
      (hSpan rightRoot hRightRoot rightCopies bodyRight hRightPeriod)
      (fun h => (hGoodExclusions leftRoot hLeftRoot leftCopies).2 (h.trans hLeftPeriod.isInfix))
      (fun h => (hGoodExclusions rightRoot hRightRoot rightCopies).1
          (h.trans hRightPeriod.isInfix))
    have hSubset : ((Finset.range phaseCount).filter (fun k =>
        (cutLeft ++ bodyLeft).length ≤ (outsideOriginalLeft ++ goodU).length + k *
            phaseBlock.length ∧
          (outsideOriginalLeft ++ goodU).length + k * phaseBlock.length + longMarker.length ≤
            (cutLeft ++ bodyLeft ++ central).length)) ⊆
        ((Finset.range phaseCount).filter (fun k =>
          (cutLeft ++ bodyLeft).length ≤ phasePre.length + k * phaseBlock.length ∧
            phasePre.length + k * phaseBlock.length + (List.replicate 15
                phaseRoot.toWord).flatten.length ≤
              (cutLeft ++ bodyLeft ++ central).length)) := by
      intro k hk
      have hData := Finset.mem_filter.mp hk
      have hLength := hShortMarkerPrefix.length_le
      rw [hPhasePrefixLength]
      exact Finset.mem_filter.mpr ⟨hData.1, hData.2.1, by omega⟩
    have hLower := hLongLower.trans (Finset.card_le_card hSubset)
    have hLossEqual : phaseCount - 3 = N - 4 := by rw [hPhaseCount]; omega
    rw [hLossEqual] at hLower
    exact hLower
  obtain ⟨phaseIndex, hPhaseAsRotate⟩ := hPhaseRotation.symm
  let phasePeriod := FreeGroup.mk phaseBlock
  have hPhaseCyclicallyReduced : FreeGroup.IsCyclicallyReduced phaseBlock := by
    rw [← hPhaseAsRotate]
    exact cyclicallyReduced_rotate a.toWord hcyclic.cyclicallyReduced phaseIndex
  have hPhasePeriodWord : phasePeriod.toWord = phaseBlock := by
    rw [FreeGroup.toWord_mk, hPhaseCyclicallyReduced.isReduced.reduce_eq]
  have hPhasePeriodPrimitive : IsPrimitive phasePeriod := by
    change IsPrimitive (FreeGroup.mk phaseBlock)
    rw [← hPhaseAsRotate]
    exact ha.rotate phaseIndex
  have hPhasePeriodCanonical : IsCyclicallyCanonical n r phasePeriod := by
    change IsCyclicallyCanonical n r (FreeGroup.mk phaseBlock)
    rw [← hPhaseAsRotate]
    exact IsCyclicallyCanonical.rotate_of_core m n hm hn hbound r hCore hcyclic phaseIndex
  have hPhasePeriodAbsent : phasePeriod ^ n ∉ (⋃ k ≤ r + 1, relators n k) := by
    change (FreeGroup.mk phaseBlock) ^ n ∉ _
    rw [← hPhaseAsRotate]
    exact rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound (r + 1)
      (by omega) hCore a hcyclic.cyclicallyReduced hnot phaseIndex
  exact align_the_retained_phase
    m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost hCore rotated cropLeft
    cropRight D E z hQ hD hE hz hSource hSourceSmall Ns lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc
    signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft
    allowedRight minimum corners choice hRun hFinalBound hOriginalWord hWord first hFirst
    i j hi hj hij hEligibleI hEligibleJ hNoInterior hIChoice hJChoice hJAfterL hIBeforeR
    hPeriodLength hOriginalBrackets hWordI hWordJ I hPeriodI J hPeriodJ hFirstTwo hLastTwo
    hActualIEnd hActualJStart G hGap capLeft retained capRight lostLeft lostRight hCapLeft
    hCapRight hRetainedPosition hRetainedInside hCoherentSource hCoherentGap
    hCoherentOutput hCoherentLeftOutput hNotWhollyLeft hNotWhollyRight localPre phaseRoot
    phaseBlock phaseH phasePre phasePost phaseCount hPhaseRoot hPhaseRotation hPhaseBlock
    hPhaseWord hPhaseCount goodU goodV longMarker endRoot hGoodUV hGoodVU leftLoss
    rightLoss hPhaseBudget hLocalPreLength hPhaseStart hPhaseEnd hInitialMarkerLower
    hPhasePrefixLength hPhaseBlockLength hCropEnd hFixedPhaseLower hPhasePeriodWord
    hPhasePeriodPrimitive hPhasePeriodCanonical hPhasePeriodAbsent

end

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (b : FreeGroup (Fin m)) (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (H : List (Fin m × Bool)) (hb : b ^ n ∈ relators n (r + 1))
    (hBlock : rotated.toWord = (List.replicate 15 b.toWord).flatten ++ H)
    (hPrimitive : IsPrimitive rotated) (hCyclic : IsCyclicallyCanonical n (r + 1 - 1) rotated)
    (hAbsent : rotated ^ n ∉ ⋃ j, ⋃ (_ : j ≤ r + 1), relators n j)
    (_ : cropLeft.length ≤ a.toWord.length)
    (hSmall14 : ¬∃ L' u R',
        L' ≠ [] ∧
          R' ≠ [] ∧
            IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14
      rotated.toWord).flatten) L' u R' ∧
              ∃ d J,
                d ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J d.toWord).flatten ∧ 78 *
      d.toWord.length ≤ u.length)
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)

private abbrev RetainedRegionProductConstraints : Prop :=
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (_ : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N a.toWord).flatten ++
      outsideOriginalRight),
    let outsideLeft : List (Fin m × Bool) := outsideOriginalLeft ++ cropLeft
    let outsideRight : List (Fin m × Bool) := (List.replicate (N - 15) rotated.toWord).flatten
      ++ cropRight ++ outsideOriginalRight
    ∀ (_ : (words mask).toWord = outsideLeft ++ (List.replicate 14 rotated.toWord).flatten ++
      outsideRight),
    ∀ (first : Fin Ns),
    ∀ (_ : first ∈ Finset.univ.filter (fun i : Fin Ns => choice i.val = true)),
    ∀ (i : Fin Ns),
    ∀ (j : Fin Ns),
    ∀ (_ : i ∈ mask),
    ∀ (_ : j ∈ mask),
    ∀ (_ : i < j),
    ∀ (_ : 78 * lengths i ≤ (signedOcc mask i).2.1.length),
    ∀ (_ : 78 * lengths j ≤ (signedOcc mask j).2.1.length),
    ∀ (_ : ∀ k ∈ mask, k ≤ i ∨ j ≤ k),
    ∀ (_ : choice (↑i : ℕ) = true),
    ∀ (_ : choice (↑j : ℕ) = true),
    ∀ (_ : L.toWord.length < (familyOcc ∅ j).1.length),
    ∀ (_ : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + (D.toWord
      ++ z ++ E.toWord).length),
    ∀ (_ : rotated.toWord.length = a.toWord.length),
    ∀ (_ : (signedOcc mask i).1.length ≤ outsideOriginalLeft.length ∧
      outsideOriginalLeft.length + N * a.toWord.length ≤ (signedOcc mask j).1.length +
      (signedOcc mask j).2.1.length),
    ∀ (_ : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (signedOcc
      mask i).2.2),
    ∀ (_ : (words mask).toWord = (signedOcc mask j).1 ++ (signedOcc mask j).2.1 ++ (signedOcc
      mask j).2.2),
    ∀ (I : ℕ),
    ∀ (_ : (signedOcc mask i).2.1 <+: (List.replicate I (signedRoots mask i).toWord).flatten),
    ∀ (J : ℕ),
    ∀ (_ : (signedOcc mask j).2.1 <+: (List.replicate J (signedRoots mask j).toWord).flatten),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate 2 a.toWord).flatten ++
        ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)),
    ∀ (_ : (words mask).toWord =
      outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2
      a.toWord).flatten ++
        outsideOriginalRight),
    ∀ (_ : (signedOcc mask i).1.length + (signedOcc mask i).2.1.length <
      outsideOriginalLeft.length + 2 * a.toWord.length),
    ∀ (_ : outsideOriginalLeft.length + (N - 2) * a.toWord.length < (signedOcc mask
      j).1.length),
    ∀ (G : List (Fin m × Bool)),
    ∀ (_ : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ G),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (retained : List (Fin m × Bool)),
    ∀ (capRight : List (Fin m × Bool)),
    ∀ (lostLeft : List (Fin m × Bool)),
    ∀ (lostRight : List (Fin m × Bool)),
    ∀ (_ : G = capLeft ++ retained ++ capRight),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capLeft),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: capRight),
    ∀ (_ : C.toWord =
      (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ retained ++
        (lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)),
    ∀ (_ : retained ≠ [] →
      (words ({k ∈ mask | k ≤ i})).toWord =
        (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++ retained ++
          (lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)),
    ∀ (_ : L.toWord.length ≤ ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length ∨
      ((familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft).length + retained.length ≤
          L.toWord.length + (D.toWord ++ z ++ E.toWord).length ∨
        ∃ leftTail rightHead,
          L.toWord = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft ++ leftTail ∧
            R.toWord = rightHead ++ lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 ∧
              retained = leftTail ++ D.toWord ++ z ++ E.toWord ++ rightHead ∧
                (words mask).toWord =
                    (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ (capLeft ++ leftTail) ++
      D.toWord ++ z ++ E.toWord ++
                          (rightHead ++ capRight) ++
                        (signedOcc mask j).2.1 ++
                      (signedOcc mask j).2.2 ∧
                  ∀ (newPrefix : List (Fin m × Bool)),
                    (words ({k ∈ mask | k ≤ i})).toWord = newPrefix ++ D.toWord ++ z ++
      E.toWord ++ R.toWord →
                      newPrefix = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft ++
      leftTail),
    ∀ (_ : (words mask).toWord =
      (signedOcc mask i).1 ++ ((signedOcc mask i).2.1 ++ G ++ (signedOcc mask j).2.1) ++
      (signedOcc mask j).2.2),
    ∀ (_ : (List.replicate N a.toWord).flatten <:+: (signedOcc mask i).2.1 ++ G ++ (signedOcc
      mask j).2.1),
    N < 15

end

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (b : FreeGroup (Fin m)) (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (H : List (Fin m × Bool)) (hb : b ^ n ∈ relators n (r + 1))
    (hBlock : rotated.toWord = (List.replicate 15 b.toWord).flatten ++ H)
    (hPrimitive : IsPrimitive rotated) (hCyclic : IsCyclicallyCanonical n (r + 1 - 1) rotated)
    (hAbsent : rotated ^ n ∉ ⋃ j, ⋃ (_ : j ≤ r + 1), relators n j)

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
    hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost hCore b rotated cropLeft
    cropRight H hb hBlock hPrimitive hCyclic hAbsent in
private theorem contradiction_of_retained_region
    (_ : cropLeft.length ≤ a.toWord.length)
    (hSmall14 : ¬∃ L' u R', L' ≠ [] ∧ R' ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1)
        (FreeGroup.mk (List.replicate 14 rotated.toWord).flatten) L' u R' ∧
      ∃ d J, d ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J d.toWord).flatten ∧
        78 * d.toWord.length ≤ u.length)
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (hQ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (hD : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (hE : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (hz : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C)
    (Ns : ℕ) (lengths : Fin Ns → ℕ) (cores : Fin Ns → List (Fin m × Bool))
    (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice) :
    RetainedRegionProductConstraints m n r C L R p q a N originalPre originalPost rotated cropLeft
      cropRight D E z Ns lengths words familyOcc signedOcc signedRoots choice := by
  unfold RetainedRegionProductConstraints
  classical
  intro mask hFinalBound outsideOriginalLeft outsideOriginalRight hOriginalWord outsideLeft
    outsideRight hWord first hFirst i j hi hj hij hEligibleI hEligibleJ hNoInterior hIChoice
    hJChoice hJAfterL hIBeforeR hPeriodLength hOriginalBrackets hWordI hWordJ I hPeriodI J
    hPeriodJ hFirstTwo hLastTwo hActualIEnd hActualJStart G hGap capLeft retained capRight
    lostLeft lostRight hRetainedOutput hCapLeft hCapRight hSourceRetained hRetainedLeftWord
    hRetainedPosition hActualSpanWord hOriginalPowerInSpan
  by_cases hRetainedInside : retained <:+: Q.toWord
  · obtain ⟨D', z', E', hRetainedParts, hD', hz', hE'⟩ :=
      exists_infix_three_parts retained D.toWord z E.toWord
        (by simpa only [hQ] using hRetainedInside)
    let blocks := [(signedOcc mask i).2.1, capLeft, D', z', E', capRight,
      (signedOcc mask j).2.1]
    have hBlocks : ∀ F ∈ blocks,
        (∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
          F <:+: (List.replicate J b.toWord).flatten) ∨
        (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
          ¬(List.replicate 15 b.toWord).flatten <:+: F) := by
      intro F hF
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨signedRoots mask i, I, (hRun.signed.side mask i).relator,
          hPeriodI.isInfix⟩
      · exact Or.inr hCapLeft
      · exact Or.inr (fun b hb hSub => hD b hb (hSub.trans hD'))
      · apply Or.inl
        rcases hz with hz | ⟨b, J, hb, hPeriod⟩
        · have hNil : F = [] := List.length_eq_zero_iff.mp (by
            have hLength := hz'.length_le
            simp only [hz, List.length_nil] at hLength
            omega)
          exact ⟨c, 0, hrel, by
            simp only [hNil, List.replicate_zero, List.flatten_nil]
            exact List.infix_refl _⟩
        · exact ⟨b, J, hb, hz'.trans hPeriod.isInfix⟩
      · exact Or.inr (fun b hb hSub => hE b hb (hSub.trans hE'))
      · exact Or.inr hCapRight
      · exact Or.inl ⟨signedRoots mask j, J, (hRun.signed.side mask j).relator,
          hPeriodJ.isInfix⟩
    have hPowerBlocks : (List.replicate N a.toWord).flatten <:+: blocks.flatten := by
      simpa only [blocks, hRetainedOutput, hRetainedParts, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.append_assoc] using hOriginalPowerInSpan
    have hTooShort := power_exponent_lt_twice_marker_free_block_count
      m n hm hn hbound (r + 1) (by omega) hCore a c ha
        (by simpa only [Nat.add_sub_cancel] using hcyclic) hnot hrel hmarker N blocks
        (List.cons_ne_nil _ _) hBlocks hPowerBlocks
    have hSeven : blocks.length = 7 := by simp only [blocks, List.length_cons, List.length_nil]
    rw [hSeven] at hTooShort
    omega
  · let retainedSourceHead := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostLeft
    let retainedSourceTail := lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2
    let retainedOutputHead := (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft
    let retainedOutputTail := capRight ++ (signedOcc mask j).2.1 ++ (signedOcc mask j).2.2
    have hRetainedNonempty : retained ≠ [] := by
      intro hNil
      apply hRetainedInside
      rw [hNil]
      exact List.nil_infix
    have hCoherentSource : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail := by
      simpa only [retainedSourceHead, retainedSourceTail, List.append_assoc] using hSourceRetained
    have hCoherentGap : (signedOcc mask j).1 = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++
        capLeft ++ retained ++ capRight := by
      simpa only [hRetainedOutput, List.append_assoc] using hGap
    have hCoherentOutput : (words mask).toWord = retainedOutputHead ++ retained ++
        retainedOutputTail := by
      simpa only [retainedOutputHead, retainedOutputTail, hCoherentGap, List.append_assoc] using
          hWordJ
    have hCoherentLeftOutput : (words (mask.filter (fun k => k ≤ i))).toWord =
        retainedOutputHead ++ retained ++ retainedSourceTail := by
      simpa only [retainedOutputHead, retainedSourceTail, List.append_assoc] using
        hRetainedLeftWord hRetainedNonempty
    have hCropHeldStart : (signedOcc mask i).1.length ≤ outsideLeft.length := by
      simp only [outsideLeft, List.length_append]
      omega
    have hCropHeldEnd : outsideLeft.length + 14 * rotated.toWord.length ≤
        (signedOcc mask j).1.length + (signedOcc mask j).2.1.length := by
      have hMul := Nat.mul_le_mul_right a.toWord.length hN
      simp only [outsideLeft, List.length_append, hPeriodLength]
      omega
    have hNotWhollyLeft : ¬retainedSourceHead.length + retained.length ≤ L.toWord.length := by
      intro hWholly
      exact current_marker_product_coherent_source_prefix_contradiction (hRun := hRun)
        hm hn hbound hr hprev A rotated b hA hPrimitive hCyclic hAbsent hb
        (show (List.replicate 15 b.toWord).flatten <+: rotated.toWord from ⟨H,
            hBlock.symm⟩).isInfix
        L.toWord (Q.toWord ++ R.toWord) (U.toWord ++ X.toWord)
        (by simpa only [List.append_assoc] using hprepared.word)
        (by simpa only [List.append_assoc] using hprepared.left)
        mask i j i hIChoice retainedSourceHead retained retainedSourceTail capLeft capRight
        hCoherentSource hWholly
        (by simp only [retainedSourceHead, List.length_append]; omega)
        hCoherentGap hCapLeft hCapRight outsideLeft outsideRight hWord hCropHeldStart
            hCropHeldEnd hSmall14
    have hNotWhollyRight : ¬retained.length + retainedSourceTail.length ≤ R.toWord.length := by
      intro hWholly
      exact current_marker_product_coherent_source_suffix_contradiction (hRun := hRun)
        hm hn hbound hr hprev hSourceSmall B rotated b hB hPrimitive hCyclic hAbsent hb
        (show (List.replicate 15 b.toWord).flatten <+: rotated.toWord from ⟨H,
            hBlock.symm⟩).isInfix
        R.toWord (L.toWord ++ Q.toWord) (X⁻¹.toWord ++ V.toWord)
        (by simpa only [List.append_assoc] using hprepared.word)
        (by simpa only [List.append_assoc] using hprepared.right)
        mask i j j hJChoice retainedSourceHead retained retainedSourceTail capLeft capRight
        hCoherentSource hWholly
        (by simp only [retainedSourceTail, List.length_append]; omega)
        hCoherentGap hCapLeft hCapRight outsideLeft outsideRight hWord hCropHeldStart
            hCropHeldEnd hSmall14
    -- Choose the good phase once, retaining its intrinsic exclusions.
    -- Its endpoint count can subsequently be reused at the stopping owners.
    obtain ⟨localPre, hLocalPre⟩ := List.prefix_of_prefix_length_le
      (show (signedOcc mask i).1 <+: (words mask).toWord from
        ⟨(signedOcc mask i).2.1 ++ (signedOcc mask i).2.2,
          by simpa only [List.append_assoc] using hWordI.symm⟩)
      (show outsideOriginalLeft <+: (words mask).toWord from
        ⟨(List.replicate N a.toWord).flatten ++ outsideOriginalRight,
          by simpa only [List.append_assoc] using hOriginalWord.symm⟩)
      hOriginalBrackets.1
    have hRightLength : (signedOcc mask j).2.2.length ≤ outsideOriginalRight.length := by
      have hWordLength := congrArg List.length (hWordJ.symm.trans hOriginalWord)
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hWordLength
      omega
    obtain ⟨localPost, hLocalPost⟩ := List.suffix_of_suffix_length_le
      (show (signedOcc mask j).2.2 <:+ (words mask).toWord from
        ⟨(signedOcc mask j).1 ++ (signedOcc mask j).2.1, hWordJ.symm⟩)
      (show outsideOriginalRight <:+ (words mask).toWord from
        ⟨outsideOriginalLeft ++ (List.replicate N a.toWord).flatten, hOriginalWord.symm⟩)
      hRightLength
    have hLiteralPowerCut : (signedOcc mask i).2.1 ++ G ++ (signedOcc mask j).2.1 =
        localPre ++ (List.replicate N a.toWord).flatten ++ localPost := by
      apply List.append_cancel_left (as := (signedOcc mask i).1)
      apply List.append_cancel_right (bs := (signedOcc mask j).2.2)
      simpa only [← hLocalPre, ← hLocalPost, List.append_assoc] using
        hActualSpanWord.symm.trans hOriginalWord
    have hActualRightContext : (signedOcc mask i).2.2 =
        G ++ (signedOcc mask j).2.1 ++ (signedOcc mask j).2.2 := by
      apply List.append_cancel_left (as := (signedOcc mask i).1 ++ (signedOcc mask i).2.1)
      simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
    exact choose_the_retained_phase
      m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
      hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost hCore rotated cropLeft
      cropRight D E z hQ hD hE hz hSource hSourceSmall Ns lengths cores
      coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners choice hRun hFinalBound hOriginalWord hWord
      first hFirst i j hi hj hij hEligibleI hEligibleJ hNoInterior hIChoice hJChoice
      hJAfterL hIBeforeR hPeriodLength hOriginalBrackets hWordI hWordJ I hPeriodI J hPeriodJ
      hFirstTwo hLastTwo hActualIEnd hActualJStart G hGap capLeft retained capRight lostLeft
      lostRight hCapLeft hCapRight hRetainedPosition hActualSpanWord hRetainedInside
      hCoherentSource hCoherentGap hCoherentOutput hCoherentLeftOutput hNotWhollyLeft
      hNotWhollyRight localPre hLocalPre localPost hLocalPost hLiteralPowerCut
      hActualRightContext

end

section

variable
    (originalPre : List (Fin m × Bool)) (originalPost : List (Fin m × Bool))
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (b : FreeGroup (Fin m)) (rotated : FreeGroup (Fin m)) (cropLeft : List (Fin m × Bool))
    (cropRight : List (Fin m × Bool))
    (H : List (Fin m × Bool)) (hb : b ^ n ∈ relators n (r + 1))
    (hCrop : a.toWord = cropLeft ++ cropRight)
    (hRotatedCut : rotated.toWord = cropRight ++ cropLeft)
    (hBlock : rotated.toWord = (List.replicate 15 b.toWord).flatten ++ H)
    (hPrimitive : IsPrimitive rotated) (hCyclic : IsCyclicallyCanonical n (r + 1 - 1) rotated)
    (hAbsent : rotated ^ n ∉ ⋃ j, ⋃ (_ : j ≤ r + 1), relators n j)


private abbrev PreparedRegionProductConstraints : Prop :=
    ∀ (_hCropLength : cropLeft.length ≤ a.toWord.length)
    (_ : ¬∃ L' u R',
        L' ≠ [] ∧
          R' ≠ [] ∧
            IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14
      rotated.toWord).flatten) L' u R' ∧
              ∃ d J,
                d ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J d.toWord).flatten ∧ 78 *
      d.toWord.length ≤ u.length)
    (D : FreeGroup (Fin m)) (E : FreeGroup (Fin m)) (z : List (Fin m × Bool))
    (_ : Q.toWord = D.toWord ++ z ++ E.toWord)
    (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D.toWord)
    (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E.toWord)
    (_ : z = [] ∨ ∃ b K, b ^ n ∈ relators n (r + 1) ∧ z <+: (List.replicate K
      b.toWord).flatten)
    (_ : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord)
    (_ : RankFreePeriodicMiddleHypotheses m n (r + 1) Q.toWord D.toWord z E.toWord)
    (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C) (Ns : ℕ)
    (lengths : Fin Ns → ℕ)
    (cores : Fin Ns → List (Fin m × Bool)) (coreRoots : Fin Ns → FreeGroup (Fin m))
    (words : Finset (Fin Ns) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (familyLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (signedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (sideCores : Fin Ns → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (cost : Fin Ns → Bool → Bool → Bool → ℚ)
    (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft : Fin Ns → Bool → Prop) (allowedRight : Fin Ns → Bool → Prop)
    (minimum : Fin Ns → Bool → Bool × Bool)
    (corners : Fin Ns → Bool → Finset (Fin Ns)) (choice : ℕ → Bool)
    (_ : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots words familyOcc
      familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft
      allowedRight minimum corners choice)
    (_ : W = words (Finset.univ.filter (fun i : Fin Ns => choice i.val = true)))
    (_ : (Finset.univ.filter (fun i : Fin Ns => choice i.val = true)) = ∅ ∧ p = L ∧ q = R ∨
      ∃ (i j : Fin Ns) (P Qᵢ Pⱼ Q : FreeGroup (Fin m)),
        i ∈ (Finset.univ.filter (fun i : Fin Ns => choice i.val = true)) ∧
          j ∈ (Finset.univ.filter (fun i : Fin Ns => choice i.val = true)) ∧
            (∀ k ∈ (Finset.univ.filter (fun i : Fin Ns => choice i.val = true)), i ≤ k ∧ k ≤ j) ∧
              RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words {i})
                  (familyOcc ∅ i).1
      (familyOcc ∅ i).2.1
                  (familyOcc ∅ i).2.2 (familyRoots ∅ i) P Qᵢ ∧
                RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words {j})
                    (familyOcc ∅ j).1
      (familyOcc ∅ j).2.1
                    (familyOcc ∅ j).2.2 (familyRoots ∅ j) Pⱼ Q ∧
                  (∀ T ⊆ (Finset.univ.filter (fun i : Fin Ns => choice i.val = true)), i ∈ T →
                      P.toWord <+: (words T).toWord)
      ∧
                    (∀ T ⊆ (Finset.univ.filter (fun i : Fin Ns => choice i.val = true)), j ∈ T →
                        Q.toWord <:+ (words
      T).toWord) ∧
                      p.toWord <+: L.toWord ∧
                        p.toWord <+: P.toWord ∧
                          (p = L ∨ p = P) ∧ q.toWord <:+ R.toWord ∧ q.toWord <:+ Q.toWord ∧ (q
      = R ∨ q = Q)),
    let mask : Finset (Fin Ns) := {k | choice (↑k : ℕ) = true}
    ∀ (_ : ∀ k ∈ mask, choice (↑k : ℕ) = true),
    ∀ (_ : ∀ (T : Finset (Fin Ns)), ∀ k ∈ T, 47 * (signedRoots T k).toWord.length ≤ (signedOcc
      T k).2.1.length),
    ∀ (_ : ∀ (k : Fin Ns), (↑(signedOcc mask k).2.1.length : ℚ) ≤ ((↑n : ℚ) / 2 + 46) *
      (↑(lengths k) : ℚ)),
    ∀ (_ : ∀ k ∈ mask,
      (signedOcc mask k).2.1.length < 78 * lengths k →
        ∃ l ∈ mask,
          ∃ q ∈ mask,
            l ⋖ k ∧
              k ⋖ q ∧
                interacts l k ∧
                  interacts k q ∧
                    78 * lengths l ≤ (signedOcc mask l).2.1.length ∧ 78 * lengths q ≤
      (signedOcc mask q).2.1.length),
    ∀ (_ : (List.replicate 14 rotated.toWord).flatten <:+: M₃.toWord),
    let outsideOriginalLeft : List (Fin m × Bool) := p.toWord ++ originalPre
    let outsideOriginalRight : List (Fin m × Bool) := originalPost ++ q.toWord
    ∀ (_ : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N a.toWord).flatten ++
      outsideOriginalRight),
    let outsideLeft : List (Fin m × Bool) := outsideOriginalLeft ++ cropLeft
    let outsideRight : List (Fin m × Bool) := (List.replicate (N - 15) rotated.toWord).flatten
      ++ cropRight ++ outsideOriginalRight
    ∀ (_ : (words mask).toWord = outsideLeft ++ (List.replicate 14 rotated.toWord).flatten ++
      outsideRight),
    N < 15

include m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB
    hprepared hframe a ha hnot N hcyclic hN hinterior c hrel hmarker originalPre originalPost
    hCore b rotated cropLeft cropRight H hb hCrop hRotatedCut hBlock hPrimitive hCyclic hAbsent
    in
private theorem contradiction_of_prepared_region :
    PreparedRegionProductConstraints m n r triangles C L Q R W p q M₃ a N originalPre
      originalPost rotated cropLeft cropRight := by
  unfold PreparedRegionProductConstraints
  intro _hCropLength hSmall14 D E z hQ hD hE hz hSource hMiddle hSourceSmall Ns lengths cores
    coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc
    signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft
    allowedRight minimum corners choice hRun hOutput hRegion
  classical
  intro mask hChoices hProcessedLong hFinalBound hNeighbors hPowerSaved outsideOriginalLeft
    outsideOriginalRight hOriginalWord outsideLeft outsideRight hWord
  rcases hRegion with ⟨hEmpty, hp, hq⟩ |
      ⟨first, last, PF, QF, PG, QG, hFirst, hLast, hMaskBounds, hChosenFirst, hChosenLast,
        _hPrefixPersistent, _hSuffixPersistent, _hpL, _hpPF, hpCases, _hqR, _hqQG, hqCases⟩
  · have hWC : W = C := hOutput.trans (by rw [hEmpty, hRun.family.source])
    have hQWord : M₃.toWord = Q.toWord := by
      apply List.append_cancel_left (as := L.toWord)
      apply List.append_cancel_right (bs := R.toWord)
      have hFrameWord := hframe.word
      rw [hWC, hp, hq] at hFrameWord
      exact hFrameWord.symm.trans hprepared.word
    have hBound := hMiddle.power_exponent_lt_six hm hn hbound (by omega) hCore
      rotated b hPrimitive hCyclic hAbsent hb
      ((isCyclicPowerSubword_iff b rotated).mpr ⟨0, by
        simpa only [List.rotate_zero] using (show (List.replicate 15 b.toWord).flatten <+:
            rotated.toWord from
          ⟨H, hBlock.symm⟩).isInfix⟩) 14
      (by simpa only [hQWord] using hPowerSaved)
    omega
  · obtain ⟨i, j, hi, hj, hij, hEligibleI, hEligibleJ, hNoInterior, hIChoice, hJChoice, hStart,
      hEnd,
        hJAfterL, hIBeforeR, hStraddling⟩ :=
      actual_current_marker_product_power_has_straddling_source_pair (hRun := hRun)
        hm hn hbound hr hprev hSourceSmall A B hA hB
        L.toWord D.toWord z E.toWord R.toWord (U.toWord ++ X.toWord) (X⁻¹.toWord ++ V.toWord)
        hSource (by simpa only [List.append_assoc] using hprepared.left)
        (by simpa only [List.append_assoc] using hprepared.right) hD hE hz hProcessedLong
        mask hChoices hFinalBound hNeighbors first last hFirst hLast hMaskBounds PF QF PG QG
            hChosenFirst hChosenLast
        rotated b hPrimitive hCyclic hAbsent hb (show (List.replicate 15 b.toWord).flatten <+:
            rotated.toWord from
          ⟨H, hBlock.symm⟩).isInfix outsideLeft outsideRight hWord
        (by rcases hpCases with hp | hp
            · left; simp only [outsideLeft, outsideOriginalLeft, hp, List.length_append]; omega
            · right; simp only [outsideLeft, outsideOriginalLeft, hp, List.length_append]; omega)
        (by rcases hqCases with hq | hq
            · left; simp only [outsideRight, outsideOriginalRight, hq, List.length_append]; omega
            · right; simp only [outsideRight, outsideOriginalRight, hq, List.length_append];
                omega) hSmall14
    have hPeriodLength : rotated.toWord.length = a.toWord.length := by
      rw [hRotatedCut, hCrop]
      simp only [List.length_append, Nat.add_comm]
    have hOriginalBrackets := actual_crop_pair_brackets_the_original_foreign_power (hRun := hRun)
      hm hn hbound hr hprev mask a ha hcyclic hnot N (by omega)
      outsideOriginalLeft outsideOriginalRight hOriginalWord hinterior i j
      (by simpa only [(hRun.signed.side mask i).period_length] using hEligibleI)
      (by simpa only [(hRun.signed.side mask j).period_length] using hEligibleJ)
      (by
        have hCropLength := congrArg List.length hCrop
        simp only [outsideLeft, List.length_append] at hStart
        simp only [List.length_append] at hCropLength
        omega)
      (by
        simp only [outsideLeft, List.length_append, hPeriodLength] at hEnd
        omega)
    have haPos : 0 < a.toWord.length := List.length_pos_iff.mpr
      (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    have hWordI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side mask i).maximal).2.1
    have hWordJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side mask j).maximal).2.1
    obtain ⟨I, hPeriodI⟩ := (hRun.signed.side mask i).fractional
    obtain ⟨J, hPeriodJ⟩ := (hRun.signed.side mask j).fractional
    have hFirstTwo : (words mask).toWord = outsideOriginalLeft ++
        (List.replicate 2 a.toWord).flatten ++
          ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight) := by
      rw [hOriginalWord]
      conv_lhs => rw [show N = 2 + (N - 2) by omega,
        List.replicate_add, List.flatten_append]
      simp only [List.append_assoc]
    have hActualIEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots mask i) ha hcyclic hnot
      (hRun.signed.side mask i).relator 2 I (words mask) outsideOriginalLeft
      (List.replicate 2 a.toWord).flatten
      ((List.replicate (N - 2) a.toWord).flatten ++ outsideOriginalRight)
      (signedOcc mask i).1 (signedOcc mask i).2.1 (signedOcc mask i).2.2
      hFirstTwo hWordI (List.infix_refl _)
      (by rw [PowerRemainder.length_flatten_replicate]) hPeriodI hOriginalBrackets.1
    have hLastTwo : (words mask).toWord =
        (outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten) ++
          (List.replicate 2 a.toWord).flatten ++ outsideOriginalRight := by
      rw [hOriginalWord]
      conv_lhs => rw [show N = (N - 2) + 2 by omega,
        List.replicate_add, List.flatten_append]
      simp only [List.append_assoc]
    have hActualJStart := rank_fractional_occurrence_starts_after_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots mask j) ha hcyclic hnot
      (hRun.signed.side mask j).relator 2 J (words mask)
      (outsideOriginalLeft ++ (List.replicate (N - 2) a.toWord).flatten)
      (List.replicate 2 a.toWord).flatten outsideOriginalRight
      (signedOcc mask j).1 (signedOcc mask j).2.1 (signedOcc mask j).2.2
      hLastTwo hWordJ (List.infix_refl _)
      (by rw [PowerRemainder.length_flatten_replicate]) hPeriodJ
      (by
        simp only [List.length_append, PowerRemainder.length_flatten_replicate]
        have hSplit : N * a.toWord.length =
            (N - 2) * a.toWord.length + 2 * a.toWord.length := by
          rw [← Nat.add_mul, show N - 2 + 2 = N by omega]
        rw [Nat.add_assoc, ← hSplit]
        exact hOriginalBrackets.2)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      at hActualIEnd hActualJStart
    have hActualDisjoint : (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤
        (signedOcc mask j).1.length := by
      have hMul := Nat.mul_le_mul_right a.toWord.length (show 2 ≤ N - 2 by omega)
      omega
    obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le
      (show (signedOcc mask i).1 ++ (signedOcc mask i).2.1 <+: (words mask).toWord from
        ⟨(signedOcc mask i).2.2, hWordI.symm⟩)
      (show (signedOcc mask j).1 <+: (words mask).toWord from
        ⟨(signedOcc mask j).2.1 ++ (signedOcc mask j).2.2,
          by simpa only [List.append_assoc] using hWordJ.symm⟩)
      (by simpa only [List.length_append] using hActualDisjoint)
    have hGap : (signedOcc mask j).1 =
        (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ G := by
      simpa only [List.append_assoc] using hG.symm
    have hSourceDisjoint : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        (familyOcc ∅ j).1.length := by
      rcases hStraddling with hLeft | hRight
      · omega
      · omega
    obtain ⟨oldGap, capLeft, retained, capRight, lostLeft, lostRight,
        hOldGap, hRetainedSource, hRetainedOutput, hCapLeft, hCapRight,
        hSourceRetained, hRetainedLeftWord, hRetainedPosition⟩ :=
      actual_current_marker_straddling_gap_crop_at_original_cuts (hRun := hRun)
        hm hn hbound hr hprev hProcessedLong L.toWord D.toWord z E.toWord R.toWord
        hSource mask i j hi hj hij hNoInterior hSourceDisjoint G hGap
    have hActualSpanWord : (words mask).toWord = (signedOcc mask i).1 ++
        ((signedOcc mask i).2.1 ++ G ++ (signedOcc mask j).2.1) ++ (signedOcc mask j).2.2 := by
      simpa only [hGap, List.append_assoc] using hWordJ
    have hOriginalPowerInSpan : (List.replicate N a.toWord).flatten <:+:
        (signedOcc mask i).2.1 ++ G ++ (signedOcc mask j).2.1 := by
      apply isInfix_of_literal_interval_containment (words mask).toWord
        outsideOriginalLeft (List.replicate N a.toWord).flatten outsideOriginalRight
        (signedOcc mask i).1 ((signedOcc mask i).2.1 ++ G ++ (signedOcc mask j).2.1)
        (signedOcc mask j).2.2 hOriginalWord hActualSpanWord hOriginalBrackets.1
      have hLength := congrArg List.length hGap
      simp only [List.length_append, PowerRemainder.length_flatten_replicate]
        at hLength ⊢
      omega
    exact contradiction_of_retained_region
      m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V p q hA hB hprepared a ha
      hnot N hcyclic hN hinterior c hrel hmarker
      originalPre originalPost hCore b rotated cropLeft
      cropRight H hb hBlock hPrimitive hCyclic hAbsent _hCropLength hSmall14 D E z hQ hD hE hz
      hSource hSourceSmall Ns lengths cores coreRoots words familyOcc familyRoots familyLeft
      familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores
      sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice hRun
      hFinalBound hOriginalWord hWord first hFirst i j hi hj hij hEligibleI hEligibleJ
      hNoInterior hIChoice hJChoice hJAfterL hIBeforeR hPeriodLength hOriginalBrackets hWordI
      hWordJ I hPeriodI J hPeriodJ hFirstTwo hLastTwo hActualIEnd hActualJStart G hGap capLeft
      retained capRight lostLeft lostRight hRetainedOutput hCapLeft hCapRight hSourceRetained
      hRetainedLeftWord hRetainedPosition hActualSpanWord hOriginalPowerInSpan

end

end rank_product_winner_small_interior_power_bound_via_actual_marker

open rank_product_winner_small_interior_power_bound_via_actual_marker

include hm hn hbound hr hprev in
theorem rank_product_winner_small_interior_power_bound_via_actual_marker
    (_hnormal : RankNormalizationHypotheses m n (r + 1))
    (_hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hwinner : IsRankWinnerOutput n (r + 1) C W)
    (hframe : RankAffectedProductFrameHypotheses (triangles := triangles) m n (r + 1) A B p₀ q₀ X
        C L R W p q M₁ M₂ M₃)
    (_hselected_old : ∃ e₁ e₂ e₃ : FreeGroup (Fin m),
      triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i)) (N : ℕ)
    (hpower : (List.replicate N a.toWord).flatten <:+: M₃.toWord)
    (hcyclic : IsCyclicallyCanonical n r a) (hN : 15 ≤ N)
    (hinterior : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (c : FreeGroup (Fin m)) (_hc : IsPrimitive c)
    (_hccyc : FreeGroup.IsCyclicallyReduced c.toWord)
    (hrel : c ^ n ∈ relators n (r + 1)) (hmarker : IsCyclicPowerSubword c a) :
    N < 15 := by
  classical
  have hPowerOriginalSaved := hpower
  obtain ⟨originalPre, originalPost, hObservedOriginal⟩ := hpower
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  obtain ⟨b, rotated, cropLeft, cropRight, H, hb, hCrop, hRotatedCut, hBlock,
      hRotated, hPrimitive, hCyclic, hAbsent, _hCropLength, hCropPower⟩ :=
    exists_good_cyclic_marker_crop hm hn hbound (by omega) hCore a c ha hcyclic hnot
      hrel ((isCyclicPowerSubword_iff c a).mp hmarker)
  have hPowerCut := hCropPower N (by omega)
  have hFourteen : (List.replicate 14 rotated.toWord).flatten <:+:
      (List.replicate N a.toWord).flatten := by
    refine ⟨cropLeft, (List.replicate (N - 15) rotated.toWord).flatten ++ cropRight, ?_⟩
    rw [hPowerCut, show N - 1 = 14 + (N - 15) by omega,
      List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hPower14 := hFourteen.trans hPowerOriginalSaved
  have hWord14 : (FreeGroup.mk (List.replicate 14 rotated.toWord).flatten).toWord =
      (List.replicate 14 rotated.toWord).flatten := by
    rw [FreeGroup.toWord_mk, (hCyclic.cyclicallyReduced.flatten_replicate 14).isReduced.reduce_eq]
  have hSmall14 : ¬(∃ L' u R' : List (Fin m × Bool), L' ≠ [] ∧ R' ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate 14 rotated.toWord).flatten)
          L' u R' ∧
      ∃ d : FreeGroup (Fin m), ∃ J : ℕ, d ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length) := by
    rintro ⟨L', u, R', hL, hR, hMax, d, J, hd, hPeriod, hLong⟩
    have hLocalWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
    rw [hWord14] at hLocalWord
    have hTarget : (a ^ N).toWord = (cropLeft ++ L') ++ u ++
        (R' ++ (List.replicate (N - 15) rotated.toWord).flatten ++ cropRight) := by
      rw [word_pow_of_cyclicallyReduced a hcyclic.cyclicallyReduced N, hPowerCut,
        show N - 1 = 14 + (N - 15) by omega, List.replicate_add, List.flatten_append,
        hLocalWord]
      simp only [List.append_assoc]
    have hMaxOriginal := hMax.of_same_neighbors m n hm hn hbound (r + 1) hCore
      (FreeGroup.mk (List.replicate 14 rotated.toWord).flatten) (a ^ N)
      L' u R' (cropLeft ++ L') (R' ++ (List.replicate (N - 15) rotated.toWord).flatten ++ cropRight)
      hTarget (by simp only [List.getLast?_append_of_ne_nil cropLeft hL])
      (by simp only [List.head?_append_of_ne_nil R' hR, List.append_assoc])
    apply hinterior
    exact ⟨cropLeft ++ L', u, R' ++ (List.replicate (N - 15) rotated.toWord).flatten ++ cropRight,
      fun h => hL (List.append_eq_nil_iff.mp h).2,
      fun h => hR (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1,
      hMaxOriginal, d, J, hd, hPeriod, hLong⟩
  obtain ⟨D, E, z, hQ, hD, hE, hz⟩ := hprepared.middle
  have hSource : C.toWord = L.toWord ++ D.toWord ++ z ++ E.toWord ++ R.toWord := by
    rw [hprepared.word, hQ]
    simp only [List.append_assoc]
  have hMiddle : RankFreePeriodicMiddleHypotheses m n (r + 1) Q.toWord D.toWord z E.toWord := by
    refine ⟨hQ, hD, hE, ?_⟩
    rcases hz with hEmpty | ⟨d, J, hd, hPeriod⟩
    · exact Or.inl hEmpty
    · exact Or.inr ⟨d, J, hd, hPeriod.isInfix⟩
  have h92 : (46 : ℚ) + 46 = 92 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℚ))
      (show 46 + 46 = 92 from rfl)
  have hSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 92) C := by
    simpa only [add_assoc, h92] using hprepared.bounded
  have hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C := by
    intro h
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    exact hSmall (h.mono_threshold (by linarith))
  obtain ⟨Ns, lengths, cores, coreRoots, words, familyOcc, familyRoots,
      familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
      signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
      allowedLeft, allowedRight, minimum, corners, choice, hRun, hOutput, hRegion⟩ :=
    hframe.affected.run
  let mask := Finset.univ.filter (fun k : Fin Ns => choice k.val = true)
  have hChoices (k : Fin Ns) (hk : k ∈ mask) : choice k.val = true := (Finset.mem_filter.mp hk).2
  have hSourceWide : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 92) (words ∅) := by
    rw [hRun.family.source]
    exact hSmall
  have hSourceCost (k : Fin Ns) : cost k false false false ≤ (n : ℚ) / 2 + 92 := by
    have hLength := (hRun.signed.side ∅ k).length_le_of_no_large_rank_power
      (Nat.succ_pos 490 |>.trans_le hbound) (Nat.succ_pos r) ((n : ℚ) / 2 + 92) hSourceWide
    have hRow : ((signedOcc ∅ k).2.1.length : ℚ) / (lengths k : ℚ) = cost k false false false := by
      simpa using rank_certification_measure_of_choice hRun.tables (fun _ => false) k
    rw [← hRow]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos k))).mpr hLength
  have hProcessedLong (T : Finset (Fin Ns)) (k : Fin Ns) (hk : k ∈ T) :
      47 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length := by
    rw [(hRun.signed.side T k).period_length]
    exact (prepared_processed_length_gt_fortyseven hRun.tables
      hbound k (hSourceCost k) T hk).le
  have hOutputProperties := (rank_winner_output_laws_succ m n hm hn hbound r hr triangles
      hprev).output_properties
    C W hprepared.canonical hSourceSmall hwinner
  have hOutputCanonical : W ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hOutputProperties.1
  have hActualOutputBound : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) (words mask) := by
    simpa only [hOutput] using hOutputProperties.2.1
  have hFinalBound (k : Fin Ns) : ((signedOcc mask k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ) :=
    (hRun.signed.side mask k).length_le_of_no_large_rank_power
      (by omega) (by omega) ((n : ℚ) / 2 + 46) hActualOutputBound
  have hLargeOriginal (k : Fin Ns) (hk : k ∈ mask)
      (hShort : (signedOcc mask k).2.1.length < 78 * lengths k) :
      ((n : ℚ) - 169) * (familyRoots ∅ k).toWord.length < ((familyOcc ∅ k).2.1.length : ℚ) := by
    have hLarge := rank_ineligible_processed_original_gt hRun.tables mask k hk hShort false false
    have hRow : ((signedOcc ∅ k).2.1.length : ℚ) / (lengths k : ℚ) = cost k false false false := by
      have hempty (j : Fin Ns) : j ∈ (∅ : Finset (Fin Ns)) ↔ false = true := by
        simp only [Finset.notMem_empty, Bool.false_eq_true]
      exact rank_certification_measure_of_mask hRun.tables ∅ k false false false
        (hempty k) (fun j _ => hempty j) (fun j _ => hempty j)
    rw [← hRow] at hLarge
    have hBody := ((hRun.signed.side ∅ k).unprocessed (Finset.notMem_empty k))
    have hLen := (hRun.signed.side ∅ k).period_length
    rw [hBody.2] at hLen
    have h := (lt_div_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos k))).mp hLarge
    simpa only [hBody.1, hLen] using h
  have hUniqueShort (i : Fin Ns) (hi : i ∈ mask)
      (hShortI : (signedOcc mask i).2.1.length < 78 * lengths i)
      (j : Fin Ns) (hj : j ∈ mask)
      (hShortJ : (signedOcc mask j).2.1.length < 78 * lengths j) : i = j := by
    have hActive (k : Fin Ns) : k ∈ Finset.univ \ (∅ : Finset (Fin Ns)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, Finset.notMem_empty k⟩
    have hStage := hRun.family.stage ∅
    obtain ⟨I, hFracI⟩ := hStage.fractional i (hActive i)
    obtain ⟨J, hFracJ⟩ := hStage.fractional j (hActive j)
    have hSame := hprepared.large_marks_eq hm hn hbound (Nat.succ_le_succ hr)
      (fun q hq => hprev q (by simpa only [Nat.succ_sub_one] using hq)) hA hB
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
      (by simpa only [hRun.family.source] using hStage.maximal i (hActive i))
      (by simpa only [hRun.family.source] using hStage.maximal j (hActive j))
      (familyRoots ∅ i) (familyRoots ∅ j) (hStage.relator i (hActive i)) (hStage.relator j
          (hActive j))
      I J hFracI hFracJ (hLargeOriginal i hi hShortI) (hLargeOriginal j hj hShortJ)
    exact hRun.family.ordered.injective (congrArg List.length hSame.1)
  have hNeighbors := prepared_short_has_linked_eligible_neighbors
    hRun.signed hRun.tables hRun.policy hRun.family.graph hbound mask hSourceCost hUniqueShort
  have hPowerSaved := hPower14
  let outsideOriginalLeft := p.toWord ++ originalPre
  let outsideOriginalRight := originalPost ++ q.toWord
  have hOriginalWord : (words mask).toWord = outsideOriginalLeft ++
      (List.replicate N a.toWord).flatten ++ outsideOriginalRight := by
    rw [← hOutput]
    simpa only [outsideOriginalLeft, outsideOriginalRight, ← hObservedOriginal, List.append_assoc]
      using hframe.word
  let outsideLeft := outsideOriginalLeft ++ cropLeft
  let outsideRight := (List.replicate (N - 15) rotated.toWord).flatten ++ cropRight ++
      outsideOriginalRight
  have hWord : (words mask).toWord = outsideLeft ++ (List.replicate 14 rotated.toWord).flatten ++
      outsideRight := by
    rw [hOriginalWord, hPowerCut, show N - 1 = 14 + (N - 15) by omega,
      List.replicate_add, List.flatten_append]
    simp only [outsideLeft, outsideRight, List.append_assoc]
  exact contradiction_of_prepared_region
    m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ hA hB
    hprepared hframe a ha hnot N hcyclic hN hinterior c hrel hmarker
    originalPre originalPost hCore b rotated cropLeft
    cropRight H hb hCrop hRotatedCut hBlock hPrimitive hCyclic hAbsent _hCropLength hSmall14 D
    E z hQ hD hE hz hSource hMiddle hSourceSmall Ns lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
    corners choice hRun hOutput hRegion hChoices hProcessedLong hFinalBound hNeighbors
    hPowerSaved hOriginalWord hWord

end
end BurnsideX.Proof

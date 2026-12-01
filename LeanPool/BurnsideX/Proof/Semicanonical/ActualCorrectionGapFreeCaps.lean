/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CorrectionGapFreeCaps
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamilyInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion
public import LeanPool.BurnsideX.ART.Turns.FiniteLocality

/-! # Free caps in the gap of a signed correction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_signed_right_gap_has_one_free_cap_and_old_factor
    {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hij : i < j)
    (hTargetLong : 47 * (signedRoots T j).toWord.length ≤ (signedOcc T j).2.1.length)
    (Q : List (Fin m × Bool))
    (hSourceGaps : ∀ M : List (Fin m × Bool),
      (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M → M <:+: Q)
    (G : List (Fin m × Bool))
    (hGap : (signedOcc (insert i T) j).1 =
      (signedOcc (insert i T) i).1 ++ (signedOcc (insert i T) i).2.1 ++ G) :
    ∃ P Z : List (Fin m × Bool), G = P ++ Z ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: P) ∧ Z <:+: Q := by
  classical
  have hiActive : i ∈ Finset.univ \ T := by
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using hi
  have hStage := hFamily.stage T
  have hUnprocessed := (hSigned.side T i).unprocessed hi
  obtain ⟨K, hPeriod⟩ := hStage.fractional i hiActive
  have hOld := hSigned.processed_diagram (insert i T) i (Finset.mem_insert_self i T)
  have hOld' : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n s (familyOcc T i).1
        ((familyRoots T i ^ n)⁻¹ * FreeGroup.mk (familyOcc T i).2.1).toWord
        (words (insert i T)) p d₁ d₂ d₃ e (signedRoots (insert i T) i) middle tail
        (signedOcc (insert i T) i) (familyRoots T i).toWord.length := by
    simpa only [Finset.erase_insert hi, hStage.period_length i hiActive] using hOld
  obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hOldDiagram⟩ := hOld'
  obtain ⟨p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle,
      hD, hE, hLeft, hRight, hRaw, hWord, hStart, hEnd⟩ :=
    exists_full_rank_complement_diagram m n hm hn hbound s hs hprev
      (words T) (words (insert i T)) (familyRoots T i) hStage.canonical
      (hStage.relator i hiActive) (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      K (hStage.maximal i hiActive) hPeriod (hStage.sixteen_periods hiActive)
      (hStage.upper_le_n_sub_fortysix hiActive) (hFamily.face T i hiActive).2.1
      p₀ d₀₁ d₀₂ d₀₃ e₀ (signedRoots (insert i T) i) middle₀ tail₀
      (signedOcc (insert i T) i) hOldDiagram
  have hOwnWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hStage.maximal i hiActive)).2.1
  have hTargetWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side T j).maximal).2.1
  have hOutput : (words (insert i T)).toWord = (p.toWord ++ d₃.toWord) ++ middle ++
      e₃.toWord ++ q.toWord := by simpa only [List.append_assoc] using hWord
  have hNewTarget : IsMaximalRankOccurrence n s (words (insert i T))
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 (signedOcc T j).2.2 := by
    simpa only [((hSigned.face T i hi j (ne_of_gt hij)).after_context hij).1] using
      (hSigned.side (insert i T) j).maximal
  have hOwnEnd : (p.toWord ++ d₃.toWord).length + middle.length ≤
      (signedOcc (insert i T) i).1.length + (signedOcc (insert i T) i).2.1.length := by
    simpa only [List.length_append] using hEnd
  have hFreeIncoming (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n s) :
      ¬(List.replicate 15 b.toWord).flatten <:+: e₂.toWord :=
    not_rank_power_fifteen_in_free_fragment n s (by omega) hs e₂ hE.free.2.1
      e₂.toWord (List.infix_refl _) b hb
  have hFreeOutgoing (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n s) :
      ¬(List.replicate 15 b.toWord).flatten <:+: e₃.toWord :=
    not_rank_power_fifteen_in_free_fragment n s (by omega) hs e₃ hE.free.2.2
      e₃.toWord (List.infix_refl _) b hb
  obtain ⟨J, hTargetPeriod⟩ := (hSigned.side T j).fractional
  have hOwnPrefix : (familyOcc T i).1 ++ (familyOcc T i).2.1 <+: (words T).toWord :=
    ⟨(familyOcc T i).2.2, hOwnWord.symm⟩
  have hTargetPrefix : (signedOcc T j).1 <+: (words T).toWord :=
    ⟨(signedOcc T j).2.1 ++ (signedOcc T j).2.2,
      by simpa only [List.append_assoc] using hTargetWord.symm⟩
  by_cases hDisjoint : (familyOcc T i).1.length + (familyOcc T i).2.1.length ≤ (signedOcc T
      j).1.length
  · obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le hOwnPrefix hTargetPrefix
      (by simpa only [List.length_append] using hDisjoint)
    have hSourceGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M := by
      simpa only [hUnprocessed.1, List.append_assoc] using hM.symm
    have hContext : (familyOcc T i).2.2 = M ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
      apply List.append_cancel_left (as := (familyOcc T i).1 ++ (familyOcc T i).2.1)
      simpa only [← hM, List.append_assoc] using hOwnWord.symm.trans hTargetWord
    have hSourceTarget : IsMaximalRankOccurrence n s (words T)
        (((familyOcc T i).1 ++ (familyOcc T i).2.1) ++ M)
        (signedOcc T j).2.1 (signedOcc T j).2.2 := by
      simpa only [← hM] using (hSigned.side T j).maximal
    obtain ⟨P, Z, hG, hP, hZ⟩ := correction_right_gap_has_free_cap_and_source_factor
      hm hn hbound hs hprev (words T) (words (insert i T)) (signedRoots T j)
      ((familyOcc T i).1 ++ (familyOcc T i).2.1) M (signedOcc T j).2.1 (signedOcc T j).2.2
      e₂.toWord q.toWord (p.toWord ++ d₃.toWord) middle e₃.toWord
      (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 G
      (hSigned.side T j).relator J hTargetPeriod (by omega) hSourceTarget
      (hFreeIncoming _ (hSigned.side T j).relator) hFreeOutgoing (hRight.symm.trans hContext)
      hOutput hNewTarget hOwnEnd hGap
    exact ⟨P, Z, hG, hP, hZ.trans (hSourceGaps M hSourceGap)⟩
  · have hStart : (familyOcc T i).1.length < (signedOcc T j).1.length := by
      simpa only [hUnprocessed.1] using hSigned.ordered T hij
    have hEndOrder := (show IsMaximalRankOccurrence _ _ _ _ _ _ from hStage.maximal i
        hiActive).end_lt_of_start_lt (words T)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
      (hSigned.side T j).maximal hStart
    have hOverlap := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from hStage.maximal i
        hiActive).end_le_start_add_sixteen m n hm hn hbound s
      hs hprev (words T) (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2 (hSigned.side T j).maximal
      (familyRoots T i) (signedRoots T j) (hStage.relator i hiActive) (hSigned.side T j).relator
      K J hPeriod hTargetPeriod hStart).2
    obtain ⟨head, hHead⟩ := List.prefix_of_prefix_length_le hTargetPrefix hOwnPrefix
      (by simp only [List.length_append]; omega)
    have hSourceLength := congrArg List.length (hOwnWord.symm.trans hTargetWord)
    simp only [List.length_append] at hSourceLength
    obtain ⟨z, hz⟩ := List.suffix_of_suffix_length_le
      (show (signedOcc T j).2.2 <:+ (words T).toWord from
        ⟨(signedOcc T j).1 ++ (signedOcc T j).2.1, hTargetWord.symm⟩)
      (show (familyOcc T i).2.2 <:+ (words T).toWord from
        ⟨(familyOcc T i).1 ++ (familyOcc T i).2.1, hOwnWord.symm⟩) (by omega)
    have hRightCut : (familyOcc T i).2.2 = z ++ (signedOcc T j).2.2 := hz.symm
    have hBodyCut : (signedOcc T j).2.1 = head ++ z := by
      apply List.append_cancel_right (bs := (signedOcc T j).2.2)
      apply List.append_cancel_left (as := (signedOcc T j).1)
      simpa only [← hHead, hRightCut, List.append_assoc] using hTargetWord.symm.trans hOwnWord
    have hHeadLength := congrArg List.length hHead
    have hBodyLength := congrArg List.length hBodyCut
    simp only [List.length_append] at hHeadLength hBodyLength
    have hzLong : 15 * (signedRoots T j).toWord.length ≤ z.length := by omega
    obtain ⟨b, I, hb, hbLength, hAligned⟩ := exists_aligned_rank_period
      m n hm hn hbound s hs hprev (signedRoots T j) (hSigned.side T j).relator z J
      ((show z <:+: (signedOcc T j).2.1 from
        ⟨head, [], by simpa only [List.append_nil] using hBodyCut.symm⟩).trans
            hTargetPeriod.isInfix)
    have hNewStart := target_start_before_output_cap_end_of_consumed_free_gap
      hm hn hbound hs hprev (words (insert i T)) b [] z (signedOcc T j).2.2 e₂.toWord q.toWord
      ((p.toWord ++ d₃.toWord) ++ middle) e₃.toWord
      (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 hb I hAligned
      (by simpa only [hbLength] using hzLong) (hFreeIncoming b hb)
      (by simpa only [List.nil_append] using hRight.symm.trans hRightCut)
      (by simpa only [List.append_assoc] using hOutput) hNewTarget (by simp)
    have hNewWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp hNewTarget).2.1
    have hGapWord : (words (insert i T)).toWord =
        ((signedOcc (insert i T) i).1 ++ (signedOcc (insert i T) i).2.1) ++ G ++
          ((signedOcc (insert i T) j).2.1 ++ (signedOcc T j).2.2) := by
      simpa only [hGap, List.append_assoc] using hNewWord
    have hGapLength := congrArg List.length hGap
    simp only [List.length_append] at hNewStart hGapLength
    have hGCap : G <:+: e₃.toWord := isInfix_of_literal_interval_containment
      (words (insert i T)).toWord
      ((signedOcc (insert i T) i).1 ++ (signedOcc (insert i T) i).2.1) G
      ((signedOcc (insert i T) j).2.1 ++ (signedOcc T j).2.2)
      ((p.toWord ++ d₃.toWord) ++ middle) e₃.toWord q.toWord hGapWord
      (by simpa only [List.append_assoc] using hOutput)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    exact ⟨G, [], by simp only [List.append_nil],
      fun b hb hSub => hFreeOutgoing b hb (hSub.trans hGCap), List.nil_infix⟩

theorem rank_signed_left_gap_has_old_factor_and_one_free_cap
    {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hj : j ∉ T) (hij : i < j)
    (hTargetLong : 47 * (signedRoots T i).toWord.length ≤ (signedOcc T i).2.1.length)
    (Q : List (Fin m × Bool))
    (hSourceGaps : ∀ M : List (Fin m × Bool),
      (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M → M <:+: Q)
    (G : List (Fin m × Bool))
    (hGap : (signedOcc (insert j T) j).1 =
      (signedOcc (insert j T) i).1 ++ (signedOcc (insert j T) i).2.1 ++ G) :
    ∃ Z S : List (Fin m × Bool), G = Z ++ S ∧ Z <:+: Q ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: S) := by
  classical
  have hFamilyInv := rank_certification_family_inv hm hn hbound hs hprev hFamily
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound hs hprev hFamily hSigned
  have hMirror (U : Finset (Fin N)) : (U.image Fin.rev).image Fin.rev = U := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hjInv : j.rev ∉ T.image Fin.rev := by
    intro hMem
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hMem
    exact hj (Fin.rev_injective hkj ▸ hk)
  have hijInv : j.rev < i.rev := by
    change N - (j.val + 1) < N - (i.val + 1)
    have := j.isLt
    change i.val < j.val at hij
    omega
  have hInvPeriod := (hSignedInv.side (T.image Fin.rev) i.rev).period_length
  dsimp only at hInvPeriod
  simp only [hMirror, Fin.rev_rev] at hInvPeriod
  have hInvLength : ((FreeGroup.mk (signedOcc T i).2.1)⁻¹ * (signedRoots T i)⁻¹ *
      FreeGroup.mk (signedOcc T i).2.1).toWord.length = (signedRoots T i).toWord.length :=
    hInvPeriod.trans (hSigned.side T i).period_length.symm
  have hTailGap (U : Finset (Fin N)) (M : List (Fin m × Bool))
      (hM : (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ M) :
      (signedOcc U i).2.2 = M ++ (signedOcc U j).2.1 ++ (signedOcc U j).2.2 := by
    have hWordI := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side U i).maximal).2.1
    have hWordJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side U j).maximal).2.1
    apply List.append_cancel_left (as := (signedOcc U i).1 ++ (signedOcc U i).2.1)
    simpa only [hM, List.append_assoc] using hWordI.symm.trans hWordJ
  have hGapInv : FreeGroup.invRev (signedOcc (insert j T) i).2.2 =
      FreeGroup.invRev (signedOcc (insert j T) j).2.2 ++
        FreeGroup.invRev (signedOcc (insert j T) j).2.1 ++ FreeGroup.invRev G := by
    simpa only [FreeGroup.invRev_append, List.append_assoc] using
      congrArg FreeGroup.invRev (hTailGap (insert j T) G hGap)
  obtain ⟨P, Z, hWordInv, hP, hZ⟩ :=
    rank_signed_right_gap_has_one_free_cap_and_old_factor hm hn hbound hs hprev
      hFamilyInv hSignedInv (T.image Fin.rev) j.rev i.rev hjInv hijInv
      (by simpa only [hMirror, Fin.rev_rev, FreeGroup.invRev_length, hInvLength] using hTargetLong)
      (FreeGroup.invRev Q)
      (by
        intro M hM
        dsimp only at hM
        simp only [hMirror, Fin.rev_rev] at hM
        have hContext := congrArg FreeGroup.invRev hM
        simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] at hContext
        have hWordI := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side T i).maximal).2.1
        have hWordJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side T j).maximal).2.1
        have hOldGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
            FreeGroup.invRev M := by
          apply List.append_cancel_right (bs := (signedOcc T j).2.1 ++ (signedOcc T j).2.2)
          simpa only [hContext, List.append_assoc] using hWordJ.symm.trans hWordI
        simpa only [FreeGroup.invRev_invRev] using invRev_isInfix (hSourceGaps _ hOldGap))
      (FreeGroup.invRev G)
      (by simpa only [Finset.image_insert, hMirror, Fin.rev_rev] using hGapInv)
  refine ⟨FreeGroup.invRev Z, FreeGroup.invRev P, ?_, ?_, ?_⟩
  · simpa only [FreeGroup.invRev_invRev, FreeGroup.invRev_append] using congrArg FreeGroup.invRev
      hWordInv
  · simpa only [FreeGroup.invRev_invRev] using invRev_isInfix hZ
  · intro b hb hSub
    have hbInv : b⁻¹ ^ n ∈ relators n s := by
      simpa only [inv_pow] using relators_inv_of_core n s (by omega) hs hprev (b ^ n) hb
    apply hP b⁻¹ hbInv
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv, FreeGroup.invRev_invRev] using
      invRev_isInfix hSub

section TwoHeld

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hFamily hSigned

private theorem full_gap_iff_of_outside_face
    (T : Finset (Fin N)) (i j k : Fin N) (hij : i < j) (hk : k ∉ T)
    (hOutside : k < i ∨ j < k) (G : List (Fin m × Bool)) :
    ((signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G ↔
      (signedOcc (insert k T) j).1 = (signedOcc (insert k T) i).1 ++
        (signedOcc (insert k T) i).2.1 ++ G) := by
  have hTailGap (U : Finset (Fin N)) :
      (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G ↔
        (signedOcc U i).2.2 = G ++ (signedOcc U j).2.1 ++ (signedOcc U j).2.2 := by
    have hWordI := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side U i).maximal).2.1
    have hWordJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side U j).maximal).2.1
    constructor
    · intro hGap
      apply List.append_cancel_left (as := (signedOcc U i).1 ++ (signedOcc U i).2.1)
      simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
    · intro hGap
      apply List.append_cancel_right (bs := (signedOcc U j).2.1 ++ (signedOcc U j).2.2)
      simpa only [hGap, List.append_assoc] using hWordJ.symm.trans hWordI
  rcases hOutside with hki | hjk
  · have hkj := hki.trans hij
    have hNonedge : ¬E k j := by
      intro hEdge
      rcases (hFamily.graph k j).mp hEdge with hCover | hCover
      · have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
        change k.val + 1 = j.val at hStep
        change k.val < i.val at hki
        change i.val < j.val at hij
        omega
      · exact lt_asymm hkj hCover.lt
    have hFaceI := hSigned.face T k hk i (ne_of_gt hki)
    have hFaceJ := hSigned.face T k hk j (ne_of_gt hkj)
    rw [hTailGap T, hTailGap (insert k T), (hFaceI.after_context hki).1,
      (hFaceJ.after_context hkj).1, (hFaceJ.noninteracting hNonedge).1]
  · have hik := hij.trans hjk
    have hNonedge : ¬E k i := by
      intro hEdge
      rcases (hFamily.graph k i).mp hEdge with hCover | hCover
      · exact lt_asymm hik hCover.lt
      · have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hCover)
        change i.val + 1 = k.val at hStep
        change i.val < j.val at hij
        change j.val < k.val at hjk
        omega
    have hFaceI := hSigned.face T k hk i (ne_of_lt hik)
    have hFaceJ := hSigned.face T k hk j (ne_of_lt hjk)
    rw [(hFaceI.before_context hik).1, (hFaceJ.before_context hjk).1,
      (hFaceI.noninteracting hNonedge).1]

theorem rank_signed_gap_has_two_free_caps_and_original_gap_factor
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (hProcessedLong : ∀ T : Finset (Fin N), ∀ k ∈ T,
      47 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length)
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k) (Q : List (Fin m × Bool))
    (hSourceGaps : ∀ M : List (Fin m × Bool),
      (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ M → M <:+: Q)
    (G : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G) :
    ∃ P Z S : List (Fin m × Bool), G = P ++ Z ++ S ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: P) ∧ Z <:+: Q ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: S) := by
  classical
  have hEmptyFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: ([] : List (Fin m × Bool)) := by
    intro b hb hSub
    have hLength := hSub.length_le
    have hPos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n s (by omega) hs b hb).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
    simp only [PowerRemainder.length_flatten_replicate, List.length_nil] at hLength
    omega
  have hOriginalLong (k : Fin N) :
      47 * (signedRoots ∅ k).toWord.length ≤ (signedOcc ∅ k).2.1.length := by
    have hOriginal := (hSigned.side ∅ k).unprocessed (Finset.notMem_empty k)
    have hLong := (hFamily.original_bounds k).1
    rw [← (hFamily.stage ∅).period_length k (by simp)] at hLong
    simpa only [hOriginal.1, hOriginal.2] using
      (Nat.mul_le_mul_right (familyRoots ∅ k).toWord.length (by omega : 47 ≤ 78)).trans hLong
  let selected := T.filter (fun k => k = i ∨ k = j)
  have hSelected : selected ⊆ {i, j} := by
    intro k hk
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hk).2
  have hLocal := finite_subset_locality (fun k : Fin N => k = i ∨ k = j) T
    (fun U => (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G)
    (fun U _ k hk hNot => by
      have hOutside : k < i ∨ j < k := by
        rcases hNoInterior k (Finset.mem_sdiff.mp hk).1 with hki | hjk
        · exact Or.inl (lt_of_le_of_ne hki (fun h => hNot (Or.inl h)))
        · exact Or.inr (lt_of_le_of_ne hjk (fun h => hNot (Or.inr h.symm)))
      exact propext (full_gap_iff_of_outside_face hFamily hSigned U i j k hij
        (Finset.mem_sdiff.mp hk).2 hOutside G).symm)
    T (Finset.Subset.refl T)
  have hPairGap : (signedOcc selected j).1 = (signedOcc selected i).1 ++
      (signedOcc selected i).2.1 ++ G := by
    rw [← hLocal]
    exact hGap
  by_cases hi : i ∈ selected
  · by_cases hj : j ∈ selected
    · have hPair : selected = {i, j} := Finset.Subset.antisymm hSelected (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hi
        · exact hj)
      have hFinalGap : (signedOcc (insert j ({i} : Finset (Fin N))) j).1 =
          (signedOcc (insert j {i}) i).1 ++ (signedOcc (insert j {i}) i).2.1 ++ G := by
        simpa only [hPair, Finset.pair_comm] using hPairGap
      by_cases hMiddle : ∃ M : List (Fin m × Bool),
          (signedOcc {i} j).1 = (signedOcc {i} i).1 ++ (signedOcc {i} i).2.1 ++ M
      · obtain ⟨M, hM⟩ := hMiddle
        obtain ⟨P₀, Z₀, hMWord, hP₀, hZ₀⟩ := rank_signed_right_gap_has_one_free_cap_and_old_factor
          hm hn hbound hs hprev hFamily hSigned ∅ i j (by simp) hij (hOriginalLong j)
          Q hSourceGaps M (by simpa only [Finset.insert_empty] using hM)
        obtain ⟨Z₁, S, hGWord, hZ₁, hS⟩ := rank_signed_left_gap_has_old_factor_and_one_free_cap
          hm hn hbound hs hprev hFamily hSigned {i} i j (by
            simpa only [Finset.mem_singleton] using hij.ne.symm)
          hij (hProcessedLong {i} i (Finset.mem_singleton_self i)) M
          (by
            intro M' hM'
            have hEq : M' = M := List.append_cancel_left (as := (signedOcc {i} i).1 ++ (signedOcc
                {i} i).2.1)
              (by simpa only [List.append_assoc] using hM'.symm.trans hM)
            simpa only [hEq] using List.infix_refl M) G hFinalGap
        obtain ⟨P, Z, empty, hParts, hP, hZ, hEmpty⟩ := exists_infix_three_parts Z₁ P₀ Z₀ []
          (by simpa only [hMWord, List.append_nil] using hZ₁)
        have hEmptyWord : empty = [] := List.length_eq_zero_iff.mp (by
          have hLength := hEmpty.length_le
          simp only [List.length_nil] at hLength
          omega)
        refine ⟨P, Z, S, ?_, fun b hb hSub => hP₀ b hb (hSub.trans hP), hZ.trans hZ₀, hS⟩
        simpa only [hParts, hEmptyWord, List.append_nil, List.append_assoc] using hGWord
      · obtain ⟨Z, S, hGWord, hZ, hS⟩ := rank_signed_left_gap_has_old_factor_and_one_free_cap
          hm hn hbound hs hprev hFamily hSigned {i} i j (by
            simpa only [Finset.mem_singleton] using hij.ne.symm)
          hij (hProcessedLong {i} i (Finset.mem_singleton_self i)) []
          (fun M hM => False.elim (hMiddle ⟨M, hM⟩)) G hFinalGap
        have hZEmpty : Z = [] := List.length_eq_zero_iff.mp (by
          have hLength := hZ.length_le
          simp only [List.length_nil] at hLength
          omega)
        exact ⟨[], [], S, by simpa only [hZEmpty, List.nil_append] using hGWord,
          hEmptyFree, List.nil_infix, hS⟩
    · have hSingle : selected = {i} := Finset.Subset.antisymm (by
        intro k hk
        rcases (show k = i ∨ k = j by simpa using hSelected hk) with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim (hj hk)) (Finset.singleton_subset_iff.mpr hi)
      obtain ⟨P, Z, hGWord, hP, hZ⟩ := rank_signed_right_gap_has_one_free_cap_and_old_factor
        hm hn hbound hs hprev hFamily hSigned ∅ i j (by simp) hij (hOriginalLong j)
        Q hSourceGaps G (by simpa only [hSingle, Finset.insert_empty] using hPairGap)
      exact ⟨P, Z, [], by simpa only [List.append_nil] using hGWord, hP, hZ, hEmptyFree⟩
  · by_cases hj : j ∈ selected
    · have hSingle : selected = {j} := Finset.Subset.antisymm (by
        intro k hk
        rcases (show k = i ∨ k = j by simpa using hSelected hk) with rfl | rfl
        · exact False.elim (hi hk)
        · exact Finset.mem_singleton_self _) (Finset.singleton_subset_iff.mpr hj)
      obtain ⟨Z, S, hGWord, hZ, hS⟩ := rank_signed_left_gap_has_old_factor_and_one_free_cap
        hm hn hbound hs hprev hFamily hSigned ∅ i j (by simp) hij (hOriginalLong i)
        Q hSourceGaps G (by simpa only [hSingle, Finset.insert_empty] using hPairGap)
      exact ⟨[], Z, S, by simpa only [List.nil_append] using hGWord, hEmptyFree, hZ, hS⟩
    · have hEmpty : selected = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        rcases (show k = i ∨ k = j by simpa using hSelected hk) with rfl | rfl
        · exact hi hk
        · exact hj hk
      exact ⟨[], G, [], by simp only [List.nil_append, List.append_nil], hEmptyFree,
        hSourceGaps G (by simpa only [hEmpty] using hPairGap), hEmptyFree⟩

end TwoHeld

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ActualCorrectionGapFreeCaps

/-! # Positions of caps and suffixes in a signed correction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_signed_right_gap_has_one_free_cap_and_source_suffix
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
    (M : List (Fin m × Bool))
    (hSourceGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M)
    (G : List (Fin m × Bool))
    (hGap : (signedOcc (insert i T) j).1 =
      (signedOcc (insert i T) i).1 ++ (signedOcc (insert i T) i).2.1 ++ G) :
    ∃ P Z : List (Fin m × Bool), G = P ++ Z ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: P) ∧
      Z <:+ M ∧ (Z ≠ [] → (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1) := by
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
  have hM : ((familyOcc T i).1 ++ (familyOcc T i).2.1) ++ M = (signedOcc T j).1 := by
    simpa only [hUnprocessed.1, List.append_assoc] using hSourceGap.symm
  have hContext : (familyOcc T i).2.2 = M ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (familyOcc T i).1 ++ (familyOcc T i).2.1)
    simpa only [← hM, List.append_assoc] using hOwnWord.symm.trans hTargetWord
  have hSourceTarget : IsMaximalRankOccurrence n s (words T)
      (((familyOcc T i).1 ++ (familyOcc T i).2.1) ++ M)
      (signedOcc T j).2.1 (signedOcc T j).2.2 := by
    simpa only [← hM] using (hSigned.side T j).maximal
  obtain ⟨P, Z, hG, hP, hZ, hBody⟩ := correction_right_gap_has_free_cap_and_source_suffix
    hm hn hbound hs hprev (words T) (words (insert i T)) (signedRoots T j)
    ((familyOcc T i).1 ++ (familyOcc T i).2.1) M (signedOcc T j).2.1 (signedOcc T j).2.2
    e₂.toWord q.toWord (p.toWord ++ d₃.toWord) middle e₃.toWord
    (signedOcc (insert i T) i).1 (signedOcc (insert i T) i).2.1
    (signedOcc (insert i T) j).1 (signedOcc (insert i T) j).2.1 G
    (hSigned.side T j).relator J hTargetPeriod (by omega) hSourceTarget
    (hFreeIncoming _ (hSigned.side T j).relator) hFreeOutgoing (hRight.symm.trans hContext)
    hOutput hNewTarget hOwnEnd hGap
  exact ⟨P, Z, hG, hP, hZ, hBody⟩

theorem rank_signed_left_gap_has_source_prefix_and_one_free_cap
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
    (M : List (Fin m × Bool))
    (hSourceGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M)
    (G : List (Fin m × Bool))
    (hGap : (signedOcc (insert j T) j).1 =
      (signedOcc (insert j T) i).1 ++ (signedOcc (insert j T) i).2.1 ++ G) :
    ∃ Z S : List (Fin m × Bool), G = Z ++ S ∧ Z <+: M ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: S) ∧
      (Z ≠ [] → (signedOcc (insert j T) i).2.1 = (signedOcc T i).2.1) := by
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
  have hSourceGapInv : FreeGroup.invRev (signedOcc T i).2.2 =
      FreeGroup.invRev (signedOcc T j).2.2 ++ FreeGroup.invRev (signedOcc T j).2.1 ++
        FreeGroup.invRev M := by
    simpa only [FreeGroup.invRev_append, List.append_assoc] using
      congrArg FreeGroup.invRev (hTailGap T M hSourceGap)
  obtain ⟨P, Z, hWordInv, hP, hZ, hBody⟩ :=
    rank_signed_right_gap_has_one_free_cap_and_source_suffix hm hn hbound hs hprev
      hFamilyInv hSignedInv (T.image Fin.rev) j.rev i.rev hjInv hijInv
      (by simpa only [hMirror, Fin.rev_rev, FreeGroup.invRev_length, hInvLength] using hTargetLong)
      (FreeGroup.invRev M)
      (by simpa only [hMirror, Fin.rev_rev] using hSourceGapInv)
      (FreeGroup.invRev G)
      (by simpa only [Finset.image_insert, hMirror, Fin.rev_rev] using hGapInv)
  refine ⟨FreeGroup.invRev Z, FreeGroup.invRev P, ?_, ?_, ?_, ?_⟩
  · simpa only [FreeGroup.invRev_invRev, FreeGroup.invRev_append] using congrArg FreeGroup.invRev
      hWordInv
  · simpa only [FreeGroup.invRev_invRev] using invRev_isSuffix hZ
  · intro b hb hSub
    have hbInv : b⁻¹ ^ n ∈ relators n s := by
      simpa only [inv_pow] using relators_inv_of_core n s (by omega) hs hprev (b ^ n) hb
    apply hP b⁻¹ hbInv
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv, FreeGroup.invRev_invRev] using
      invRev_isInfix hSub
  · intro hNonempty
    have hZNonempty : Z ≠ [] := by
      intro h
      apply hNonempty
      rw [h]
      rfl
    have hEqual := hBody hZNonempty
    dsimp only at hEqual
    simp only [Finset.image_insert, hMirror, Fin.rev_rev] at hEqual
    simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hEqual

end BurnsideX.Proof

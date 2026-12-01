/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.IsolatedTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSeparatedGuardBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # Actual isolated faces preserve both marked core cuts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Keep the position of the marker while placing it in the actual gap
between two marked maximal occurrences. -/
theorem isRankIsolatedToRight_of_positioned_marker
    {m n r : ℕ} (B c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (P Q L u R M v T : List (Fin m × Bool))
    (hWord : B.toWord = P ++ (List.replicate 15 c.toWord).flatten ++ Q)
    (hLeft : IsMaximalRankOccurrence n r B L u R)
    (hRight : IsMaximalRankOccurrence n r B M v T)
    (hBefore : L.length + u.length ≤ P.length)
    (hAfter : P.length + (List.replicate 15 c.toWord).flatten.length ≤ M.length) :
    IsRankIsolatedToRight n r B (L, u, R) (M, v, T) := by
  have hLeftWord := ((isMaximalRankOccurrence_iff n r B L u R).mp hLeft).2.1
  have hRightWord := ((isMaximalRankOccurrence_iff n r B M v T).mp hRight).2.1
  have hBeforePrefix : L ++ u <+: B.toWord := ⟨R, hLeftWord.symm⟩
  have hAfterPrefix : M <+: B.toWord :=
    ⟨v ++ T, by simpa only [List.append_assoc] using hRightWord.symm⟩
  obtain ⟨gap, hGap⟩ := List.prefix_of_prefix_length_le hBeforePrefix hAfterPrefix (by
    simp only [List.length_append]
    omega)
  have hGapLength := congrArg List.length hGap
  simp only [List.length_append] at hGapLength
  have hTail : R = gap ++ v ++ T := by
    apply List.append_cancel_left (as := L ++ u)
    simpa only [← hGap, List.append_assoc] using hLeftWord.symm.trans hRightWord
  have hGapWord : B.toWord = (L ++ u) ++ gap ++ (v ++ T) := by
    simpa only [hTail, List.append_assoc] using hLeftWord
  have hMarker : (List.replicate 15 c.toWord).flatten <:+: gap :=
    isInfix_of_literal_interval_containment B.toWord P (List.replicate 15 c.toWord).flatten Q
      (L ++ u) gap (v ++ T) hWord hGapWord
      (by simpa only [List.length_append] using hBefore)
      (by simp only [List.length_append]; omega)
  exact (isRankIsolatedToRight_iff n r B (L, u, R) (M, v, T)).mpr
    ⟨hLeft, hRight, gap, c, hc, hGap.symm, hTail, hMarker⟩

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles)

include hFamily hSigned hm hn hbound hr hprev

/-- Apply the existing isolated-turn theorem to the actual signed observer.
Its starting context and fixed core then identify both selected core cuts,
including when the observer's own bit has already been processed. -/
theorem rank_signed_core_cuts_eq_of_isolated_right_face
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hji : j < i)
    (hIso : IsRankIsolatedToRight n r (words T) (signedOcc T j) (familyOcc T i)) :
    (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1 ∧
      signedLeft (insert i T) j = signedLeft T j ∧
      signedRight (insert i T) j = signedRight T j := by
  classical
  have hiActive : i ∈ Finset.univ \ T := by
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using hi
  have hstage := hFamily.stage T
  obtain ⟨K, hperiod⟩ := hstage.fractional i hiActive
  have hlo := hstage.sixteen_periods hiActive
  have hhi := hstage.upper_le_n_sub_fortysix hiActive
  obtain ⟨tail, hnew⟩ := hIso.exists_left_occurrence_after_turn m n hm hn hbound r hr hprev
    (words T) (words (insert i T)) (familyRoots T i) hstage.canonical
    (hstage.relator i hiActive) (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
    (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2 K hperiod
    (by omega) (hhi.trans (Nat.mul_le_mul_right _ (by omega)))
    (hFamily.face T i hiActive).2.1
  have hface := hSigned.face T i hi j (ne_of_lt hji)
  have hbefore := hface.before_context hji
  have heq := maximalRankOccurrence_start_injOn n r (words (insert i T))
    (x₁ := signedOcc (insert i T) j) (x₂ := ((signedOcc T j).1, (signedOcc T j).2.1, tail))
    hface.maximal hnew (by dsimp only; rw [hbefore.1])
  have hbody : (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1 :=
    congrArg (fun x => x.2.1) heq
  have hown : (if j ∈ insert i T then true else false) = (if j ∈ T then true else false) := by
    simp only [Finset.mem_insert, show j ≠ i from ne_of_lt hji, false_or]
  have hdecomp := hSigned.core_decomposition (insert i T) j
  rw [hbody, hbefore.2, hown, hSigned.core_decomposition T j] at hdecomp
  have hright : signedRight (insert i T) j = signedRight T j := by
    exact (List.append_cancel_left hdecomp).symm
  exact ⟨hbody, hbefore.2, hright⟩

/-- The reflected geometric situation uses the same existing isolated-turn
construction. Equality of the unchanged ending context identifies the actual
maximal observer, and its fixed core identifies the other cut. -/
theorem rank_signed_core_cuts_eq_of_isolated_left_face
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hij : i < j)
    (hIso : IsRankIsolatedToRight n r (words T) (familyOcc T i) (signedOcc T j)) :
    (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1 ∧
      signedLeft (insert i T) j = signedLeft T j ∧
      signedRight (insert i T) j = signedRight T j := by
  classical
  have hiActive : i ∈ Finset.univ \ T := by
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using hi
  have hstage := hFamily.stage T
  obtain ⟨K, hperiod⟩ := hstage.fractional i hiActive
  have hlo := hstage.sixteen_periods hiActive
  have hhi := hstage.upper_le_n_sub_fortysix hiActive
  obtain ⟨_, _, gap, c, hc, hleft, hright, hgap⟩ :=
    (isRankIsolatedToRight_iff n r (words T) (familyOcc T i) (signedOcc T j)).mp hIso
  obtain ⟨B, head, _hturn, hB, hnew⟩ := exists_isolated_turn_preserving_right m n hm hn hbound r
      hr hprev
    (words T) (familyRoots T i) c hstage.canonical (hstage.relator i hiActive) hc
    (familyOcc T i).1 (familyOcc T i).2.1 gap (signedOcc T j).2.1 (signedOcc T j).2.2 K
    (by simpa only [hright] using hstage.maximal i hiActive)
    (by simpa only [hleft] using (hSigned.side T j).maximal) hperiod
    (by omega) (hhi.trans (Nat.mul_le_mul_right _ (by omega))) hgap
  have hBWord : B = words (insert i T) := hB.trans (by
    simpa only [hright] using (hFamily.face T i hiActive).2.1.symm)
  rw [hBWord] at hnew
  have hface := hSigned.face T i hi j (ne_of_gt hij)
  have hafter := hface.after_context hij
  have heq := maximalRankOccurrence_suffixLength_injOn n r (words (insert i T))
    (x₁ := signedOcc (insert i T) j) (x₂ := (head, (signedOcc T j).2.1, (signedOcc T j).2.2))
    hface.maximal hnew (by dsimp only; rw [hafter.1])
  have hbody : (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1 :=
    congrArg (fun x => x.2.1) heq
  have hown : (if j ∈ insert i T then true else false) = (if j ∈ T then true else false) := by
    simp only [Finset.mem_insert, show j ≠ i from ne_of_gt hij, false_or]
  have hdecomp := hSigned.core_decomposition (insert i T) j
  rw [hbody, hafter.2, hown, hSigned.core_decomposition T j] at hdecomp
  have hleft : signedLeft (insert i T) j = signedLeft T j := by
    exact (List.append_cancel_right (List.append_cancel_right hdecomp)).symm
  exact ⟨hbody, hleft, hafter.2⟩

/-- Two original guards control the actual processed left observer. A
third retained marker then separates it from the unchanged right original.
All output positions come from the same actual singleton face. -/
theorem rank_isolation_after_left_turn_of_separated_original_guards
    (hs : 2 ≤ r) (i j : Fin N) (hij : i < j)
    (first c d a : FreeGroup (Fin m))
    (hFirst : first ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (hd : d ^ n ∈ relators n r) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (r - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ r, relators n q))
    (basePrefix before between tail beforeThird afterThird : List (Fin m × Bool))
    (hBase : A.toWord = basePrefix ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hMarkers : (familyOcc ∅ i).2.2 = before ++ (List.replicate 15 first.toWord).flatten ++
      between ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hTail : tail = beforeThird ++ (List.replicate 15 d.toWord).flatten ++ afterThird ++
      (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
    (hRightCut : (familyOcc ∅ j).1 = basePrefix ++ (List.replicate 15 c.toWord).flatten ++
      beforeThird ++ (List.replicate 15 d.toWord).flatten ++ afterThird)
    (K : ℕ)
    (hSpan : between ++ (List.replicate 15 c.toWord).flatten <:+:
      (List.replicate K a.toWord).flatten)
    (hLong : 2 * a.toWord.length ≤ (between ++ (List.replicate 15 c.toWord).flatten).length) :
    IsRankIsolatedToRight n r (words ∅) (signedOcc ∅ i) (familyOcc ∅ j) ∧
      IsRankIsolatedToRight n r (words {i}) (signedOcc {i} i) (familyOcc {i} j) := by
  classical
  have hOldI := ((hSigned.side ∅ i).unprocessed (by simp)).1
  have hOldJ := ((hSigned.side ∅ j).unprocessed (by simp)).1
  have hMaxI := (hFamily.stage ∅).maximal i (by simp)
  have hMaxJ := (hFamily.stage ∅).maximal j (by simp)
  have hBase' : (words ∅).toWord = basePrefix ++ (List.replicate 15 c.toWord).flatten ++ tail := by
    simpa only [hFamily.source] using hBase
  have hOriginalWord := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp hMaxI).2.1
  have hOriginalLength := congrArg List.length (hOriginalWord.symm.trans hBase')
  simp only [hMarkers, List.length_append] at hOriginalLength
  have hIso : IsRankIsolatedToRight n r (words ∅) (signedOcc ∅ i) (familyOcc ∅ j) := by
    rw [hOldI]
    apply isRankIsolatedToRight_of_positioned_marker (words ∅) c hc basePrefix tail
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 hBase' hMaxI hMaxJ
    · omega
    · simp only [hRightCut, List.length_append]
      omega
  obtain ⟨outputHead, hOutput, hBounds⟩ :=
    rank_certification_guard_and_bounds_at_every_mask_of_original_markers hm hn hbound hs hprev
      hFamily hSigned {i} first c a hFirst ha hcan hnot basePrefix between tail K hBase
      (by intro k hk; have hki : k = i := Finset.mem_singleton.mp hk; subst k; exact ⟨before,
          hMarkers⟩)
      hSpan hLong {i} (Finset.Subset.refl _)
  have hIEnd := hBounds i (Finset.mem_singleton_self _)
  have hCuts := rank_signed_core_cuts_eq_of_isolated_left_face hFamily hSigned hm hn hbound hr hprev
    ∅ i j (by simp) hij (by simpa only [hOldI, hOldJ] using hIso)
  have hjNot : j ∉ ({i} : Finset (Fin N)) := by simp only [Finset.mem_singleton]; exact ne_of_gt hij
  have hNewJ := ((hSigned.side {i} j).unprocessed hjNot).1
  have hJBody : (familyOcc {i} j).2.1 = (familyOcc ∅ j).2.1 := by
    simpa only [Finset.insert_empty, hOldJ, hNewJ] using hCuts.1
  have hJRight : (familyOcc {i} j).2.2 = (familyOcc ∅ j).2.2 := by
    simpa only [Finset.insert_empty, hOldJ, hNewJ] using
      ((hSigned.face ∅ i (by simp) j (ne_of_gt hij)).after_context hij).1
  have hjActive : j ∈ Finset.univ \ ({i} : Finset (Fin N)) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hjNot
  have hMaxNewJ := (hFamily.stage {i}).maximal j hjActive
  have hNewWord := ((isMaximalRankOccurrence_iff n r (words {i}) _ _ _).mp hMaxNewJ).2.1
  have hJLeft : (familyOcc {i} j).1 = outputHead ++ (List.replicate 15 c.toWord).flatten ++
      beforeThird ++ (List.replicate 15 d.toWord).flatten ++ afterThird := by
    apply List.append_cancel_right (bs := (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
    simpa only [hJBody, hJRight, hTail, List.append_assoc] using hNewWord.symm.trans hOutput
  refine ⟨hIso, ?_⟩
  apply isRankIsolatedToRight_of_positioned_marker (words {i}) d hd
    (outputHead ++ (List.replicate 15 c.toWord).flatten ++ beforeThird)
    (afterThird ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
    (signedOcc {i} i).1 (signedOcc {i} i).2.1 (signedOcc {i} i).2.2
    (familyOcc {i} j).1 (familyOcc {i} j).2.1 (familyOcc {i} j).2.2
    (by simpa only [hTail, List.append_assoc] using hOutput)
    (hSigned.side {i} i).maximal hMaxNewJ
  · simp only [List.length_append] at hIEnd ⊢
    omega
  · simp only [hJLeft, List.length_append]
    omega

/-- Four actual isolated faces exclude every directed change of either
observer's marked cuts. Both directions are checked separately, so this uses
no reciprocity assertion about a directed effect. -/
theorem rank_pair_core_cuts_eq_of_actual_isolated_faces
    (i j : Fin N) (hij : i < j)
    (hLeft : ∀ T : Finset (Fin N), T ⊆ {i, j} → j ∉ T →
      IsRankIsolatedToRight n r (words T) (signedOcc T i) (familyOcc T j))
    (hRight : ∀ T : Finset (Fin N), T ⊆ {i, j} → i ∉ T →
      IsRankIsolatedToRight n r (words T) (familyOcc T i) (signedOcc T j)) :
    ∀ T : Finset (Fin N), T ⊆ {i, j} →
      (signedLeft T j = signedLeft (if i ∈ T then T.erase i else insert i T) j ∧
        signedRight T j = signedRight (if i ∈ T then T.erase i else insert i T) j) ∧
      (signedLeft T i = signedLeft (if j ∈ T then T.erase j else insert j T) i ∧
        signedRight T i = signedRight (if j ∈ T then T.erase j else insert j T) i) := by
  classical
  intro T hT
  constructor
  · by_cases hi : i ∈ T
    · have h := rank_signed_core_cuts_eq_of_isolated_left_face hFamily hSigned hm hn hbound hr hprev
        (T.erase i) i j (Finset.notMem_erase _ _) hij
        (hRight (T.erase i) ((Finset.erase_subset _ _).trans hT) (Finset.notMem_erase _ _))
      rw [Finset.insert_erase hi] at h
      simp only [ite_eq_left hi]
      exact h.2
    · have h := rank_signed_core_cuts_eq_of_isolated_left_face hFamily hSigned hm hn hbound hr hprev
        T i j hi hij (hRight T hT hi)
      simp only [ite_eq_right hi]
      exact ⟨h.2.1.symm, h.2.2.symm⟩
  · by_cases hj : j ∈ T
    · have h := rank_signed_core_cuts_eq_of_isolated_right_face hFamily hSigned hm hn hbound hr
        hprev
        (T.erase j) j i (Finset.notMem_erase _ _) hij
        (hLeft (T.erase j) ((Finset.erase_subset _ _).trans hT) (Finset.notMem_erase _ _))
      rw [Finset.insert_erase hj] at h
      simp only [ite_eq_left hj]
      exact h.2
    · have h := rank_signed_core_cuts_eq_of_isolated_right_face hFamily hSigned hm hn hbound hr
        hprev
        T j i hj hij (hLeft T hT hj)
      simp only [ite_eq_right hj]
      exact ⟨h.2.1.symm, h.2.2.symm⟩

/-- Apply the actual OR interaction law to the separately preserved cuts
on the four isolated faces. -/
theorem rank_no_essential_interaction_of_actual_isolated_faces
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (i j : Fin N) (hij : i < j)
    (hLeft : ∀ T : Finset (Fin N), T ⊆ {i, j} → j ∉ T →
      IsRankIsolatedToRight n r (words T) (signedOcc T i) (familyOcc T j))
    (hRight : ∀ T : Finset (Fin N), T ⊆ {i, j} → i ∉ T →
      IsRankIsolatedToRight n r (words T) (familyOcc T i) (signedOcc T j)) :
    ¬interacts i j := by
  intro hEssential
  obtain ⟨_hne, T, hT, hChange⟩ := (hPolicy.interaction i j).mp hEssential
  have hCuts := rank_pair_core_cuts_eq_of_actual_isolated_faces hFamily hSigned hm hn hbound hr
      hprev
    i j hij hLeft hRight T hT
  rcases hChange with hChange | hChange
  · rcases hChange with hChange | hChange
    · exact hChange (congrArg List.length hCuts.1.1)
    · exact hChange (congrArg List.length hCuts.1.2)
  · rcases hChange with hChange | hChange
    · exact hChange (congrArg List.length hCuts.2.1)
    · exact hChange (congrArg List.length hCuts.2.2)

end

end BurnsideX.Proof

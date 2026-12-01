/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedProductStoppingOwners
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedPostOwnerCorridorBudgets

/-! # Selecting owners for periodic phases in a prepared word -/

@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations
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
theorem rank_left_selected_phase_owner_with_budget
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (Hinput : FreeGroup (Fin m)) (hCanonical : Hinput ∈ canonicalWords n (r + 1))
    (T : Finset (Fin Ns)) (i j : Fin Ns) (hiT : i ∈ T) (hChoice : choice i.val = true)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (hILong : 78 * (signedRoots T i).toWord.length ≤ (signedOcc T i).2.1.length)
    (hActualBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (sourceHead outputHead Z sourceTail outputTail oldCut inputTail
      lostPrefix cap leftTail afterCut : List (Fin m × Bool))
    (hSource : C.toWord = sourceHead ++ Z ++ sourceTail)
    (hLeftOnly : (words (T.filter (fun k => k ≤ i))).toWord = outputHead ++ Z ++ sourceTail)
    (hFinal : (words T).toWord = outputHead ++ Z ++ outputTail)
    (hSourceHead : sourceHead = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix)
    (hOutputHead : outputHead = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ cap)
    (hCut : oldCut = sourceHead ++ leftTail)
    (hZ : Z = leftTail ++ afterCut) (hAfterCut : afterCut ≠ [])
    (hInput : Hinput.toWord = oldCut ++ inputTail)
    (hRight : oldCut.length < (familyOcc ∅ j).1.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (d : ℕ) (hd : d = 15 ∨ d = 30)
    (H foldPre foldPost : List (Fin m × Bool))
    (hBlock : a.toWord = (List.replicate d c.toWord).flatten ++ H)
    (hAvoid : ¬(List.replicate 15 c.toWord).flatten <:+: cap)
    (Nfold : ℕ) (hNfold : 9 ≤ Nfold)
    (hFoldWord : (words T).toWord = foldPre ++ (List.replicate Nfold a.toWord).flatten ++ foldPost)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate Nfold a.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hOrigin : (signedOcc T i).1.length ≤ foldPre.length)
    (phasePre phasePost : List (Fin m × Bool)) (M testedEnd : ℕ)
    (hPhase : (words T).toWord = phasePre ++ (List.replicate M a.toWord).flatten ++ phasePost)
    (hWindowEnd : phasePre.length + M * a.toWord.length ≤ testedEnd)
    (hHeldEnd : testedEnd ≤ (signedOcc T j).1.length + (signedOcc T j).2.1.length) :
    ∃ p : Fin Ns, i ≤ p ∧ p < j ∧
      (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤ oldCut.length ∧
      ((((Finset.range M).filter (fun k =>
        (signedOcc T i).1.length + (signedOcc T i).2.1.length ≤ phasePre.length + k *
            a.toWord.length ∧
        phasePre.length + k * a.toWord.length + (List.replicate d c.toWord).flatten.length ≤
          (outputHead ++ leftTail).length)).card ≤ 2 ∧ p = i) ∨ ∀ k : Fin Ns,
        (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldCut.length → k ≤ p) ∧
      78 * (signedRoots T p).toWord.length ≤ (signedOcc T p).2.1.length ∧
      (signedOcc T p).1.length ≤ foldPre.length ∧
      ((Finset.range M).filter (fun k =>
        (signedOcc T p).1.length + (signedOcc T p).2.1.length ≤ phasePre.length + k *
            a.toWord.length ∧
        phasePre.length + k * a.toWord.length + (List.replicate d c.toWord).flatten.length ≤
          (outputHead ++ leftTail).length)).card ≤ if d = 15 then 4 else 3 := by
  classical
  let marker := (List.replicate d c.toWord).flatten
  let half := (List.replicate 15 c.toWord).flatten
  let newCut := outputHead ++ leftTail
  let oldTail := afterCut ++ sourceTail
  let ownHead := (signedOcc T i).1 ++ (signedOcc T i).2.1
  have hSourceCut : C.toWord = oldCut ++ oldTail := by
    simpa only [hZ, hCut, oldTail, List.append_assoc] using hSource
  have hLeftCut : (words (T.filter (fun k => k ≤ i))).toWord = newCut ++ oldTail := by
    simpa only [newCut, oldTail, hZ, List.append_assoc] using hLeftOnly
  have hRetained : newCut <+: (words T).toWord :=
    ⟨afterCut ++ outputTail, by simpa only [newCut, hZ, List.append_assoc] using hFinal.symm⟩
  have hOriginalCut : oldCut =
      (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix ++ leftTail := by
    simp only [hCut, hSourceHead, List.append_assoc]
  have hActualCut : newCut =
      (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ cap ++ leftTail := by
    simp only [newCut, hOutputHead, List.append_assoc]
  have hIWhole : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ oldCut.length := by
    rw [hOriginalCut]
    simp only [List.length_append]
    omega
  have hij : i < j := by
    by_contra hNot
    have hStarts := hRun.family.ordered.monotone (show j ≤ i by omega)
    omega
  by_cases hShort : ((Finset.range M).filter (fun k =>
      (signedOcc T i).1.length + (signedOcc T i).2.1.length ≤ phasePre.length + k *
          a.toWord.length ∧
      phasePre.length + k * a.toWord.length + marker.length ≤ newCut.length)).card ≤ 2
  · refine ⟨i, le_rfl, hij, hIWhole, Or.inl ⟨hShort, rfl⟩, hILong, hOrigin, ?_⟩
    exact hShort.trans (by split_ifs <;> omega)
  have hCorridorWord : (words T).toWord = ownHead ++ (cap ++ leftTail) ++ (afterCut ++ outputTail)
      := by
    simpa only [ownHead, hOutputHead, hZ, List.append_assoc] using hFinal
  have hSpan : (List.replicate 2 a.toWord).flatten ++ marker <:+: cap ++ leftTail := by
    by_contra hNo
    have hBound := periodic_marker_count_le_of_forbidden_span a.toWord marker H (words T).toWord
      phasePre phasePost ownHead (cap ++ leftTail) (afterCut ++ outputTail) hBlock M 2
      hPhase hCorridorWord hNo
    apply hShort
    simpa only [marker, newCut, ownHead, hOutputHead, List.length_append, Nat.add_assoc] using
        hBound
  let markerRemainder := (List.replicate (d - 15) c.toWord).flatten
  have hMarkerSplit : marker = half ++ markerRemainder := by
    have hdLong : 15 ≤ d := by rcases hd with rfl | rfl <;> omega
    dsimp only [marker, half, markerRemainder]
    conv_lhs => rw [show d = 15 + (d - 15) from by omega]
    rw [List.replicate_add, List.flatten_append]
  have hBlockHalf : a.toWord = half ++ (markerRemainder ++ H) := by
    have h : a.toWord = marker ++ H := hBlock
    simpa only [hMarkerSplit, List.append_assoc] using h
  have hThree : half ++ (markerRemainder ++ H) ++ half ++ (markerRemainder ++ H) ++ half <:+:
      cap ++ leftTail := by
    have hInside : half ++ (markerRemainder ++ H) ++ half ++ (markerRemainder ++ H) ++ half <:+:
        (List.replicate 2 a.toWord).flatten ++ marker := by
      refine ⟨[], markerRemainder, ?_⟩
      simp only [hBlockHalf, hMarkerSplit, List.replicate_succ, List.replicate_zero,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append, List.append_assoc]
    exact hInside.trans hSpan
  obtain ⟨p, hip, hpj, hWhole, hLast, hLong, hStart⟩ :=
    exists_rank_left_prepared_last_whole_owner_with_eligible_folded_start hRun
      hm hn hbound hr hprev Hinput hCanonical T i j hiT hChoice hNoInterior hILong hActualBound
      sourceHead outputHead Z sourceTail outputTail oldCut inputTail lostPrefix cap leftTail
          afterCut
      hSource hLeftOnly hFinal hSourceHead hOutputHead hCut hZ hAfterCut hInput hRight
      a c ha hcan hnot hc (markerRemainder ++ H) foldPre foldPost hBlockHalf hAvoid hThree
      Nfold hNfold hFoldWord hSmall hOrigin
  refine ⟨p, hip, hpj, hWhole, Or.inr hLast, hLong, hStart, ?_⟩
  by_cases hSame : p = i
  · subst p
    rcases hd with rfl | rfl
    · have hBound := rank_capped_post_owner_corridor_marker_count_le_four_of_changed_prefix hRun
        hm hn hbound hr hprev Hinput hCanonical oldCut newCut oldTail inputTail lostPrefix cap
            leftTail
        hSourceCut hInput T i j hNoInterior hRight hLast hOriginalCut hActualCut hLeftCut hRetained
        hActualBound hChoice testedEnd hHeldEnd a c ha hcan hnot hc hAvoid
        a.toWord H phasePre phasePost (List.IsRotated.refl _) hBlock M hPhase hWindowEnd
      simpa only [ite_eq_left rfl, ite_true] using hBound
    · have hBound := rank_capped_prepared_owner_selected_marker_budget hRun
        hm hn hbound hr hprev Hinput hCanonical oldCut newCut oldTail inputTail lostPrefix cap
            leftTail
        hSourceCut hInput T i j hNoInterior hRight hLast hOriginalCut hActualCut hLeftCut hRetained
        hActualBound hChoice testedEnd hHeldEnd a c ha hcan hnot hc hAvoid 30 (Or.inr rfl)
        a.toWord H phasePre phasePost (List.IsRotated.refl _) hBlock M hPhase hWindowEnd
      simpa only [ite_eq_right (show (30 : ℕ) ≠ 15 by omega)] using hBound
  · have hip' : i < p := by omega
    exact rank_post_whole_prepared_owner_selected_marker_budget hRun
      hm hn hbound hr hprev Hinput hCanonical oldCut newCut oldTail inputTail hSourceCut hInput
      T i p j hip' hNoInterior hRight hWhole hLast hLeftCut hRetained hActualBound hChoice
      testedEnd hHeldEnd a c ha hcan hnot hc d hd a.toWord H phasePre phasePost
      (List.IsRotated.refl _) hBlock M hPhase hWindowEnd

end ActualPrefixStop
end BurnsideX.Proof

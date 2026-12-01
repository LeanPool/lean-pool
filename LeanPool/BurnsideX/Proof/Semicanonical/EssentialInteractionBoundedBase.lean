/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedSignedThreeGuards
public import LeanPool.BurnsideX.Proof.Semicanonical.RebasedWinnerSideBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedBodyGapLocality
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInteractionBodies

/-! # An actual bounded winner gap controls the original interaction policy -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At a lambda-bounded actual base, even a short signed ghost is a valid
endpoint for the three-guard obstruction. Outside faces move the SAME gap
to its two-label corner. Only the fixed base orientations need upper bounds.
The four actual corners then contradict the ORIGINAL policy, not a newly
defined or assumed rebased interaction relation. -/
theorem rank_no_essential_interaction_of_three_guards_at_bounded_base
    {m n r N : ℕ} {A : FreeGroup (Fin m)}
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
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (base : Finset (Fin N))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (i j : Fin N) (hij : i ⋖ j) (G : List (Fin m × Bool))
    (hGap : (signedOcc base j).1 = (signedOcc base i).1 ++ (signedOcc base i).2.1 ++ G)
    (c d e : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (hd : d ^ n ∈ relators n r) (he : e ^ n ∈ relators n r)
    (between₁ between₂ : List (Fin m × Bool))
    (hGuards : (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten <:+: G) : ¬interacts i j := by
  classical
  let T := base.filter (fun k => k = i ∨ k = j)
  let toggle := fun (U : Finset (Fin N)) (k : Fin N) =>
    if k ∈ U then U.erase k else insert k U
  let Ti := toggle T i
  let Tj := toggle T j
  have hne : i ≠ j := ne_of_lt hij.lt
  have hMemI : i ∈ T ↔ i ∈ base := by simp only [T, Finset.mem_filter, true_or, and_true]
  have hMemJ : j ∈ T ↔ j ∈ base := by simp only [T, Finset.mem_filter, or_true, and_true]
  have hPreserve (U : Finset (Fin N)) (k v : Fin N) (hvk : v ≠ k) :
      v ∈ toggle U k ↔ v ∈ U := by
    by_cases hk : k ∈ U <;> simp [toggle, hk, hvk]
  have hUpper := rank_certification_fixed_orientation_upper_of_base_bound hSigned hFamily.graph
    hbound hr base hBase
  have hUpperI := hUpper T i hMemI
  have hUpperJ := hUpper T j hMemJ
  have hUpperJTi := hUpper Ti j ((hPreserve T i j hne.symm).trans hMemJ)
  have hUpperITj := hUpper Tj i ((hPreserve T j i hne).trans hMemI)
  have hPairGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G :=
    (rank_signed_body_gap_iff_at_pair_mask hSigned hFamily.graph base i j hij G).mp hGap
  obtain ⟨before, after, hCut⟩ := hGuards
  have hG : G = before ++ (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after := by
    simpa only [List.append_assoc] using hCut.symm
  have hWordI := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hSigned.side T i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hSigned.side T j).maximal).2.1
  have hTail : (signedOcc T i).2.2 = G ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
    simpa only [hPairGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hMarker : (List.replicate 15 c.toWord).flatten <:+: G := by
    refine ⟨before, between₁ ++ (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after, ?_⟩
    simpa only [List.append_assoc] using hG.symm
  have hIso : IsRankIsolatedToRight n r (words T) (signedOcc T i) (signedOcc T j) :=
    (isRankIsolatedToRight_iff n r (words T) _ _).mpr
      ⟨(hSigned.side T i).maximal, (hSigned.side T j).maximal, G, c, hc, hPairGap, hTail, hMarker⟩
  have hIsoI := rank_isolation_after_bounded_left_toggle_of_three_signed_guards hFamily hSigned
    hm hn hbound hr hprev T i j hij.lt hUpperI G before between₁ between₂ after
      c d e hc hd he hPairGap hG
  have hIsoJ := rank_isolation_after_bounded_right_toggle_of_three_signed_guards hFamily hSigned
    hm hn hbound hr hprev T i j hij.lt hUpperJ G before between₁ between₂ after
      c d e hc hd he hPairGap hG
  have hBodyJ₀ := rank_signed_right_body_eq_after_bounded_isolated_left_toggle
    hSigned hm hn hbound hr hprev T i j hij.lt hUpperI hIso
  have hBodyI₀ := rank_signed_left_body_eq_after_bounded_isolated_right_toggle
    hSigned hm hn hbound hr hprev T i j hij.lt hUpperJ hIso
  have hBodyI₁ := rank_signed_left_body_eq_after_bounded_isolated_right_toggle
    hSigned hm hn hbound hr hprev Ti i j hij.lt hUpperJTi hIsoI
  have hBodyJ₁ := rank_signed_right_body_eq_after_bounded_isolated_left_toggle
    hSigned hm hn hbound hr hprev Tj i j hij.lt hUpperITj hIsoJ
  have hLJ₀ := congrArg List.length hBodyJ₀
  have hLI₀ := congrArg List.length hBodyI₀
  have hLI₁ := congrArg List.length hBodyI₁
  have hLJ₁ := congrArg List.length hBodyJ₁
  change (signedOcc (toggle T i) j).2.1.length = (signedOcc T j).2.1.length at hLJ₀
  change (signedOcc (toggle T j) i).2.1.length = (signedOcc T i).2.1.length at hLI₀
  change (signedOcc (toggle (toggle T i) j) i).2.1.length = (signedOcc (toggle T i) i).2.1.length
      at hLI₁
  change (signedOcc (toggle (toggle T j) i) j).2.1.length = (signedOcc (toggle T j) j).2.1.length
      at hLJ₁
  have hCases (U : Finset (Fin N)) (hU : U ⊆ {i, j}) :
      U = ∅ ∨ U = {i} ∨ U = {j} ∨ U = {i, j} := by
    rcases Finset.subset_singleton_iff.mp (Finset.subset_insert_iff.mp hU) with hErase | hErase
    · by_cases hi : i ∈ U
      · exact Or.inr (Or.inl (by simpa only [hErase, Finset.insert_empty] using
          (Finset.insert_erase hi).symm))
      · exact Or.inl (by simpa only [Finset.erase_eq_of_notMem hi] using hErase)
    · by_cases hi : i ∈ U
      · exact Or.inr (Or.inr (Or.inr (by simpa only [hErase] using (Finset.insert_erase hi).symm)))
      · exact Or.inr (Or.inr (Or.inl (by simpa only [Finset.erase_eq_of_notMem hi] using hErase)))
  have hT : T ⊆ {i, j} := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
  have hPair : ({j, i} : Finset (Fin N)) = {i, j} := Finset.pair_comm j i
  have hEraseI : ({i, j} : Finset (Fin N)).erase i = {j} :=
    Finset.erase_insert (by simpa only [Finset.mem_singleton] using hne)
  have hEraseJ : ({i, j} : Finset (Fin N)).erase j = {i} := by
    rw [← hPair]
    exact Finset.erase_insert (by simpa only [Finset.mem_singleton] using hne.symm)
  have hNoChange (U : Finset (Fin N)) (hU : U ⊆ {i, j}) :
      (signedOcc U j).2.1.length = (signedOcc (toggle U i) j).2.1.length ∧
      (signedOcc U i).2.1.length = (signedOcc (toggle U j) i).2.1.length := by
    rcases hCases T hT with hT | hT | hT | hT
    all_goals rw [hT] at hLJ₀ hLI₀ hLI₁ hLJ₁
    all_goals rcases hCases U hU with rfl | rfl | rfl | rfl
    all_goals simp [toggle, hne, hne.symm, hPair, hEraseI, hEraseJ] at hLJ₀ hLI₀ hLI₁ hLJ₁ ⊢
    all_goals omega
  intro hEssential
  obtain ⟨_, U, hU, hChange⟩ := (rank_winner_interaction_iff_body_change hSigned
    sequence interacts allowedLeft allowedRight hPolicy i j).mp hEssential
  rcases hNoChange U hU with ⟨hNoJ, hNoI⟩
  rcases hChange with hChange | hChange
  · exact hChange hNoJ
  · exact hChange hNoI

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ThreeGuardComplementTail
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationIsolatedPairCuts
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamilyInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion

/-! # Three original guards exclude an essential two-label interaction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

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

/-- Three disjoint initial guards leave the processed left label isolated
from the unchanged right original. The original upper bound comes from the
unprocessed stage; no upper bound on a complementary side is used. -/
theorem rank_isolation_after_left_turn_of_three_original_guards
    (i j : Fin N) (hij : i < j)
    (G before between₁ between₂ after : List (Fin m × Bool))
    (c d e : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (hd : d ^ n ∈ relators n r) (he : e ^ n ∈ relators n r)
    (hGap : (familyOcc ∅ j).1 = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ G)
    (hGuards : G = before ++ (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after) :
    IsRankIsolatedToRight n r (words {i}) (signedOcc {i} i) (familyOcc {i} j) := by
  classical
  have hStage := hFamily.stage ∅
  have hActive (k : Fin N) : k ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hOldJ := ((hSigned.side ∅ j).unprocessed (by simp)).1
  have hWordI := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
    (hStage.maximal i (hActive i))).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
    (hStage.maximal j (hActive j))).2.1
  have hRight : (familyOcc ∅ i).2.2 = G ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 := by
    apply List.append_cancel_left (as := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hMarker : (List.replicate 15 c.toWord).flatten <:+: G := by
    refine ⟨before, between₁ ++ (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after, ?_⟩
    simpa only [List.append_assoc] using hGuards.symm
  have hIso : IsRankIsolatedToRight n r (words ∅) (familyOcc ∅ i) (familyOcc ∅ j) :=
    (isRankIsolatedToRight_iff n r (words ∅) _ _).mpr
      ⟨hStage.maximal i (hActive i), hStage.maximal j (hActive j), G, c, hc, hGap, hRight, hMarker⟩
  have hCuts := rank_signed_core_cuts_eq_of_isolated_left_face hFamily hSigned hm hn hbound hr hprev
    ∅ i j (by simp) hij (by simpa only [hOldJ] using hIso)
  have hjNot : j ∉ ({i} : Finset (Fin N)) := by
    simpa only [Finset.mem_singleton] using ne_of_gt hij
  have hNewJ := ((hSigned.side {i} j).unprocessed hjNot).1
  have hJBody : (familyOcc {i} j).2.1 = (familyOcc ∅ j).2.1 := by
    simpa only [Finset.insert_empty, hOldJ, hNewJ] using hCuts.1
  have hJRight : (familyOcc {i} j).2.2 = (familyOcc ∅ j).2.2 := by
    simpa only [Finset.insert_empty, hOldJ, hNewJ] using
      ((hSigned.face ∅ i (by simp) j (ne_of_gt hij)).after_context hij).1
  obtain ⟨K, hPeriod⟩ := hStage.fractional i (hActive i)
  obtain ⟨p, d₁, d₂, d₃, e₀, middle, tail, hDiag⟩ :=
    hSigned.processed_diagram {i} i (Finset.mem_singleton_self _)
  simp only [Finset.erase_singleton] at hDiag
  have hDiag' : RankComplementDiagramHypotheses m n r (familyOcc ∅ i).1
      ((familyRoots ∅ i ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ i).2.1).toWord
      (words {i}) p d₁ d₂ d₃ e₀ (signedRoots {i} i) middle tail (signedOcc {i} i)
      (familyRoots ∅ i).toWord.length := by
    simpa only [hStage.period_length i (hActive i)] using hDiag
  obtain ⟨gap, hTail⟩ := exists_third_guard_after_actual_complement m n hm hn hbound r hr hprev
    (words ∅) (words {i}) (familyRoots ∅ i) hStage.canonical (hStage.relator i (hActive i))
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 K
      (hStage.maximal i (hActive i)) hPeriod
      (by simpa only [hStage.period_length i (hActive i)] using hStage.sixteen_periods (hActive i))
      (by
        simpa only [hStage.period_length i (hActive i)] using
          hStage.upper_le_n_sub_fortysix (hActive i))
      (by simpa only [Finset.insert_empty] using (hFamily.face ∅ i (hActive i)).2.1)
      p d₁ d₂ d₃ e₀ (signedRoots {i} i) middle tail (signedOcc {i} i) hDiag'
      c d e hc hd before between₁ between₂ (after ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
      (by simpa only [hGuards, List.append_assoc] using hRight)
  let Gnew := gap ++ (List.replicate 15 e.toWord).flatten ++ after
  have hTailNew : (signedOcc {i} i).2.2 = Gnew ++ (familyOcc {i} j).2.1 ++ (familyOcc
      {i} j).2.2 := by
    simpa only [Gnew, hJBody, hJRight, List.append_assoc] using hTail
  have hWordINew := ((isMaximalRankOccurrence_iff n r (words {i}) _ _ _).mp
    (hSigned.side {i} i).maximal).2.1
  have hWordJNew := ((isMaximalRankOccurrence_iff n r (words {i}) _ _ _).mp
    ((hFamily.stage {i}).maximal j (by simpa using hjNot))).2.1
  apply (isRankIsolatedToRight_iff n r (words {i}) _ _).mpr
  refine ⟨(hSigned.side {i} i).maximal, (hFamily.stage {i}).maximal j (by simpa using hjNot),
    Gnew, e, he, ?_, hTailNew, ?_⟩
  · apply List.append_cancel_right (bs := (familyOcc {i} j).2.1 ++ (familyOcc {i} j).2.2)
    simpa only [hTailNew, List.append_assoc] using hWordJNew.symm.trans hWordINew
  · exact ⟨gap, after, rfl⟩

/-- Reflection of the same actual family gives the other singleton face.
It uses the original right label's bound, not the processed observer's. -/
theorem rank_isolation_after_right_turn_of_three_original_guards
    (i j : Fin N) (hij : i < j)
    (G before between₁ between₂ after : List (Fin m × Bool))
    (c d e : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (hd : d ^ n ∈ relators n r) (he : e ^ n ∈ relators n r)
    (hGap : (familyOcc ∅ j).1 = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ G)
    (hGuards : G = before ++ (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after) :
    IsRankIsolatedToRight n r (words {j}) (familyOcc {j} i) (signedOcc {j} j) := by
  classical
  have hFamilyInv := rank_certification_family_inv hm hn hbound hr hprev hFamily
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound hr hprev hFamily hSigned
  have hStage := hFamily.stage ∅
  have hWordI := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
    (hStage.maximal i (by simp))).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
    (hStage.maximal j (by simp))).2.1
  have hRight : (familyOcc ∅ i).2.2 = G ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 := by
    apply List.append_cancel_left (as := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hGapInv : FreeGroup.invRev (familyOcc ∅ i).2.2 =
      FreeGroup.invRev (familyOcc ∅ j).2.2 ++ FreeGroup.invRev (familyOcc ∅ j).2.1 ++
          FreeGroup.invRev G := by
    simpa only [FreeGroup.invRev_append, List.append_assoc] using congrArg FreeGroup.invRev hRight
  have hcInv : c⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (c ^ n) hc
  have hdInv : d⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (d ^ n) hd
  have heInv : e⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (e ^ n) he
  have hInv := rank_isolation_after_left_turn_of_three_original_guards hFamilyInv hSignedInv
    hm hn hbound hr hprev j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    (FreeGroup.invRev G) (FreeGroup.invRev after) (FreeGroup.invRev between₂)
    (FreeGroup.invRev between₁) (FreeGroup.invRev before)
    e⁻¹ d⁻¹ c⁻¹ heInv hdInv hcInv
    (by simpa only [Finset.image_empty, Fin.rev_rev] using hGapInv)
    (by simp only [hGuards, FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv, List.append_assoc])
  dsimp only at hInv
  simp only [Finset.image_singleton, Fin.rev_rev] at hInv
  simpa only [inv_inv, FreeGroup.invRev_invRev] using hInv.inv m n hm hn hbound r hr hprev

/-- Essential interaction forbids three disjoint current fifteen-powers
in the original gap. This is the initial-face assertion in the paper's
isolation example; it asserts nothing about arbitrary rebased faces. -/
theorem rank_no_essential_interaction_of_three_original_guards
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (i j : Fin N) (hij : i < j) (G : List (Fin m × Bool))
    (hGap : (familyOcc ∅ j).1 = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ G)
    (c d e : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (hd : d ^ n ∈ relators n r) (he : e ^ n ∈ relators n r)
    (between₁ between₂ : List (Fin m × Bool))
    (hGuards : (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten <:+: G) : ¬interacts i j := by
  classical
  obtain ⟨before, after, hCut⟩ := hGuards
  have hG : G = before ++ (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after := by
    simpa only [List.append_assoc] using hCut.symm
  have hLeft := rank_isolation_after_left_turn_of_three_original_guards hFamily hSigned
    hm hn hbound hr hprev i j hij G before between₁ between₂ after c d e hc hd he hGap hG
  have hRight := rank_isolation_after_right_turn_of_three_original_guards hFamily hSigned
    hm hn hbound hr hprev i j hij G before between₁ between₂ after c d e hc hd he hGap hG
  have hStage := hFamily.stage ∅
  have hWordI := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
    (hStage.maximal i (by simp))).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
    (hStage.maximal j (by simp))).2.1
  have hTail : (familyOcc ∅ i).2.2 = G ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2 := by
    apply List.append_cancel_left (as := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hMarker : (List.replicate 15 c.toWord).flatten <:+: G := by
    refine ⟨before, between₁ ++ (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after, ?_⟩
    simpa only [List.append_assoc] using hG.symm
  have hInitial : IsRankIsolatedToRight n r (words ∅) (familyOcc ∅ i) (familyOcc ∅ j) :=
    (isRankIsolatedToRight_iff n r (words ∅) _ _).mpr
      ⟨hStage.maximal i (by simp), hStage.maximal j (by simp), G, c, hc, hGap, hTail, hMarker⟩
  have hOldI := ((hSigned.side ∅ i).unprocessed (by simp)).1
  have hOldJ := ((hSigned.side ∅ j).unprocessed (by simp)).1
  apply rank_no_essential_interaction_of_actual_isolated_faces hFamily hSigned hm hn hbound hr hprev
    sequence interacts allowedLeft allowedRight hPolicy i j hij
  · intro T hT hj
    have hSub : T ⊆ {i} := by
      intro k hk
      rcases Finset.mem_insert.mp (hT hk) with hki | hkj
      · exact Finset.mem_singleton.mpr hki
      · exact False.elim (hj (Finset.mem_singleton.mp hkj ▸ hk))
    rcases Finset.subset_singleton_iff.mp hSub with rfl | rfl
    · simpa only [hOldI] using hInitial
    · exact hLeft
  · intro T hT hi
    have hSub : T ⊆ {j} := by
      intro k hk
      rcases Finset.mem_insert.mp (hT hk) with hki | hkj
      · exact False.elim (hi (hki ▸ hk))
      · exact hkj
    rcases Finset.subset_singleton_iff.mp hSub with rfl | rfl
    · simpa only [hOldJ] using hInitial
    · exact hRight

end

end BurnsideX.Proof

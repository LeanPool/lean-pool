/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.EssentialPairAnchoredCorridorAtBase
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationTwoGuardPrefixCubes
public import LeanPool.BurnsideX.Proof.Semicanonical.ClosedPrefixWinnerDecisions

/-! # The physical post-owner pattern closes both common-prefix policies

The old and updated pattern cuts and the next-occurrence END bounds are
explicit. Source guard locality constructs the full prefix cube, while the
bounded-base three-guard theorem closes both boundary edges.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N M : ℕ} {A B : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool}
    {corners : Fin N → Bool → Finset (Fin N)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool}
    {otherCorners : Fin M → Bool → Finset (Fin M)}
    {choice otherChoice : ℕ → Bool}
    {hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice}
    {hOtherRun : RankWinnerRunHypotheses m n (r + 1) M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice}

include hRun hOtherRun in
/-- A physical three-guard pattern after the last common whole owner closes
both prefix boundaries when their actual next ENDs reach its foreign tail.
The full signed prefix cube is constructed from the original two guards;
neither boundary requires an input giant or an assumed essential edge. -/
theorem rank_all_prefix_choices_eq_of_post_owner_guards_and_next_end_bounds
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (p : Fin N) (base : Finset (Fin N))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (hOtherBase : ∀ j, ((otherSignedOcc ∅ j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (otherLengths j : ℚ))
    (oldHead newHead G tail sourceRest actualRest otherRest : List (Fin m × Bool))
    (hOriginalWord : A.toWord = oldHead ++ G ++ tail ++ sourceRest)
    (hOtherWord : B.toWord = oldHead ++ G ++ tail ++ otherRest)
    (hActualWord : (words base).toWord = newHead ++ G ++ tail ++ actualRest)
    (hOriginalBefore : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤ oldHead.length)
    (hActualBefore : (signedOcc base p).1.length + (signedOcc base p).2.1.length ≤ newHead.length)
    (hNextEnd : ∀ j : Fin N, p ⋖ j → (newHead ++ G ++ tail).length ≤
      (signedOcc base j).1.length + (signedOcc base j).2.1.length)
    (hOtherNextEnd : ∀ j : Fin M, j.val = p.val + 1 → (oldHead ++ G ++ tail).length ≤
      (otherSignedOcc ∅ j).1.length + (otherSignedOcc ∅ j).2.1.length)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (K : ℕ) (hTail : tail <:+: (List.replicate K a.toWord).flatten)
    (hTailLong : 2 * a.toWord.length ≤ tail.length)
    (c d e : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n (r + 1))
    (hd : d ^ n ∈ relators n (r + 1)) (he : e ^ n ∈ relators n (r + 1))
    (between₁ between₂ : List (Fin m × Bool))
    (hGuards : (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten <:+: G) :
    ∀ k : Fin (p.val + 1), choice k.val = otherChoice k.val := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hWordP : A.toWord = (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1 ++ (familyOcc ∅ p).2.2 := by
    simpa only [hRun.family.source] using
      ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
        ((hRun.family.stage ∅).maximal p (by simp))).2.1
  obtain ⟨beforeHead, hBeforeHead⟩ := List.prefix_of_prefix_length_le
    (show (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1 <+: A.toWord from
      ⟨(familyOcc ∅ p).2.2, hWordP.symm⟩)
    (show oldHead <+: A.toWord from
      ⟨G ++ tail ++ sourceRest, by simpa only [List.append_assoc] using hOriginalWord.symm⟩)
    (by simpa only [List.length_append] using hOriginalBefore)
  have hOldHead : oldHead = (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1 ++ beforeHead := by
    simpa only [List.append_assoc] using hBeforeHead.symm
  have hTailP : (familyOcc ∅ p).2.2 = beforeHead ++ G ++ tail ++ sourceRest := by
    apply List.append_cancel_left (as := (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1)
    simpa only [hOldHead, List.append_assoc] using hWordP.symm.trans hOriginalWord
  have hGuardPattern := hGuards
  obtain ⟨guardBefore, guardAfter, hGuardsWord⟩ := hGuards
  have hG : G = guardBefore ++ (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ guardAfter := by
    simpa only [List.append_assoc] using hGuardsWord.symm
  let cubePrefix := oldHead ++ guardBefore ++ (List.replicate 15 c.toWord).flatten ++ between₁
  let sourceTail := between₂ ++ (List.replicate 15 e.toWord).flatten ++ guardAfter ++ tail ++
      sourceRest
  let otherTail := between₂ ++ (List.replicate 15 e.toWord).flatten ++ guardAfter ++ tail ++
      otherRest
  have hCubeSource : A.toWord = cubePrefix ++ (List.replicate 15 d.toWord).flatten ++
      sourceTail := by
    simpa only [cubePrefix, sourceTail, hG, List.append_assoc] using hOriginalWord
  have hCubeOther : B.toWord = cubePrefix ++ (List.replicate 15 d.toWord).flatten ++ otherTail := by
    simpa only [cubePrefix, otherTail, hG, List.append_assoc] using hOtherWord
  have hSourceGuards : (familyOcc ∅ p).2.2 = (beforeHead ++ guardBefore) ++
      (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ sourceTail := by
    simpa only [sourceTail, hG, List.append_assoc] using hTailP
  obtain ⟨hKN, hKM, hFullCube⟩ :=
      rank_signed_initial_prefix_cubes_of_two_guards_after_original_label
    hRun.family hOtherRun.family hRun.signed hOtherRun.signed hm hn hbound (by omega) hCore
      p c d hc hd cubePrefix sourceTail otherTail (beforeHead ++ guardBefore) between₁
      hCubeSource hCubeOther hSourceGuards
  have hCube (S : Finset (Fin (p.val + 1))) (k : Fin (p.val + 1)) :=
    (hFullCube S).choose_spec.2.2.2 k
  let last : Fin (p.val + 1) := ⟨p.val, by omega⟩
  have hOldCast : Fin.castLE hKN last = p := Fin.ext rfl
  let otherP := Fin.castLE hKM last
  have hInitial := hCube ∅ last
  simp only [Finset.image_empty, hOldCast] at hInitial
  have hOtherBefore : (otherSignedOcc ∅ otherP).1.length +
      (otherSignedOcc ∅ otherP).2.1.length ≤ oldHead.length := by
    change (otherSignedOcc ∅ (Fin.castLE hKM last)).1.length +
      (otherSignedOcc ∅ (Fin.castLE hKM last)).2.1.length ≤ oldHead.length
    rw [← hInitial.1, ← hInitial.2.1,
      ((hRun.signed.side ∅ p).unprocessed (Finset.notMem_empty p)).1]
    exact hOriginalBefore
  have hClosedOld : ∀ i j : Fin N, i ⋖ j → i.val < p.val + 1 → p.val + 1 ≤ j.val →
      ¬interacts i j := by
    intro i j hij hi hj
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
    have hiEq : i = p := Fin.ext (by change i.val + 1 = j.val at hStep; omega)
    have hpj : p ⋖ j := hiEq ▸ hij
    have hNo := rank_no_interaction_of_three_guards_and_foreign_tail_at_bounded_base
      hRun.family hRun.signed hm hn hbound (by omega) hCore rankCertificationSequence
      interacts allowedLeft allowedRight hRun.policy base hBase p j hpj a ha hcan hnot
      newHead G tail actualRest K hActualWord hTail hTailLong c d e hc hd he between₁ between₂
      hGuardPattern hActualBefore (hNextEnd j hpj)
    simpa only [hiEq] using hNo
  have hClosedOther : ∀ i j : Fin M, i ⋖ j → i.val < p.val + 1 → p.val + 1 ≤ j.val →
      ¬otherInteracts i j := by
    intro i j hij hi hj
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
    have hiEq : i = otherP := Fin.ext (by
      change i.val + 1 = j.val at hStep
      change i.val = p.val
      omega)
    have hOtherPj : otherP ⋖ j := hiEq ▸ hij
    have hValueJ : j.val = p.val + 1 := by
      change i.val + 1 = j.val at hStep
      omega
    have hOtherWord' : (otherWords ∅).toWord = oldHead ++ G ++ tail ++ otherRest := by
      simpa only [hOtherRun.family.source] using hOtherWord
    have hNo := rank_no_interaction_of_three_guards_and_foreign_tail_at_bounded_base
      hOtherRun.family hOtherRun.signed hm hn hbound (by omega) hCore rankCertificationSequence
      otherInteracts otherAllowedLeft otherAllowedRight hOtherRun.policy ∅ hOtherBase
      otherP j hOtherPj a ha hcan hnot oldHead G tail otherRest K hOtherWord'
      hTail hTailLong c d e hc hd he between₁ between₂ hGuardPattern hOtherBefore (hOtherNextEnd j
          hValueJ)
    simpa only [hiEq] using hNo
  exact rank_winner_choices_eq_of_matching_closed_prefix m n hm hn hbound (r + 1)
    (by omega) triangles hprev A B N M lengths cores coreRoots words familyOcc familyRoots
    familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
    sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun hOtherRun
    hKN hKM hCube hClosedOld hClosedOther

include hRun hOtherRun in
/-- A changed earlier winner excludes 5 complete phase markers in
the SAME old/new corridor after the last common whole source owner. -/
theorem rank_post_owner_corridor_marker_count_le_four_of_changed_prefix
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (p : Fin N) (base : Finset (Fin N))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (hOtherBase : ∀ j, ((otherSignedOcc ∅ j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (otherLengths j : ℚ))
    (oldHead newHead corridor sourceRest actualRest otherRest : List (Fin m × Bool))
    (hOriginalWord : A.toWord = oldHead ++ corridor ++ sourceRest)
    (hOtherWord : B.toWord = oldHead ++ corridor ++ otherRest)
    (hActualWord : (words base).toWord = newHead ++ corridor ++ actualRest)
    (hOriginalBefore : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤ oldHead.length)
    (hActualBefore : (signedOcc base p).1.length + (signedOcc base p).2.1.length ≤ newHead.length)
    (hNextEnd : ∀ j : Fin N, p ⋖ j → (newHead ++ corridor).length ≤
      (signedOcc base j).1.length + (signedOcc base j).2.1.length)
    (hOtherNextEnd : ∀ j : Fin M, j.val = p.val + 1 → (oldHead ++ corridor).length ≤
      (otherSignedOcc ∅ j).1.length + (otherSignedOcc ∅ j).2.1.length)
    (changed : Fin (p.val + 1)) (hChanged : choice changed.val ≠ otherChoice changed.val)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (block H P Q : List (Fin m × Bool)) (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (Npow : ℕ) (hPower : (words base).toWord = P ++ (List.replicate Npow block).flatten ++ Q) :
    ((Finset.range Npow).filter (fun k =>
      newHead.length ≤ P.length + k * block.length ∧
        P.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          newHead.length + corridor.length)).card ≤ 4 := by
  classical
  apply periodic_marker_count_le_of_forbidden_span block
    (List.replicate 15 c.toWord).flatten H (words base).toWord P Q newHead corridor actualRest
        hBlock Npow 4 hPower hActualWord
  intro hFive
  obtain ⟨before, after, hFiveCut⟩ := hFive
  let marker := (List.replicate 15 c.toWord).flatten
  let G := (List.replicate 2 block).flatten ++ marker
  let T := H ++ block ++ marker
  let S := (List.replicate 4 block).flatten ++ marker
  have hCut : S = G ++ T := by
    simp only [S, G, T, marker, hBlock, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hWord : (words base).toWord = (newHead ++ before) ++ G ++ T ++ (after ++ actualRest) := by
    rw [hActualWord, ← hFiveCut]
    simp only [← hCut, S, marker, List.append_assoc]
  obtain ⟨phase, hPhase⟩ := hRotate.symm
  have hBlockLength : block.length = a.toWord.length := by
    have h := congrArg List.length hPhase
    simpa only [List.length_rotate] using h.symm
  have hPrefix : S <+: (List.replicate 5 block).flatten := by
    refine ⟨H, ?_⟩
    simp only [S, marker, hBlock, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hPowerPhase : (List.replicate 5 block).flatten <:+:
      (List.replicate 10 a.toWord).flatten := by
    have h := rotate_isInfix_double (List.replicate 5 a.toWord).flatten phase
    rw [rotate_flatten_replicate, hPhase] at h
    simpa only [show 10 = 5 + 5 by omega, List.replicate_add, List.flatten_append] using h
  have hTail : T <:+: (List.replicate 10 a.toWord).flatten :=
    (show T <:+ S from ⟨G, hCut.symm⟩).isInfix.trans (hPrefix.isInfix.trans hPowerPhase)
  have hTailLong : 2 * a.toWord.length ≤ T.length := by
    have hLength := congrArg List.length hBlock
    simp only [List.length_append] at hLength
    simp only [T, marker, List.length_append]
    omega
  have hGuards : marker ++ H ++ marker ++ H ++ marker <:+: G := by
    refine ⟨[], [], ?_⟩
    simp only [G, marker, hBlock, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append, List.append_assoc]
  have hOriginalPattern : A.toWord = (oldHead ++ before) ++ G ++ T ++ (after ++ sourceRest) := by
    rw [hOriginalWord, ← hFiveCut]
    simp only [← hCut, S, marker, List.append_assoc]
  have hOtherPattern : B.toWord = (oldHead ++ before) ++ G ++ T ++ (after ++ otherRest) := by
    rw [hOtherWord, ← hFiveCut]
    simp only [← hCut, S, marker, List.append_assoc]
  have hFits : before.length + G.length + T.length ≤ corridor.length := by
    have hLength : before.length + S.length + after.length = corridor.length := by
      simpa only [S, marker, List.length_append, Nat.add_assoc] using congrArg List.length hFiveCut
    have hCutLength := congrArg List.length hCut
    simp only [List.length_append] at hCutLength
    omega
  have hAgreement := rank_all_prefix_choices_eq_of_post_owner_guards_and_next_end_bounds
    (hRun := hRun) (hOtherRun := hOtherRun) hm hn hbound hr hprev p base hBase hOtherBase
      (oldHead ++ before) (newHead ++ before) G T (after ++ sourceRest) (after ++ actualRest)
          (after ++ otherRest)
      hOriginalPattern hOtherPattern hWord
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by
        intro j hj
        have hEnd := hNextEnd j hj
        simp only [List.length_append] at hEnd ⊢
        omega)
      (by
        intro j hj
        have hEnd := hOtherNextEnd j hj
        simp only [List.length_append] at hEnd ⊢
        omega)
      a ha hcan hnot 10 hTail hTailLong c c c hc hc hc H H hGuards
  exact hChanged (hAgreement changed)

include hRun hOtherRun in
/-- A changed earlier winner excludes 4 complete phase markers in
the SAME old/new corridor after the last common whole source owner. -/
theorem rank_post_owner_corridor_double_marker_count_le_three_of_changed_prefix
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (p : Fin N) (base : Finset (Fin N))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (hOtherBase : ∀ j, ((otherSignedOcc ∅ j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (otherLengths j : ℚ))
    (oldHead newHead corridor sourceRest actualRest otherRest : List (Fin m × Bool))
    (hOriginalWord : A.toWord = oldHead ++ corridor ++ sourceRest)
    (hOtherWord : B.toWord = oldHead ++ corridor ++ otherRest)
    (hActualWord : (words base).toWord = newHead ++ corridor ++ actualRest)
    (hOriginalBefore : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤ oldHead.length)
    (hActualBefore : (signedOcc base p).1.length + (signedOcc base p).2.1.length ≤ newHead.length)
    (hNextEnd : ∀ j : Fin N, p ⋖ j → (newHead ++ corridor).length ≤
      (signedOcc base j).1.length + (signedOcc base j).2.1.length)
    (hOtherNextEnd : ∀ j : Fin M, j.val = p.val + 1 → (oldHead ++ corridor).length ≤
      (otherSignedOcc ∅ j).1.length + (otherSignedOcc ∅ j).2.1.length)
    (changed : Fin (p.val + 1)) (hChanged : choice changed.val ≠ otherChoice changed.val)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (block H P Q : List (Fin m × Bool)) (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 30 c.toWord).flatten ++ H)
    (Npow : ℕ) (hPower : (words base).toWord = P ++ (List.replicate Npow block).flatten ++ Q) :
    ((Finset.range Npow).filter (fun k =>
      newHead.length ≤ P.length + k * block.length ∧
        P.length + k * block.length + (List.replicate 30 c.toWord).flatten.length ≤
          newHead.length + corridor.length)).card ≤ 3 := by
  classical
  apply periodic_marker_count_le_of_forbidden_span block
    (List.replicate 30 c.toWord).flatten H (words base).toWord P Q newHead corridor actualRest
        hBlock Npow 3 hPower hActualWord
  intro hFour
  obtain ⟨before, after, hFourCut⟩ := hFour
  let marker := (List.replicate 15 c.toWord).flatten
  have hDouble : (List.replicate 30 c.toWord).flatten = marker ++ marker := by
    rw [show 30 = 15 + 15 from rfl, List.replicate_add, List.flatten_append]
  have hBlock' : block = marker ++ marker ++ H := by rw [hBlock, hDouble]
  let G := block ++ marker
  let T := marker ++ H ++ block ++ marker ++ marker
  let S := (List.replicate 3 block).flatten ++ marker ++ marker
  have hCut : S = G ++ T := by
    simp only [S, G, T, hBlock', List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hWord : (words base).toWord = (newHead ++ before) ++ G ++ T ++ (after ++ actualRest) := by
    rw [hActualWord, ← hFourCut, hDouble]
    simp only [← hCut, S, List.append_assoc]
  obtain ⟨phase, hPhase⟩ := hRotate.symm
  have hBlockLength : block.length = a.toWord.length := by
    have h := congrArg List.length hPhase
    simpa only [List.length_rotate] using h.symm
  have hPrefix : S <+: (List.replicate 4 block).flatten := by
    refine ⟨H, ?_⟩
    simp only [S, hBlock', List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hPowerPhase : (List.replicate 4 block).flatten <:+:
      (List.replicate 8 a.toWord).flatten := by
    have h := rotate_isInfix_double (List.replicate 4 a.toWord).flatten phase
    rw [rotate_flatten_replicate, hPhase] at h
    simpa only [show 8 = 4 + 4 from rfl, List.replicate_add, List.flatten_append] using h
  have hTail : T <:+: (List.replicate 8 a.toWord).flatten :=
    (show T <:+ S from ⟨G, hCut.symm⟩).isInfix.trans (hPrefix.isInfix.trans hPowerPhase)
  have hTailLong : 2 * a.toWord.length ≤ T.length := by
    have hLength := congrArg List.length hBlock'
    simp only [marker, List.length_append] at hLength
    simp only [T, marker, List.length_append]
    omega
  have hGuards : marker ++ [] ++ marker ++ H ++ marker <:+: G := by
    refine ⟨[], [], ?_⟩
    simp only [G, hBlock', List.append_nil, List.nil_append, List.append_assoc]
  have hOriginalPattern : A.toWord = (oldHead ++ before) ++ G ++ T ++ (after ++ sourceRest) := by
    rw [hOriginalWord, ← hFourCut, hDouble]
    simp only [← hCut, S, List.append_assoc]
  have hOtherPattern : B.toWord = (oldHead ++ before) ++ G ++ T ++ (after ++ otherRest) := by
    rw [hOtherWord, ← hFourCut, hDouble]
    simp only [← hCut, S, List.append_assoc]
  have hFits : before.length + G.length + T.length ≤ corridor.length := by
    have hLength : before.length + S.length + after.length = corridor.length := by
      simpa only [S, hDouble, List.length_append, Nat.add_assoc] using congrArg List.length hFourCut
    have hCutLength := congrArg List.length hCut
    simp only [List.length_append] at hCutLength
    omega
  have hAgreement := rank_all_prefix_choices_eq_of_post_owner_guards_and_next_end_bounds
    (hRun := hRun) (hOtherRun := hOtherRun) hm hn hbound hr hprev p base hBase hOtherBase
      (oldHead ++ before) (newHead ++ before) G T (after ++ sourceRest) (after ++ actualRest)
          (after ++ otherRest)
      hOriginalPattern hOtherPattern hWord
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by
        intro j hj
        have hEnd := hNextEnd j hj
        simp only [List.length_append] at hEnd ⊢
        omega)
      (by
        intro j hj
        have hEnd := hOtherNextEnd j hj
        simp only [List.length_append] at hEnd ⊢
        omega)
      a ha hcan hnot 8 hTail hTailLong c c c hc hc hc [] H hGuards
  exact hChanged (hAgreement changed)

end

end BurnsideX.Proof

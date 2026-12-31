/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentMarkerSourcePrefixContradiction
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedMiddleOutsideTurns
public import LeanPool.BurnsideX.Proof.Rank.MissingHeldEndpointCrops
public import LeanPool.BurnsideX.Proof.Semicanonical.SevenForeignPrefix
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSourceStopPacket
public import LeanPool.BurnsideX.Proof.Semicanonical.CoherentWinnerGapPosition
public import LeanPool.BurnsideX.Proof.Semicanonical.PostOwnerPeriodicPrefixAgreement
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedNoIntermediateInputMark
public import Mathlib.Order.MinMax
public import LeanPool.BurnsideX.Proof.Rank.SmallGapPowerBounds

/-! # Marker bounds in the portion after a whole prepared owner -/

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

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (Hinput : FreeGroup (Fin m)) (hCanonical : Hinput ∈ canonicalWords n (r + 1))
    (oldPrefix newPrefix sourceTail inputTail : List (Fin m × Bool))
    (hSource : C.toWord = oldPrefix ++ sourceTail)
    (hInput : Hinput.toWord = oldPrefix ++ inputTail)
    (T : Finset (Fin Ns)) (i p j : Fin Ns) (hip : i < p)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (hSourceRight : oldPrefix.length < (familyOcc ∅ j).1.length)
    (hWhole : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤ oldPrefix.length)
    (hLastWhole : ∀ k : Fin Ns,
      (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length → k ≤ p)
    (hLeftOnly : (words (T.filter (fun k => k ≤ i))).toWord = newPrefix ++ sourceTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hActualBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hChanged : choice i.val = true)
    (testedEnd : ℕ)
    (hHeldEnd : testedEnd ≤ (signedOcc T j).1.length + (signedOcc T j).2.1.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (d : ℕ) (hd : d = 15 ∨ d = 30)
    (block H phasePrefix phaseTail : List (Fin m × Bool))
    (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate d c.toWord).flatten ++ H)
    (M : ℕ)
    (hPower : (words T).toWord = phasePrefix ++ (List.replicate M block).flatten ++ phaseTail)
    (hWindowEnd : phasePrefix.length + M * block.length ≤ testedEnd)

namespace rank_post_whole_prepared_owner_selected_marker_budget

include hRun hm hn hbound hr hprev Hinput hCanonical oldPrefix newPrefix sourceTail inputTail
    hSource hInput T i p hip hLastWhole hActualBound hChanged testedEnd a c ha hcan hnot hc d
    hd block H phasePrefix phaseTail hRotate hBlock M hPower in
private theorem budget_of_matched_post_owner_corridor
    (hCore : ∀ q ≤ r + 1 - 1, RankCoreHypotheses m n q triangles) :
    let base : Finset (Fin Ns) := {k ∈ T | k ≤ i}
    ∀ (_ : 0 < (List.replicate d c.toWord).flatten.length),
    ∀ (_ : (List.replicate d c.toWord).flatten.length ≤ block.length),
    ∀ (_ : ∀ k < M, phasePrefix.length + k * block.length + (List.replicate d
      c.toWord).flatten.length ≤ testedEnd),
    ∀ (_ : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length < oldPrefix.length),
    ∀ (bridge : List (Fin m × Bool)),
    ∀ (_ : oldPrefix = (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1 ++ bridge),
    ∀ (_ : (signedOcc base p).1.length + (signedOcc base p).2.1.length < newPrefix.length),
    ∀ (actualTail : List (Fin m × Bool)),
    ∀ (_ : newPrefix ++ actualTail = (words T).toWord),
    ∀ (_ : List (Fin m × Bool)),
    let newHead : List (Fin m × Bool) := (signedOcc T p).1 ++ (signedOcc T p).2.1
    ∀ (_ : newPrefix = newHead ++ bridge),
    ∀ (_ : newHead.length = (signedOcc T p).1.length + (signedOcc T p).2.1.length),
    ∀ (_ : ¬testedEnd ≤ newHead.length),
    let cut : ℕ := min bridge.length (testedEnd - newHead.length)
    let corridor : List (Fin m × Bool) := List.take cut bridge
    let bridgeRest : List (Fin m × Bool) := List.drop cut bridge
    ∀ (_ : cut ≤ bridge.length),
    ∀ (_ : corridor.length = cut),
    ∀ (_ : bridge = corridor ++ bridgeRest),
    ∀ (_ : newHead.length + corridor.length ≤ newPrefix.length ∧ newHead.length +
      corridor.length ≤ testedEnd),
    ∀ (_ : ∀ (q : Fin Ns), p ⋖ q → (newHead ++ corridor).length ≤ (signedOcc T q).1.length +
      (signedOcc T q).2.1.length),
    {k ∈ Finset.range M |
          (signedOcc T p).1.length + (signedOcc T p).2.1.length ≤ phasePrefix.length + k *
      block.length ∧
            phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length
      ≤ newPrefix.length}.card ≤
      if d = 15 then 4 else 3 := by
  classical
  intro base hMarkerPos hMarkerLength hMarkerEnd hStrict bridge hOldPrefix hInside actualTail
    hActualTail rest newHead hNewPrefix hNewHeadLength hPast cut corridor bridgeRest hCutLe
    hCorridorLength hBridgeSplit hNewHigh hNextEnd
  let oldHead : List (Fin m × Bool) := (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1
  have hSelf := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev
      Hinput hCanonical
  obtain ⟨_, _, Minput, ls, cs, crs, ws, fs, frs, fls, frrs, ss, srs,
      os, ors, ols, orrs, scs, scrs, costs, edges, als, ars, mins, cns, bits, hComparison, _⟩ :=
    (isRankWinnerOutput_iff n (r + 1) Hinput Hinput).mp hSelf
  have hPrevious : ∀ q, q ≤ (r + 1) - 1 → RankConstructionHypotheses m n q triangles :=
    fun q hq => hprev q (by omega)
  have hFalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound
    (r + 1) (by omega) triangles hPrevious Hinput hCanonical Minput ls cs crs ws fs frs fls frrs
        ss srs
    os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
  have hInputSmall := (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).bounded
      Hinput hCanonical
  have hOtherBound (q : Fin Minput) : ((os ∅ q).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (ls q : ℚ) :=
    (hComparison.signed.side ∅ q).length_le_of_no_large_rank_power (by omega) (by omega)
      ((n : ℚ) / 2 + 46) (by simpa only [hComparison.family.source] using hInputSmall)
  obtain ⟨otherP, _restP, hPValue, _hPCommon, _hPRight, _hPMatch, _hPRoot, _hPPeriod⟩ :=
    rank_original_label_value_in_common_prefix hRun.family hComparison.family hm hn hbound hCore
      oldPrefix sourceTail inputTail hSource hInput p hStrict
  have hIInput : i.val < Minput := by have := otherP.isLt; change i.val < p.val at hip; omega
  let changed : Fin (p.val + 1) := ⟨i.val, by change i.val < p.val at hip; omega⟩
  have hDifferent : choice changed.val ≠ bits changed.val := by
    intro h
    have hBad : true = false := hChanged.symm.trans (h.trans (hFalse ⟨i.val, hIInput⟩))
    cases hBad
  have hOtherNextEnd (q : Fin Minput) (hq : q.val = p.val + 1) :
      (oldHead ++ corridor).length ≤ (os ∅ q).1.length + (os ∅ q).2.1.length := by
    have hEnd : oldPrefix.length ≤ (os ∅ q).1.length + (os ∅ q).2.1.length := by
      by_contra hNot
      have hEmpty := ((hComparison.signed.side ∅ q).unprocessed (Finset.notMem_empty q)).1
      have hInside : (fs ∅ q).1.length + (fs ∅ q).2.1.length < oldPrefix.length := by
        simpa only [hEmpty] using lt_of_not_ge hNot
      obtain ⟨k, rest, hValue, _hCommon, _hRight, hMatch, _hRoot, _hPeriod⟩ :=
        rank_original_label_value_in_common_prefix hComparison.family hRun.family hm hn hbound
            hCore
          oldPrefix inputTail sourceTail hInput hSource q hInside
      have hWholeK : (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length
          := by
        simpa only [hMatch] using hInside.le
      have hk := hLastWhole k hWholeK
      change k.val ≤ p.val at hk
      omega
    have hLength := congrArg List.length hOldPrefix
    simp only [List.length_append, oldHead] at hLength ⊢
    omega
  have hSourceCorridor : C.toWord = oldHead ++ corridor ++ (bridgeRest ++ sourceTail) := by
    simpa only [hOldPrefix, hBridgeSplit, oldHead, List.append_assoc] using hSource
  have hInputCorridor : Hinput.toWord = oldHead ++ corridor ++ (bridgeRest ++ inputTail) := by
    simpa only [hOldPrefix, hBridgeSplit, oldHead, List.append_assoc] using hInput
  have hActualCorridor : (words T).toWord = newHead ++ corridor ++ (bridgeRest ++ actualTail)
      := by
    simpa only [hNewPrefix, hBridgeSplit, List.append_assoc] using hActualTail.symm
  have hCroppedBudget : ((Finset.range M).filter (fun k =>
      newHead.length ≤ phasePrefix.length + k * block.length ∧
        phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length ≤
          newHead.length + corridor.length)).card ≤ if d = 15 then 4 else 3 := by
    rcases hd with rfl | rfl
    · simpa only [ite_eq_left rfl, ite_true] using
        rank_post_owner_corridor_marker_count_le_four_of_changed_prefix
        (hRun := hRun) (hOtherRun := hComparison) hm hn hbound hr hprev p T hActualBound
            hOtherBound
        oldHead newHead corridor (bridgeRest ++ sourceTail) (bridgeRest ++ actualTail)
            (bridgeRest ++ inputTail)
        hSourceCorridor hInputCorridor hActualCorridor
        (by simp only [oldHead, List.length_append]; omega) (by
          simp only [newHead, List.length_append]
          omega)
        hNextEnd hOtherNextEnd changed hDifferent a c ha hcan hnot hc
        block H phasePrefix phaseTail hRotate hBlock M hPower
    · simpa only [ite_eq_right (show (30 : ℕ) ≠ 15 by omega)] using
        rank_post_owner_corridor_double_marker_count_le_three_of_changed_prefix
        (hRun := hRun) (hOtherRun := hComparison) hm hn hbound hr hprev p T hActualBound
            hOtherBound
        oldHead newHead corridor (bridgeRest ++ sourceTail) (bridgeRest ++ actualTail)
            (bridgeRest ++ inputTail)
        hSourceCorridor hInputCorridor hActualCorridor
        (by simp only [oldHead, List.length_append]; omega) (by
          simp only [newHead, List.length_append]
          omega)
        hNextEnd hOtherNextEnd changed hDifferent a c ha hcan hnot hc
        block H phasePrefix phaseTail hRotate hBlock M hPower
  have hCountEq : (Finset.range M).filter (fun k =>
      (signedOcc T p).1.length + (signedOcc T p).2.1.length ≤ phasePrefix.length + k *
          block.length ∧
        phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length ≤
            newPrefix.length) =
      (Finset.range M).filter (fun k =>
        newHead.length ≤ phasePrefix.length + k * block.length ∧
          phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length ≤
            newHead.length + corridor.length) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hLow, hHigh⟩
      have hEnd := hMarkerEnd k (Finset.mem_range.mp hk)
      have hLength := congrArg List.length hNewPrefix
      simp only [List.length_append] at hLength
      have hMin : cut = bridge.length ∨ cut = testedEnd - newHead.length := min_choice _ _
      refine ⟨hk, by omega, ?_⟩
      rcases hMin with hMin | hMin <;> omega
    · rintro ⟨hk, hLow, hHigh⟩
      exact ⟨hk, by omega, by omega⟩
  rw [hCountEq]
  exact hCroppedBudget

end rank_post_whole_prepared_owner_selected_marker_budget

open rank_post_whole_prepared_owner_selected_marker_budget

include hRun hm hn hbound hr hprev Hinput hCanonical oldPrefix newPrefix sourceTail inputTail
    hSource hInput T i p j hip hNoInterior hSourceRight hWhole hLastWhole hLeftOnly hRetained
    hActualBound hChanged testedEnd hHeldEnd a c ha hcan hnot hc d hd block H phasePrefix
    phaseTail hRotate hBlock M hPower hWindowEnd in
theorem rank_post_whole_prepared_owner_selected_marker_budget :
    ((Finset.range M).filter (fun k =>
      (signedOcc T p).1.length + (signedOcc T p).2.1.length ≤ phasePrefix.length + k *
          block.length ∧
        phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length ≤
          newPrefix.length)).card ≤ if d = 15 then 4 else 3 := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hRetainedPrefix := hRetained
  let base := T.filter (fun k => k ≤ i)
  have hSubset : base ⊆ T := Finset.filter_subset _ _
  have hLeft (k : Fin Ns) (hk : k ∈ base) : k < p :=
    lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hip
  have hpj : p < j := by
    by_contra hNot
    have hjp : j ≤ p := by omega
    have hStarts := hRun.family.ordered.monotone hjp
    omega
  have hRight (k : Fin Ns) (hk : k ∈ T) (hkBase : k ∉ base) : p < k := by
    rcases hNoInterior k hk with hki | hjk
    · exact False.elim (hkBase (Finset.mem_filter.mpr ⟨hk, hki⟩))
    · exact hpj.trans_le hjk
  have hcPos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) c hc).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hMarkerPos : 0 < (List.replicate d c.toWord).flatten.length := by
    rw [PowerRemainder.length_flatten_replicate]
    exact Nat.mul_pos (by rcases hd with rfl | rfl <;> omega) hcPos
  have hMarkerLength : (List.replicate d c.toWord).flatten.length ≤ block.length := by
    rw [hBlock, List.length_append]
    omega
  have hMarkerEnd (k : ℕ) (hk : k < M) :
      phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length ≤
          testedEnd := by
    have hMul := Nat.mul_le_mul_right block.length (show k + 1 ≤ M by omega)
    rw [Nat.add_mul, Nat.one_mul] at hMul
    omega
  by_cases hStrict : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length < oldPrefix.length
  · have hWordP : C.toWord = (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1 ++ (familyOcc ∅ p).2.2 := by
      simpa only [hRun.family.source] using
        ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
          ((hRun.family.stage ∅).maximal p (by simp))).2.1
    obtain ⟨bridge, hBridge⟩ := List.prefix_of_prefix_length_le
      (show (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1 <+: C.toWord from
        ⟨(familyOcc ∅ p).2.2, hWordP.symm⟩)
      (show oldPrefix <+: C.toWord from ⟨sourceTail, hSource.symm⟩)
      (by simpa only [List.length_append] using hWhole)
    have hOldPrefix : oldPrefix = (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1 ++ bridge := by
      simpa only [List.append_assoc] using hBridge.symm
    have hOldRight : (familyOcc ∅ p).2.2 = bridge ++ sourceTail := by
      apply List.append_cancel_left (as := (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1)
      simpa only [hOldPrefix, List.append_assoc] using hWordP.symm.trans hSource
    have hRightBase := (hRun.signed.right_context_and_cap_eq_empty_of_left_mask p base hLeft).1
    have hOld := ((hRun.signed.side ∅ p).unprocessed (Finset.notMem_empty p)).1
    have hBaseWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side base p).maximal).2.1
    have hNewPrefixBase : newPrefix = (signedOcc base p).1 ++ (signedOcc base p).2.1 ++ bridge := by
      apply List.append_cancel_right (bs := sourceTail)
      simpa only [hLeftOnly, hRightBase, hOld, hOldRight, base, List.append_assoc] using hBaseWord
    have hBridgePositive : 0 < bridge.length := by
      have hLength := congrArg List.length hOldPrefix
      simp only [List.length_append] at hLength
      omega
    have hInside : (signedOcc base p).1.length + (signedOcc base p).2.1.length < newPrefix.length
        := by
      have hLength := congrArg List.length hNewPrefixBase
      simp only [List.length_append] at hLength
      omega
    let value := fun U : Finset (Fin Ns) => (signedOcc U p).1
    have hFace (U : Finset (Fin Ns)) (_hU : U ⊆ T) (k : Fin Ns)
        (hk : k ∈ T \ U) (hRemove : ¬(¬p < k)) : value (insert k U) = value U := by
      have hpk : p < k := by simpa only [not_not] using hRemove
      exact ((hRun.signed.face U k (Finset.mem_sdiff.mp hk).2 p (ne_of_lt hpk)).before_context
          hpk).1
    have hFilter : T.filter (fun k => ¬p < k) = base := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hKeep⟩
        by_cases hkBase : k ∈ base
        · exact hkBase
        · exact False.elim (hKeep (hRight k hk hkBase))
      · intro hk
        exact ⟨hSubset hk, fun h => (not_lt_of_ge (hLeft k hk).le) h⟩
    have hStart : (signedOcc T p).1 = (signedOcc base p).1 := by
      have h := finite_subset_locality (fun k : Fin Ns => ¬p < k) T value hFace T
          (Finset.Subset.refl _)
      simpa only [hFilter, value] using h
    obtain ⟨actualTail, hActualTail⟩ := hRetained
    obtain ⟨rest, _hRest, _hCut, _hTail, hTransfer⟩ :=
      exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound (r + 1) hCore
        (words base) (words T) newPrefix sourceTail actualTail
        (signedOcc base p).1 (signedOcc base p).2.1 (signedOcc base p).2.2
        (by simpa only [base] using hLeftOnly) hActualTail.symm
        (hRun.signed.side base p).maximal hInside
    have hSame := hTransfer.eq_of_same_start (words T)
      (signedOcc base p).1 (signedOcc base p).2.1 (rest ++ actualTail)
      (signedOcc T p).1 (signedOcc T p).2.1 (signedOcc T p).2.2
      (hRun.signed.side T p).maximal (congrArg List.length hStart.symm)
    have hBody : (signedOcc T p).2.1 = (signedOcc base p).2.1 := hSame.2.1.symm
    let oldHead := (familyOcc ∅ p).1 ++ (familyOcc ∅ p).2.1
    let newHead := (signedOcc T p).1 ++ (signedOcc T p).2.1
    have hNewPrefix : newPrefix = newHead ++ bridge := by
      simpa only [newHead, hStart, hBody, List.append_assoc] using hNewPrefixBase
    have hNewHeadLength : newHead.length = (signedOcc T p).1.length + (signedOcc T p).2.1.length
        := by
      simp only [newHead, List.length_append]
    by_cases hPast : testedEnd ≤ newHead.length
    · have hEmpty : (Finset.range M).filter (fun k =>
          (signedOcc T p).1.length + (signedOcc T p).2.1.length ≤ phasePrefix.length + k *
              block.length ∧
            phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length ≤
              newPrefix.length) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have hData := Finset.mem_filter.mp hk
        have hEnd := hMarkerEnd k (Finset.mem_range.mp hData.1)
        omega
      rw [hEmpty, Finset.card_empty]
      exact Nat.zero_le _
    have hHeadBefore : newHead.length < testedEnd := by omega
    let cut := min bridge.length (testedEnd - newHead.length)
    let corridor := bridge.take cut
    let bridgeRest := bridge.drop cut
    have hCutLe : cut ≤ bridge.length := Nat.min_le_left _ _
    have hCorridorLength : corridor.length = cut := by
      simp only [corridor, List.length_take, Nat.min_eq_left hCutLe]
    have hBridgeSplit : bridge = corridor ++ bridgeRest := (List.take_append_drop cut bridge).symm
    have hNewHigh : newHead.length + corridor.length ≤ newPrefix.length ∧
        newHead.length + corridor.length ≤ testedEnd := by
      have hLength := congrArg List.length hNewPrefix
      simp only [List.length_append] at hLength
      have hCutEnd := Nat.min_le_right bridge.length (testedEnd - newHead.length)
      change cut ≤ testedEnd - newHead.length at hCutEnd
      omega
    have hNextEnd (q : Fin Ns) (hpq : p ⋖ q) :
        (newHead ++ corridor).length ≤ (signedOcc T q).1.length + (signedOcc T q).2.1.length := by
      have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hpq)
      have hqj : q ≤ j := by change p.val + 1 = q.val at hStep; change p.val < j.val at hpj; omega
      rcases lt_or_eq_of_le hqj with hqj | hEq
      · have hCross : oldPrefix.length ≤ (familyOcc ∅ q).1.length + (familyOcc ∅ q).2.1.length := by
          by_contra hNot
          have hBefore := hLastWhole q (by omega)
          exact not_le_of_gt hpq.lt hBefore
        have hRightQ (k : Fin Ns) (hk : k ∈ T) (hkBase : k ∉ base) : q < k := by
          rcases hNoInterior k hk with hki | hjk
          · exact False.elim (hkBase (Finset.mem_filter.mpr ⟨hk, hki⟩))
          · exact hqj.trans_le hjk
        have hEnd := rank_original_right_crosser_reaches_retained_prefix_at_winner_mask hRun
          hm hn hbound hCore base T q hSubset (fun k hk => (hLeft k hk).trans hpq.lt) hRightQ
          oldPrefix newPrefix sourceTail hSource (by simpa only [base] using hLeftOnly)
              hRetainedPrefix hCross
        simp only [List.length_append]
        omega
      · rw [hEq]
        simp only [List.length_append]
        omega
    exact budget_of_matched_post_owner_corridor
      hRun hm hn hbound hr hprev Hinput hCanonical oldPrefix newPrefix sourceTail inputTail
      hSource hInput T i p hip hLastWhole hActualBound hChanged testedEnd a c ha hcan hnot
      hc d hd block H phasePrefix phaseTail hRotate hBlock M hPower hCore
      hMarkerPos hMarkerLength hMarkerEnd
      hStrict bridge hOldPrefix hInside actualTail hActualTail rest hNewPrefix hNewHeadLength
      hPast hCutLe hCorridorLength hBridgeSplit hNewHigh hNextEnd
  · have hCross : oldPrefix.length ≤ (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length := by
      omega
    have hProtected := rank_original_right_crosser_reaches_retained_prefix_at_winner_mask hRun
      hm hn hbound hCore base T p hSubset hLeft hRight oldPrefix newPrefix sourceTail hSource
      (by simpa only [base] using hLeftOnly) hRetainedPrefix hCross
    have hEmpty : (Finset.range M).filter (fun k =>
        (signedOcc T p).1.length + (signedOcc T p).2.1.length ≤ phasePrefix.length + k *
            block.length ∧
          phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length ≤
              newPrefix.length) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hData := (Finset.mem_filter.mp hk).2
      omega
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _

end
include hRun in
private theorem actual_shared_post_whole_owner_pattern_is_impossible
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (Hinput : FreeGroup (Fin m)) (hCanonical : Hinput ∈ canonicalWords n (r + 1))
    (oldPrefix newPrefix sourceTail inputTail : List (Fin m × Bool))
    (hSource : C.toWord = oldPrefix ++ sourceTail)
    (hInput : Hinput.toWord = oldPrefix ++ inputTail)
    (T : Finset (Fin Ns)) (i p j : Fin Ns) (hip : i ≤ p)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (hSourceRight : oldPrefix.length < (familyOcc ∅ j).1.length)
    (hLastWhole : ∀ k : Fin Ns,
      (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length → k ≤ p)
    (hLeftOnly : (words (T.filter (fun k => k ≤ i))).toWord = newPrefix ++ sourceTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hActualBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hChanged : choice i.val = true)
    (oldHead newHead G tail after : List (Fin m × Bool))
    (hOldPattern : oldPrefix = oldHead ++ G ++ tail ++ after)
    (hNewPattern : newPrefix = newHead ++ G ++ tail ++ after)
    (hOriginalBefore : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤ oldHead.length)
    (hActualBefore : (signedOcc T p).1.length + (signedOcc T p).2.1.length ≤ newHead.length)
    (testedEnd : ℕ)
    (hHeldEnd : testedEnd ≤ (signedOcc T j).1.length + (signedOcc T j).2.1.length)
    (hPatternEnd : (newHead ++ G ++ tail).length ≤ testedEnd)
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
      (List.replicate 15 e.toWord).flatten <:+: G) : False := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hcPos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) c hc).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hGPos : 0 < G.length := by
    have hLength := hGuards.length_le
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength
    omega
  have hStrict : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length < oldPrefix.length := by
    have hLength := congrArg List.length hOldPattern
    simp only [List.length_append] at hLength
    omega
  have hpj : p < j := by
    by_contra hNot
    have hStarts := hRun.family.ordered.monotone (show j ≤ p by omega)
    omega
  let base := T.filter (fun k => k ≤ i)
  have hSubset : base ⊆ T := Finset.filter_subset _ _
  have hNextEnd (q : Fin Ns) (hpq : p ⋖ q) :
      (newHead ++ G ++ tail).length ≤ (signedOcc T q).1.length + (signedOcc T q).2.1.length := by
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hpq)
    have hqj : q ≤ j := by change p.val + 1 = q.val at hStep; change p.val < j.val at hpj; omega
    rcases lt_or_eq_of_le hqj with hqj | hEq
    · have hCross : oldPrefix.length ≤ (familyOcc ∅ q).1.length + (familyOcc ∅ q).2.1.length := by
        by_contra hNot
        exact not_le_of_gt hpq.lt (hLastWhole q (by omega))
      have hLeft (k : Fin Ns) (hk : k ∈ base) : k < q :=
        (Finset.mem_filter.mp hk).2.trans_lt (hip.trans_lt hpq.lt)
      have hRight (k : Fin Ns) (hk : k ∈ T) (hkBase : k ∉ base) : q < k := by
        rcases hNoInterior k hk with hki | hjk
        · exact False.elim (hkBase (Finset.mem_filter.mpr ⟨hk, hki⟩))
        · exact hqj.trans_le hjk
      have hEnd := rank_original_right_crosser_reaches_retained_prefix_at_winner_mask hRun
        hm hn hbound hCore base T q hSubset hLeft hRight oldPrefix newPrefix sourceTail
        hSource (by simpa only [base] using hLeftOnly) hRetained hCross
      have hLength := congrArg List.length hNewPattern
      simp only [List.length_append] at hLength ⊢
      omega
    · rw [hEq]
      omega
  have hSelf := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev Hinput
      hCanonical
  obtain ⟨_, _, Minput, ls, cs, crs, ws, fs, frs, fls, frrs, ss, srs,
      os, ors, ols, orrs, scs, scrs, costs, edges, als, ars, mins, cns, bits, hComparison, _⟩ :=
    (isRankWinnerOutput_iff n (r + 1) Hinput Hinput).mp hSelf
  have hPrevious : ∀ q, q ≤ (r + 1) - 1 → RankConstructionHypotheses m n q triangles :=
    fun q hq => hprev q (by omega)
  have hFalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound
    (r + 1) (by omega) triangles hPrevious Hinput hCanonical Minput ls cs crs ws fs frs fls frrs
        ss srs
    os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
  have hInputSmall := (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).bounded
      Hinput hCanonical
  have hOtherBound (q : Fin Minput) : ((os ∅ q).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (ls q : ℚ) :=
    (hComparison.signed.side ∅ q).length_le_of_no_large_rank_power (by omega) (by omega)
      ((n : ℚ) / 2 + 46) (by simpa only [hComparison.family.source] using hInputSmall)
  obtain ⟨otherP, _restP, hPValue, _hPCommon, _hPRight, _hPMatch, _hPRoot, _hPPeriod⟩ :=
    rank_original_label_value_in_common_prefix hRun.family hComparison.family hm hn hbound hCore
      oldPrefix sourceTail inputTail hSource hInput p hStrict
  have hIInput : i.val < Minput := by have := otherP.isLt; change i.val ≤ p.val at hip; omega
  let changed : Fin (p.val + 1) := ⟨i.val, by change i.val ≤ p.val at hip; omega⟩
  have hDifferent : choice changed.val ≠ bits changed.val := by
    intro h
    have hBad : true = false := hChanged.symm.trans (h.trans (hFalse ⟨i.val, hIInput⟩))
    cases hBad
  have hOtherNextEnd (q : Fin Minput) (hq : q.val = p.val + 1) :
      (oldHead ++ G ++ tail).length ≤ (os ∅ q).1.length + (os ∅ q).2.1.length := by
    have hEnd : oldPrefix.length ≤ (os ∅ q).1.length + (os ∅ q).2.1.length := by
      by_contra hNot
      have hEmpty := ((hComparison.signed.side ∅ q).unprocessed (Finset.notMem_empty q)).1
      have hInside : (fs ∅ q).1.length + (fs ∅ q).2.1.length < oldPrefix.length := by
        simpa only [hEmpty] using lt_of_not_ge hNot
      obtain ⟨k, rest, hValue, _hCommon, _hRight, hMatch, _hRoot, _hPeriod⟩ :=
        rank_original_label_value_in_common_prefix hComparison.family hRun.family hm hn hbound hCore
          oldPrefix inputTail sourceTail hInput hSource q hInside
      have hWholeK : (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length := by
        simpa only [hMatch] using hInside.le
      have hk := hLastWhole k hWholeK
      change k.val ≤ p.val at hk
      omega
    have hLength := congrArg List.length hOldPattern
    simp only [List.length_append] at hLength ⊢
    omega
  obtain ⟨actualTail, hActualTail⟩ := hRetained
  have hSourcePattern : C.toWord = oldHead ++ G ++ tail ++ (after ++ sourceTail) := by
    simpa only [hOldPattern, List.append_assoc] using hSource
  have hInputPattern : Hinput.toWord = oldHead ++ G ++ tail ++ (after ++ inputTail) := by
    simpa only [hOldPattern, List.append_assoc] using hInput
  have hActualPattern : (words T).toWord = newHead ++ G ++ tail ++ (after ++ actualTail) := by
    simpa only [hNewPattern, List.append_assoc] using hActualTail.symm
  have hAgreement := rank_all_prefix_choices_eq_of_post_owner_guards_and_next_end_bounds
    (hRun := hRun) (hOtherRun := hComparison) hm hn hbound hr hprev p T hActualBound hOtherBound
      oldHead newHead G tail (after ++ sourceTail) (after ++ actualTail) (after ++ inputTail)
      hSourcePattern hInputPattern hActualPattern hOriginalBefore hActualBefore hNextEnd
          hOtherNextEnd
      a ha hcan hnot K hTail hTailLong c d e hc hd he between₁ between₂ hGuards
  exact hDifferent (hAgreement changed)

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (Hinput : FreeGroup (Fin m)) (hCanonical : Hinput ∈ canonicalWords n (r + 1))
    (oldPrefix newPrefix sourceTail inputTail lostPrefix cap leftTail : List (Fin m × Bool))
    (hSource : C.toWord = oldPrefix ++ sourceTail)
    (hInput : Hinput.toWord = oldPrefix ++ inputTail)
    (T : Finset (Fin Ns)) (i j : Fin Ns)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (hSourceRight : oldPrefix.length < (familyOcc ∅ j).1.length)
    (hLastWhole : ∀ k : Fin Ns,
      (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length → k ≤ i)
    (hOriginalCut : oldPrefix = (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix ++ leftTail)
    (hActualCut : newPrefix = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ cap ++ leftTail)
    (hLeftOnly : (words (T.filter (fun k => k ≤ i))).toWord = newPrefix ++ sourceTail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hActualBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hChanged : choice i.val = true)
    (testedEnd : ℕ)
    (hHeldEnd : testedEnd ≤ (signedOcc T j).1.length + (signedOcc T j).2.1.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q)) (hc : c ^ n ∈ relators n (r + 1))
    (hAvoid : ¬(List.replicate 15 c.toWord).flatten <:+: cap)
    (d : ℕ) (hd : d = 15 ∨ d = 30)
    (block H phasePrefix phaseTail : List (Fin m × Bool))
    (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate d c.toWord).flatten ++ H)
    (M : ℕ)
    (hPower : (words T).toWord = phasePrefix ++ (List.replicate M block).flatten ++ phaseTail)
    (hWindowEnd : phasePrefix.length + M * block.length ≤ testedEnd)

include hRun hm hn hbound hr hprev Hinput hCanonical oldPrefix newPrefix sourceTail inputTail
    lostPrefix cap leftTail hSource hInput T i j hNoInterior hSourceRight hLastWhole
    hOriginalCut hActualCut hLeftOnly hRetained hActualBound hChanged testedEnd hHeldEnd a c ha
    hcan hnot hc hAvoid d hd block H phasePrefix phaseTail hRotate hBlock M hPower hWindowEnd in
theorem rank_capped_prepared_owner_selected_marker_budget :
    ((Finset.range M).filter (fun k =>
      (signedOcc T i).1.length + (signedOcc T i).2.1.length ≤ phasePrefix.length + k *
          block.length ∧
        phasePrefix.length + k * block.length + (List.replicate d c.toWord).flatten.length ≤
          newPrefix.length)).card ≤ if d = 15 then 5 else 3 := by
  classical
  let marker := (List.replicate d c.toWord).flatten
  let half := (List.replicate 15 c.toWord).flatten
  let steps := if d = 15 then 5 else 3
  let slots := (Finset.range M).filter (fun k =>
    (signedOcc T i).1.length + (signedOcc T i).2.1.length ≤ phasePrefix.length + k * block.length ∧
      phasePrefix.length + k * block.length + marker.length ≤ newPrefix.length)
  change slots.card ≤ steps
  by_contra hTooMany
  have hNonempty : slots.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q, hq, hMin⟩ := slots.exists_min_image (fun k : ℕ => k) hNonempty
  have hFar : ∃ l ∈ slots, q + steps ≤ l := by
    by_contra hNone
    have hSubset : slots ⊆ (Finset.range steps).image (fun k => q + k) := by
      intro l hl
      have hlo := hMin l hl
      have hhi : l < q + steps := by
        by_contra hNot
        exact hNone ⟨l, hl, by omega⟩
      exact Finset.mem_image.mpr ⟨l - q, Finset.mem_range.mpr (by omega), by omega⟩
    have hCard := Finset.card_le_card hSubset
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), Finset.card_range]
        at hCard
    omega
  obtain ⟨l, hl, hql⟩ := hFar
  have hQ := Finset.mem_filter.mp hq
  have hL := Finset.mem_filter.mp hl
  have hQLt : q + steps < M := by have := Finset.mem_range.mp hL.1; omega
  let phaseBefore := phasePrefix ++ (List.replicate q block).flatten
  let span := (List.replicate steps block).flatten ++ marker
  let phaseAfter := H ++ (List.replicate (M - q - steps - 1) block).flatten ++ phaseTail
  have hSpanWord : (words T).toWord = phaseBefore ++ span ++ phaseAfter := by
    rw [hPower]
    exact repeated_marker_cut block marker H phasePrefix phaseTail hBlock M q steps hQLt
  have hMarkerLength : marker.length ≤ block.length := by
    change (List.replicate d c.toWord).flatten.length ≤ block.length
    rw [hBlock, List.length_append]
    omega
  have hSpanEnd : phaseBefore.length + span.length ≤ newPrefix.length := by
    have hMul := Nat.mul_le_mul_right block.length hql
    simp only [phaseBefore, span, List.length_append, PowerRemainder.length_flatten_replicate]
    rw [Nat.add_mul] at hMul
    omega
  have hSpanTestEnd : phaseBefore.length + span.length ≤ testedEnd := by
    have hMul := Nat.mul_le_mul_right block.length (show q + steps + 1 ≤ M by omega)
    simp only [phaseBefore, span, List.length_append, PowerRemainder.length_flatten_replicate]
    simp only [Nat.add_mul, Nat.one_mul] at hMul ⊢
    omega
  let ownHead := (signedOcc T i).1 ++ (signedOcc T i).2.1
  have hOwnLength : ownHead.length = (signedOcc T i).1.length + (signedOcc T i).2.1.length := by
    simp only [ownHead, List.length_append]
  have hRetainedCopy := hRetained
  obtain ⟨actualTail, hActualTail⟩ := hRetainedCopy
  have hOwnWord : (words T).toWord = ownHead ++ (cap ++ leftTail) ++ actualTail := by
    simpa only [ownHead, hActualCut, List.append_assoc] using hActualTail.symm
  obtain ⟨before, hBefore⟩ := List.prefix_of_prefix_length_le
    (show ownHead <+: (words T).toWord from
      ⟨cap ++ leftTail ++ actualTail, by simpa only [List.append_assoc] using hOwnWord.symm⟩)
    (show phaseBefore <+: (words T).toWord from
      ⟨span ++ phaseAfter, by simpa only [List.append_assoc] using hSpanWord.symm⟩)
    (by simp only [phaseBefore, List.length_append, PowerRemainder.length_flatten_replicate]; omega)
  have hTailWord : (cap ++ leftTail) ++ actualTail = (before ++ span) ++ phaseAfter := by
    apply List.append_cancel_left (as := ownHead)
    simpa only [← hBefore, List.append_assoc] using hOwnWord.symm.trans hSpanWord
  have hBeforeSpan : (before ++ span).length ≤ (cap ++ leftTail).length := by
    have hBeforeLength := congrArg List.length hBefore
    have hPrefixLength := congrArg List.length hActualCut
    simp only [List.length_append, ownHead] at hBeforeLength hPrefixLength ⊢
    omega
  obtain ⟨after, hAfter⟩ := List.prefix_of_prefix_length_le
    (show before ++ span <+: (cap ++ leftTail) ++ actualTail from ⟨phaseAfter, hTailWord.symm⟩)
    (List.prefix_append (cap ++ leftTail) actualTail) hBeforeSpan
  have hCapTail : cap ++ leftTail = before ++ span ++ after := by
    simpa only [List.append_assoc] using hAfter.symm
  let tail := H ++ block ++ marker
  have hTailIn : tail <:+: (List.replicate 3 block).flatten := by
    refine ⟨marker, H, ?_⟩
    simp only [tail, hBlock, marker, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hBlockLength := hRotate.perm.length_eq
  obtain ⟨rotation, hRotation⟩ := hRotate.symm
  have hThreeIn : (List.replicate 3 block).flatten <:+: (List.replicate 6 a.toWord).flatten := by
    have h := rotate_isInfix_double (List.replicate 3 a.toWord).flatten rotation
    rw [rotate_flatten_replicate, hRotation] at h
    simpa only [show 6 = 3 + 3 from rfl, List.replicate_add, List.flatten_append] using h
  have hTail : tail <:+: (List.replicate 6 a.toWord).flatten := hTailIn.trans hThreeIn
  have hTailLong : 2 * a.toWord.length ≤ tail.length := by
    have hLength := congrArg List.length hBlock
    simp only [List.length_append] at hLength
    simp only [tail, marker, List.length_append]
    omega
  rcases hd with rfl | rfl
  · have hFirstCut : cap ++ leftTail = before ++ half ++ H ++ half ++
        (H ++ (List.replicate 3 block).flatten ++ half ++ after) := by
      simpa only [span, steps, marker, half, ite_eq_left rfl, hBlock, List.replicate_succ,
        List.replicate_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.append_assoc] using hCapTail
    obtain ⟨rest, hCapRest, _hRestNe, hLeftTail⟩ := second_guard_retained_after_avoiding_prefix
      cap leftTail before half H half (H ++ (List.replicate 3 block).flatten ++ half ++ after)
          hFirstCut hAvoid
    let G := (List.replicate 2 block).flatten ++ half
    let oldHead := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix ++ rest ++ H
    let newHead := ownHead ++ cap ++ rest ++ H
    have hLeftTailPattern : leftTail = (rest ++ H) ++ G ++ tail ++ after := by
      simpa only [G, tail, marker, half, hBlock, List.replicate_succ, List.replicate_zero,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hLeftTail
    have hOldPattern : oldPrefix = oldHead ++ G ++ tail ++ after := by
      simpa only [oldHead, hLeftTailPattern, List.append_assoc] using hOriginalCut
    have hNewPattern : newPrefix = newHead ++ G ++ tail ++ after := by
      simpa only [newHead, ownHead, hLeftTailPattern, List.append_assoc] using hActualCut
    have hNewHeadPhase : newHead = phaseBefore ++ block := by
      have h := congrArg (fun t => ownHead ++ t ++ H) hCapRest
      simpa only [newHead, half, hBlock, ← hBefore, List.append_assoc] using h
    have hPatternEnd : (newHead ++ G ++ tail).length ≤ testedEnd := by
      have hLength := congrArg List.length hBlock
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength
      simp only [hNewHeadPhase, G, tail, marker, half, span, steps, ite_eq_left rfl,
        List.length_append, PowerRemainder.length_flatten_replicate] at hSpanTestEnd ⊢
      omega
    have hGuards : half ++ H ++ half ++ H ++ half <:+: G := by
      refine ⟨[], [], ?_⟩
      simp only [G, half, hBlock, List.replicate_succ, List.replicate_zero,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append, List.append_assoc]
    exact actual_shared_post_whole_owner_pattern_is_impossible hRun hm hn hbound hr hprev
      Hinput hCanonical oldPrefix newPrefix sourceTail inputTail hSource hInput T i i j le_rfl
      hNoInterior hSourceRight hLastWhole hLeftOnly hRetained hActualBound hChanged
      oldHead newHead G tail after hOldPattern hNewPattern
      (by simp only [oldHead, List.length_append]; omega)
      (by simp only [newHead, ownHead, List.length_append]; omega)
      testedEnd hHeldEnd hPatternEnd a ha hcan hnot 6 hTail hTailLong c c c hc hc hc H H hGuards
  · have hDouble : marker = half ++ half := by
      simp only [marker, half, show 30 = 15 + 15 from rfl, List.replicate_add, List.flatten_append]
    have hBlockHalf : block = half ++ half ++ H := by
      have h := hBlock
      change block = marker ++ H at h
      simpa only [hDouble] using h
    have hFirstCut : cap ++ leftTail = before ++ half ++ [] ++ half ++
        (H ++ block ++ block ++ marker ++ after) := by
      simpa only [span, steps, hDouble, ite_eq_right (show (30 : ℕ) ≠ 15 by omega), hBlockHalf,
        List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.nil_append, List.append_assoc] using hCapTail
    obtain ⟨rest, hCapRest, _hRestNe, hLeftTail⟩ := second_guard_retained_after_avoiding_prefix
      cap leftTail before half [] half (H ++ block ++ block ++ marker ++ after) hFirstCut hAvoid
    let G := half ++ H ++ marker
    let oldHead := (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix ++ rest
    let newHead := ownHead ++ cap ++ rest
    have hLeftTailPattern : leftTail = rest ++ G ++ tail ++ after := by
      simpa only [G, tail, hBlock, List.nil_append, List.append_assoc] using hLeftTail
    have hOldPattern : oldPrefix = oldHead ++ G ++ tail ++ after := by
      simpa only [oldHead, hLeftTailPattern, List.append_assoc] using hOriginalCut
    have hNewPattern : newPrefix = newHead ++ G ++ tail ++ after := by
      simpa only [newHead, ownHead, hLeftTailPattern, List.append_assoc] using hActualCut
    have hNewHeadPhase : newHead = phaseBefore ++ half := by
      have h := congrArg (fun t => ownHead ++ t) hCapRest
      simpa only [newHead, ← hBefore, List.append_assoc] using h
    have hPatternEnd : (newHead ++ G ++ tail).length ≤ testedEnd := by
      have hLength := congrArg List.length hBlock
      have hDoubleLength := congrArg List.length hDouble
      simp only [marker, half, List.length_append,
        PowerRemainder.length_flatten_replicate] at hLength hDoubleLength
      simp only [hNewHeadPhase, G, tail, marker, half, span, steps, ite_eq_right (show (30 : ℕ) ≠
          15 by omega),
        List.length_append, PowerRemainder.length_flatten_replicate] at hSpanTestEnd ⊢
      omega
    have hGuards : half ++ H ++ half ++ [] ++ half <:+: G := by
      refine ⟨[], [], ?_⟩
      simp only [G, hDouble, List.append_nil, List.nil_append, List.append_assoc]
    exact actual_shared_post_whole_owner_pattern_is_impossible hRun hm hn hbound hr hprev
      Hinput hCanonical oldPrefix newPrefix sourceTail inputTail hSource hInput T i i j le_rfl
      hNoInterior hSourceRight hLastWhole hLeftOnly hRetained hActualBound hChanged
      oldHead newHead G tail after hOldPattern hNewPattern
      (by simp only [oldHead, List.length_append]; omega)
      (by simp only [newHead, ownHead, List.length_append]; omega)
      testedEnd hHeldEnd hPatternEnd a ha hcan hnot 6 hTail hTailLong c c c hc hc hc H [] hGuards

end

end ActualPrefixStop
end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedInputTraceAfterLastOwner
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedPostOwnerCorridorBudgets
public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerCutRoom
public import LeanPool.BurnsideX.Proof.Semicanonical.BoundarySelection

/-! # Aligning the input trace of a prepared owner with its endpoints -/

@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations
section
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
    (T : Finset (Fin Ns)) (held owner right : Fin Ns)
    (hChoice : choice held.val = true)
    (hHeldOwner : held ≤ owner) (hOwnerRight : owner < right)
    (hNoInterior : ∀ k ∈ T, k ≤ held ∨ right ≤ k)
    (oldPrefix newCut sourceTail inputTail actualTail lostPrefix heldCap heldTail rightGap : List
        (Fin m × Bool))
    (hWhole : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length ≤ oldPrefix.length)
    (hSourceWord : C.toWord = oldPrefix ++ sourceTail)
    (hInputWord : Hinput.toWord = oldPrefix ++ inputTail)
    (hLeftOnly : (words (T.filter (fun k => k ≤ held))).toWord = newCut ++ sourceTail)
    (hFinalWord : (words T).toWord = newCut ++ actualTail)
    (hOldHeldCut : oldPrefix = (familyOcc ∅ held).1 ++ (familyOcc ∅ held).2.1 ++ lostPrefix ++
        heldTail)
    (hNewHeldCut : newCut = (signedOcc T held).1 ++ (signedOcc T held).2.1 ++ heldCap ++ heldTail)
    (hRightCut : (signedOcc T right).1 = newCut ++ rightGap)
    (hLastWhole : ∀ k : Fin Ns,
      (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldPrefix.length → k ≤ owner)
    (hActualBound : ∀ k, ((signedOcc T k).2.1.length : ℚ) ≤ ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hRightLong : 78 * (signedRoots T right).toWord.length ≤ (signedOcc T right).2.1.length)
    (a markRoot : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyclic : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (hMarkerRel : markRoot ^ n ∈ relators n (r + 1))
    (hHeldCapAvoid : ¬(List.replicate 15 markRoot.toWord).flatten <:+: heldCap)
    (originalPre originalPost : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (hPowerWord : (words T).toWord = originalPre ++ (List.replicate Npow a.toWord).flatten ++
        originalPost)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate Npow a.toWord).flatten) L u
          R ∧
      ∃ b J, b ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J b.toWord).flatten ∧
        78 * b.toWord.length ≤ u.length))
    (hOwnerStart : (signedOcc T owner).1.length ≤ originalPre.length)
    (block gap phasePre phasePost : List (Fin m × Bool)) (Mphase : ℕ)
    (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 15 markRoot.toWord).flatten ++ gap)
    (hSelectedWord : (words T).toWord = phasePre ++ (List.replicate Mphase block).flatten ++
        phasePost)
    (hMphase : Npow - 2 ≤ Mphase)
    (hPhaseStart : originalPre.length ≤ phasePre.length)
    (hPhaseUpper : phasePre.length ≤ originalPre.length + 2 * a.toWord.length)
    (hFew : ((Finset.range Mphase).filter (fun k =>
      (signedOcc T owner).1.length + (signedOcc T owner).2.1.length ≤ phasePre.length + k *
          block.length ∧
      phasePre.length + k * block.length + (List.replicate 15 markRoot.toWord).flatten.length ≤
          newCut.length)).card ≤ 4)
    (hMany : 3 ≤ ((Finset.range Mphase).filter (fun k =>
      (signedOcc T owner).1.length + (signedOcc T owner).2.1.length ≤ phasePre.length + k *
          block.length ∧
      phasePre.length + k * block.length + (List.replicate 15 markRoot.toWord).flatten.length ≤
          newCut.length)).card)
    (inputCap inputBody inputRight : List (Fin m × Bool)) (inputRoot : FreeGroup (Fin m))
        (inputCopies : ℕ)
    (hInputGiantWord : Hinput.toWord = oldPrefix ++ inputCap ++ inputBody ++ inputRight)
    (hInputCap : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: inputCap)
    (hInputMax : IsMaximalRankOccurrence n (r + 1) Hinput (oldPrefix ++ inputCap) inputBody
        inputRight)
    (hInputRoot : inputRoot ^ n ∈ relators n (r + 1))
    (hInputPeriod : inputBody <+: (List.replicate inputCopies inputRoot.toWord).flatten)
    (hInputLong : 78 * inputRoot.toWord.length ≤ inputBody.length)

namespace rank_actual_prepared_owner_has_end_aligned_input_trace

include hRun hm hn hbound hr hprev Hinput hCanonical T held owner right hChoice hHeldOwner
    hOwnerRight hNoInterior oldPrefix newCut sourceTail inputTail rightGap hSourceWord
    hInputWord hLeftOnly hRightCut hLastWhole hActualBound hRightLong a markRoot ha hcyclic hnot
    hMarkerRel originalPre originalPost Npow hNpow hPowerWord hSmall hOwnerStart block gap
    phasePre Mphase hRotate hBlock hMphase hPhaseStart hPhaseUpper hFew hMany inputCap inputBody
    inputRight inputRoot inputCopies hInputGiantWord hInputCap hInputMax hInputRoot hInputPeriod
    hInputLong in
private theorem input_trace_of_retained_piece
    (hCore : ∀ q ≤ r + 1 - 1, RankCoreHypotheses m n q triangles) :
    let base : Finset (Fin Ns) := {k ∈ T | k ≤ held}
    ∀ (_ : newCut <+: (words T).toWord),
    ∀ (_ : base ⊆ T),
    ∀ (_ : ∀ k ∈ base, k ≤ held),
    ∀ (_ : ∀ k ∈ T, k ∉ base → owner < k),
    ∀ (_ : block.length = a.toWord.length),
    ∀ (lost : List (Fin m × Bool)),
    ∀ (cap : List (Fin m × Bool)),
    ∀ (tail : List (Fin m × Bool)),
    ∀ (_ : oldPrefix = (familyOcc ∅ owner).1 ++ (familyOcc ∅ owner).2.1 ++ lost ++ tail),
    ∀ (_ : newCut = (signedOcc T owner).1 ++ (signedOcc T owner).2.1 ++ cap ++ tail),
    ∀ (_ : ¬(List.replicate 15 markRoot.toWord).flatten <:+: cap),
    ∀ (_ : (words T).toWord = (signedOcc T owner).1 ++ (signedOcc T owner).2.1 ++ (signedOcc T
      owner).2.2),
    ∀ (_ : (List.replicate 15 markRoot.toWord).flatten ++ gap ++ (List.replicate 15
      markRoot.toWord).flatten ++ gap ++
        (List.replicate 15 markRoot.toWord).flatten <:+:
      cap ++ tail),
    ∀ (Minput : ℕ),
    ∀ (ls : Fin Minput → ℕ),
    ∀ (cs : Fin Minput → List (Fin m × Bool)),
    ∀ (crs : Fin Minput → FreeGroup (Fin m)),
    ∀ (ws : Finset (Fin Minput) → FreeGroup (Fin m)),
    ∀ (fs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (frs : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (fls : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (frrs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (ss : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (srs : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (os : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (ors : Finset (Fin Minput) → Fin Minput → FreeGroup (Fin m)),
    ∀ (ols : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (orrs : Finset (Fin Minput) → Fin Minput → List (Fin m × Bool)),
    ∀ (scs : Fin Minput → Bool → List (Fin m × Bool)),
    ∀ (scrs : Fin Minput → Bool → FreeGroup (Fin m)),
    ∀ (costs : Fin Minput → Bool → Bool → Bool → ℚ),
    ∀ (edges : Fin Minput → Fin Minput → Prop),
    ∀ (als : Fin Minput → Bool → Prop),
    ∀ (ars : Fin Minput → Bool → Prop),
    ∀ (mins : Fin Minput → Bool → Bool × Bool),
    ∀ (cns : Fin Minput → Bool → Finset (Fin Minput)),
    ∀ (bits : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) Minput Hinput ls cs crs ws fs frs fls frrs ss
      srs os ors ols orrs scs scrs costs
      edges als ars mins cns bits),
    ∃ lost cap tail b traceStart trace traceTail J,
      oldPrefix = (familyOcc ∅ owner).1 ++ (familyOcc ∅ owner).2.1 ++ lost ++ tail ∧
        newCut = (signedOcc T owner).1 ++ (signedOcc T owner).2.1 ++ cap ++ tail ∧
          originalPre.length + 2 * a.toWord.length < newCut.length ∧
            newCut.length < originalPre.length + (Npow - 2) * a.toWord.length ∧
              b ^ n ∈ relators n (r + 1) ∧
                trace <+: (List.replicate J b.toWord).flatten ∧
                  C.toWord = traceStart ++ trace ++ traceTail ∧
                    47 * b.toWord.length < trace.length ∧
                      traceStart.length + trace.length = oldPrefix.length ∧
                        trace <:+ tail ∧ (List.replicate 31 b.toWord).flatten <+: trace := by
  classical
  intro base hRetained hSubset hBaseBefore hNewAfter hBlockLength lost cap tail hOldCut
    hNewCut hAvoid hOwnerWord hThree Minput ls cs crs ws fs frs fls frrs ss srs os ors ols
    orrs scs scrs costs edges als ars mins cns bits hComparison
  have hPrevious : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles :=
    fun k hk => hprev k (by omega)
  have hFalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound
    (r + 1) (by omega) triangles hPrevious Hinput hCanonical Minput ls cs crs ws fs frs fls frrs
        ss srs
    os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
  obtain ⟨afterGuard, hKN, hKM, _hAfterGuard, hFullCube⟩ :=
    rank_signed_initial_prefix_cubes_of_three_guards_in_actual_left_corridor
      hRun.family hComparison.family hRun.signed hComparison.signed hm hn hbound (by omega) hCore
      owner markRoot markRoot markRoot hMarkerRel hMarkerRel oldPrefix [] sourceTail inputTail
      lost tail cap gap gap (by simpa only [List.append_nil] using hSourceWord)
      hInputWord hOldCut hAvoid hThree
  have hCube (S : Finset (Fin (owner.val + 1))) (k : Fin (owner.val + 1)) :=
    (hFullCube S).choose_spec.2.2.2 k
  let S := Finset.univ.filter (fun k : Fin (owner.val + 1) => Fin.castLE hKN k ∈ base)
  have hImage : S.image (Fin.castLE hKN) = base := by
    ext k
    constructor
    · intro hk
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hv).2
    · intro hk
      let v : Fin (owner.val + 1) := ⟨k.val, by
        have hki := (hBaseBefore k hk).trans hHeldOwner
        change k.val ≤ owner.val at hki
        omega⟩
      have hCast : Fin.castLE hKN v = k := Fin.ext rfl
      exact Finset.mem_image.mpr ⟨v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hCast] using hk⟩, hCast⟩
  obtain ⟨common, hCommonSource, hCommonOther, _hEnds, _hMatches⟩ := hFullCube S
  rw [hImage] at hCommonSource
  have hCommon : common ++ afterGuard = newCut := by
    apply List.append_cancel_right (bs := sourceTail)
    simpa only [List.append_nil, List.append_assoc] using hCommonSource.symm.trans hLeftOnly
  have hLeftOther : (ws (S.image (Fin.castLE hKM))).toWord = newCut ++ inputTail := by
    simpa only [← hCommon, List.append_assoc] using hCommonOther
  let query : Fin (owner.val + 1) :=
    ⟨held.val, by change held.val ≤ owner.val at hHeldOwner; omega⟩
  have hInputIndex : held.val < Minput := by omega
  have hDifferent : choice query.val ≠ bits query.val := by
    intro hEq
    have hBad : true = false := hChoice.symm.trans (hEq.trans (hFalse ⟨held.val, hInputIndex⟩))
    cases hBad
  obtain ⟨ownerCopies, hOwnerPeriod⟩ := (hRun.signed.side T owner).fractional
  have hFirstTwo : (words T).toWord = originalPre ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate (Npow - 2) a.toWord).flatten ++ originalPost) := by
    rw [hPowerWord]
    conv_lhs => rw [show Npow = 2 + (Npow - 2) by omega, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hOwnerEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span
    m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T owner) ha hcyclic hnot
    (hRun.signed.side T owner).relator 2 ownerCopies (words T) originalPre
    (List.replicate 2 a.toWord).flatten ((List.replicate (Npow - 2) a.toWord).flatten ++
        originalPost)
    (signedOcc T owner).1 (signedOcc T owner).2.1 (signedOcc T owner).2.2 hFirstTwo
    hOwnerWord (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
    hOwnerPeriod hOwnerStart
  simp only [PowerRemainder.length_flatten_replicate] at hOwnerEnd
  have hMarkerPos : 0 < (List.replicate 15 markRoot.toWord).flatten.length := by
    have hRootPos : 0 < markRoot.toWord.length := List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) markRoot
          hMarkerRel).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
    rw [PowerRemainder.length_flatten_replicate]
    omega
  have hMarkerLength : (List.replicate 15 markRoot.toWord).flatten.length ≤ a.toWord.length := by
    rw [← hBlockLength, hBlock, List.length_append]
    omega
  have hRoom := periodic_marker_cut_has_two_periods_of_room_after_two_crops Npow Mphase
      originalPre.length
    phasePre.length a.toWord.length (List.replicate 15 markRoot.toWord).flatten.length
    ((signedOcc T owner).1.length + (signedOcc T owner).2.1.length) newCut.length
    hNpow hMphase hPhaseStart hPhaseUpper hMarkerPos hMarkerLength hOwnerEnd
    (by simpa only [hBlockLength] using hFew)
    (by simpa only [hBlockLength] using hMany)
  obtain ⟨traceRoot, traceStart, trace, traceTail, traceCopies, hTraceRoot, hTracePeriod,
      hTraceWord, hTraceLong, hTraceEnd, hTraceSuffix, _hThirtyOne⟩ :=
    rank_prepared_input_trace_after_last_whole_owner (hRun := hRun) (hOtherRun := hComparison)
      hm hn hbound hr hprev owner hKN hKM hCube S T
      (by simpa only [hImage] using hSubset)
      (by intro k hk hkBase; exact hNewAfter k hk (by simpa only [hImage] using hkBase))
      oldPrefix newCut sourceTail inputTail lost cap tail hSourceWord hInputWord
      (by simpa only [hImage] using hLeftOnly) hLeftOther hRetained hOldCut hNewCut hLastWhole
      a markRoot ha hcyclic hnot hMarkerRel block gap hRotate hBlock hAvoid hThree
      hActualBound (fun k hk hCover =>
        (processed_cover_eq_right_boundary hOwnerRight
          (fun v hv => (hNoInterior v hv).imp (fun h => h.trans hHeldOwner) id)
          hCover hk).symm ▸ hRightLong)
      right hOwnerRight (fun k hk => (hNoInterior k hk).imp (fun h => h.trans hHeldOwner) id)
      (by have hLength := congrArg List.length hRightCut
          simp only [List.length_append] at hLength
          omega)
      originalPre originalPost Npow (by omega) hPowerWord hRoom.1 hRoom.2
      hSmall query hDifferent
      inputCap inputBody inputRight inputRoot inputCopies hInputGiantWord hInputCap hInputMax
          hInputRoot
      hInputPeriod hInputLong
  have hTrace31 : (List.replicate 31 traceRoot.toWord).flatten <+: trace := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix traceRoot.toWord (le_max_left 31 traceCopies))
      (hTracePeriod.trans (flatten_replicate_prefix traceRoot.toWord (le_max_right 31
          traceCopies)))
    simp only [PowerRemainder.length_flatten_replicate]
    omega
  exact ⟨lost, cap, tail, traceRoot, traceStart, trace, traceTail, traceCopies,
    hOldCut, hNewCut, hRoom.1, hRoom.2, hTraceRoot, hTracePeriod, hTraceWord, hTraceLong,
        hTraceEnd, hTraceSuffix, hTrace31⟩

end rank_actual_prepared_owner_has_end_aligned_input_trace

open rank_actual_prepared_owner_has_end_aligned_input_trace

include hRun hm hn hbound hr hprev Hinput hCanonical T held owner right hChoice hHeldOwner
    hOwnerRight hNoInterior oldPrefix newCut sourceTail inputTail actualTail lostPrefix heldCap
    heldTail rightGap hWhole hSourceWord hInputWord hLeftOnly hFinalWord hOldHeldCut hNewHeldCut
    hRightCut hLastWhole hActualBound hRightLong a markRoot ha hcyclic hnot hMarkerRel
    hHeldCapAvoid originalPre originalPost Npow hNpow hPowerWord hSmall hOwnerStart block gap
    phasePre phasePost Mphase hRotate hBlock hSelectedWord hMphase hPhaseStart hPhaseUpper hFew
    hMany inputCap inputBody inputRight inputRoot inputCopies hInputGiantWord hInputCap
    hInputMax hInputRoot hInputPeriod hInputLong in
/-- Actual source and winner cuts, with three to four markers after the last
whole source owner, construct a long input trace ending at that same cut.
No comparison cube, exposed trace, or scan is an assumption. -/
theorem rank_actual_prepared_owner_has_end_aligned_input_trace :
    ∃ lost cap tail : List (Fin m × Bool), ∃ b : FreeGroup (Fin m),
      ∃ traceStart trace traceTail : List (Fin m × Bool), ∃ J : ℕ,
      oldPrefix = (familyOcc ∅ owner).1 ++ (familyOcc ∅ owner).2.1 ++ lost ++ tail ∧
      newCut = (signedOcc T owner).1 ++ (signedOcc T owner).2.1 ++ cap ++ tail ∧
      originalPre.length + 2 * a.toWord.length < newCut.length ∧
      newCut.length < originalPre.length + (Npow - 2) * a.toWord.length ∧
      b ^ n ∈ relators n (r + 1) ∧ trace <+: (List.replicate J b.toWord).flatten ∧
      C.toWord = traceStart ++ trace ++ traceTail ∧
      47 * b.toWord.length < trace.length ∧ traceStart.length + trace.length = oldPrefix.length ∧
      trace <:+ tail ∧ (List.replicate 31 b.toWord).flatten <+: trace := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  let base := T.filter (fun k => k ≤ held)
  have hRetained : newCut <+: (words T).toWord := ⟨actualTail, hFinalWord.symm⟩
  have hSubset : base ⊆ T := Finset.filter_subset _ _
  have hBaseBefore (k : Fin Ns) (hk : k ∈ base) : k ≤ held := (Finset.mem_filter.mp hk).2
  have hNewAfter (k : Fin Ns) (hk : k ∈ T) (hkBase : k ∉ base) : owner < k := by
    rcases hNoInterior k hk with hki | hjk
    · exact False.elim (hkBase (Finset.mem_filter.mpr ⟨hk, hki⟩))
    · exact hOwnerRight.trans_le hjk
  have hBlockLength : block.length = a.toWord.length := hRotate.perm.length_eq
  have hCapTracePacket : ∃ lost cap tail : List (Fin m × Bool),
      oldPrefix = (familyOcc ∅ owner).1 ++ (familyOcc ∅ owner).2.1 ++ lost ++ tail ∧
      newCut = (signedOcc T owner).1 ++ (signedOcc T owner).2.1 ++ cap ++ tail ∧
      ¬(List.replicate 15 markRoot.toWord).flatten <:+: cap := by
    by_cases hSame : owner = held
    · subst owner
      exact ⟨lostPrefix, heldCap, heldTail,
        hOldHeldCut, hNewHeldCut, hHeldCapAvoid⟩
    have hStrictOwner : held < owner := lt_of_le_of_ne hHeldOwner (Ne.symm hSame)
    have hBaseLeft (k : Fin Ns) (hk : k ∈ base) : k < owner := (hBaseBefore k hk).trans_lt
        hStrictOwner
    have hStrict : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length <
        oldPrefix.length := by
      by_contra hNot
      have hEqual : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length =
          oldPrefix.length := by omega
      have hEnd := rank_original_right_crosser_reaches_retained_prefix_at_winner_mask hRun
        hm hn hbound hCore base T owner hSubset hBaseLeft hNewAfter
        oldPrefix newCut sourceTail hSourceWord hLeftOnly hRetained hEqual.ge
      have hEmpty : ((Finset.range Mphase).filter (fun k =>
          (signedOcc T owner).1.length + (signedOcc T owner).2.1.length ≤
            phasePre.length + k * block.length ∧
          phasePre.length + k * block.length + (List.replicate 15 markRoot.toWord).flatten.length ≤
            newCut.length)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have hData := (Finset.mem_filter.mp hk).2
        have hRootPos : 0 < markRoot.toWord.length := List.length_pos_iff.mpr (fun h =>
          (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) markRoot
              hMarkerRel).1.ne_one
            (FreeGroup.toWord_eq_nil_iff.mp h))
        simp only [PowerRemainder.length_flatten_replicate] at hData
        omega
      change 3 ≤ ((Finset.range Mphase).filter (fun k =>
          (signedOcc T owner).1.length + (signedOcc T owner).2.1.length ≤
            phasePre.length + k * block.length ∧
          phasePre.length + k * block.length + (List.replicate 15 markRoot.toWord).flatten.length ≤
            newCut.length)).card at hMany
      rw [hEmpty, Finset.card_empty] at hMany
      omega
    have hWordOwner : C.toWord = (familyOcc ∅ owner).1 ++ (familyOcc ∅ owner).2.1 ++
        (familyOcc ∅ owner).2.2 := by
      simpa only [hRun.family.source] using
        ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
          ((hRun.family.stage ∅).maximal owner (by simp))).2.1
    obtain ⟨bridge, hBridge⟩ := List.prefix_of_prefix_length_le
      (show (familyOcc ∅ owner).1 ++ (familyOcc ∅ owner).2.1 <+: C.toWord from
        ⟨(familyOcc ∅ owner).2.2, hWordOwner.symm⟩)
      (show oldPrefix <+: C.toWord from ⟨sourceTail, hSourceWord.symm⟩)
      (by simpa only [List.length_append] using hWhole)
    have hOldCut : oldPrefix = (familyOcc ∅ owner).1 ++ (familyOcc ∅ owner).2.1 ++ bridge := by
      simpa only [List.append_assoc] using hBridge.symm
    have hOldRight : (familyOcc ∅ owner).2.2 = bridge ++ sourceTail := by
      apply List.append_cancel_left (as := (familyOcc ∅ owner).1 ++ (familyOcc ∅ owner).2.1)
      simpa only [hOldCut, List.append_assoc] using hWordOwner.symm.trans hSourceWord
    have hRightBase := (hRun.signed.right_context_and_cap_eq_empty_of_left_mask owner base
        hBaseLeft).1
    have hOld := ((hRun.signed.side ∅ owner).unprocessed (Finset.notMem_empty owner)).1
    have hBaseWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side base owner).maximal).2.1
    have hNewCutBase : newCut = (signedOcc base owner).1 ++ (signedOcc base owner).2.1 ++
        bridge := by
      apply List.append_cancel_right (bs := sourceTail)
      simpa only [hLeftOnly, hRightBase, hOld, hOldRight, base, List.append_assoc] using hBaseWord
    have hBridgePositive : 0 < bridge.length := by
      have hLength := congrArg List.length hOldCut
      simp only [List.length_append] at hLength
      omega
    have hInside : (signedOcc base owner).1.length + (signedOcc base owner).2.1.length <
        newCut.length := by
      have hLength := congrArg List.length hNewCutBase
      simp only [List.length_append] at hLength
      omega
    let value := fun T : Finset (Fin Ns) => (signedOcc T owner).1
    have hFace (V : Finset (Fin Ns)) (_hV : V ⊆ T) (k : Fin Ns)
        (hk : k ∈ T \ V) (hRemove : ¬(¬owner < k)) : value (insert k V) = value V := by
      have hpk : owner < k := by simpa only [not_not] using hRemove
      exact ((hRun.signed.face V k (Finset.mem_sdiff.mp hk).2 owner (ne_of_lt hpk)).before_context
          hpk).1
    have hFilter : T.filter (fun k => ¬owner < k) = base := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hKeep⟩
        by_cases hkBase : k ∈ base
        · exact hkBase
        · exact False.elim (hKeep (hNewAfter k hk hkBase))
      · intro hk
        exact ⟨hSubset hk, fun h => (not_lt_of_ge (hBaseLeft k hk).le) h⟩
    have hStart : (signedOcc T owner).1 = (signedOcc base owner).1 := by
      have h := finite_subset_locality (fun k : Fin Ns => ¬owner < k) T value hFace T
          (Finset.Subset.refl _)
      simpa only [hFilter, value] using h
    obtain ⟨retainedRest, hRetainedWord⟩ := hRetained
    obtain ⟨rest, _hRest, _hCut, _hTail, hTransfer⟩ :=
      exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound (r + 1) hCore
        (words base) (words T) newCut sourceTail retainedRest
        (signedOcc base owner).1 (signedOcc base owner).2.1 (signedOcc base owner).2.2
        hLeftOnly hRetainedWord.symm (hRun.signed.side base owner).maximal hInside
    have hSameBody := hTransfer.eq_of_same_start (words T)
      (signedOcc base owner).1 (signedOcc base owner).2.1 (rest ++ retainedRest)
      (signedOcc T owner).1 (signedOcc T owner).2.1 (signedOcc T owner).2.2
      (hRun.signed.side T owner).maximal (congrArg List.length hStart.symm)
    have hBody : (signedOcc T owner).2.1 = (signedOcc base owner).2.1 := hSameBody.2.1.symm
    refine ⟨[], [], bridge, ?_, ?_, ?_⟩
    · simpa only [List.append_nil] using hOldCut
    · simpa only [hStart, hBody, List.append_nil] using hNewCutBase
    · intro hSub
      have hLength := hSub.length_le
      have hRootPos : 0 < markRoot.toWord.length := List.length_pos_iff.mpr (fun h =>
        (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) markRoot
            hMarkerRel).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h))
      simp only [PowerRemainder.length_flatten_replicate, List.length_nil] at hLength
      omega
  obtain ⟨lost, cap, tail, hOldCut, hNewCut, hAvoid⟩ := hCapTracePacket
  have hOwnerWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T owner).maximal).2.1
  have hCorridorWord : (words T).toWord =
      ((signedOcc T owner).1 ++ (signedOcc T owner).2.1) ++ (cap ++ tail) ++
        actualTail := by
    simpa only [hNewCut, List.append_assoc] using hFinalWord
  have hSpan : (List.replicate 2 block).flatten ++
      (List.replicate 15 markRoot.toWord).flatten <:+: cap ++ tail := by
    by_contra hNoSpan
    have hCount := periodic_marker_count_le_of_forbidden_span block
      (List.replicate 15 markRoot.toWord).flatten gap (words T).toWord phasePre phasePost
      ((signedOcc T owner).1 ++ (signedOcc T owner).2.1) (cap ++ tail)
      actualTail hBlock Mphase 2
      hSelectedWord hCorridorWord hNoSpan
    have hMany := hMany
    simp only [hNewCut, List.length_append, Nat.add_assoc] at hCount hMany
    omega
  have hThree : (List.replicate 15 markRoot.toWord).flatten ++ gap ++
      (List.replicate 15 markRoot.toWord).flatten ++ gap ++
      (List.replicate 15 markRoot.toWord).flatten <:+: cap ++ tail := by
    simpa only [hBlock, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc] using hSpan
  have hSelf := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev Hinput
      hCanonical
  obtain ⟨_, _, Minput, ls, cs, crs, ws, fs, frs, fls, frrs, ss, srs,
      os, ors, ols, orrs, scs, scrs, costs, edges, als, ars, mins, cns, bits, hComparison, _⟩ :=
    (isRankWinnerOutput_iff n (r + 1) Hinput Hinput).mp hSelf
  exact input_trace_of_retained_piece
    hRun hm hn hbound hr hprev Hinput hCanonical T held owner right hChoice hHeldOwner
    hOwnerRight hNoInterior oldPrefix newCut sourceTail inputTail rightGap hSourceWord
    hInputWord hLeftOnly hRightCut hLastWhole hActualBound hRightLong a markRoot ha hcyclic
    hnot hMarkerRel originalPre originalPost Npow hNpow hPowerWord hSmall hOwnerStart block
    gap phasePre Mphase hRotate hBlock hMphase hPhaseStart hPhaseUpper hFew hMany inputCap
    inputBody inputRight inputRoot inputCopies hInputGiantWord hInputCap hInputMax
    hInputRoot hInputPeriod hInputLong hCore hRetained hSubset hBaseBefore hNewAfter
    hBlockLength lost cap tail hOldCut hNewCut hAvoid hOwnerWord hThree Minput ls cs crs ws fs
    frs fls frrs ss srs os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison

end
end
end BurnsideX.Proof

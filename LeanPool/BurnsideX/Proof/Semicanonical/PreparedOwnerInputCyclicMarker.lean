/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedOwnerActualInputTrace

/-! # Cyclic marker bounds in the input of a prepared owner -/

@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem actual_left_selected_marker_count_le_one_of_end_aligned_trace
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a b c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hb : b ^ n ∈ relators n s) (hc : c ^ n ∈ relators n s)
    (word originalPre originalPost X corridor Y before trace : List (Fin m × Bool))
    (N J : ℕ)
    (hOriginal : word = originalPre ++ (List.replicate N a.toWord).flatten ++ originalPost)
    (hCorridor : word = X ++ corridor ++ Y)
    (hEndTrace : corridor = before ++ trace)
    (hTrace : trace <:+: (List.replicate J b.toWord).flatten)
    (hThirtyOne : (List.replicate 31 b.toWord).flatten <+: trace)
    (hCross : X.length + corridor.length ≤ originalPre.length + N * a.toWord.length)
    (hNoInside : ¬(List.replicate 31 b.toWord).flatten <:+:
      (List.replicate N a.toWord).flatten)
    (block H selectedPre selectedPost : List (Fin m × Bool)) (M : ℕ)
    (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (hSelected : word = selectedPre ++ (List.replicate M block).flatten ++ selectedPost)
    (hStart : originalPre.length ≤ selectedPre.length) :
    ((Finset.range M).filter (fun k =>
      X.length ≤ selectedPre.length + k * block.length ∧
        selectedPre.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          X.length + corridor.length)).card ≤ 1 := by
  classical
  have hTraceWord : word = (X ++ before) ++ trace ++ Y := by
    simpa only [hEndTrace, List.append_assoc] using hCorridor
  have hBefore : (X ++ before).length ≤ originalPre.length := by
    by_contra hNot
    obtain ⟨rest, hRest⟩ := hThirtyOne
    have hAnchorWord : word = (X ++ before) ++ (List.replicate 31 b.toWord).flatten ++
        (rest ++ Y) := by
      simpa only [← hRest, List.append_assoc] using hTraceWord
    apply hNoInside
    apply isInfix_of_literal_interval_containment word (X ++ before)
      (List.replicate 31 b.toWord).flatten (rest ++ Y)
      originalPre (List.replicate N a.toWord).flatten originalPost hAnchorWord hOriginal
    · omega
    · have hFits := (show (List.replicate 31 b.toWord).flatten <+: trace from ⟨rest,
        hRest⟩).length_le
      simp only [hEndTrace, List.length_append, PowerRemainder.length_flatten_replicate]
        at hCross hFits ⊢
      omega
  have hTraceBudget := periodic_marker_corridor_count_le_one_in_relator_fraction m n hm hn
    hbound s hs hprev a b c ha hcan hnot hb hc block H word selectedPre selectedPost
      (X ++ before) trace Y hRotate hBlock M J hSelected hTraceWord hTrace
  have hSubset : ((Finset.range M).filter (fun k =>
      X.length ≤ selectedPre.length + k * block.length ∧
        selectedPre.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          X.length + corridor.length)) ⊆
      ((Finset.range M).filter (fun k =>
        (X ++ before).length ≤ selectedPre.length + k * block.length ∧
          selectedPre.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
            (X ++ before).length + trace.length)) := by
    intro k hk
    have hData := Finset.mem_filter.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨hData.1, ?_, ?_⟩
    · omega
    · simpa only [hEndTrace, List.length_append, Nat.add_assoc] using hData.2.2
  exact (Finset.card_le_card hSubset).trans hTraceBudget

/-- The31-period input trace, when wholly inside the ORIGINAL tested
power, puts30 periods in one cyclic cut of that same primitive period. -/
private theorem actual_cyclic_thirty_marker_of_thirtyone_in_original_power
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hb : b ^ n ∈ relators n s) (N : ℕ)
    (hInside : (List.replicate 31 b.toWord).flatten <:+:
      (List.replicate N a.toWord).flatten) :
    ∃ phase : ℕ, (List.replicate 30 b.toWord).flatten <:+: a.toWord.rotate phase := by
  have hShort := new_relator_overlap_lt_sum_of_periods m n hm hn hbound s (by omega)
    hprev a b ha hcan.cyclicallyReduced hnot hb N 31
      (List.replicate 31 b.toWord).flatten hInside (List.infix_refl _)
  have hThirty : 30 * b.toWord.length ≤ a.toWord.length := by
    simp only [PowerRemainder.length_flatten_replicate] at hShort
    omega
  obtain ⟨U, V, hUV, hPre⟩ := exists_cyclic_cut_of_replicate_infix
    a.toWord (List.replicate 31 b.toWord).flatten N hInside
  have hLength : (V ++ U).length = a.toWord.length := by
    rw [hUV, List.length_append, List.length_append, Nat.add_comm]
  have hPrefix : (List.replicate 30 b.toWord).flatten <+: V ++ U := by
    have hSmall : (List.replicate 30 b.toWord).flatten <+:
        (List.replicate (N + 2) (V ++ U)).flatten :=
      ((flatten_replicate_prefix b.toWord (show 30 ≤ 31 by omega)).trans hPre).trans
        (flatten_replicate_prefix (V ++ U) (by omega))
    have hRoot : V ++ U <+: (List.replicate (N + 2) (V ++ U)).flatten := by
      simpa only [List.replicate_one, List.flatten_singleton] using
        flatten_replicate_prefix (V ++ U) (show 1 ≤ N + 2 by omega)
    apply List.prefix_of_prefix_length_le hSmall hRoot
    simpa only [PowerRemainder.length_flatten_replicate, hLength] using hThirty
  refine ⟨U.length, ?_⟩
  rw [hUV, List.rotate_append_length_eq]
  exact hPrefix.isInfix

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

include hRun in
theorem rank_actual_prepared_owner_has_cyclic_thirty_marker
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
    (hInputLong : 78 * inputRoot.toWord.length ≤ inputBody.length) :
    ∃ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) ∧
      ∃ phase : ℕ, (List.replicate 30 b.toWord).flatten <:+: a.toWord.rotate phase := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  obtain ⟨lost, cap, tail, traceRoot, traceStart, trace, traceTail, traceCopies,
      _hOldCut, hNewCut, _hLeftRoom, hRightRoom, hTraceRoot, hTracePeriod,
      _hTraceWord, _hTraceLong, _hTraceEnd, hTraceSuffix, hTrace31⟩ :=
    rank_actual_prepared_owner_has_end_aligned_input_trace (hRun := hRun)
      hm hn hbound hr hprev Hinput hCanonical T held owner right hChoice hHeldOwner hOwnerRight
          hNoInterior
      oldPrefix newCut sourceTail inputTail actualTail lostPrefix heldCap heldTail rightGap
      hWhole hSourceWord hInputWord hLeftOnly hFinalWord hOldHeldCut hNewHeldCut hRightCut
          hLastWhole
      hActualBound hRightLong a markRoot ha hcyclic hnot hMarkerRel hHeldCapAvoid
      originalPre originalPost Npow hNpow hPowerWord hSmall hOwnerStart block gap phasePre
          phasePost Mphase
      hRotate hBlock hSelectedWord hMphase hPhaseStart hPhaseUpper hFew hMany
      inputCap inputBody inputRight inputRoot inputCopies hInputGiantWord hInputCap hInputMax
          hInputRoot
      hInputPeriod hInputLong
  have hCorridorWord : (words T).toWord = ((signedOcc T owner).1 ++ (signedOcc T owner).2.1) ++
      (cap ++ tail) ++ actualTail := by
    simpa only [hNewCut, List.append_assoc] using hFinalWord
  have h31Inside : (List.replicate 31 traceRoot.toWord).flatten <:+:
      (List.replicate Npow a.toWord).flatten := by
    by_contra hNoInside
    obtain ⟨before, hBefore⟩ := hTraceSuffix
    have hEndTrace : cap ++ tail = (cap ++ before) ++ trace := by
      simpa only [List.append_assoc] using congrArg (cap ++ ·) hBefore.symm
    have hCount := actual_left_selected_marker_count_le_one_of_end_aligned_trace
      hm hn hbound (by omega) hCore a traceRoot markRoot ha hcyclic hnot hTraceRoot hMarkerRel
      (words T).toWord originalPre originalPost ((signedOcc T owner).1 ++ (signedOcc T owner).2.1)
      (cap ++ tail) actualTail (cap ++ before) trace Npow traceCopies
      hPowerWord hCorridorWord hEndTrace hTracePeriod.isInfix hTrace31
      (by have hLength := congrArg List.length hNewCut
          simp only [List.length_append] at hLength
          have hMultiply := Nat.mul_le_mul_right a.toWord.length (show Npow - 2 ≤ Npow by omega)
          simp only [List.length_append]
          omega)
      hNoInside block gap phasePre phasePost Mphase hRotate hBlock hSelectedWord hPhaseStart
    have hCountMany := hMany
    simp only [hNewCut, List.length_append, Nat.add_assoc] at hCount hCountMany
    omega
  obtain ⟨phase, hPhase⟩ := actual_cyclic_thirty_marker_of_thirtyone_in_original_power
    hm hn hbound (by omega) hCore a traceRoot ha hcyclic hnot hTraceRoot Npow h31Inside
  exact ⟨traceRoot, hTraceRoot, phase, hPhase⟩

end

/-- The inverse of the same literal thirtieth-power cyclic marker is a
current cyclic marker in the original word. The actual reflected cut is kept. -/
theorem cyclic_thirty_current_marker_of_inverse
    {m n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n s)
    (phase : ℕ) (hMarker : (List.replicate 30 b.toWord).flatten <:+: a⁻¹.toWord.rotate phase) :
    b⁻¹ ^ n ∈ relators n s ∧
      ∃ inversePhase : ℕ, (List.replicate 30 b⁻¹.toWord).flatten <:+: a.toWord.rotate inversePhase
          := by
  refine ⟨?_, a.toWord.length - phase % a.toWord.length, ?_⟩
  · simpa only [inv_pow] using
      relators_inv_of_core n s hn hs hCore (b ^ n) hb
  · simpa only [invRev_flatten_replicate, invRev_rotate, FreeGroup.toWord_inv,
      FreeGroup.invRev_invRev, FreeGroup.invRev_length] using invRev_isInfix hMarker

end BurnsideX.Proof

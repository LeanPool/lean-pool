/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module



public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedNoIntermediateInputMark

public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentMarkerSourcePrefixContradiction
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedMiddleOutsideTurns
public import LeanPool.BurnsideX.Proof.Rank.MissingHeldEndpointCrops
public import LeanPool.BurnsideX.Proof.Semicanonical.SevenForeignPrefix
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSourceStopPacket
public import LeanPool.BurnsideX.Proof.Semicanonical.CoherentWinnerGapPosition
public import LeanPool.BurnsideX.Proof.Rank.SmallGapPowerBounds

/-! Staged direct current-cyclic-marker product consumer. The private finite
physical scan count below is part of the intended original proof, not an
additional Higher interface. The original wrapper is not activated yet. -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s Ns : ℕ} {C : FreeGroup (Fin m)}
    {E : Fin Ns → Fin Ns → Prop} [DecidableRel E]
    {lengths : Fin Ns → ℕ} {cores : Fin Ns → List (Fin m × Bool)}
    {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s Ns C E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s Ns E lengths words familyOcc
        familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (sequence : ℕ → Bool) (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft allowedRight : Fin Ns → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s Ns sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)

include hFamily hSigned hm hn hbound hs hprev hPolicy

section

variable
    (base : Finset (Fin Ns))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (first last : Fin Ns) (hFirstLast : first < last)
    (hChain : ∀ k l : Fin Ns, k ⋖ l → first ≤ k → l ≤ last → interacts k l)
    (hProper : ∀ k : Fin Ns, first < k → k < last →
      78 * (signedRoots base k).toWord.length ≤ (signedOcc base k).2.1.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q)) (hc : c ^ n ∈ relators n s)
    (H P Q : List (Fin m × Bool))
    (hBlock : a.toWord = (List.replicate 15 c.toWord).flatten ++ H)
    (N : ℕ) (hN : 9 ≤ N)
    (hWord : (words base).toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate N a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hOrigin : (signedOcc base first).1.length ≤ P.length)

include base hBase first last hFirstLast hChain hProper a c ha hcan hnot hc H P Q hBlock N hN
    hWord hSmall hOrigin in
private theorem actual_source_chain_marker_slots_le_four :
    ((Finset.range N).filter (fun q =>
      (signedOcc base first).1.length + (signedOcc base first).2.1.length ≤
          P.length + q * a.toWord.length ∧
        P.length + q * a.toWord.length + (List.replicate 15 c.toWord).flatten.length ≤
          (signedOcc base last).1.length)).card ≤ 4 := by
  classical
  let marker := (List.replicate 15 c.toWord).flatten
  let slots := (Finset.range N).filter (fun q =>
    (signedOcc base first).1.length + (signedOcc base first).2.1.length ≤
      P.length + q * a.toWord.length ∧
    P.length + q * a.toWord.length + marker.length ≤ (signedOcc base last).1.length)
  change slots.card ≤ 4
  by_contra hTooMany
  have hNe : slots.Nonempty := Finset.card_pos.mp (by omega)
  let lo := slots.min' hNe
  let hi := slots.max' hNe
  have hLo := Finset.mem_filter.mp (Finset.min'_mem slots hNe)
  have hHi := Finset.mem_filter.mp (Finset.max'_mem slots hNe)
  change lo ∈ Finset.range N ∧
    (signedOcc base first).1.length + (signedOcc base first).2.1.length ≤ P.length + lo *
        a.toWord.length ∧
    P.length + lo * a.toWord.length + marker.length ≤ (signedOcc base last).1.length at hLo
  change hi ∈ Finset.range N ∧
    (signedOcc base first).1.length + (signedOcc base first).2.1.length ≤ P.length + hi *
        a.toWord.length ∧
    P.length + hi * a.toWord.length + marker.length ≤ (signedOcc base last).1.length at hHi
  have hInterval : slots ⊆ Finset.Icc lo hi := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le slots q hq, Finset.le_max' slots q hq⟩
  have hCardInterval := Finset.card_le_card hInterval
  rw [Nat.card_Icc] at hCardInterval
  have hSpan : lo + 4 ≤ hi := by omega
  have hLoN : lo < N := Finset.mem_range.mp hLo.1
  have hHiN : hi < N := Finset.mem_range.mp hHi.1
  have haPos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hMarkerLength : marker.length ≤ a.toWord.length := by
    rw [hBlock]
    dsimp only [marker]
    simp only [List.length_append]
    omega
  have hFiveBeforeTerminal : P.length + lo * a.toWord.length + 4 * a.toWord.length + marker.length ≤
      (signedOcc base last).1.length := by
    have hMul := Nat.mul_le_mul_right a.toWord.length hSpan
    simp only [Nat.add_mul] at hMul
    omega
  have hFiveBeforePowerEnd : P.length + lo * a.toWord.length + 4 * a.toWord.length + marker.length ≤
      P.length + N * a.toWord.length := by
    have hMul := Nat.mul_le_mul_right a.toWord.length (show lo + 5 ≤ N by omega)
    simp only [Nat.add_mul] at hMul
    omega
  have hTerminalNotLeft : ¬(signedOcc base last).1.length ≤ P.length := by omega
  have hMarkWord (k : Fin Ns) : (words base).toWord =
      (signedOcc base k).1 ++ (signedOcc base k).2.1 ++ (signedOcc base k).2.2 :=
    ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side base k).maximal).2.1
  have hFirstWord : (words base).toWord = P ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate (N - 2) a.toWord).flatten ++ Q) := by
    rw [hWord]
    conv_lhs =>
      rw [show N = 2 + (N - 2) by omega, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hLeftEnd (k : Fin Ns) (hk : (signedOcc base k).1.length ≤ P.length) :
      (signedOcc base k).1.length + (signedOcc base k).2.1.length < P.length + 2 *
          a.toWord.length := by
    obtain ⟨J, hPeriod⟩ := (hSigned.side base k).fractional
    have h := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound s hs hprev a (signedRoots base k) ha hcan hnot
        (hSigned.side base k).relator 2 J (words base) P (List.replicate 2 a.toWord).flatten
        ((List.replicate (N - 2) a.toWord).flatten ++ Q)
        (signedOcc base k).1 (signedOcc base k).2.1 (signedOcc base k).2.2 hFirstWord
        (hMarkWord k) (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
            hPeriod hk
    simpa only [PowerRemainder.length_flatten_replicate] using h
  let leftLabels := (Finset.Icc first last).filter (fun k => (signedOcc base k).1.length ≤ P.length)
  have hLeftNe : leftLabels.Nonempty :=
    ⟨first, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hFirstLast.le⟩, hOrigin⟩⟩
  let k := leftLabels.max' hLeftNe
  have hk := Finset.mem_filter.mp (Finset.max'_mem leftLabels hLeftNe)
  have hkInterval := Finset.mem_Icc.mp hk.1
  have hklast : k < last := lt_of_le_of_ne hkInterval.2 (by
    intro hEq
    exact hTerminalNotLeft (hEq ▸ hk.2))
  let l : Fin Ns := ⟨k.val + 1, by have := last.isLt; change k.val < last.val at hklast; omega⟩
  have hCover : k ⋖ l := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hlLast : l ≤ last := by change k.val + 1 ≤ last.val; change k.val < last.val at hklast; omega
  have hlStart : P.length < (signedOcc base l).1.length := by
    by_contra hNot
    have hlMember : l ∈ leftLabels := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hkInterval.1.trans hCover.le, hlLast⟩, by omega⟩
    exact (not_le_of_gt hCover.lt) (Finset.le_max' leftLabels l hlMember)
  have hNLength : N * a.toWord.length = (N - 2) * a.toWord.length + 2 * a.toWord.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hlAfter : l = last ∨ P.length + (N - 2) * a.toWord.length < (signedOcc base l).1.length := by
    by_cases hEq : l = last
    · exact Or.inl hEq
    right
    have hlProper : l < last := lt_of_le_of_ne hlLast hEq
    have hEnd : P.length + N * a.toWord.length ≤
        (signedOcc base l).1.length + (signedOcc base l).2.1.length := by
      by_contra hNot
      have hPowerFactor : (List.replicate N a.toWord).flatten <:+: (words base).toWord := ⟨P, Q,
          hWord.symm⟩
      have hReduced := FreeGroup.isReduced_toWord.infix hPowerFactor
      have hLocalWord : (FreeGroup.mk (List.replicate N a.toWord).flatten).toWord =
          [] ++ (List.replicate N a.toWord).flatten ++ [] := by
        rw [FreeGroup.toWord_mk, hReduced.reduce_eq]
        simp only [List.nil_append, List.append_nil]
      obtain ⟨L, R, _, hL, hR, _, _, hLocal⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
          (hSigned.side base l).maximal).in_common_middle
        m n hm hn hbound s hprev (words base) (FreeGroup.mk (List.replicate N a.toWord).flatten)
        (signedOcc base l).1 (signedOcc base l).2.1 (signedOcc base l).2.2
        P Q [] [] (List.replicate N a.toWord).flatten hWord hLocalWord hlStart
        (by rw [PowerRemainder.length_flatten_replicate]; omega)
      obtain ⟨J, hPeriod⟩ := (hSigned.side base l).fractional
      apply hSmall
      refine ⟨L, (signedOcc base l).2.1, R, hL, hR, ?_, signedRoots base l, J,
        (hSigned.side base l).relator, hPeriod, hProper l (hkInterval.1.trans_lt hCover.lt)
            hlProper⟩
      simpa only [List.nil_append, List.append_nil] using hLocal
    have hLastWord : (words base).toWord = (P ++ (List.replicate (N - 2) a.toWord).flatten) ++
        (List.replicate 2 a.toWord).flatten ++ Q := by
      rw [hWord]
      conv_lhs => rw [show N = (N - 2) + 2 by omega, List.replicate_add, List.flatten_append]
      simp only [List.append_assoc]
    obtain ⟨J, hPeriod⟩ := (hSigned.side base l).fractional
    have h := rank_fractional_occurrence_starts_after_foreign_periodic_span
      m n hm hn hbound s hs hprev a (signedRoots base l) ha hcan hnot
        (hSigned.side base l).relator 2 J (words base)
        (P ++ (List.replicate (N - 2) a.toWord).flatten) (List.replicate 2 a.toWord).flatten Q
        (signedOcc base l).1 (signedOcc base l).2.1 (signedOcc base l).2.2 hLastWord
        (hMarkWord l) (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriod
        (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
    simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using h
  let phase := if P.length + 2 * a.toWord.length ≤ P.length + lo * a.toWord.length then lo else lo
      + 2
  have hPhaseN : phase + 2 < N := by dsimp only [phase]; split_ifs <;> omega
  have hBefore : (signedOcc base k).1.length + (signedOcc base k).2.1.length ≤
      P.length + phase * a.toWord.length := by
    have hEnd := hLeftEnd k hk.2
    dsimp only [phase]
    split_ifs with hCase
    · omega
    · simp only [Nat.add_mul]
      omega
  have hAfter : P.length + phase * a.toWord.length + 2 * a.toWord.length + marker.length ≤
      (signedOcc base l).1.length := by
    have hSeven := Nat.mul_le_mul_right a.toWord.length (show 7 ≤ N - 2 by omega)
    dsimp only [phase]
    split_ifs with hCase
    · rcases hlAfter with hEq | hAfter
      · rw [hEq]; omega
      · omega
    · simp only [Nat.add_mul]
      rcases hlAfter with hEq | hAfter
      · rw [hEq]; omega
      · omega
  let guardPrefix := P ++ (List.replicate phase a.toWord).flatten
  let triple := (List.replicate 2 a.toWord).flatten ++ marker
  let guardSuffix := H ++ (List.replicate (N - phase - 2 - 1) a.toWord).flatten ++ Q
  have hTripleWord : (words base).toWord = guardPrefix ++ triple ++ guardSuffix := by
    rw [hWord]
    exact repeated_marker_cut a.toWord marker H P Q hBlock N phase 2 hPhaseN
  have hLeftPrefix : (signedOcc base k).1 ++ (signedOcc base k).2.1 <+: (words base).toWord :=
    ⟨(signedOcc base k).2.2, (hMarkWord k).symm⟩
  have hRightPrefix : (signedOcc base l).1 <+: (words base).toWord :=
    ⟨(signedOcc base l).2.1 ++ (signedOcc base l).2.2,
      by simpa only [List.append_assoc] using (hMarkWord l).symm⟩
  obtain ⟨actualGap, hGap⟩ := List.prefix_of_prefix_length_le hLeftPrefix hRightPrefix (by
    simp only [List.length_append]
    omega)
  have hGapWord : (words base).toWord = ((signedOcc base k).1 ++ (signedOcc base k).2.1) ++
      actualGap ++ ((signedOcc base l).2.1 ++ (signedOcc base l).2.2) := by
    simpa only [← hGap, List.append_assoc] using hMarkWord l
  have hTripleInside : triple <:+: actualGap := by
    apply isInfix_of_literal_interval_containment (words base).toWord guardPrefix triple guardSuffix
      ((signedOcc base k).1 ++ (signedOcc base k).2.1) actualGap
      ((signedOcc base l).2.1 ++ (signedOcc base l).2.2) hTripleWord hGapWord
    · simpa only [guardPrefix, List.length_append, PowerRemainder.length_flatten_replicate] using
        hBefore
    · have hGapLength := congrArg List.length hGap
      simp only [List.length_append] at hGapLength
      simpa only [guardPrefix, triple, List.length_append,
          PowerRemainder.length_flatten_replicate] using
        (show P.length + phase * a.toWord.length + (2 * a.toWord.length + marker.length) ≤
          ((signedOcc base k).1 ++ (signedOcc base k).2.1).length + actualGap.length by
            simp only [List.length_append]; omega)
  have hGuards : marker ++ H ++ marker ++ H ++ marker <:+: actualGap := by
    simpa only [triple, hBlock, marker, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hTripleInside
  exact rank_no_essential_interaction_of_three_guards_at_bounded_base hFamily hSigned hm hn hbound
    (by omega) hprev sequence interacts allowedLeft allowedRight hPolicy base hBase
      k l hCover actualGap hGap.symm c c c hc hc hc H H hGuards
      (hChain k l hCover hkInterval.1 hlLast)

end

private theorem actual_proper_source_scan_stop_starts_before_tested_power
    (base : Finset (Fin Ns))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))
    (first last : Fin Ns) (hFirstLast : first < last)
    (hChain : ∀ k l : Fin Ns, k ⋖ l → first ≤ k → l ≤ last → interacts k l)
    (hProper : ∀ k : Fin Ns, first < k → k < last →
      78 * (signedRoots base k).toWord.length ≤ (signedOcc base k).2.1.length)
    (hLastLong : 78 * (signedRoots base last).toWord.length ≤ (signedOcc base last).2.1.length)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q)) (hc : c ^ n ∈ relators n s)
    (H P Q : List (Fin m × Bool))
    (hBlock : a.toWord = (List.replicate 15 c.toWord).flatten ++ H)
    (N : ℕ) (hN : 9 ≤ N)
    (hWord : (words base).toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate N a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hOrigin : (signedOcc base first).1.length ≤ P.length) :
    (signedOcc base last).1.length ≤ P.length := by
  classical
  by_contra hAfter
  have haPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  obtain ⟨J, hLastPeriod⟩ := (hSigned.side base last).fractional
  obtain ⟨I, hFirstPeriod⟩ := (hSigned.side base first).fractional
  have hFirstWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side base first).maximal).2.1
  have hLastWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side base last).maximal).2.1
  have hLastEnd : P.length + N * a.toWord.length ≤
      (signedOcc base last).1.length + (signedOcc base last).2.1.length := by
    by_contra hNot
    have hLocalWord : (FreeGroup.mk (List.replicate N a.toWord).flatten).toWord =
        [] ++ (List.replicate N a.toWord).flatten ++ [] := by
      rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate N).isReduced.reduce_eq]
      simp only [List.nil_append, List.append_nil]
    obtain ⟨L, R, _, hL, hR, _, _, hMax⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
        (hSigned.side base last).maximal).in_common_middle
      m n hm hn hbound s hprev (words base) (FreeGroup.mk (List.replicate N a.toWord).flatten)
      (signedOcc base last).1 (signedOcc base last).2.1 (signedOcc base last).2.2 P Q [] []
      (List.replicate N a.toWord).flatten hWord hLocalWord (by omega)
      (by simp only [PowerRemainder.length_flatten_replicate]; omega)
    exact hSmall ⟨L, (signedOcc base last).2.1, R, hL, hR,
      by simpa only [List.nil_append, List.append_nil] using hMax,
      signedRoots base last, J, (hSigned.side base last).relator, hLastPeriod, hLastLong⟩
  have hEarlyWord : (words base).toWord = P ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate (N - 2) a.toWord).flatten ++ Q) := by
    rw [hWord]
    conv_lhs => rw [show N = 2 + (N - 2) by omega, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hFirstEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span
    m n hm hn hbound s hs hprev a (signedRoots base first) ha hcan hnot
    (hSigned.side base first).relator 2 I (words base) P (List.replicate 2 a.toWord).flatten
    ((List.replicate (N - 2) a.toWord).flatten ++ Q)
    (signedOcc base first).1 (signedOcc base first).2.1 (signedOcc base first).2.2
    hEarlyWord hFirstWord (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
    hFirstPeriod hOrigin
  have hLateWord : (words base).toWord = (P ++ (List.replicate (N - 2) a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ Q := by
    rw [hWord]
    conv_lhs => rw [show N = (N - 2) + 2 by omega, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hSplit : N * a.toWord.length = (N - 2) * a.toWord.length + 2 * a.toWord.length := by
    rw [← Nat.add_mul, show N - 2 + 2 = N by omega]
  have hLastStart := rank_fractional_occurrence_starts_after_foreign_periodic_span
    m n hm hn hbound s hs hprev a (signedRoots base last) ha hcan hnot
    (hSigned.side base last).relator 2 J (words base)
    (P ++ (List.replicate (N - 2) a.toWord).flatten) (List.replicate 2 a.toWord).flatten Q
    (signedOcc base last).1 (signedOcc base last).2.1 (signedOcc base last).2.2
    hLateWord hLastWord (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
    hLastPeriod (by
      simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      rw [Nat.add_assoc, ← hSplit]
      exact hLastEnd)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hFirstEnd hLastStart
  have hMarkerLength : (List.replicate 15 c.toWord).flatten.length ≤ a.toWord.length := by
    rw [hBlock, List.length_append]
    omega
  have hBudget := actual_source_chain_marker_slots_le_four hFamily hSigned hm hn hbound hs hprev
    sequence interacts allowedLeft allowedRight hPolicy base hBase first last hFirstLast hChain
        hProper
    a c ha hcan hnot hc H P Q hBlock N hN hWord hSmall hOrigin
  have hSub : Finset.Icc 2 6 ⊆ (Finset.range N).filter (fun k =>
      (signedOcc base first).1.length + (signedOcc base first).2.1.length ≤ P.length + k *
          a.toWord.length ∧
        P.length + k * a.toWord.length + (List.replicate 15 c.toWord).flatten.length ≤
          (signedOcc base last).1.length) := by
    intro k hk
    have hkBounds := Finset.mem_Icc.mp hk
    have hLow := Nat.mul_le_mul_right a.toWord.length hkBounds.1
    have hHigh := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ N - 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hHigh
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  have hFive : (Finset.Icc 2 6).card = 5 := by rw [Nat.card_Icc]
  have hLower := Finset.card_le_card hSub
  rw [hFive] at hLower
  omega

end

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
    (T : Finset (Fin Ns)) (i j : Fin Ns)

include hRun hm hn hbound hr hprev Hinput hCanonical T i j in
theorem exists_rank_left_prepared_last_whole_owner_with_eligible_folded_start
    (_hiT : i ∈ T) (hChoice : choice i.val = true)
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
    (H foldPre foldPost : List (Fin m × Bool))
    (hBlock : a.toWord = (List.replicate 15 c.toWord).flatten ++ H)
    (hAvoid : ¬(List.replicate 15 c.toWord).flatten <:+: cap)
    (hGuards : (List.replicate 15 c.toWord).flatten ++ H ++
      (List.replicate 15 c.toWord).flatten ++ H ++
      (List.replicate 15 c.toWord).flatten <:+: cap ++ leftTail)
    (Nfold : ℕ) (hNfold : 9 ≤ Nfold)
    (hFoldWord : (words T).toWord = foldPre ++ (List.replicate Nfold a.toWord).flatten ++ foldPost)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate Nfold a.toWord).flatten) L u
          R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (hOrigin : (signedOcc T i).1.length ≤ foldPre.length) :
    ∃ p : Fin Ns, i ≤ p ∧ p < j ∧
      (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length ≤ oldCut.length ∧
      (∀ k : Fin Ns,
        (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ oldCut.length → k ≤ p) ∧
      78 * (signedRoots T p).toWord.length ≤ (signedOcc T p).2.1.length ∧
      (signedOcc T p).1.length ≤ foldPre.length := by
  classical
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  let marker := (List.replicate 15 c.toWord).flatten
  let base := T.filter (fun k => k ≤ i)
  let newCut := outputHead ++ leftTail
  let oldTail := afterCut ++ sourceTail
  have hSourceCut : C.toWord = oldCut ++ oldTail := by
    simpa only [hZ, hCut, oldTail, List.append_assoc] using hSource
  have hLeftCut : (words base).toWord = newCut ++ oldTail := by
    simpa only [base, newCut, oldTail, hZ, List.append_assoc] using hLeftOnly
  have hRetained : newCut <+: (words T).toWord :=
    ⟨afterCut ++ outputTail, by simpa only [newCut, hOutputHead, hZ, List.append_assoc] using
        hFinal.symm⟩
  have hOriginalCut : oldCut =
      (familyOcc ∅ i).1 ++ (familyOcc ∅ i).2.1 ++ lostPrefix ++ leftTail := by
    simp only [hCut, hSourceHead, List.append_assoc]
  obtain ⟨before, after, hThreeWord⟩ := hGuards
  have hFirstCut : cap ++ leftTail = before ++ marker ++ H ++ marker ++ (H ++ marker ++ after) := by
    simpa only [marker, List.append_assoc] using hThreeWord.symm
  obtain ⟨rest, _hCapRest, _hRest, hLeftTail⟩ := second_guard_retained_after_avoiding_prefix
    cap leftTail before marker H marker (H ++ marker ++ after) hFirstCut hAvoid
  have hcPos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) c hc).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hTailPositive : 0 < leftTail.length := by
    have hLength := congrArg List.length hLeftTail
    simp only [marker, List.length_append, PowerRemainder.length_flatten_replicate] at hLength
    omega
  have hIWhole : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ oldCut.length := by
    rw [hOriginalCut]
    simp only [List.length_append]
    omega
  rcases exists_rank_prepared_source_last_whole_prefix_owner_and_scan
      hRun hm hn hbound hr hprev Hinput hCanonical oldCut oldTail inputTail
      hSourceCut hInput i hChoice with hNone | ⟨p, hWhole, hLast, hScanAlternative⟩
  · have h := hNone i
    omega
  have hip : i ≤ p := hLast i hIWhole
  have hpj : p < j := by
    by_contra hNot
    have hStarts := hRun.family.ordered.monotone (show j ≤ p by omega)
    omega
  have hSubset : base ⊆ T := Finset.filter_subset _ _
  have hBaseBefore (k : Fin Ns) (hk : k ∈ base) : k ≤ i := (Finset.mem_filter.mp hk).2
  have hLater (k : Fin Ns) (hk : k ∈ T) (hkBase : k ∉ base) : p < k := by
    rcases hNoInterior k hk with hki | hjk
    · exact False.elim (hkBase (Finset.mem_filter.mpr ⟨hk, hki⟩))
    · exact hpj.trans_le hjk
  by_cases hSameOwner : p = i
  · subst p
    exact ⟨i, le_rfl, hpj, hWhole, hLast, hILong, hOrigin⟩
  have hip : i < p := by omega
  have hBaseLeft (k : Fin Ns) (hk : k ∈ base) : k < p := (hBaseBefore k hk).trans_lt hip
  have hLong : 78 * (signedRoots T p).toWord.length ≤ (signedOcc T p).2.1.length := by
    by_cases hStrict : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length < oldCut.length
    · have hSelf := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev
        Hinput hCanonical
      obtain ⟨_, _, Minput, ls, cs, crs, ws, fs, frs, fls, frrs, ss, srs,
          os, ors, ols, orrs, scs, scrs, costs, edges, als, ars, mins, cns, bits, hComparison, _⟩ :=
        (isRankWinnerOutput_iff n (r + 1) Hinput Hinput).mp hSelf
      have hPrevious : ∀ q, q ≤ (r + 1) - 1 → RankConstructionHypotheses m n q triangles :=
        fun q hq => hprev q (by omega)
      have hFalse := rank_winner_run_choices_false_of_canonical_source m n hm hn hbound
        (r + 1) (by omega) triangles hPrevious Hinput hCanonical Minput ls cs crs ws fs frs fls
            frrs ss srs
        os ors ols orrs scs scrs costs edges als ars mins cns bits hComparison
      have hCWord : C.toWord = oldCut ++ [] ++ oldTail := by simpa only [List.append_nil] using
          hSourceCut
      have hThree : marker ++ H ++ marker ++ H ++ marker <:+: cap ++ leftTail :=
        ⟨before, after, by simpa only [marker, List.append_assoc] using hThreeWord⟩
      obtain ⟨afterGuard, hKN, hKM, _hAfter, hFullCube⟩ :=
        rank_signed_initial_prefix_cubes_of_three_guards_in_actual_left_corridor
          hRun.family hComparison.family hRun.signed hComparison.signed hm hn hbound (by omega)
              hCore
          i c c c hc hc oldCut [] oldTail inputTail lostPrefix leftTail cap H H
          hCWord hInput hOriginalCut hAvoid hThree
      have hCube (U : Finset (Fin (i.val + 1))) (k : Fin (i.val + 1)) :=
        (hFullCube U).choose_spec.2.2.2 k
      let S := Finset.univ.filter (fun k : Fin (i.val + 1) => Fin.castLE hKN k ∈ base)
      have hImage : S.image (Fin.castLE hKN) = base := by
        ext k
        constructor
        · intro hk
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
          exact (Finset.mem_filter.mp hv).2
        · intro hk
          let v : Fin (i.val + 1) := ⟨k.val, by
            have := hBaseBefore k hk
            change k.val ≤ i.val at this
            omega⟩
          have hCast : Fin.castLE hKN v = k := Fin.ext rfl
          exact Finset.mem_image.mpr ⟨v,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hCast] using hk⟩, hCast⟩
      obtain ⟨common, hCommonSource, hCommonOther, _hEnds, _hMatches⟩ := hFullCube S
      rw [hImage] at hCommonSource
      have hCommon : common ++ afterGuard = newCut := by
        apply List.append_cancel_right (bs := oldTail)
        simpa only [List.nil_append, List.append_assoc] using hCommonSource.symm.trans hLeftCut
      have hLeftOther : (ws (S.image (Fin.castLE hKM))).toWord = newCut ++ inputTail := by
        simpa only [← hCommon, List.append_assoc] using hCommonOther
      have hIndex : i.val < Minput := by omega
      have hDifferent : choice i.val ≠ bits i.val := by
        intro h
        have hBad : true = false := hChoice.symm.trans (h.trans (hFalse ⟨i.val, hIndex⟩))
        cases hBad
      exact rank_original_whole_prefix_owner_stays_eligible_at_retained_prefix
        (hRun := hRun) (hOtherRun := hComparison) hm hn hbound hr hprev i p hip hKN hKM hCube
        S T (by simpa only [hImage] using hSubset)
        (by intro k hk hkBase; exact hLater k hk (by simpa only [hImage] using hkBase))
        oldCut newCut oldTail inputTail hSourceCut hInput
        (by simpa only [hImage] using hLeftCut) hLeftOther hRetained hStrict hDifferent
    · have hEqual : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length = oldCut.length := by
        omega
      have hAfterPositive : 0 < afterCut.length := List.length_pos_iff.mpr hAfterCut
      have hSpanZ : Z = (rest ++ H) ++ a.toWord ++ marker ++ (after ++ afterCut) := by
        simp only [hZ, hLeftTail, hBlock, marker, List.append_assoc]
      have hSpanEnd : (sourceHead ++ (rest ++ H) ++ a.toWord ++ marker).length ≤
          (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length := by
        have hLength := congrArg List.length hLeftTail
        have hBlockLength : a.toWord.length = marker.length + H.length := by
          simpa only [List.length_append] using congrArg List.length hBlock
        have hCutLength := congrArg List.length hCut
        simp only [List.length_append] at hLength hCutLength ⊢
        omega
      have hEnd : (familyOcc ∅ p).1.length + (familyOcc ∅ p).2.1.length <
          sourceHead.length + Z.length := by
        have hCutLength := congrArg List.length hCut
        have hZLength := congrArg List.length hZ
        simp only [List.length_append] at hCutLength hZLength
        omega
      exact rank_original_owner_stays_eligible_after_coherently_retained_marker_span (hRun := hRun)
        hm hn hbound hr (fun q hq => (hprev q (by omega)).toRankCoreHypotheses)
        base T p hSubset hBaseLeft hLater sourceHead outputHead Z sourceTail outputTail
        (rest ++ H) (after ++ afterCut) a.toWord H
        hSource (by simpa only [base] using hLeftOnly) hFinal a c ha hcan hnot hc
        (List.IsRotated.refl _) hBlock hSpanZ hSpanEnd hEnd
  have hStart : (signedOcc T p).1.length ≤ foldPre.length := by
    rcases hScanAlternative with hBefore | ⟨own, hStart, t, g, mask, W, hScan, hEssential,
        hReached, hProper⟩
    · exact False.elim (not_le_of_gt hip hBefore)
    refine actual_proper_source_scan_stop_starts_before_tested_power hRun.family hRun.signed
      hm hn hbound (by omega) hCore rankCertificationSequence interacts allowedLeft allowedRight
          hRun.policy
      T hActualBound i p hip ?_ ?_ hLong a c ha hcan hnot hc H foldPre foldPost hBlock Nfold
      hNfold hFoldWord hSmall hOrigin
    · intro k l hCover hk hl
      exact hEssential k l hCover hk ((show l.val ≤ p.val from hl).trans hReached)
    · intro k hik hkp
      let q := k.val - i.val
      have hq : 1 ≤ q := by dsimp only [q]; change i.val < k.val at hik; omega
      have hqt : q < t := by dsimp only [q]; change k.val < p.val at hkp; omega
      have hIndex : (⟨i.val + q, by have := hScan.end_bound; omega⟩ : Fin Ns) = k := by
        apply Fin.ext
        dsimp only [q]
        change i.val < k.val at hik
        omega
      simpa only [hIndex] using hProper q hq hqt T
  exact ⟨p, hip.le, hpj, hWhole, hLast, hLong, hStart⟩

end

end ActualPrefixStop
end BurnsideX.Proof

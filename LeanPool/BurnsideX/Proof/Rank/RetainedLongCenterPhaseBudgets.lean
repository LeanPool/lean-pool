/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerMiddleBudget
public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.Proof.Turns.SharedWindowMaximality
public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts
public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerSpan

/-! # Periodic phase bounds at a long retained center -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two original-phase markers after a retained long current fraction put
every marker ending before that fraction's END in one actual maximal
current fraction. The lower counting cut is arbitrary. -/
theorem periodic_marker_prefix_count_le_one_of_two_markers_after_retained_long_center
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (W a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k)) (hc : c ^ n ∈ relators n s)
    (P R block H phaseP phaseQ X z Y : List (Fin m × Bool))
    (N M low : ℕ)
    (hOriginal : W.toWord = P ++ (List.replicate N a.toWord).flatten ++ R)
    (hPhase : W.toWord = phaseP ++ (List.replicate M block).flatten ++ phaseQ)
    (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (hPhaseStart : P.length ≤ phaseP.length)
    (hPhaseEnd : phaseP.length + M * block.length ≤ P.length + N * a.toWord.length)
    (hContext : W.toWord = X ++ z ++ Y)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n s) (J : ℕ)
    (hFraction : z <:+: (List.replicate J b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ z.length)
    (hAfterTwo : 2 ≤ ((Finset.range M).filter (fun k =>
      (X ++ z).length ≤ phaseP.length + k * block.length)).card)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate N a.toWord).flatten) L u R ∧
      ∃ d : FreeGroup (Fin m), ∃ K : ℕ, d ^ n ∈ relators n s ∧
        u <+: (List.replicate K d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length)) :
    ((Finset.range M).filter (fun k => low ≤ phaseP.length + k * block.length ∧
      phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
        (X ++ z).length)).card ≤ 1 := by
  classical
  let marker := (List.replicate 15 c.toWord).flatten
  have hMarkerLength : marker.length ≤ block.length := by
    simp only [hBlock, List.length_append, marker]
    omega
  obtain ⟨aligned, K, hAligned, hAlignedLength, hAlignedFraction⟩ := exists_aligned_rank_period
    m n hm hn hbound s (by omega) hprev b hb z J hFraction
  have hAlignedLong : 78 * aligned.toWord.length ≤ z.length := by
    simpa only [hAlignedLength] using hLong
  obtain ⟨vLeft, v, vRight, d, I, hMax, hd, hPeriod, hPeriodLength, hStart, hEnd, _hContains⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound s (by omega)
      hprev W X z Y hContext aligned hAligned K hAlignedFraction (by omega)
  have hvLong : 78 * d.toWord.length ≤ v.length := by
    rw [hPeriodLength]
    omega
  have hMaxWord := ((isMaximalRankOccurrence_iff n s W vLeft v vRight).mp hMax).2.1
  let afterSet := (Finset.range M).filter (fun k => (X ++ z).length ≤ phaseP.length + k *
      block.length)
  have hSize : 2 ≤ afterSet.card := hAfterTwo
  have hPair : ∃ i ∈ afterSet, ∃ j ∈ afterSet, i < j := by
    by_contra hNone
    push Not at hNone
    have hAtMost : afterSet.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      have hij := hNone i hi j hj
      have hji := hNone j hj i hi
      omega)
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := hPair
  have hiData := Finset.mem_filter.mp hi
  have hjData := Finset.mem_filter.mp hj
  have hjM := Finset.mem_range.mp hjData.1
  have hiFit : i + 1 + 1 ≤ M := by omega
  let guardBefore := phaseP ++ (List.replicate i block).flatten
  let guardSpan := block ++ marker
  let guardAfter := H ++ (List.replicate (M - i - 1 - 1) block).flatten ++ phaseQ
  have hGuardWord : W.toWord = guardBefore ++ guardSpan ++ guardAfter := by
    rw [hPhase]
    simpa only [guardBefore, guardSpan, guardAfter, List.replicate_one,
      List.flatten_singleton, List.append_assoc] using
      repeated_marker_cut block marker H phaseP phaseQ hBlock M i 1 hiFit
  have hGuardStart : guardBefore.length = phaseP.length + i * block.length := by
    simp only [guardBefore, List.length_append, PowerRemainder.length_flatten_replicate]
  have hGuardLength : guardSpan.length = block.length + marker.length := by
    simp only [guardSpan, List.length_append]
  have hBeforeSpan : vLeft.length ≤ guardBefore.length := by
    have hAfter := hiData.2
    simp only [List.length_append] at hAfter
    rw [hGuardStart]
    omega
  have hGuardInside : guardBefore.length + guardSpan.length ≤ P.length + N * a.toWord.length := by
    have hMul := Nat.mul_le_mul_right block.length hiFit
    simp only [Nat.add_mul, Nat.one_mul] at hMul
    rw [hGuardStart, hGuardLength]
    omega
  have hEndBeforeSpan : vLeft.length + v.length < guardBefore.length + guardSpan.length := by
    by_contra hNot
    have hSpanIn : guardSpan <:+: v := isInfix_of_literal_interval_containment W.toWord
      guardBefore guardSpan guardAfter vLeft v vRight hGuardWord hMaxWord hBeforeSpan (by omega)
    exact not_periodic_marker_span_in_relator_fraction m n hm hn hbound s hs hprev
      a d c ha hcan hnot hd hc block H hRotate hBlock I (hSpanIn.trans hPeriod.isInfix)
  have hEndBeforePower : vLeft.length + v.length < P.length + N * a.toWord.length := by omega
  have hStartBeforePower : vLeft.length ≤ P.length := by
    by_contra hNot
    have hPowerWord : (FreeGroup.mk (List.replicate N a.toWord).flatten).toWord =
        (List.replicate N a.toWord).flatten := by
      rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate N).isReduced.reduce_eq]
    obtain ⟨L', R', _hCut, hL', hR', _hLeftCut, _hRightCut, hInside⟩ :=
      hMax.in_common_middle m n hm hn hbound s hprev W
        (FreeGroup.mk (List.replicate N a.toWord).flatten) vLeft v vRight
        P R [] [] (List.replicate N a.toWord).flatten hOriginal
        (by simpa only [List.nil_append, List.append_nil] using hPowerWord)
        (by omega) (by simpa only [PowerRemainder.length_flatten_replicate] using hEndBeforePower)
    apply hSmall
    refine ⟨L', v, R', hL', hR', ?_, d, I, hd, hPeriod, hvLong⟩
    simpa only [List.nil_append, List.append_nil] using hInside
  have hFractionCount := periodic_marker_corridor_count_le_one_in_relator_fraction
    m n hm hn hbound s hs hprev a d c ha hcan hnot hd hc block H W.toWord phaseP phaseQ
      vLeft v vRight hRotate hBlock M I hPhase hMaxWord hPeriod.isInfix
  refine le_trans (Finset.card_le_card ?_) hFractionCount
  intro k hk
  have hkData := Finset.mem_filter.mp hk
  apply Finset.mem_filter.mpr
  refine ⟨hkData.1, ?_, ?_⟩
  · omega
  · have hEnding := hkData.2.2
    simp only [List.length_append] at hEnding
    omega

/-- Two original-phase markers before a retained long current fraction
put every marker starting after that fraction's START in one actual maximal
current fraction. The upper counting cut is arbitrary; the phase is not reflected. -/
theorem periodic_marker_suffix_count_le_one_of_two_markers_before_retained_long_center
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (W a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k)) (hc : c ^ n ∈ relators n s)
    (P R block H phaseP phaseQ X z Y : List (Fin m × Bool))
    (N M high : ℕ)
    (hOriginal : W.toWord = P ++ (List.replicate N a.toWord).flatten ++ R)
    (hPhase : W.toWord = phaseP ++ (List.replicate M block).flatten ++ phaseQ)
    (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (hPhaseStart : P.length ≤ phaseP.length)
    (hPhaseEnd : phaseP.length + M * block.length ≤ P.length + N * a.toWord.length)
    (hContext : W.toWord = X ++ z ++ Y)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n s) (J : ℕ)
    (hFraction : z <:+: (List.replicate J b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ z.length)
    (hBeforeTwo : 2 ≤ ((Finset.range M).filter (fun k =>
      phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          X.length)).card)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate N a.toWord).flatten) L u R ∧
      ∃ d : FreeGroup (Fin m), ∃ K : ℕ, d ^ n ∈ relators n s ∧
        u <+: (List.replicate K d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length)) :
    ((Finset.range M).filter (fun k => X.length ≤ phaseP.length + k * block.length ∧
      phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤ high)).card
          ≤ 1 := by
  classical
  let marker := (List.replicate 15 c.toWord).flatten
  have hMarkerLength : marker.length ≤ block.length := by
    simp only [hBlock, List.length_append, marker]
    omega
  obtain ⟨aligned, K, hAligned, hAlignedLength, hAlignedFraction⟩ := exists_aligned_rank_period
    m n hm hn hbound s (by omega) hprev b hb z J hFraction
  have hAlignedLong : 78 * aligned.toWord.length ≤ z.length := by
    simpa only [hAlignedLength] using hLong
  obtain ⟨vLeft, v, vRight, d, I, hMax, hd, hPeriod, hPeriodLength, hStart, hEnd, _hContains⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound s (by omega)
      hprev W X z Y hContext aligned hAligned K hAlignedFraction (by omega)
  have hvLong : 78 * d.toWord.length ≤ v.length := by
    rw [hPeriodLength]
    omega
  have hMaxWord := ((isMaximalRankOccurrence_iff n s W vLeft v vRight).mp hMax).2.1
  let beforeSet := (Finset.range M).filter (fun k => phaseP.length + k * block.length +
      marker.length ≤ X.length)
  have hSize : 2 ≤ beforeSet.card := hBeforeTwo
  have hPair : ∃ i ∈ beforeSet, ∃ j ∈ beforeSet, i < j := by
    by_contra hNone
    push Not at hNone
    have hAtMost : beforeSet.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      have hij := hNone i hi j hj
      have hji := hNone j hj i hi
      omega)
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := hPair
  have hjData := Finset.mem_filter.mp hj
  have hjM := Finset.mem_range.mp hjData.1
  have hiFit : i + 1 + 1 ≤ M := by omega
  let guardBefore := phaseP ++ (List.replicate i block).flatten
  let guardSpan := block ++ marker
  let guardAfter := H ++ (List.replicate (M - i - 1 - 1) block).flatten ++ phaseQ
  have hGuardWord : W.toWord = guardBefore ++ guardSpan ++ guardAfter := by
    rw [hPhase]
    simpa only [guardBefore, guardSpan, guardAfter, List.replicate_one,
      List.flatten_singleton, List.append_assoc] using
      repeated_marker_cut block marker H phaseP phaseQ hBlock M i 1 hiFit
  have hGuardStart : guardBefore.length = phaseP.length + i * block.length := by
    simp only [guardBefore, List.length_append, PowerRemainder.length_flatten_replicate]
  have hGuardLength : guardSpan.length = block.length + marker.length := by
    simp only [guardSpan, List.length_append]
  have hGuardBeforeCenter : guardBefore.length + guardSpan.length ≤ X.length := by
    have hMul := Nat.mul_le_mul_right block.length (show i + 1 ≤ j by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hMul
    rw [hGuardStart, hGuardLength]
    omega
  have hAfterSpan : guardBefore.length + guardSpan.length ≤ vLeft.length + v.length := by omega
  have hStartAfterSpan : guardBefore.length < vLeft.length := by
    by_contra hNot
    have hSpanIn : guardSpan <:+: v := isInfix_of_literal_interval_containment W.toWord
      guardBefore guardSpan guardAfter vLeft v vRight hGuardWord hMaxWord (by omega) hAfterSpan
    exact not_periodic_marker_span_in_relator_fraction m n hm hn hbound s hs hprev
      a d c ha hcan hnot hd hc block H hRotate hBlock I (hSpanIn.trans hPeriod.isInfix)
  have hStartAfterPower : P.length < vLeft.length := by rw [hGuardStart] at hStartAfterSpan; omega
  have hEndAfterPower : P.length + N * a.toWord.length ≤ vLeft.length + v.length := by
    by_contra hNot
    have hPowerWord : (FreeGroup.mk (List.replicate N a.toWord).flatten).toWord =
        (List.replicate N a.toWord).flatten := by
      rw [FreeGroup.toWord_mk, (hcan.cyclicallyReduced.flatten_replicate N).isReduced.reduce_eq]
    obtain ⟨L', R', _hCut, hL', hR', _hLeftCut, _hRightCut, hInside⟩ :=
      hMax.in_common_middle m n hm hn hbound s hprev W
        (FreeGroup.mk (List.replicate N a.toWord).flatten) vLeft v vRight
        P R [] [] (List.replicate N a.toWord).flatten hOriginal
        (by simpa only [List.nil_append, List.append_nil] using hPowerWord)
        hStartAfterPower (by simp only [PowerRemainder.length_flatten_replicate]; omega)
    apply hSmall
    refine ⟨L', v, R', hL', hR', ?_, d, I, hd, hPeriod, hvLong⟩
    simpa only [List.nil_append, List.append_nil] using hInside
  have hFractionCount := periodic_marker_corridor_count_le_one_in_relator_fraction
    m n hm hn hbound s hs hprev a d c ha hcan hnot hd hc block H W.toWord phaseP phaseQ
      vLeft v vRight hRotate hBlock M I hPhase hMaxWord hPeriod.isInfix
  refine le_trans (Finset.card_le_card ?_) hFractionCount
  intro k hk
  have hkData := Finset.mem_filter.mp hk
  have hkM := Finset.mem_range.mp hkData.1
  apply Finset.mem_filter.mpr
  refine ⟨hkData.1, ?_, ?_⟩
  · omega
  · change phaseP.length + k * block.length + marker.length ≤ vLeft.length + v.length
    have hMul := Nat.mul_le_mul_right block.length (show k + 1 ≤ M by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hMul
    omega

end BurnsideX.Proof

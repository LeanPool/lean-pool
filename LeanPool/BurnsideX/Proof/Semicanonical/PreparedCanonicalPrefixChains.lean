/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedPrefixDecisionEscape
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPrefixBoundaryLabels
public import LeanPool.BurnsideX.Proof.Semicanonical.CanonicalRunPreferences

/-! # Actual source scans forced by a canonical common-prefix comparison

The family on the common prefix is an actual supplied family. At rank two
the consumer constructs it from the preceding canonicality of that prefix.
No assertion that every raw prefix is preceding-rank canonical is made.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section PreparedCanonicalPrefixChains

variable {m n r N M : ℕ} {A B : FreeGroup (Fin m)}
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (choice otherChoice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n (r + 1) M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)

include hRun hOtherRun in
/-- An actual78-period prefix trace in a common prefix determines a complete
initial matching window in the other word. At equality with the cut only
its START/root is needed; no canonicality of the raw common prefix is used.
-/
private theorem prepared_initial_matching_at_long_common_prefix_trace
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankCoreHypotheses m n q triangles)
    {K : ℕ} (hKN : K + 1 ≤ N) (common oldTail newTail : List (Fin m × Bool))
    (hA : A.toWord = common ++ oldTail) (hB : B.toWord = common ++ newTail)
    (trace : List (Fin m × Bool))
    (hTrace : trace <+: (familyOcc ∅ (Fin.castLE hKN (Fin.last K))).2.1)
    (hLong : 78 * (familyRoots ∅ (Fin.castLE hKN (Fin.last K))).toWord.length ≤ trace.length)
    (hFits : (familyOcc ∅ (Fin.castLE hKN (Fin.last K))).1.length + trace.length ≤ common.length) :
    ∃ hKM : K + 1 ≤ M,
      ((signedOcc ∅ (Fin.castLE hKN (Fin.last K))).1 =
          (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ∧
        signedRoots ∅ (Fin.castLE hKN (Fin.last K)) =
          otherSignedRoots ∅ (Fin.castLE hKM (Fin.last K))) ∧
      ∀ q : Fin K,
        (signedOcc ∅ (Fin.castLE hKN q.castSucc)).1 = (otherSignedOcc ∅ (Fin.castLE hKM
            q.castSucc)).1 ∧
        (signedOcc ∅ (Fin.castLE hKN q.castSucc)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM
            q.castSucc)).2.1 ∧
        signedRoots ∅ (Fin.castLE hKN q.castSucc) = otherSignedRoots ∅ (Fin.castLE hKM q.castSucc)
            := by
  classical
  let i := Fin.castLE hKN (Fin.last K)
  change trace <+: (familyOcc ∅ i).2.1 at hTrace
  change 78 * (familyRoots ∅ i).toWord.length ≤ trace.length at hLong
  change (familyOcc ∅ i).1.length + trace.length ≤ common.length at hFits
  have hactive (q : Fin N) : q ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hotherActive (q : Fin M) : q ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hmax (q : Fin N) : IsMaximalRankOccurrence n (r + 1) A
      (familyOcc ∅ q).1 (familyOcc ∅ q).2.1 (familyOcc ∅ q).2.2 := by
    simpa only [hRun.family.source] using (hRun.family.stage ∅).maximal q (hactive q)
  have hotherMax (q : Fin M) : IsMaximalRankOccurrence n (r + 1) B
      (otherFamilyOcc ∅ q).1 (otherFamilyOcc ∅ q).2.1 (otherFamilyOcc ∅ q).2.2 := by
    simpa only [hOtherRun.family.source] using (hOtherRun.family.stage ∅).maximal q (hotherActive q)
  obtain ⟨J, hperiod⟩ := (hRun.family.stage ∅).fractional i (hactive i)
  have hrel := (hRun.family.stage ∅).relator i (hactive i)
  have hTracePeriod := hTrace.trans hperiod
  have hTraceLength := hTrace.length_le
  have hTraceSaved := hTrace
  obtain ⟨removedTail, hRemovedTail⟩ := hTraceSaved
  have hMarkWord := ((isMaximalRankOccurrence_iff n (r + 1) A _ _ _).mp (hmax i)).2.1
  have hSourceTrace : A.toWord = (familyOcc ∅ i).1 ++ trace ++
      (removedTail ++ (familyOcc ∅ i).2.2) := by
    simpa only [← hRemovedTail, List.append_assoc] using hMarkWord
  have hBefore (q : Fin K) :
      (familyOcc ∅ (Fin.castLE hKN q.castSucc)).1.length +
        (familyOcc ∅ (Fin.castLE hKN q.castSucc)).2.1.length < common.length := by
    have hqi : Fin.castLE hKN q.castSucc < i := q.isLt
    have hStarts := hRun.family.ordered hqi
    change (familyOcc ∅ (Fin.castLE hKN q.castSucc)).1.length <
      (familyOcc ∅ i).1.length at hStarts
    have hStops : (familyOcc ∅ (Fin.castLE hKN q.castSucc)).1.length +
        (familyOcc ∅ (Fin.castLE hKN q.castSucc)).2.1.length < (familyOcc ∅ i).1.length +
            trace.length := by
      by_contra hnot
      have hsame := IsMaximalRankOccurrence.eq_of_contains_long_occurrence m n hm hn hbound (r + 1)
        hprev A (familyOcc ∅ i).1 trace (removedTail ++ (familyOcc ∅ i).2.2) hSourceTrace
        (familyRoots ∅ i) hrel J hTracePeriod (by omega)
        (familyOcc ∅ (Fin.castLE hKN q.castSucc)).1 (familyOcc ∅ (Fin.castLE hKN q.castSucc)).2.1
          (familyOcc ∅ (Fin.castLE hKN q.castSucc)).2.2
        (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 (hmax _) (hmax i)
        (by omega) (by omega) le_rfl (by omega)
      have hLen := congrArg List.length hsame.1
      omega
    exact hStops.trans_le hFits
  have finish (j : Fin M) (hvalue : j.val = K)
      (hstart : (otherFamilyOcc ∅ j).1 = (familyOcc ∅ i).1)
      (hroot : otherFamilyRoots ∅ j = familyRoots ∅ i) :
      ∃ hKM : K + 1 ≤ M,
        ((signedOcc ∅ (Fin.castLE hKN (Fin.last K))).1 =
            (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ∧
          signedRoots ∅ (Fin.castLE hKN (Fin.last K)) =
            otherSignedRoots ∅ (Fin.castLE hKM (Fin.last K))) ∧
        ∀ q : Fin K,
          (signedOcc ∅ (Fin.castLE hKN q.castSucc)).1 = (otherSignedOcc ∅ (Fin.castLE hKM
              q.castSucc)).1 ∧
          (signedOcc ∅ (Fin.castLE hKN q.castSucc)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM
              q.castSucc)).2.1 ∧
          signedRoots ∅ (Fin.castLE hKN q.castSucc) = otherSignedRoots ∅ (Fin.castLE hKM
              q.castSucc) := by
    have hKM : K + 1 ≤ M := by have := j.isLt; omega
    have hj : j = Fin.castLE hKM (Fin.last K) := Fin.ext hvalue
    have hZero (q : Fin N) := (hRun.signed.side ∅ q).unprocessed (Finset.notMem_empty q)
    have hOtherZero (q : Fin M) := (hOtherRun.signed.side ∅ q).unprocessed (Finset.notMem_empty q)
    refine ⟨hKM, ?_, ?_⟩
    · change (signedOcc ∅ i).1 = (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ∧
        signedRoots ∅ i = otherSignedRoots ∅ (Fin.castLE hKM (Fin.last K))
      rw [← hj, (hZero i).1, (hZero i).2, (hOtherZero j).1, (hOtherZero j).2]
      exact ⟨hstart.symm, hroot.symm⟩
    · intro q
      obtain ⟨q', _, hq', _, _, hmark, hroot, _⟩ :=
        rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hprev
          common oldTail newTail hA hB (Fin.castLE hKN q.castSucc) (hBefore q)
      have hq : q' = Fin.castLE hKM q.castSucc := Fin.ext hq'
      have hData := And.intro (congrArg (fun t => t.1) hmark).symm
        (And.intro (congrArg (fun t => t.2.1) hmark).symm hroot.symm)
      simpa only [(hZero _).1, (hZero _).2, (hOtherZero _).1, (hOtherZero _).2, hq] using hData
  have hOccPrefix : (familyOcc ∅ i).1 ++ trace <+: A.toWord :=
    ⟨removedTail ++ (familyOcc ∅ i).2.2, hSourceTrace.symm⟩
  obtain ⟨rest, hCut⟩ := List.prefix_of_prefix_length_le hOccPrefix
    (show common <+: A.toWord from ⟨oldTail, hA.symm⟩)
    (by simpa only [List.length_append] using hFits)
  have htrace : B.toWord = (familyOcc ∅ i).1 ++ trace ++ (rest ++ newTail) := by
    simpa only [← hCut, List.append_assoc] using hB
  obtain ⟨v, R, T, hnew, hnewPeriod, hprefixV⟩ :=
    exists_maximal_rank_occurrence_of_long_prefix m n hm hn hbound (r + 1) (by omega) hprev
      A B (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
      trace (rest ++ newTail) (hmax i) (familyRoots ∅ i) hrel J hperiod
      hTrace (by omega) htrace
  obtain ⟨j, hj, _⟩ := exists_unique_rank_certification_label_index (by omega) hOtherRun.family
    ((familyOcc ∅ i).1, v, R) (familyRoots ∅ i) T hnew hrel hnewPeriod
    (hLong.trans hprefixV.length_le)
  have hstart : (otherFamilyOcc ∅ j).1 = (familyOcc ∅ i).1 := congrArg (fun t => t.1) hj.1
  have hLower : K ≤ j.val := by
    by_contra hlt
    let q : Fin K := ⟨j.val, by omega⟩
    obtain ⟨q', _, hval, _, _, hmark, _, _⟩ :=
      rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hprev
        common oldTail newTail hA hB (Fin.castLE hKN q.castSucc) (hBefore q)
    have hqj : q' = j := Fin.ext hval
    have hltStart := hRun.family.ordered (show Fin.castLE hKN q.castSucc < i from q.isLt)
    change (familyOcc ∅ (Fin.castLE hKN q.castSucc)).1.length <
      (familyOcc ∅ i).1.length at hltStart
    have heqStart : (familyOcc ∅ (Fin.castLE hKN q.castSucc)).1 = (familyOcc ∅ i).1 :=
      (congrArg (fun t => t.1) hmark).symm.trans (by simpa only [hqj] using hstart)
    rw [heqStart] at hltStart
    exact (lt_irrefl _) hltStart
  have hUpper : j.val ≤ K := by
    by_contra hgt
    let q : Fin M := ⟨K, by have := j.isLt; omega⟩
    have hltStart := hOtherRun.family.ordered (show q < j from by change K < j.val; omega)
    change (otherFamilyOcc ∅ q).1.length < (otherFamilyOcc ∅ j).1.length at hltStart
    rw [hstart] at hltStart
    have hqInside : (otherFamilyOcc ∅ q).1.length + (otherFamilyOcc ∅ q).2.1.length <
        common.length := by
      by_contra hnot
      have hsame := IsMaximalRankOccurrence.eq_of_contains_long_occurrence m n hm hn hbound (r + 1)
        hprev B (familyOcc ∅ i).1 trace (rest ++ newTail) htrace
        (familyRoots ∅ i) hrel J hTracePeriod (by omega)
        (otherFamilyOcc ∅ q).1 (otherFamilyOcc ∅ q).2.1 (otherFamilyOcc ∅ q).2.2
        (familyOcc ∅ i).1 v R (hotherMax q) hnew (by omega) (by omega) le_rfl
        (by have := hprefixV.length_le; omega)
      have hsameLen := congrArg List.length hsame.1
      omega
    obtain ⟨q', _, hval, _, _, hmark, _, _⟩ :=
      rank_original_label_value_in_common_prefix hOtherRun.family hRun.family hm hn hbound hprev
        common newTail oldTail hB hA q hqInside
    have hqi : q' = i := Fin.ext hval
    have heqStart : (otherFamilyOcc ∅ q).1 = (familyOcc ∅ i).1 := by
      simpa only [hqi] using (congrArg (fun t => t.1) hmark).symm
    rw [heqStart] at hltStart
    exact (lt_irrefl _) hltStart
  exact finish j (by omega) hstart hj.2

include hRun hOtherRun in
/-- The all-rank entry uses the actual long owner trace in the common
literal prefix. The raw common prefix need not be canonical. Its same
position constructs the ambient owner and complete earlier correspondence. -/
theorem exists_rank_prepared_source_scan_at_long_common_prefix_trace
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hCanonical : B ∈ canonicalWords n (r + 1))
    {K : ℕ} (hKN : K + 1 ≤ N)
    (common oldTail newTail : List (Fin m × Bool))
    (hA : A.toWord = common ++ oldTail) (hB : B.toWord = common ++ newTail)
    (trace : List (Fin m × Bool))
    (hTrace : trace <+: (familyOcc ∅ (Fin.castLE hKN (Fin.last K))).2.1)
    (hLong : 78 * (familyRoots ∅ (Fin.castLE hKN (Fin.last K))).toWord.length ≤ trace.length)
    (hFits : (familyOcc ∅ (Fin.castLE hKN (Fin.last K))).1.length + trace.length ≤ common.length)
    (j : Fin K) (hProcessed : choice j.val = true) :
    K + 1 ≤ N ∧
    ∃ (own : Bool) (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n (r + 1) N lengths words signedOcc
          signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W,
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      K + 1 ≤ j.val + t + 1 ∧
      ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin N)),
        78 * (signedRoots T ⟨j.val + q, by have := hScan.end_bound; omega⟩).toWord.length ≤
          (signedOcc T ⟨j.val + q, by have := hScan.end_bound; omega⟩).2.1.length := by
  classical
  have hcores : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨hKM, hOwner, hInitial⟩ :=
    prepared_initial_matching_at_long_common_prefix_trace
      (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
      (hprev := hcores) (hKN := hKN) (common := common) (oldTail := oldTail) (newTail := newTail)
      (hA := hA) (hB := hB) (trace := trace) (hTrace := hTrace) (hLong := hLong) (hFits := hFits)
  have hOtherFalseAll : ∀ i : Fin M, otherChoice i.val = false :=
    rank_winner_run_choices_false_of_canonical_source
      (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound)
      (s := r + 1) (hs := by omega) (triangles := triangles)
      (hprev := by simpa only [Nat.add_sub_cancel] using hprev)
      (A := B) (hA := hCanonical) (hRun := hOtherRun)
  have hOtherFalse : otherChoice j.val = false := hOtherFalseAll (Fin.castLE hKM j.castSucc)
  have hDistinct : choice j.val ≠ otherChoice j.val := by
    intro hEqual
    rw [hProcessed, hOtherFalse] at hEqual
    cases hEqual
  exact ⟨hKN, exists_rank_prepared_source_scan_escape_of_initial_matching
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hr := hr) (hprev := hprev) (hKN := hKN) (hKM := hKM) (hOwner := hOwner)
    (hInitial := hInitial) (j := j) (hDistinct := hDistinct)⟩

end PreparedCanonicalPrefixChains

end BurnsideX.Proof

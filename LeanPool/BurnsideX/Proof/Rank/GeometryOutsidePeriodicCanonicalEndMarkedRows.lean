/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryLeftPeriodicCanonicalEndMarkedRows
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerLocalTiedFrameBoundaryCongruence

/-! # Canonical-end rows before a power with an actual interior reference -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section LeftPeriodicEnd

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
          minimum corners)

include hData in
/-- Choose the full original prefix once from the actual endpoint order.
Both directions of the cutoff are retained for later comparison windows. -/
theorem rank_winner_exists_complete_original_prefix_cut
    (initial : List (Fin m × Bool)) (j : Fin N)
    (hKnown : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length ≤ initial.length) :
    ∃ (K : ℕ) (hKN : K ≤ N), j.val < K ∧
      (∀ i : Fin K, (familyOcc ∅ (Fin.castLE hKN i)).1.length +
        (familyOcc ∅ (Fin.castLE hKN i)).2.1.length ≤ initial.length) ∧
      ∀ i : Fin N, (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ initial.length ↔ i.val
          < K := by
  classical
  let selected := Finset.univ.filter (fun i : Fin N =>
    (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ initial.length)
  have hjSelected : j ∈ selected :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKnown⟩
  have hSelectedNonempty : selected.Nonempty := ⟨j, hjSelected⟩
  let last := selected.max' hSelectedNonempty
  have hLastSelected : last ∈ selected := Finset.max'_mem selected hSelectedNonempty
  let K := last.val + 1
  have hKN : K ≤ N := by dsimp only [K]; exact last.isLt
  have hCutIndex (i : Fin N) (hi : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
      initial.length) :
      i.val < K := by
    have hiLast := Finset.le_max' selected i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    change i.val ≤ last.val at hiLast
    dsimp only [K]
    omega
  have hAllEnds (i : Fin K) : (familyOcc ∅ (Fin.castLE hKN i)).1.length +
      (familyOcc ∅ (Fin.castLE hKN i)).2.1.length ≤ initial.length := by
    have hiLast : Fin.castLE hKN i ≤ last := by
      change i.val ≤ last.val
      have hi := i.isLt
      dsimp only [K] at hi
      omega
    have hLastEnd := (Finset.mem_filter.mp hLastSelected).2
    rcases eq_or_lt_of_le hiLast with heq | hlt
    · simpa only [heq] using hLastEnd
    · have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hData.family.stage ∅).maximal
        (Fin.castLE hKN i) (by simp)).end_lt_of_start_lt
        (words ∅) _ _ _ _ _ _ ((hData.family.stage ∅).maximal last (by simp))
            (hData.family.ordered hlt)
      omega
  refine ⟨K, hKN, hCutIndex j hKnown, hAllEnds, ?_⟩
  intro i
  constructor
  · exact hCutIndex i
  · intro hi
    exact hAllEnds ⟨i.val, hi⟩

include hData in
/-- A central label beginning before the power may use ANY actual eligible
interior label to bound both certification windows. The existing prefix cube
and policy comparison then supply its original admissible marked rows. -/
theorem rank_outside_left_periodic_canonical_end_marked_rows_with_baseline
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (s - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n s)
    (j : Fin N) (hOutside : (familyOcc ∅ j).1.length ≤ L.toWord.length)
    (reference : Fin N)
    (hRefLeft : L.toWord.length < (familyOcc ∅ reference).1.length)
    (hRefRight : (familyOcc ∅ reference).1.length + (familyOcc ∅ reference).2.1.length <
      L.toWord.length + Npow * a.toWord.length) :
    (RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2)) ∧
    ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
    ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
    ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
    ∃ otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
    ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
    ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
    ∃ otherInteracts : Fin M → Fin M → Prop,
    ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
    ∃ otherMinimum : Fin M → Bool → Bool × Bool,
    ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
      RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR)
        otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
        otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
            otherAllowedRight
        otherMinimum otherCorners otherChoice ∧
      lengths j = otherLengths otherJ ∧
      (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
      familyRoots ∅ j = otherRoots ∅ otherJ ∧
      (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
      (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
       (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
         (f (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
           f (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
      (∀ own, cost j (minimum j own).1 own (minimum j own).2 =
        otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum otherJ own).2) ∧
      ∀ own, otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost otherJ false own
          false =
        cost j (minimum j own).1 own false - cost j false own false := by
  classical
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨hmax, hb₀, hb₀Length, ⟨Kpow₀, hFraction₀⟩, hLong₀, _hMeasure₀⟩ := hData.original_mark j
  obtain ⟨hRefMax, hb, hbLength, ⟨Kpow, hFraction⟩, hLong, _hMeasure⟩ := hData.original_mark
      reference
  let b₀ := familyRoots ∅ j
  let u₀ := (familyOcc ∅ j).2.1
  let b := familyRoots ∅ reference
  let u := (familyOcc ∅ reference).2.1
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hbpos : 0 < b.toWord.length := by
    rw [show b.toWord.length = lengths reference from hbLength]
    exact hData.tables.period_pos reference
  have hnotOld : a ^ n ∉ (⋃ i ≤ s - 1, relators n i) := by
    rintro hOld
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨his, hai⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hai⟩⟩)
  have hPeriod : (List.replicate Npow a.toWord).flatten <:+: A.toWord :=
    ⟨L.toWord, R.toWord, hAword.symm⟩
  have haCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans hPeriod⟩
  have hacyc := haCan.cyclicallyReduced
  have hActualWord := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hRefMax).2.1
  obtain ⟨pu, qu, _hPrefix, _hSuffix, hInside⟩ := exists_pieces_of_literal_interval_containment
    A.toWord (familyOcc ∅ reference).1 u (familyOcc ∅ reference).2.2
    L.toWord (List.replicate Npow a.toWord).flatten R.toWord hActualWord hAword hRefLeft.le
    (by simpa only [PowerRemainder.length_flatten_replicate] using hRefRight.le)
  have hShort : u.length < a.toWord.length + b.toWord.length :=
    new_relator_overlap_lt_sum_of_periods m n hm hn hbound s (by omega) hprevCore
      a b ha hacyc hnot hb Npow Kpow u ⟨pu, qu, hInside.symm⟩ hFraction.isInfix
  have hTwo : u.length < 2 * a.toWord.length := by
    change 78 * b.toWord.length ≤ u.length at hLong
    omega
  have hFifteen := fifteen_power_infix_period_of_seventy_eight_fraction
    a.toWord b.toWord u Npow Kpow hbpos ⟨pu, qu, hInside.symm⟩ hFraction.isInfix hTwo hLong
  obtain ⟨phase, q, hSplitWord⟩ := hFifteen
  have hSplit : a.toWord = phase ++ (List.replicate 15 b.toWord).flatten ++ q := hSplitWord.symm
  have hSpan₂ : (List.replicate 2 a.toWord).flatten <:+:
      (List.replicate 2 a.toWord).flatten := List.infix_refl _
  have hPowerSplit₂ : (List.replicate Npow a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate (Npow - 2) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 2 ≤ Npow)]
  have hJEnd : (familyOcc ∅ j).1.length + u₀.length < L.toWord.length + 2 * a.toWord.length := by
    have hOccurrence := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hmax).2.1
    have hBound := rank_fractional_occurrence_ends_before_foreign_periodic_span m n hm hn hbound s
        hs
      hprevCore a b₀ ha haCan hnot hb₀ 2 Kpow₀ A L.toWord (List.replicate 2 a.toWord).flatten
      ((List.replicate (Npow - 2) a.toWord).flatten ++ R.toWord)
      (familyOcc ∅ j).1 u₀ (familyOcc ∅ j).2.2
      (by rw [hAword, hPowerSplit₂]; simp only [List.append_assoc]) hOccurrence hSpan₂
      (by simp only [PowerRemainder.length_flatten_replicate]; exact le_rfl) hFraction₀ hOutside
    simpa only [PowerRemainder.length_flatten_replicate] using hBound
  let initial := L.toWord ++ (List.replicate 12 a.toWord).flatten ++ phase
  let between := q ++ a.toWord ++ phase
  let oldTail := q ++ (List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord
  let newTail := q ++ endR.toWord
  let common := L.toWord ++ (List.replicate 15 a.toWord).flatten
  have hInitialLength : initial.length = L.toWord.length + 12 * a.toWord.length + phase.length := by
    simp only [initial, List.length_append, PowerRemainder.length_flatten_replicate]
  have hSplitPower : (List.replicate Npow a.toWord).flatten =
      (List.replicate 15 a.toWord).flatten ++ (List.replicate (Npow - 15) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hNpow]
  have hAcommon : A.toWord = common ++ ((List.replicate (Npow - 15) a.toWord).flatten ++
      R.toWord) := by
    rw [hAword, hSplitPower]
    simp only [common, List.append_assoc]
  have hBcommon : (L * a ^ 15 * endR).toWord = common ++ endR.toWord := by
    simpa only [common] using hEndWord
  have hjInside : (familyOcc ∅ j).1.length + u₀.length < common.length := by
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨tail, _hCommonCut, _hTailNonempty, _hOldTail, hEndMax⟩ :=
    hmax.in_common_prefix m n hm hn hbound s hprevCore A (L * a ^ 15 * endR)
      (familyOcc ∅ j).1 u₀ (familyOcc ∅ j).2.2 common
      ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord) endR.toWord
      hAcommon hBcommon hjInside
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, _hOtherJ, _hOtherJRoot, _hOtherJLength, _hOtherJCost⟩ :=
    exists_canonical_source_run_containing_actual_mark m n hm hn hbound s hs triangles hprev
      (L * a ^ 15 * endR) b₀ hEndCanonical (familyOcc ∅ j).1 u₀ (tail ++ endR.toWord) Kpow₀
      hEndMax hb₀ hFraction₀ hLong₀
  have hOtherData := hRun.toRankWinnerComparisonDataHypotheses
  have hCuts := (separated_marker_cuts_at_twelve_fourteen a.toWord phase
    (List.replicate 15 b.toWord).flatten q L.toWord R.toWord (Npow - 15) hSplit).1
  have hAcuts : A.toWord = initial ++ (List.replicate 15 b.toWord).flatten ++ between ++
      (List.replicate 15 b.toWord).flatten ++ oldTail := by
    have hCuts' : L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord =
        initial ++ (List.replicate 15 b.toWord).flatten ++ between ++
          (List.replicate 15 b.toWord).flatten ++ oldTail := by
      simpa only [initial, between, oldTail, Nat.add_sub_of_le hNpow, List.append_assoc] using hCuts
    exact hAword.trans hCuts'
  have hBcuts : (L * a ^ 15 * endR).toWord = initial ++ (List.replicate 15 b.toWord).flatten ++
      between ++
      (List.replicate 15 b.toWord).flatten ++ newTail := by
    simpa only [initial, between, newTail, Nat.add_zero, List.replicate_zero, List.flatten_nil,
      List.nil_append, List.append_assoc] using hEndWord.trans
        (separated_marker_cuts_at_twelve_fourteen a.toWord phase
          (List.replicate 15 b.toWord).flatten q L.toWord endR.toWord 0 hSplit).1
  have hSpan := separated_marker_span_in_three_copies a.toWord phase
    (List.replicate 15 b.toWord).flatten q hSplit
  have hSpanLength : (between ++ (List.replicate 15 b.toWord).flatten).length =
      2 * a.toWord.length := by
    simpa only [between, List.append_assoc] using hSpan.2
  obtain ⟨K, hKN, hjK, hAllEnds, hCutIndexIff⟩ :=
    rank_winner_exists_complete_original_prefix_cut hData initial j (by
      change (familyOcc ∅ j).1.length + u₀.length ≤ initial.length
      omega)
  have hCutIndex (i : Fin N) (hi : (familyOcc ∅ i).1.length +
      (familyOcc ∅ i).2.1.length ≤ initial.length) : i.val < K := (hCutIndexIff i).mp hi
  obtain ⟨hKM, hCubeFull⟩ := rank_signed_prefix_cubes_eq_of_original_separated_marker_geometry
    hData.family hRun.family hData.signed hRun.signed hm hn hbound hs hprevCore
    b b a hb hb ha haCan hnot initial between oldTail newTail 3 hAcuts hBcuts
    (by simpa only [between, List.append_assoc] using hSpan.1)
    (by rw [hSpanLength])
    K hKN hAllEnds
  have hCube (T : Finset (Fin K)) (i : Fin K) := (hCubeFull T).choose_spec.2.2 i
  have hInitial (i : Fin K) :
      (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
      (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
      otherRoots ∅ (Fin.castLE hKM i) = familyRoots ∅ (Fin.castLE hKN i) := by
    have hOld := (hData.signed.side ∅ (Fin.castLE hKN i)).unprocessed (by simp)
    have hNew := (hRun.signed.side ∅ (Fin.castLE hKM i)).unprocessed (by simp)
    have hMatch := hCube ∅ i
    simp only [Finset.image_empty, hOld.1, hOld.2, hNew.1, hNew.2] at hMatch
    exact ⟨hMatch.1.symm, hMatch.2.1.symm, hMatch.2.2.symm⟩
  let jK : Fin K := ⟨j.val, hjK⟩
  have hjKValue : jK.val = j.val := rfl
  have hjCastValue : (Fin.castLE hKN jK).val = j.val := rfl
  have hjCast : Fin.castLE hKN jK = j := Fin.ext rfl
  let sourcePhase := ((familyOcc ∅ reference).1.length - L.toWord.length) % a.toWord.length
  let sourcePos := if sourcePhase = 0 then a.toWord.length else sourcePhase
  have hPhaseLt : sourcePhase < a.toWord.length := Nat.mod_lt _ hapos
  have hPos : 0 < sourcePos := by dsimp only [sourcePos]; split_ifs <;> omega
  have hPosLe : sourcePos ≤ a.toWord.length := by dsimp only [sourcePos]; split_ifs <;> omega
  have hPhaseEq : sourcePhase = sourcePos % a.toWord.length := by
    dsimp only [sourcePos]
    split_ifs with hz
    · simp only [hz, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt hPhaseLt).symm
  have hCopies : 15 * a.toWord.length ≤ Npow * a.toWord.length := Nat.mul_le_mul_right _ hNpow
  obtain ⟨small, hSmallBody, hSmallRoot, _hSmallLength, hSmallStart⟩ :=
    exists_certification_original_label_at_periodic_position hm hn hbound hprevCore hData.family
      a L.toWord R.toWord Npow hAword reference hRefLeft hRefRight sourcePos hPos
      (by change sourcePos + u.length < Npow * a.toWord.length; omega) hPhaseEq
  have hSmallEnd : (familyOcc ∅ small).1.length + (familyOcc ∅ small).2.1.length <
      L.toWord.length + 3 * a.toWord.length := by
    rw [hSmallBody]
    change (familyOcc ∅ small).1.length + u.length < L.toWord.length + 3 * a.toWord.length
    omega
  have hSmallK : small.val < K := hCutIndex small (by omega)
  let refK : Fin K := ⟨small.val, hSmallK⟩
  exact matched_rows_at_reference_index hprevCore hapos hbpos hPeriod hacyc hTwo phase q
    hSplit hInitialLength hAcommon hBcommon M otherLengths otherCores otherCoreRoots
    otherWords otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight
    otherMinimum otherCorners otherChoice otherJ hRun hOtherData hSpanLength K hKN hjK
    hCutIndex hKM hCube hInitial hjKValue hjCastValue hjCast hPos small hSmallBody hSmallStart
    hSmallEnd hSmallK
where
  matched_rows_at_reference_index
      (hprevCore : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles) :
      let b : FreeGroup (Fin m) := familyRoots ∅ reference
      let u : List (Fin m × Bool) := (familyOcc ∅ reference).2.1
      ∀ (_ : 0 < a.toWord.length),
      ∀ (_ : 0 < b.toWord.length),
      ∀ (_ : (List.replicate Npow a.toWord).flatten <:+: A.toWord),
      ∀ (_ : FreeGroup.IsCyclicallyReduced a.toWord),
      ∀ (_ : u.length < 2 * a.toWord.length),
      ∀ (phase : List (Fin m × Bool)),
      ∀ (q : List (Fin m × Bool)),
      ∀ (_ : a.toWord = phase ++ (List.replicate 15 b.toWord).flatten ++ q),
      let initial : List (Fin m × Bool) := L.toWord ++ (List.replicate 12 a.toWord).flatten ++
        phase
      let between : List (Fin m × Bool) := q ++ a.toWord ++ phase
      let common : List (Fin m × Bool) := L.toWord ++ (List.replicate 15 a.toWord).flatten
      ∀ (_ : initial.length = L.toWord.length + 12 * a.toWord.length + phase.length),
      ∀ (_ : A.toWord = common ++ ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)),
      ∀ (_ : (L * a ^ 15 * endR).toWord = common ++ endR.toWord),
      ∀ (M : ℕ),
      ∀ (otherLengths : Fin M → ℕ),
      ∀ (otherCores : Fin M → List (Fin m × Bool)),
      ∀ (otherCoreRoots : Fin M → FreeGroup (Fin m)),
      ∀ (otherWords : Finset (Fin M) → FreeGroup (Fin m)),
      ∀ (otherOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
        (Fin m × Bool)),
      ∀ (otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherLeft : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSideOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool)),
      ∀ (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherSignedOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool)),
      ∀ (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherSignedLeft : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSideCores : Fin M → Bool → List (Fin m × Bool)),
      ∀ (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)),
      ∀ (otherCost : Fin M → Bool → Bool → Bool → ℚ),
      ∀ (otherInteracts : Fin M → Fin M → Prop),
      ∀ (otherAllowedLeft : Fin M → Bool → Prop),
      ∀ (otherAllowedRight : Fin M → Bool → Prop),
      ∀ (otherMinimum : Fin M → Bool → Bool × Bool),
      ∀ (otherCorners : Fin M → Bool → Finset (Fin M)),
      ∀ (otherChoice : ℕ → Bool),
      ∀ (otherJ : Fin M),
      ∀ (_ : RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR) otherLengths otherCores
        otherCoreRoots otherWords otherOcc
        otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft
        otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
        otherAllowedLeft otherAllowedRight
        otherMinimum otherCorners otherChoice),
      ∀ (_ : RankWinnerComparisonDataHypotheses m n s M (L * a ^ 15 * endR) otherLengths
        otherCores otherCoreRoots otherWords
        otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft
        otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
        otherAllowedLeft otherAllowedRight
        otherMinimum otherCorners),
      ∀ (_ : (between ++ (List.replicate 15 b.toWord).flatten).length = 2 * a.toWord.length),
      ∀ (K : ℕ),
      ∀ (hKN : K ≤ N),
      ∀ (hjK : (↑j : ℕ) < K),
      ∀ (_ : ∀ (i : Fin N), (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        initial.length → (↑i : ℕ) < K),
      ∀ (hKM : K ≤ M),
      ∀ (_ : ∀ (T : Finset (Fin K)) (i : Fin K),
        (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).1 =
            (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).1 ∧
          (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).2.1 =
              (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).2.1 ∧
            signedRoots (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i) =
              otherSignedRoots (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)),
      ∀ (_ : ∀ (i : Fin K),
        (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
          (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
            otherRoots ∅ (Fin.castLE hKM i) = familyRoots ∅ (Fin.castLE hKN i)),
      let jK : Fin K := ⟨(↑j : ℕ), hjK⟩
      ∀ (_ : (↑jK : ℕ) = (↑j : ℕ)),
      ∀ (_ : (↑(Fin.castLE hKN jK) : ℕ) = (↑j : ℕ)),
      ∀ (_ : Fin.castLE hKN jK = j),
      let sourcePhase : ℕ := ((familyOcc ∅ reference).1.length - L.toWord.length) %
        a.toWord.length
      let sourcePos : ℕ := open scoped Classical in if sourcePhase = 0 then a.toWord.length else
        sourcePhase
      ∀ (_ : 0 < sourcePos),
      ∀ (small : Fin N),
      ∀ (_ : (familyOcc ∅ small).2.1 = (familyOcc ∅ reference).2.1),
      ∀ (_ : (familyOcc ∅ small).1.length = L.toWord.length + sourcePos),
      ∀ (_ : (familyOcc ∅ small).1.length + (familyOcc ∅ small).2.1.length < L.toWord.length + 3
        * a.toWord.length),
      ∀ (_ : (↑small : ℕ) < K),
      (RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
        (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
        (fun p => allowedLeft j p.1 ∧ allowedRight j p.2)) ∧
      ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
      ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
      ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
      ∃ otherOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
      ∃ otherSideOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherSignedOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
      ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
      ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
      ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
      ∃ otherInteracts : Fin M → Fin M → Prop,
      ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
      ∃ otherMinimum : Fin M → Bool → Bool × Bool,
      ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
        RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR)
          otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
          otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft
              otherSignedRight
          otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
              otherAllowedRight
          otherMinimum otherCorners otherChoice ∧
        lengths j = otherLengths otherJ ∧
        (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
        familyRoots ∅ j = otherRoots ∅ otherJ ∧
        (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
        (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
         (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
           (f (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
             f (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
        (∀ own, cost j (minimum j own).1 own (minimum j own).2 =
          otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum otherJ own).2) ∧
        ∀ own, otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost otherJ false own
            false =
          cost j (minimum j own).1 own false - cost j false own false := by
    classical
    intro b u hapos hbpos hPeriod hacyc hTwo phase q hSplit initial between common
      hInitialLength hAcommon hBcommon M otherLengths otherCores otherCoreRoots otherWords
      otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
      otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
      otherChoice otherJ hRun hOtherData hSpanLength K hKN hjK hCutIndex hKM hCube hInitial jK
      hjKValue hjCastValue hjCast sourcePhase sourcePos hPos small hSmallBody hSmallStart
      hSmallEnd hSmallK
    let refK : Fin K := ⟨(↑small : ℕ), hSmallK⟩
    have hRefCast : Fin.castLE hKN refK = small := Fin.ext rfl
    have hJNext : jK.val + 1 < K := by
      have hJSmall : j < small := hData.family.ordered.lt_iff_lt.mp (by omega)
      change j.val < small.val at hJSmall
      change j.val + 1 < K
      omega
    have hOtherCutIndex (i : Fin M)
        (hi : (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length ≤ initial.length) : i.val < K :=
            by
      have hInitialCommon : initial.length < common.length := by
        have hlen := congrArg List.length hSplit
        simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
        simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
        omega
      obtain ⟨i', _tail, hvalue, _hCommon, _hTail, hMark, _hRoot, _hLength⟩ :=
        rank_original_label_value_in_common_prefix hRun.family hData.family hm hn hbound hprevCore
          common endR.toWord ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)
          hBcommon hAcommon i (hi.trans_lt hInitialCommon)
      have hi' : i'.val < K := hCutIndex i' (by simpa only [hMark] using hi)
      omega
    have hStopOld (own : Bool) (ha' : jK.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
        (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
        (hScan : RankCertificationScanWordHypotheses m n s N lengths words signedOcc signedRoots
          jK.val t ha' own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
              else 0) g mask W) :
        jK.val + t + 1 < K := by
      obtain ⟨next, hNext, _hBody, _hRoot, _hLength, hEnd⟩ :=
        exists_periodic_original_successor_after_scan_of_early_origin hm hn hbound (by omega)
            hprevCore
          hData.family hData.original_upper hData.signed hData.tables hScan a ha hacyc hnot L.toWord
              R.toWord Npow hNpow
          hAword reference hRefLeft hRefRight hTwo hOutside
      have hNextK := hCutIndex next (by omega)
      omega
    have hStopNew (own : Bool) (ha' : jK.val + 1 < M) (t : ℕ) (g : ℕ → Bool)
        (mask : Finset (Fin M)) (W : FreeGroup (Fin m))
        (hScan : RankCertificationScanWordHypotheses m n s M otherLengths otherWords otherSignedOcc
            otherSignedRoots
          jK.val t ha' own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
              else 0) g mask W) :
        jK.val + t + 1 < K := by
      have hJ := hInitial jK
      rw [hjCast] at hJ
      have hRef := hInitial refK
      rw [hRefCast] at hRef
      have hLeftNew : L.toWord.length < (otherOcc ∅ (Fin.castLE hKM refK)).1.length := by
        rw [hRef.1]; omega
      have hRightNew : (otherOcc ∅ (Fin.castLE hKM refK)).1.length +
          (otherOcc ∅ (Fin.castLE hKM refK)).2.1.length < L.toWord.length + 15 * a.toWord.length :=
              by
        rw [hRef.1, hRef.2.1]; omega
      obtain ⟨next, hNext, _hBody, _hRoot, _hLength, hEnd⟩ :=
        exists_periodic_original_successor_after_scan_of_early_origin hm hn hbound (by omega)
            hprevCore
          hRun.family hRun.original_upper hRun.signed hRun.tables hScan a ha hacyc hnot L.toWord
              endR.toWord 15 le_rfl
          hEndWord (Fin.castLE hKM refK) hLeftNew hRightNew
          (by rw [hRef.2.1, hSmallBody]; exact hTwo)
          (by
            change (otherOcc ∅ (Fin.castLE hKM jK)).1.length ≤ L.toWord.length
            rw [hJ.1]
            exact hOutside)
      have hNextK := hOtherCutIndex next (by omega)
      omega
    obtain ⟨hPeriod, hRowWords, hAllowed⟩ := rank_winner_matching_prefix_rows_and_admissibility
      hData hm hn hbound (by omega) hprevCore hOtherData hKN hKM
      (fun T i => ⟨(hCube T i).2.1, (hCube T i).2.2⟩) jK hJNext hStopOld hStopNew
    let newJ := Fin.castLE hKM jK
    have hPeriodPoint : lengths j = otherLengths newJ := by
      simpa only [hjCast] using hPeriod
    let oldRow := fun (own : Bool) (p : Bool × Bool) => (signedOcc
      (if own then insert j (Finset.univ.filter (fun i : Fin N =>
        (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
       else Finset.univ.filter (fun i : Fin N =>
        (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1
    let newRow := fun (own : Bool) (p : Bool × Bool) => (otherSignedOcc
      (if own then insert newJ (Finset.univ.filter (fun i : Fin M =>
        (i ⋖ newJ ∧ p.1 = true) ∨ (newJ ⋖ i ∧ p.2 = true)))
       else Finset.univ.filter (fun i : Fin M =>
        (i ⋖ newJ ∧ p.1 = true) ∨ (newJ ⋖ i ∧ p.2 = true))) newJ).2.1
    have hRowsPoint (own : Bool) (p : Bool × Bool) : oldRow own p = newRow own p := by
      simpa only [hjCast] using hRowWords own p
    have hCostMatch (l own q : Bool) : cost j l own q = otherCost newJ l own q := by
      have hOld := rank_certification_measure_at_neighbor_mask hData.tables j own (l, q)
      have hNew := rank_certification_measure_at_neighbor_mask hRun.tables newJ own (l, q)
      change ((oldRow own (l, q)).length : ℚ) / (lengths j : ℚ) = cost j l own q at hOld
      change ((newRow own (l, q)).length : ℚ) / (otherLengths newJ : ℚ) =
        otherCost newJ l own q at hNew
      rw [← hOld, ← hNew, hRowsPoint own (l, q), hPeriodPoint]
    have hAllowedPoint (bit : Bool) :
        (allowedLeft j bit ↔ otherAllowedLeft newJ bit) ∧
        (allowedRight j bit ↔ otherAllowedRight newJ bit) := by
      simpa only [hjCast] using hAllowed bit
    have hProfiles := minimum_profiles_and_left_differences_eq_of_matching_rows
      (cost j) (otherCost newJ) (allowedLeft j) (allowedRight j)
      (otherAllowedLeft newJ) (otherAllowedRight newJ) (minimum j) (otherMinimum newJ)
      (hData.tables.rectangle j) (hRun.tables.rectangle newJ)
      (hData.minimum_le j) (hRun.minimum_le newJ) (hRun.minimum_allowed newJ) hCostMatch
      (fun own => ⟨(hAllowedPoint _).1.mp (hData.minimum_allowed j own).1,
        (hAllowedPoint _).2.mp (hData.minimum_allowed j own).2⟩)
      (fun own => ⟨(hAllowedPoint _).1.mpr (hRun.minimum_allowed newJ own).1,
        (hAllowedPoint _).2.mpr (hRun.minimum_allowed newJ own).2⟩)
    have hEmpty := hCube ∅ jK
    have hOldEmpty := (hData.signed.side ∅ j).unprocessed (by simp)
    have hNewEmpty := (hRun.signed.side ∅ newJ).unprocessed (by simp)
    dsimp only [newJ] at hNewEmpty
    simp only [Finset.image_empty, hjCast, hOldEmpty.1, hOldEmpty.2,
      hNewEmpty.1, hNewEmpty.2] at hEmpty
    have hSingle := hCube {jK} jK
    simp only [Finset.image_singleton, hjCast] at hSingle
    have hRelative :
        let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
        (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
          (f (FreeGroup.mk (otherSignedOcc {newJ} newJ).1))⁻¹ *
            f (FreeGroup.mk (otherOcc ∅ newJ).1) := by
      dsimp only
      rw [hSingle.1, hEmpty.1]
    constructor
    · refine
        ⟨⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
        otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
        otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
        otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners,
            otherChoice,
        Fin.castLE hKM jK, hRun, ?_, ?_⟩⟩
      · simpa only [hjCast] using hPeriod
      · intro own
        constructor
        · intro p hp
          refine ⟨p, (by simpa only [hjCast] using (hAllowed p.1).1.mp hp.1),
            (by simpa only [hjCast] using (hAllowed p.2).2.mp hp.2), ?_⟩
          simpa only [hjCast] using (hRowWords own p).symm
        · intro p hp
          refine ⟨p, ⟨(by simpa only [hjCast] using (hAllowed p.1).1.mpr hp.1),
            (by simpa only [hjCast] using (hAllowed p.2).2.mpr hp.2)⟩, ?_⟩
          simpa only [hjCast] using hRowWords own p
    · exact
        ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
        otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
        otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
        otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners,
            otherChoice,
        newJ, hRun, hPeriodPoint, hEmpty.2.1, hEmpty.2.2, hSingle.2.1, hRelative,
        hProfiles.1, hProfiles.2⟩

include hData in
/-- Preserve the original admissible marked-row interface. -/
theorem rank_outside_left_periodic_canonical_end_marked_rows
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (s - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n s)
    (j : Fin N) (hOutside : (familyOcc ∅ j).1.length ≤ L.toWord.length)
    (reference : Fin N)
    (hRefLeft : L.toWord.length < (familyOcc ∅ reference).1.length)
    (hRefRight : (familyOcc ∅ reference).1.length + (familyOcc ∅ reference).2.1.length <
      L.toWord.length + Npow * a.toWord.length) :
    RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2) := by
  exact (rank_outside_left_periodic_canonical_end_marked_rows_with_baseline hData
    hm hn hbound hs hprev hA a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical
    j hOutside reference hRefLeft hRefRight).1

end LeftPeriodicEnd

end BurnsideX.Proof

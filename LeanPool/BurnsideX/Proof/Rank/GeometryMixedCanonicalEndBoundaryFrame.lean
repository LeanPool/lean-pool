/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerLocalObservedBoundaryFrame
public import LeanPool.BurnsideX.Proof.Rank.GeometryNoInteriorPeriodicCanonicalEndMarkedRows
public import LeanPool.BurnsideX.Proof.Rank.GeometryInteriorPeriodicCanonicalEndMarkedRows
public import LeanPool.BurnsideX.Proof.Rank.GeometryPeriodicWindows

/-! # Canonical-end physical circles and midpoint cut sums

Keep one actual observed end run and its chosen tied frame together.
The geometric transport supplies the circle rotation and the exact sum
of start lifts. Equality of the four midpoint words is a proved consequence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section BoundaryPointAssembly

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
private theorem boundary_point_of_near_left_periodic_source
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
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false)
    (hNear : (familyOcc ∅ j).1.length ≤ L.toWord.length + 6 * a.toWord.length) :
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
  obtain ⟨hMax, hb, _hPeriod, ⟨Kpow, hFraction⟩, _hLong, _hMeasure⟩ := hData.original_mark j
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hnotOld : a ^ n ∉ (⋃ i ≤ s - 1, relators n i) := by
    rintro hOld
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨his, hai⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hai⟩⟩)
  have hPeriodIn : (List.replicate Npow a.toWord).flatten <:+: A.toWord :=
    ⟨L.toWord, R.toWord, hAword.symm⟩
  have haCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans hPeriodIn⟩
  have hOccurrence := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hMax).2.1
  have hEndBefore (q : ℕ) (hq : q + 2 ≤ Npow)
      (hStart : (familyOcc ∅ j).1.length ≤ L.toWord.length + q * a.toWord.length) :
      (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
        L.toWord.length + (q + 2) * a.toWord.length := by
    have hPowerSplit : (List.replicate Npow a.toWord).flatten =
        (List.replicate q a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten ++
          (List.replicate (Npow - (q + 2)) a.toWord).flatten := by
      conv_lhs => rw [show Npow = (q + 2) + (Npow - (q + 2)) by omega]
      rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
    have hEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span m n hm hn hbound s hs
      hprevCore a (familyRoots ∅ j) ha haCan hnot hb 2 Kpow A
      (L.toWord ++ (List.replicate q a.toWord).flatten) (List.replicate 2 a.toWord).flatten
      ((List.replicate (Npow - (q + 2)) a.toWord).flatten ++ R.toWord)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
      (by rw [hAword, hPowerSplit]; simp only [List.append_assoc]) hOccurrence (List.infix_refl _)
      (by simp only [PowerRemainder.length_flatten_replicate]; exact le_rfl)
      hFraction (by simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using
          hStart)
    simpa only [List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mul,
      Nat.add_assoc] using hEnd
  by_cases hOutside : (familyOcc ∅ j).1.length ≤ L.toWord.length
  · by_cases hReference : ∃ i : Fin N, L.toWord.length < (familyOcc ∅ i).1.length ∧
        (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
          L.toWord.length + Npow * a.toWord.length
    · obtain ⟨reference, hRefLeft, hRefRight⟩ := hReference
      exact (rank_outside_left_periodic_canonical_end_marked_rows_with_baseline hData hm hn hbound
          hs hprev hA
        a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical j hOutside
        reference hRefLeft hRefRight).2
    · have hNoInterior : ∀ i : Fin N, ¬(L.toWord.length < (familyOcc ∅ i).1.length ∧
          (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
            L.toWord.length + Npow * a.toWord.length) := fun i hi => hReference ⟨i, hi⟩
      exact (rank_no_interior_left_periodic_canonical_end_marked_rows_with_baseline hData hm hn
          hbound hs hprev hA
        a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical hNoInterior j
        (by
          have hEnd := hEndBefore 0 (by omega)
            (by simpa only [Nat.zero_mul, Nat.add_zero] using hOutside)
          simpa only [Nat.zero_mul, Nat.add_zero] using hEnd)).2
  have hRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + Npow * a.toWord.length := by
    have hEnd := hEndBefore 6 (by omega) hNear
    have hCopies : 8 * a.toWord.length < Npow * a.toWord.length :=
      (Nat.mul_lt_mul_right hapos).mpr (by omega)
    omega
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ₀, hRun, hPeriod, hRowWords, hAllowed,
    K, hKN, hKM, jK, hjCast, hjOtherCast, _hNext, b, oldTail, newTail, _hRoot, _hb, hCubeFull⟩ :=
    exists_rank_left_periodic_canonical_end_matched_run hData hm hn hbound hs hprev hA
      a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical j htall (by omega) hRight hNear
  have hCube (T : Finset (Fin K)) (i : Fin K) := (hCubeFull T).choose_spec.2.2 i
  let newJ := Fin.castLE hKM jK
  have hPeriodPoint : lengths j = otherLengths newJ := by
    simpa only [← hjOtherCast] using hPeriod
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
    simpa only [← hjOtherCast] using hRowWords own p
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
    simpa only [← hjOtherCast] using hAllowed bit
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
  exact ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    newJ, hRun, hPeriodPoint, hEmpty.2.1, hEmpty.2.2, hSingle.2.1, hRelative,
    hProfiles.1, hProfiles.2⟩

end BoundaryPointAssembly

section BoundaryPointAssembly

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
private theorem boundary_point_of_deep_periodic_source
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
    (j : Fin N)
    (hDeepLeft : L.toWord.length + 6 * a.toWord.length < (familyOcc ∅ j).1.length)
    (hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + (Npow - 6) * a.toWord.length) :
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
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, hPeriod, hRowWords, hAllowed,
    K, oldBase, newBase, f, g, jK, _hF, _hG, _hf, _hg, hjF, hjG, _hPrevious, _hNext,
    b, c, H, H', R₀, R₁, _hBaseRoot, _hb, _hc, hCubeFull⟩ :=
    exists_rank_interior_periodic_canonical_end_matched_run hData hm hn hbound hs hprev hA
      a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical j hDeepLeft hDeepRight
  have hPeriodPoint : lengths j = otherLengths otherJ := hPeriod
  let oldRow := fun (own : Bool) (p : Bool × Bool) => (signedOcc
    (if own then insert j (Finset.univ.filter (fun i : Fin N =>
      (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
     else Finset.univ.filter (fun i : Fin N =>
      (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1
  let newRow := fun (own : Bool) (p : Bool × Bool) => (otherSignedOcc
    (if own then insert otherJ (Finset.univ.filter (fun i : Fin M =>
      (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true)))
     else Finset.univ.filter (fun i : Fin M =>
      (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true))) otherJ).2.1
  have hRowsPoint (own : Bool) (p : Bool × Bool) : oldRow own p = newRow own p := by
    exact hRowWords own p
  have hCostMatch (l own q : Bool) : cost j l own q = otherCost otherJ l own q := by
    have hOld := rank_certification_measure_at_neighbor_mask hData.tables j own (l, q)
    have hNew := rank_certification_measure_at_neighbor_mask hRun.tables otherJ own (l, q)
    change ((oldRow own (l, q)).length : ℚ) / (lengths j : ℚ) = cost j l own q at hOld
    change ((newRow own (l, q)).length : ℚ) / (otherLengths otherJ : ℚ) = otherCost otherJ l own q
        at hNew
    rw [← hOld, ← hNew, hRowsPoint own (l, q), hPeriodPoint]
  have hAllowedPoint (bit : Bool) :
      (allowedLeft j bit ↔ otherAllowedLeft otherJ bit) ∧
      (allowedRight j bit ↔ otherAllowedRight otherJ bit) := by
    exact hAllowed bit
  have hProfiles := minimum_profiles_and_left_differences_eq_of_matching_rows
    (cost j) (otherCost otherJ) (allowedLeft j) (allowedRight j)
    (otherAllowedLeft otherJ) (otherAllowedRight otherJ) (minimum j) (otherMinimum otherJ)
    (hData.tables.rectangle j) (hRun.tables.rectangle otherJ)
    (hData.minimum_le j) (hRun.minimum_le otherJ) (hRun.minimum_allowed otherJ) hCostMatch
    (fun own => ⟨(hAllowedPoint _).1.mp (hData.minimum_allowed j own).1,
      (hAllowedPoint _).2.mp (hData.minimum_allowed j own).2⟩)
    (fun own => ⟨(hAllowedPoint _).1.mpr (hRun.minimum_allowed otherJ own).1,
      (hAllowedPoint _).2.mpr (hRun.minimum_allowed otherJ own).2⟩)
  obtain ⟨_middle₀, _hWord₀, _hOtherWord₀, hMarks₀, _hBounds₀, _hOtherBounds₀⟩ := hCubeFull ∅
  obtain ⟨P₀, hOldLeft₀, hNewLeft₀, hBody₀, hRoot₀⟩ := hMarks₀ jK
  have hOldEmpty := (hData.signed.side ∅ j).unprocessed (by simp)
  have hNewEmpty := (hRun.signed.side ∅ otherJ).unprocessed (by simp)
  simp only [Finset.image_empty, hjF, hjG, hOldEmpty.1, hOldEmpty.2,
    hNewEmpty.1, hNewEmpty.2] at hOldLeft₀ hNewLeft₀ hBody₀ hRoot₀
  obtain ⟨_middle₁, _hWord₁, _hOtherWord₁, hMarks₁, _hBounds₁, _hOtherBounds₁⟩ := hCubeFull {jK}
  obtain ⟨P₁, hOldLeft₁, hNewLeft₁, hBody₁, _hRoot₁⟩ := hMarks₁ jK
  simp only [Finset.image_singleton, hjF, hjG] at hOldLeft₁ hNewLeft₁ hBody₁
  have hRelative :
      let q := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
      (q (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * q (FreeGroup.mk (familyOcc ∅ j).1) =
        (q (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
          q (FreeGroup.mk (otherOcc ∅ otherJ).1) := by
    dsimp only
    rw [hOldLeft₁, hNewLeft₁, hOldLeft₀, hNewLeft₀]
    simp only [← FreeGroup.mul_mk, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, hPeriodPoint, hBody₀, hRoot₀, hBody₁, hRelative, hProfiles.1, hProfiles.2⟩

end BoundaryPointAssembly

section

variable
    (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 154) A)
    (hnormal : RankNormalizationHypotheses m n s)
    (a L₁ R₁ L₂ R₂ : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hred₁ : FreeGroup.IsReduced (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂ : FreeGroup.IsReduced (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (hcan₁ : L₁ * a ^ 15 * R₁ ∈ canonicalWords n s)
    (hcan₂ : L₂ * a ^ 15 * R₂ ∈ canonicalWords n s)
    (hAword : A = L₁ * a ^ Npow * R₂)
    (hred : FreeGroup.IsReduced (L₁.toWord ++ (List.replicate Npow a.toWord).flatten ++ R₂.toWord))
    (N : ℕ)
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
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false)
    (htie : cost j (minimum j false).1 false (minimum j false).2 = cost j (minimum j true).1 true
        (minimum j true).2)
    (removedLeft removedRight capLeft capRight middle : List (Fin m × Bool))
    (cycles Iu Iv Fu Fv : ℕ) (shifted : FreeGroup (Fin m))
    (u₀ v₀ c d : List (Fin m × Bool))
    (p d₁ d₂ d₃ e : FreeGroup (Fin m)) (tail : List (Fin m × Bool))
    (hdata :
      RankComplementDiagramHypotheses m n s (familyOcc (corners j true) j).1
        ((familyRoots (corners j true) j ^ n)⁻¹ * FreeGroup.mk (familyOcc (corners j true)
            j).2.1).toWord
        (words (insert j (corners j true))) p d₁ d₂ d₃ e (signedRoots (insert j (corners j true))
            j) middle tail
        (signedOcc (insert j (corners j true)) j) (lengths j) ∧
      removedLeft = d₂.toWord ∧ removedRight = e.toWord ∧
      (signedOcc (insert j (corners j true)) j).1 ++ capLeft = p.toWord ++ d₃.toWord ∧
      ((familyRoots (corners j true) j ^ n)⁻¹ * FreeGroup.mk (familyOcc (corners j true)
          j).2.1).toWord =
        removedLeft ++ middle ++ removedRight ∧
      (signedOcc (insert j (corners j true)) j).2.1 = capLeft ++ middle ++ capRight ∧
      16 * lengths j ≤ middle.length ∧
      removedLeft.length < 15 * lengths j ∧ removedRight.length < 15 * lengths j ∧
      capLeft.length < 15 * lengths j ∧ capRight.length < 15 * lengths j ∧
      Iu + (signedLeft (corners j false) j).length = cycles * (familyRoots (corners j true) j ^
          n).toWord.length +
        (signedLeft (corners j true) j).length ∧
      Iv + removedLeft.length = cycles * (familyRoots (corners j true) j ^ n).toWord.length +
        capLeft.length ∧
      RankWinnerProfileFrameHypotheses m n s (familyRoots (corners j true) j) shifted
        (signedOcc (corners j false) j).2.1 (signedOcc (insert j (corners j true)) j).2.1 Iu Iv Fu
            Fv u₀ v₀ c d)

namespace exists_rank_mixed_period_tall_canonical_end_boundary_frame

section

variable
    (hprevCore : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles)
    (hInvEndEq : R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹ = (L₂ * a ^ 15 * R₂)⁻¹)
    (M : ℕ) (invLengths : Fin M → ℕ) (invCores : Fin M → List (Fin m × Bool))
    (invCoreRoots : Fin M → FreeGroup (Fin m))
    (invWords : Finset (Fin M) → FreeGroup (Fin m))
    (invOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m
      × Bool))
    (invRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (invLeft : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (invRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (invSideOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (invSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (invSignedOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (invSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (invSignedLeft : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (invSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (invSideCores : Fin M → Bool → List (Fin m × Bool))
    (invSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (invCost : Fin M → Bool → Bool → Bool → ℚ)
    (invInteracts : Fin M → Fin M → Prop) (invAllowedLeft : Fin M → Bool → Prop)
    (invAllowedRight : Fin M → Bool → Prop)
    (invMinimum : Fin M → Bool → Bool × Bool) (invCorners : Fin M → Bool → Finset (Fin M))
    (invChoice : ℕ → Bool)
    (invJ : Fin M)
    (hInvRelative : have f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s -
      1), relators n i));
    ((f : FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s -
      1), relators n i))
            (FreeGroup.mk
              (FreeGroup.invRev (signedOcc (Finset.image Fin.rev {j.rev}) j.rev.rev).2.2,
                  FreeGroup.invRev (signedOcc (Finset.image Fin.rev {j.rev}) j.rev.rev).2.1,
                  FreeGroup.invRev (signedOcc (Finset.image Fin.rev {j.rev})
      j.rev.rev).1).1))⁻¹ *
        (f : FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
          (FreeGroup.mk
            (FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) j.rev.rev).2.2,
                FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) j.rev.rev).2.1,
                FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) j.rev.rev).1).1) =
      ((f : FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
            (FreeGroup.mk (invSignedOcc {invJ} invJ).1))⁻¹ *
        (f : FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
          (FreeGroup.mk (invOcc ∅ invJ).1))
    (hInvValues : ∀ (own : Bool),
      cost j.rev.rev ((minimum j.rev.rev own).2, (minimum j.rev.rev own).1).2 own
          ((minimum j.rev.rev own).2, (minimum j.rev.rev own).1).1 =
        invCost invJ (invMinimum invJ own).1 own (invMinimum invJ own).2)
    (hInvLeftDifference : ∀ (own : Bool),
      invCost invJ (invMinimum invJ own).1 own false - invCost invJ false own false =
        cost j.rev.rev false own ((minimum j.rev.rev own).2, (minimum j.rev.rev own).1).1 -
      cost j.rev.rev false own false)

private abbrev ReflectedCertificationConstraints : Prop :=
    let inverseOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) := fun x =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot : List (Fin m × Bool) → FreeGroup (Fin m) → FreeGroup (Fin m) := fun u b
      => (FreeGroup.mk u)⁻¹ * b⁻¹ * FreeGroup.mk u
    let mirror : Finset (Fin M) → Finset (Fin M) := fun T => Finset.image Fin.rev T
    let otherLengths : Fin M → ℕ := fun i => invLengths i.rev
    let _otherCores : Fin M → List (Fin m × Bool) := fun i => FreeGroup.invRev (invCores i.rev)
    let _otherCoreRoots : Fin M → FreeGroup (Fin m) := fun i => inverseRoot (invCores i.rev)
      (invCoreRoots i.rev)
    let _otherWords : Finset (Fin M) → FreeGroup (Fin m) := fun T => (invWords (mirror T))⁻¹
    let otherOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool) := fun T i => inverseOcc (invOcc (mirror T) i.rev)
    let otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m) := fun T i => inverseRoot
      (invOcc (mirror T) i.rev).2.1 (invRoots (mirror T) i.rev)
    let _otherLeft : Finset (Fin M) → Fin M → List (Fin m × Bool) := fun T i =>
      FreeGroup.invRev (invRight (mirror T) i.rev)
    let _otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool) := fun T i =>
      FreeGroup.invRev (invLeft (mirror T) i.rev)
    let _otherSideOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) := fun T i => inverseOcc (invSideOcc (mirror T) i.rev)
    let _otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m) := fun T i => inverseRoot
      (invSideOcc (mirror T) i.rev).2.1 (invSideRoots (mirror T) i.rev)
    let otherSignedOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) := fun T i => inverseOcc (invSignedOcc (mirror T) i.rev)
    let _otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m) := fun T i =>
      inverseRoot (invSignedOcc (mirror T) i.rev).2.1 (invSignedRoots (mirror T) i.rev)
    let _otherSignedLeft : Finset (Fin M) → Fin M → List (Fin m × Bool) := fun T i =>
      FreeGroup.invRev (invSignedRight (mirror T) i.rev)
    let _otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool) := fun T i =>
      FreeGroup.invRev (invSignedLeft (mirror T) i.rev)
    let _otherSideCores : Fin M → Bool → List (Fin m × Bool) := fun i own => FreeGroup.invRev
      (invSideCores i.rev own)
    let _otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m) := fun i own => inverseRoot
      (invSideCores i.rev own) (invSideCoreRoots i.rev own)
    let _otherCost : Fin M → Bool → Bool → Bool → ℚ := fun i l own r => invCost i.rev r own l
    let _otherInteracts : Fin M → Fin M → Prop := fun i k => invInteracts i.rev k.rev
    let _otherAllowedLeft : Fin M → Bool → Prop := fun i own => invAllowedRight i.rev own
    let _otherAllowedRight : Fin M → Bool → Prop := fun i own => invAllowedLeft i.rev own
    let _otherMinimum : Fin M → Bool → Bool × Bool := fun i own => ((invMinimum i.rev own).2,
      (invMinimum i.rev own).1)
    let _otherCorners : Fin M → Bool → Finset (Fin M) := fun i own => Finset.image Fin.rev
      (invCorners i.rev own)
    let _otherChoice : ℕ → Bool := open scoped Classical in fun k => if k < M then invChoice (M
      - (k + 1)) else false
    let otherJ : Fin M := invJ.rev
    ∀ (_ : RankWinnerRunHypotheses m n s M (R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹)⁻¹ (fun j => invLengths
      j.rev)
      (fun j => FreeGroup.invRev (invCores j.rev))
      (fun j => (FreeGroup.mk (invCores j.rev))⁻¹ * (invCoreRoots j.rev)⁻¹ * FreeGroup.mk
      (invCores j.rev))
      (fun T => (invWords (Finset.image Fin.rev T))⁻¹)
      (fun T j =>
        (FreeGroup.invRev (invOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (invOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (invOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (invOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ * (invRoots (Finset.image
      Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (invOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j => FreeGroup.invRev (invRight (Finset.image Fin.rev T) j.rev))
      (fun T j => FreeGroup.invRev (invLeft (Finset.image Fin.rev T) j.rev))
      (fun T j =>
        (FreeGroup.invRev (invSideOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (invSideOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (invSideOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (invSideOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ * (invSideRoots
      (Finset.image Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (invSideOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j =>
        (FreeGroup.invRev (invSignedOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (invSignedOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (invSignedOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (invSignedOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ *
            (invSignedRoots (Finset.image Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (invSignedOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j => FreeGroup.invRev (invSignedRight (Finset.image Fin.rev T) j.rev))
      (fun T j => FreeGroup.invRev (invSignedLeft (Finset.image Fin.rev T) j.rev))
      (fun j b => FreeGroup.invRev (invSideCores j.rev b))
      (fun j b =>
        (FreeGroup.mk (invSideCores j.rev b))⁻¹ * (invSideCoreRoots j.rev b)⁻¹ * FreeGroup.mk
      (invSideCores j.rev b))
      (fun j l own q => invCost j.rev q own l) (fun i j => invInteracts i.rev j.rev)
      (fun j own => invAllowedRight j.rev own) (fun j own => invAllowedLeft j.rev own)
      (fun j own => ((invMinimum j.rev own).2, (invMinimum j.rev own).1))
      (fun j own => Finset.image Fin.rev (invCorners j.rev own)) fun k => if k < M then
      invChoice (M - (k + 1)) else false),
    ∀ (_ : lengths j = otherLengths otherJ),
    ∀ (_ : (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1),
    ∀ (_ : familyRoots ∅ j = otherRoots ∅ otherJ),
    ∀ (_ : (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1),
    ∃ endWord,
      (endWord = L₁ * a ^ 15 * R₁ ∨ endWord = L₂ * a ^ 15 * R₂) ∧
        ∃ M otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft
      otherRight otherSideOcc
          otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots
          otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
      otherCorners otherChoice otherJ,
          RankWinnerRunHypotheses m n s M endWord otherLengths otherCores otherCoreRoots
      otherWords otherOcc otherRoots
              otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft
              otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight
              otherMinimum otherCorners otherChoice ∧
            lengths j = otherLengths otherJ ∧
              (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
                familyRoots ∅ j = otherRoots ∅ otherJ ∧
                  (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
                    (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s -
      1), relators n i));
                      ((f :
                                FreeGroup (Fin m) →
                                  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤
      s - 1), relators n i))
                              (FreeGroup.mk (signedOcc {j} j).1))⁻¹ *
                          (f :
                              FreeGroup (Fin m) →
                                FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
                            (FreeGroup.mk (familyOcc ∅ j).1) =
                        ((f :
                                FreeGroup (Fin m) →
                                  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤
      s - 1), relators n i))
                              (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
                          (f :
                              FreeGroup (Fin m) →
                                FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
                            (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
                      (∀ (own : Bool),
                          cost j (minimum j own).1 own (minimum j own).2 =
                            otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum
      otherJ own).2) ∧
                        ∀ (own : Bool),
                          otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost
      otherJ false own false =
                            cost j (minimum j own).1 own false - cost j false own false

end

include m n s triangles A a L₁ R₁ L₂ R₂ N lengths cores coreRoots words familyOcc familyRoots
    familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
    sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners hData j in
private theorem compare_reflected_certification_rows
    (hprevCore : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles)
    (hInvEndEq : R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹ = (L₂ * a ^ 15 * R₂)⁻¹)
    (M : ℕ) (invLengths : Fin M → ℕ) (invCores : Fin M → List (Fin m × Bool))
    (invCoreRoots : Fin M → FreeGroup (Fin m))
    (invWords : Finset (Fin M) → FreeGroup (Fin m))
    (invOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m
      × Bool))
    (invRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (invLeft : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (invRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (invSideOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (invSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (invSignedOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (invSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (invSignedLeft : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (invSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (invSideCores : Fin M → Bool → List (Fin m × Bool))
    (invSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (invCost : Fin M → Bool → Bool → Bool → ℚ)
    (invInteracts : Fin M → Fin M → Prop) (invAllowedLeft : Fin M → Bool → Prop)
    (invAllowedRight : Fin M → Bool → Prop)
    (invMinimum : Fin M → Bool → Bool × Bool) (invCorners : Fin M → Bool → Finset (Fin M))
    (invChoice : ℕ → Bool)
    (invJ : Fin M)
    (hInvRelative : have f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s -
      1), relators n i));
    ((f : FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s -
      1), relators n i))
            (FreeGroup.mk
              (FreeGroup.invRev (signedOcc (Finset.image Fin.rev {j.rev}) j.rev.rev).2.2,
                  FreeGroup.invRev (signedOcc (Finset.image Fin.rev {j.rev}) j.rev.rev).2.1,
                  FreeGroup.invRev (signedOcc (Finset.image Fin.rev {j.rev})
      j.rev.rev).1).1))⁻¹ *
        (f : FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
          (FreeGroup.mk
            (FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) j.rev.rev).2.2,
                FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) j.rev.rev).2.1,
                FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) j.rev.rev).1).1) =
      ((f : FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
            (FreeGroup.mk (invSignedOcc {invJ} invJ).1))⁻¹ *
        (f : FreeGroup (Fin m) → FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
          (FreeGroup.mk (invOcc ∅ invJ).1))
    (hInvValues : ∀ (own : Bool),
      cost j.rev.rev ((minimum j.rev.rev own).2, (minimum j.rev.rev own).1).2 own
          ((minimum j.rev.rev own).2, (minimum j.rev.rev own).1).1 =
        invCost invJ (invMinimum invJ own).1 own (invMinimum invJ own).2)
    (hInvLeftDifference : ∀ (own : Bool),
      invCost invJ (invMinimum invJ own).1 own false - invCost invJ false own false =
        cost j.rev.rev false own ((minimum j.rev.rev own).2, (minimum j.rev.rev own).1).1 -
      cost j.rev.rev false own false) :
    ReflectedCertificationConstraints m n s a L₁ R₁ L₂ R₂ N lengths familyOcc familyRoots
      signedOcc cost minimum j M invLengths invCores invCoreRoots invWords invOcc invRoots invLeft
      invRight invSideOcc invSideRoots invSignedOcc invSignedRoots invSignedLeft invSignedRight
      invSideCores invSideCoreRoots invCost invInteracts invAllowedLeft invAllowedRight invMinimum
      invCorners invChoice invJ := by
  unfold ReflectedCertificationConstraints
  classical
  intro inverseOcc inverseRoot mirror otherLengths otherCores otherCoreRoots otherWords
    otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
    otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
    otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
    otherChoice otherJ hRun hPeriodPoint hBaseBody hBaseRoot hNegativeBody
  let q := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
  have hRightClass :
      q (FreeGroup.mk (signedOcc {j} j).2.2) * (q (FreeGroup.mk (familyOcc ∅ j).2.2))⁻¹ =
      q (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).2.2) * (q (FreeGroup.mk (otherOcc ∅
          otherJ).2.2))⁻¹ := by
    simpa only [q, otherOcc, otherSignedOcc, mirror, otherJ, inverseOcc, Finset.image_empty,
      Finset.image_singleton, Fin.rev_rev, ← FreeGroup.inv_mk, map_inv, inv_inv] using
          hInvRelative
  let V := (familyRoots ∅ j ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ j).2.1
  have hNormOld : words (insert j ∅) = rankCanonicalForm n (s - 1)
      (FreeGroup.mk (familyOcc ∅ j).1 * (familyRoots ∅ j ^ n)⁻¹ *
        FreeGroup.mk (familyOcc ∅ j).2.1 * FreeGroup.mk (familyOcc ∅ j).2.2) :=
    (hData.family.face ∅ j (by simp)).2.1
  have hNormNew : otherWords (insert otherJ ∅) = rankCanonicalForm n (s - 1)
      (FreeGroup.mk (otherOcc ∅ otherJ).1 * (otherRoots ∅ otherJ ^ n)⁻¹ *
        FreeGroup.mk (otherOcc ∅ otherJ).2.1 * FreeGroup.mk (otherOcc ∅ otherJ).2.2) :=
    (hRun.family.face ∅ otherJ (by simp)).2.1
  simp only [Finset.insert_empty] at hNormOld hNormNew
  have hClassOld : q (words {j}) =
      q (FreeGroup.mk (familyOcc ∅ j).1) * q V * q (FreeGroup.mk (familyOcc ∅ j).2.2) := by
    have h := rankCanonicalForm_preserves_coset (hprevCore (s - 1) le_rfl)
      (FreeGroup.mk (familyOcc ∅ j).1 * (familyRoots ∅ j ^ n)⁻¹ *
        FreeGroup.mk (familyOcc ∅ j).2.1 * FreeGroup.mk (familyOcc ∅ j).2.2)
    rw [← hNormOld] at h
    simpa only [V, map_mul, mul_assoc] using h
  have hClassNew : q (otherWords {otherJ}) =
      q (FreeGroup.mk (otherOcc ∅ otherJ).1) * q V * q (FreeGroup.mk (otherOcc ∅ otherJ).2.2)
          := by
    have h := rankCanonicalForm_preserves_coset (hprevCore (s - 1) le_rfl)
      (FreeGroup.mk (otherOcc ∅ otherJ).1 * (otherRoots ∅ otherJ ^ n)⁻¹ *
        FreeGroup.mk (otherOcc ∅ otherJ).2.1 * FreeGroup.mk (otherOcc ∅ otherJ).2.2)
    rw [← hNormNew] at h
    simpa only [← hBaseRoot, ← hBaseBody, V, map_mul, mul_assoc] using h
  have hOutOld : q (words {j}) =
      q (FreeGroup.mk (signedOcc {j} j).1) * q (FreeGroup.mk (signedOcc {j} j).2.1) *
        q (FreeGroup.mk (signedOcc {j} j).2.2) := by
    have h := congrArg (fun w => q (FreeGroup.mk w))
      (((isMaximalRankOccurrence_iff n s (words {j}) _ _ _).mp (hData.signed.side
          {j} j).maximal).2.1)
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, map_mul] using h
  have hOutNew : q (otherWords {otherJ}) =
      q (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1) * q (FreeGroup.mk (signedOcc
          {j} j).2.1) *
        q (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).2.2) := by
    have h := congrArg (fun w => q (FreeGroup.mk w))
      (((isMaximalRankOccurrence_iff n s (otherWords {otherJ}) _ _ _).mp (hRun.signed.side
          {otherJ} otherJ).maximal).2.1)
    have hRaw : q (otherWords {otherJ}) =
        q (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1) *
          q (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).2.1) *
          q (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).2.2) := by
      simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, map_mul] using h
    rw [← hNegativeBody] at hRaw
    exact hRaw
  have hAlgebra (o src b v rr sr :
      FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
      (h : o * b * rr = src * v * sr) :
      o⁻¹ * src = b * (rr * sr⁻¹) * v⁻¹ := by
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
      mul_inv_cancel, mul_one] using
      (congrArg (fun x => o⁻¹ * x * (v * sr)⁻¹) h).symm
  have hRelative :
      (q (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * q (FreeGroup.mk (familyOcc ∅ j).1) =
        (q (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ * q (FreeGroup.mk (otherOcc ∅
            otherJ).1) := by
    have hOld := hAlgebra _ _ _ _ _ _ (hOutOld.symm.trans hClassOld)
    have hNew := hAlgebra _ _ _ _ _ _ (hOutNew.symm.trans hClassNew)
    exact hOld.trans ((congrArg (fun x => q (FreeGroup.mk (signedOcc {j} j).2.1) * x *
        (q V)⁻¹) hRightClass).trans hNew.symm)
  have hValues (own : Bool) : cost j (minimum j own).1 own (minimum j own).2 =
      otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum otherJ own).2 := by
    simpa only [otherCost, otherMinimum, otherJ, Fin.rev_rev] using hInvValues own
  have hRightDifference (own : Bool) :
      otherCost otherJ false own (otherMinimum otherJ own).2 - otherCost otherJ false own false =
        cost j false own (minimum j own).2 - cost j false own false := by
    simpa only [otherCost, otherMinimum, otherJ, Fin.rev_rev] using hInvLeftDifference own
  have hZero (own : Bool) : cost j false own false = otherCost otherJ false own false := by
    have hOld := rank_certification_measure_at_neighbor_mask hData.tables j own (false, false)
    have hNew := rank_certification_measure_at_neighbor_mask hRun.tables otherJ own (false, false)
    simp only [Bool.false_eq_true, and_false, or_self, Finset.filter_false, Finset.insert_empty]
        at hOld hNew
    cases own
    · simp only [Bool.false_eq_true, ite_false] at hOld hNew
      have hOldEmpty := (hData.signed.side ∅ j).unprocessed (by simp)
      have hNewEmpty := (hRun.signed.side ∅ otherJ).unprocessed (by simp)
      have hBodies : (signedOcc ∅ j).2.1 = (otherSignedOcc ∅ otherJ).2.1 :=
        (congrArg (fun x => x.2.1) hOldEmpty.1).trans
          (hBaseBody.trans (congrArg (fun x => x.2.1) hNewEmpty.1).symm)
      calc
        _ = ((signedOcc ∅ j).2.1.length : ℚ) / (lengths j : ℚ) := hOld.symm
        _ = ((otherSignedOcc ∅ otherJ).2.1.length : ℚ) / (otherLengths otherJ : ℚ) := by
          rw [hBodies, hPeriodPoint]
        _ = _ := hNew
    · simp only [ite_true] at hOld hNew
      calc
        _ = ((signedOcc {j} j).2.1.length : ℚ) / (lengths j : ℚ) := hOld.symm
        _ = ((otherSignedOcc {otherJ} otherJ).2.1.length : ℚ) / (otherLengths otherJ : ℚ) := by
          rw [hNegativeBody, hPeriodPoint]
        _ = _ := hNew
  have hLeftDifference (own : Bool) :
      otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost otherJ false own false =
        cost j (minimum j own).1 own false - cost j false own false := by
    have hOld := rational_rectangle_about_reference (fun l r => cost j l own r)
        (hData.tables.rectangle j own)
      (minimum j own).1 (minimum j own).2 false false
    have hNew := rational_rectangle_about_reference (fun l r => otherCost otherJ l own r)
        (hRun.tables.rectangle otherJ own)
      (otherMinimum otherJ own).1 (otherMinimum otherJ own).2 false false
    have hv := hValues own
    have hz := hZero own
    have hr := hRightDifference own
    linarith only [hOld, hNew, hv, hz, hr]
  refine ⟨(R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹)⁻¹, Or.inr (by rw [hInvEndEq, inv_inv]), M,
    otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots, otherLeft,
        otherRight,
    otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots, otherSignedLeft,
        otherSignedRight,
    otherSideCores, otherSideCoreRoots, otherCost, otherInteracts, otherAllowedLeft,
        otherAllowedRight,
    otherMinimum, otherCorners, otherChoice, otherJ, hRun, hPeriodPoint, hBaseBody, hBaseRoot,
    hNegativeBody, hRelative, hValues, hLeftDifference⟩

section

variable
    (hprevCore : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles)
    (hMu : ¬HasLargeRankPower n s ((↑n : ℚ) - 123) A)
    (hAactual : A.toWord = L₁.toWord ++ (List.replicate Npow a.toWord).flatten ++ R₂.toWord)
    (hEnd₂ : (L₂ * a ^ 15 * R₂).toWord = L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++
      R₂.toWord)
    (_ : ¬(familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length < L₁.toWord.length + (Npow -
      6) * a.toWord.length)

private abbrev ReflectedEndpointConstraints : Prop :=
    ∃ endWord,
      (endWord = L₁ * a ^ 15 * R₁ ∨ endWord = L₂ * a ^ 15 * R₂) ∧
        ∃ M otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft
      otherRight otherSideOcc
          otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots
          otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
      otherCorners otherChoice otherJ,
          RankWinnerRunHypotheses m n s M endWord otherLengths otherCores otherCoreRoots
      otherWords otherOcc otherRoots
              otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft
              otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight
              otherMinimum otherCorners otherChoice ∧
            lengths j = otherLengths otherJ ∧
              (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
                familyRoots ∅ j = otherRoots ∅ otherJ ∧
                  (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
                    (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s -
      1), relators n i));
                      ((f :
                                FreeGroup (Fin m) →
                                  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤
      s - 1), relators n i))
                              (FreeGroup.mk (signedOcc {j} j).1))⁻¹ *
                          (f :
                              FreeGroup (Fin m) →
                                FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
                            (FreeGroup.mk (familyOcc ∅ j).1) =
                        ((f :
                                FreeGroup (Fin m) →
                                  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤
      s - 1), relators n i))
                              (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
                          (f :
                              FreeGroup (Fin m) →
                                FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
      - 1), relators n i))
                            (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
                      (∀ (own : Bool),
                          cost j (minimum j own).1 own (minimum j own).2 =
                            otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum
      otherJ own).2) ∧
                        ∀ (own : Bool),
                          otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost
      otherJ false own false =
                            cost j (minimum j own).1 own false - cost j false own false

end

include m n hm hn hbound s hs triangles hprev A hA hnormal a L₁ R₁ L₂ R₂ Npow hNpow ha hnot
    hcan₂ N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc
    sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost
    interacts allowedLeft allowedRight minimum corners hData j htall in
private theorem align_the_reflected_endpoint
    (hprevCore : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles)
    (hMu : ¬HasLargeRankPower n s ((↑n : ℚ) - 123) A)
    (hAactual : A.toWord = L₁.toWord ++ (List.replicate Npow a.toWord).flatten ++ R₂.toWord)
    (hEnd₂ : (L₂ * a ^ 15 * R₂).toWord = L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++
      R₂.toWord)
    (_ : ¬(familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length < L₁.toWord.length + (Npow -
      6) * a.toWord.length) :
    ReflectedEndpointConstraints m n s a L₁ R₁ L₂ R₂ N lengths familyOcc familyRoots signedOcc
      cost minimum j := by
  unfold ReflectedEndpointConstraints
  classical
  have hDataInv := rank_winner_comparison_data_inv m n hm hn hbound s hs triangles hprev
    A hA hMu N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight
    minimum corners hData
  dsimp only at hDataInv
  have hAInv : A⁻¹ ∈ canonicalWords n (s - 1) :=
    canonicalWords_inv (hprevCore (s - 1) le_rfl) A hA
  have hNotInv : a⁻¹ ^ n ∉ (⋃ i ≤ s, relators n i) := by
    intro hInv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hInv
    obtain ⟨his, hmem⟩ := Set.mem_iUnion.mp hi
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n i := by
      by_cases hiZero : i = 0
      · subst i
        rw [relators_zero, Set.mem_singleton_iff] at hmem ⊢
        rw [hmem, inv_one]
      · exact relators_inv_of_core n i (by omega) (by omega)
          (fun k hk => hprevCore k (by omega)) _ hmem
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨his,
      by simpa only [inv_pow, inv_inv] using hBack⟩⟩)
  have hInvWord : A⁻¹.toWord =
      R₂⁻¹.toWord ++ (List.replicate Npow a⁻¹.toWord).flatten ++ L₁⁻¹.toWord := by
    simp only [FreeGroup.toWord_inv, hAactual, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hInvEndEq : R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹ = (L₂ * a ^ 15 * R₂)⁻¹ := by
    simp only [mul_inv_rev, inv_pow, mul_assoc]
  have hInvEndWord : (R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹).toWord =
      R₂⁻¹.toWord ++ (List.replicate 15 a⁻¹.toWord).flatten ++ L₂⁻¹.toWord := by
    rw [hInvEndEq, FreeGroup.toWord_inv, hEnd₂]
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hInvEndCan : R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹ ∈ canonicalWords n s := by
    rw [hInvEndEq, hnormal.image]
    refine ⟨(L₂ * a ^ 15 * R₂)⁻¹, ?_⟩
    rw [hnormal.inv, hnormal.fixed _ hcan₂]
  have hSource := ((isMaximalRankOccurrence_iff n s A _ _ _).mp (hData.original_mark j).1).2.1
  have hSourceLength := congrArg List.length hSource
  have hTotalLength := congrArg List.length hAactual
  simp only [List.length_append,
    PowerRemainder.length_flatten_replicate] at hSourceLength hTotalLength
  have hPowerLength : (Npow - 6) * a.toWord.length + 6 * a.toWord.length =
      Npow * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 6 ≤ Npow)]
  have hMirrorNear : (familyOcc ∅ j).2.2.length ≤ R₂.toWord.length + 6 * a.toWord.length := by
      omega
  obtain ⟨M, invLengths, invCores, invCoreRoots, invWords, invOcc, invRoots,
    invLeft, invRight, invSideOcc, invSideRoots, invSignedOcc, invSignedRoots,
    invSignedLeft, invSignedRight, invSideCores, invSideCoreRoots, invCost,
    invInteracts, invAllowedLeft, invAllowedRight, invMinimum, invCorners, invChoice,
    invJ, hInvRun, hInvPeriod, hInvBody, hInvRoot, hInvNegativeBody, hInvRelative,
    hInvValues, hInvLeftDifference⟩ :=
    boundary_point_of_near_left_periodic_source hDataInv hm hn hbound hs hprev hAInv
      a⁻¹ R₂⁻¹ L₁⁻¹ L₂⁻¹ Npow hNpow ha.inv hNotInv hInvWord hInvEndWord hInvEndCan
      j.rev (by simpa only [Fin.rev_rev] using htall)
      (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.toWord_inv,
        FreeGroup.invRev_length] using hMirrorNear)
  obtain ⟨hInvEndOld, hInvEndMu⟩ := canonical_source_in_winner_run_domain
    m n hm hn hbound s hs triangles hprev _ hInvEndCan
  have hRefData := rank_winner_comparison_data_inv m n hm hn hbound s hs triangles hprev
    (R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹) hInvEndOld hInvEndMu M invLengths invCores invCoreRoots invWords
    invOcc invRoots invLeft invRight invSideOcc invSideRoots invSignedOcc invSignedRoots
        invSignedLeft invSignedRight
    invSideCores invSideCoreRoots invCost invInteracts invAllowedLeft invAllowedRight invMinimum
        invCorners
    hInvRun.toRankWinnerComparisonDataHypotheses
  have hRefDecision := rank_winner_profile_decision_inv m n hm hn hbound s hs triangles hprev
    (R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹) hInvEndOld hInvEndMu M invLengths invCores invCoreRoots invWords
    invOcc invRoots invLeft invRight invSideOcc invSideRoots invSignedOcc invSignedRoots
        invSignedLeft invSignedRight
    invSideCores invSideCoreRoots invCost invInteracts invAllowedLeft invAllowedRight invMinimum
        invCorners invChoice hInvRun
  dsimp only at hRefData hRefDecision
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseRoot := fun (u : List (Fin m × Bool)) (b : FreeGroup (Fin m)) =>
    (FreeGroup.mk u)⁻¹ * b⁻¹ * FreeGroup.mk u
  let mirror := fun T : Finset (Fin M) => T.image Fin.rev
  let otherLengths := fun i : Fin M => invLengths i.rev
  let otherCores := fun i : Fin M => FreeGroup.invRev (invCores i.rev)
  let otherCoreRoots := fun i : Fin M => inverseRoot (invCores i.rev) (invCoreRoots i.rev)
  let otherWords := fun T : Finset (Fin M) => (invWords (mirror T))⁻¹
  let otherOcc := fun (T : Finset (Fin M)) (i : Fin M) => inverseOcc (invOcc (mirror T) i.rev)
  let otherRoots := fun (T : Finset (Fin M)) (i : Fin M) =>
    inverseRoot (invOcc (mirror T) i.rev).2.1 (invRoots (mirror T) i.rev)
  let otherLeft := fun (T : Finset (Fin M)) (i : Fin M) => FreeGroup.invRev (invRight (mirror T)
      i.rev)
  let otherRight := fun (T : Finset (Fin M)) (i : Fin M) => FreeGroup.invRev (invLeft (mirror T)
      i.rev)
  let otherSideOcc := fun (T : Finset (Fin M)) (i : Fin M) => inverseOcc (invSideOcc (mirror T)
      i.rev)
  let otherSideRoots := fun (T : Finset (Fin M)) (i : Fin M) =>
    inverseRoot (invSideOcc (mirror T) i.rev).2.1 (invSideRoots (mirror T) i.rev)
  let otherSignedOcc := fun (T : Finset (Fin M)) (i : Fin M) => inverseOcc (invSignedOcc
      (mirror T) i.rev)
  let otherSignedRoots := fun (T : Finset (Fin M)) (i : Fin M) =>
    inverseRoot (invSignedOcc (mirror T) i.rev).2.1 (invSignedRoots (mirror T) i.rev)
  let otherSignedLeft := fun (T : Finset (Fin M)) (i : Fin M) => FreeGroup.invRev
      (invSignedRight (mirror T) i.rev)
  let otherSignedRight := fun (T : Finset (Fin M)) (i : Fin M) => FreeGroup.invRev
      (invSignedLeft (mirror T) i.rev)
  let otherSideCores := fun (i : Fin M) (own : Bool) => FreeGroup.invRev (invSideCores i.rev own)
  let otherSideCoreRoots := fun (i : Fin M) (own : Bool) => inverseRoot (invSideCores i.rev own)
      (invSideCoreRoots i.rev own)
  let otherCost := fun (i : Fin M) (l own r : Bool) => invCost i.rev r own l
  let otherInteracts := fun i k : Fin M => invInteracts i.rev k.rev
  let otherAllowedLeft := fun (i : Fin M) (own : Bool) => invAllowedRight i.rev own
  let otherAllowedRight := fun (i : Fin M) (own : Bool) => invAllowedLeft i.rev own
  let otherMinimum := fun (i : Fin M) (own : Bool) => ((invMinimum i.rev own).2,
      (invMinimum i.rev own).1)
  let otherCorners := fun (i : Fin M) (own : Bool) => (invCorners i.rev own).image Fin.rev
  let otherChoice := fun k : ℕ => if k < M then invChoice (M - (k + 1)) else false
  let otherJ := invJ.rev
  have hRun := RankWinnerRunHypotheses.mk hRefData hRefDecision
  have hPeriodPoint : lengths j = otherLengths otherJ := by
    simpa only [otherLengths, otherJ, Fin.rev_rev] using hInvPeriod
  have hInvBody' : FreeGroup.invRev (familyOcc ∅ j).2.1 = (invOcc ∅ invJ).2.1 := by
    simpa only [Finset.image_empty, Fin.rev_rev] using hInvBody
  have hInvRoot' : (FreeGroup.mk (familyOcc ∅ j).2.1)⁻¹ * (familyRoots ∅ j)⁻¹ *
      FreeGroup.mk (familyOcc ∅ j).2.1 = invRoots ∅ invJ := by
    simpa only [Finset.image_empty, Fin.rev_rev] using hInvRoot
  have hInvNegativeBody' : FreeGroup.invRev (signedOcc {j} j).2.1 = (invSignedOcc
      {invJ} invJ).2.1 := by
    simpa only [Finset.image_singleton, Fin.rev_rev] using hInvNegativeBody
  have hBaseBody : (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 := by
    simpa only [otherOcc, mirror, otherJ, inverseOcc, Finset.image_empty, Fin.rev_rev,
      FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hInvBody'
  have hBaseRoot : familyRoots ∅ j = otherRoots ∅ otherJ := by
    simp only [otherRoots, mirror, otherJ, Finset.image_empty, Fin.rev_rev]
    rw [← hInvBody', ← hInvRoot']
    dsimp only [inverseRoot]
    simp only [← FreeGroup.inv_mk, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have hNegativeBody : (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 := by
    simpa only [otherSignedOcc, mirror, otherJ, inverseOcc, Finset.image_singleton,
      Fin.rev_rev, FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hInvNegativeBody'
  exact compare_reflected_certification_rows
    m n s triangles A a L₁ R₁ L₂ R₂ N lengths cores coreRoots words familyOcc familyRoots
    familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
    sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners hData j
    hprevCore hInvEndEq M invLengths invCores
    invCoreRoots invWords invOcc invRoots invLeft invRight invSideOcc invSideRoots
    invSignedOcc invSignedRoots invSignedLeft invSignedRight invSideCores invSideCoreRoots
    invCost invInteracts invAllowedLeft invAllowedRight invMinimum invCorners invChoice invJ
    hInvRelative hInvValues hInvLeftDifference hRun hPeriodPoint hBaseBody hBaseRoot
    hNegativeBody

end exists_rank_mixed_period_tall_canonical_end_boundary_frame

open exists_rank_mixed_period_tall_canonical_end_boundary_frame

include m n hm hn hbound s hs triangles hprev A hA hsmall hnormal a L₁ R₁ L₂ R₂ Npow hNpow ha
    hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred N lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    hData j htall htie removedLeft removedRight capLeft capRight middle cycles Iu Iv Fu Fv
    shifted u₀ v₀ c d p d₁ d₂ d₃ e tail hdata in
/-- Realize the same tied comparison in a canonical end window,
transporting its literal boundary cuts on the same oriented circle. The
observed end run, its chosen key and its actual cap witnesses stay joint. -/
theorem exists_rank_mixed_period_tall_canonical_end_boundary_frame :
    ∃ (endWord : FreeGroup (Fin m)) (x y : ℚ) (bit : Bool),
      (endWord = L₁ * a ^ 15 * R₁ ∨ endWord = L₂ * a ^ 15 * R₂) ∧
      x = cost j (minimum j false).1 false (minimum j false).2 ∧
      y = cost j (minimum j true).1 true (minimum j true).2 ∧
      ∃ a' shifted' : FreeGroup (Fin m), ∃ positive' negative' : List (Fin m × Bool),
      ∃ Iu' Iv' Fu' Fv' : ℕ, ∃ u' v' c' d' : List (Fin m × Bool),
      ∃ origin : ℕ,
        RankWinnerObservedBoundaryFrameHypotheses m n s endWord x y bit
          ((familyRoots (corners j true) j) ^ n).toWord ((signedLeft (corners j false) j).length +
              removedLeft.length) ((signedLeft (corners j true) j).length + capLeft.length) origin
          a' shifted' positive' negative' Iu' Iv' Fu' Fv' u' v' c' d' := by
  classical
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hMu : ¬HasLargeRankPower n s ((n : ℚ) - 123) A := by
    intro hLarge
    exact hsmall (hLarge.mono_threshold (by linarith))
  have hAactual : A.toWord =
      L₁.toWord ++ (List.replicate Npow a.toWord).flatten ++ R₂.toWord := by
    rw [hAword]
    exact toWord_mul_pow_mul_of_reduced L₁ a R₂ Npow hred
  have hEnd₁ := toWord_mul_pow_mul_of_reduced L₁ a R₁ 15 hred₁
  have hEnd₂ := toWord_mul_pow_mul_of_reduced L₂ a R₂ 15 hred₂
  have hPoint :
    ∃ endWord : FreeGroup (Fin m), (endWord = L₁ * a ^ 15 * R₁ ∨ endWord = L₂ * a ^ 15 * R₂) ∧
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
      RankWinnerRunHypotheses m n s M endWord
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
    by_cases hSame₁ : A = L₁ * a ^ 15 * R₁
    · obtain ⟨choice, hDecision⟩ := exists_rank_winner_profile_decisions m n hm hn hbound s hs
        triangles hprev
        A hA hMu N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
            sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost hData.family
            hData.signed hData.tables
        interacts allowedLeft allowedRight hData.policy minimum hData.minimum_allowed
            hData.minimum_le corners hData.corner
      have hRun := RankWinnerRunHypotheses.mk hData hDecision
      exact ⟨A, Or.inl hSame₁, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
        familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft,
            signedRight,
        sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners,
            choice, j,
        hRun, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl)⟩
    by_cases hSame₂ : A = L₂ * a ^ 15 * R₂
    · obtain ⟨choice, hDecision⟩ := exists_rank_winner_profile_decisions m n hm hn hbound s hs
        triangles hprev
        A hA hMu N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
            sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost hData.family
            hData.signed hData.tables
        interacts allowedLeft allowedRight hData.policy minimum hData.minimum_allowed
            hData.minimum_le corners hData.corner
      have hRun := RankWinnerRunHypotheses.mk hData hDecision
      exact ⟨A, Or.inr hSame₂, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
        familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft,
            signedRight,
        sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners,
            choice, j,
        hRun, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl)⟩
    by_cases hNear : (familyOcc ∅ j).1.length ≤ L₁.toWord.length + 6 * a.toWord.length
    · refine ⟨L₁ * a ^ 15 * R₁, Or.inl rfl, ?_⟩
      exact boundary_point_of_near_left_periodic_source hData hm hn hbound hs hprev hA
        a L₁ R₂ R₁ Npow hNpow ha hnot hAactual hEnd₁ hcan₁ j htall hNear
    by_cases hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
        L₁.toWord.length + (Npow - 6) * a.toWord.length
    · refine ⟨L₁ * a ^ 15 * R₁, Or.inl rfl, ?_⟩
      exact boundary_point_of_deep_periodic_source hData hm hn hbound hs hprev hA
        a L₁ R₂ R₁ Npow hNpow ha hnot hAactual hEnd₁ hcan₁ j (by omega) hDeepRight
    exact align_the_reflected_endpoint
      m n hm hn hbound s hs triangles hprev A hA hnormal a L₁ R₁ L₂ R₂ Npow hNpow ha hnot
      hcan₂ N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners hData j htall
      hprevCore hMu hAactual hEnd₂ hDeepRight
  obtain ⟨endWord, hEndChoice, M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc,
      otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, hPeriod, hBaseBody, hBaseRoot, hNegativeBody, hRelative, hValues,
        hDirectional⟩ := hPoint
  have hOldFrame : RankWinnerTiedFrameHypotheses m n s N lengths words familyOcc signedOcc
      familyRoots signedRoots signedLeft corners j removedLeft removedRight capLeft capRight middle
      cycles Iu Iv Fu Fv shifted u₀ v₀ c d p d₁ d₂ d₃ e tail := ⟨hdata⟩
  obtain ⟨bit, a', shifted', positive', negative', Iu', Iv', Fu', Fv', u', v', c', d', origin,
      hObserved⟩ :=
    exists_rank_observed_boundary_frame_of_matching_baseline_classes m n hm hn hbound s hs
        triangles hprev A endWord N M
      (hRun := hData) (otherChoice := otherChoice) (hOtherRun := hRun)
      (oldJ := j) (newJ := otherJ) (hPeriod := hPeriod) (hBaseRoot := hBaseRoot)
      (hBaseBody := hBaseBody) (hNegativeBody := hNegativeBody) (hRelativeClass := hRelative)
      (hDirectional := hDirectional) (hValue := hValues) (htie := htie) (hOldFrame := hOldFrame)
  exact ⟨endWord, cost j (minimum j false).1 false (minimum j false).2,
    cost j (minimum j true).1 true (minimum j true).2, bit, hEndChoice, rfl, rfl,
    a', shifted', positive', negative', Iu', Iv', Fu', Fv', u', v', c', d', origin, hObserved⟩

end
end BurnsideX.Proof

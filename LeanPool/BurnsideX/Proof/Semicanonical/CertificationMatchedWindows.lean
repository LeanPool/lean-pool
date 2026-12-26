/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationGuardedWindowCubes
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInteractionBodies
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWindowTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversionTables
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationNeighborMask
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerOriginalMarks
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPolicyInversion
public import Mathlib.Order.Interval.Finset.Fin

/-! # Actual complete signed windows and their stopping policies

The two ambient words may have different external contexts. The proofs retain
actual sentinel marks, all interior labels, aligned roots and positioned signed
cubes; policy transport uses the actual stopping cuts of the supplied scans.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem ordered_label_gap_eq_of_two_complete_windows {N M : ℕ}
    (position : Fin N → ℕ) (otherPosition : Fin M → ℕ)
    (horder : StrictMono position) (hOtherOrder : StrictMono otherPosition)
    (oldHead newHead : ℕ) (a b : Fin N) (a' b' : Fin M)
    (hstart : position a + newHead = otherPosition a' + oldHead)
    (hend : position b + newHead = otherPosition b' + oldHead)
    (hforward : ∀ i, a ≤ i → i < b → ∃ j,
      position i + newHead = otherPosition j + oldHead)
    (hback : ∀ j, a' ≤ j → j < b' → ∃ i,
      position i + newHead = otherPosition j + oldHead) :
    b'.val - a'.val = b.val - a.val := by
  classical
  have hforward' : ∀ i ∈ Finset.Ico a b, ∃ j ∈ Finset.Ico a' b',
      position i + newHead = otherPosition j + oldHead := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    obtain ⟨j, hj⟩ := hforward i hi'.1 hi'.2
    refine ⟨j, Finset.mem_Ico.mpr ⟨?_, ?_⟩, hj⟩
    · apply hOtherOrder.le_iff_le.mp
      have hlo := horder.monotone hi'.1
      omega
    · apply hOtherOrder.lt_iff_lt.mp
      have hhi := horder hi'.2
      omega
  choose f hf using hforward'
  have hcard : (Finset.Ico a b).card = (Finset.Ico a' b').card := by
    apply Finset.card_bij f (fun i hi => (hf i hi).1)
    · intro i hi k hk heq
      apply horder.injective
      have hfi := (hf i hi).2
      have hfk := (hf k hk).2
      rw [heq] at hfi
      omega
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      obtain ⟨i, hi⟩ := hback j hj'.1 hj'.2
      have himem : i ∈ Finset.Ico a b := by
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · apply horder.le_iff_le.mp
          have hlo := hOtherOrder.monotone hj'.1
          omega
        · apply horder.lt_iff_lt.mp
          have hhi := hOtherOrder hj'.2
          omega
      refine ⟨i, himem, hOtherOrder.injective ?_⟩
      have hfi := (hf i himem).2
      omega
  simpa only [Fin.card_Ico] using hcard.symm

theorem neighbor_mask_image_of_consecutive_indices {K N : ℕ}
    (f : Fin K → Fin N) (base : ℕ) (hPosition : ∀ i, (f i).val = base + i.val)
    (j : Fin K) (hPrevious : 0 < j.val) (hNext : j.val + 1 < K) (l q : Bool) :
    (Finset.univ.filter (fun i : Fin K => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true))).image f =
      Finset.univ.filter (fun i : Fin N => (i ⋖ f j ∧ l = true) ∨ (f j ⋖ i ∧ q = true)) := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hk).2 with ⟨hkj, hl⟩ | ⟨hjk, hq⟩
    · have hs := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkj)
      refine Or.inl ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr ?_), hl⟩
      rw [hPosition k, hPosition j]
      omega
    · have hs := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)
      refine Or.inr ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr ?_), hq⟩
      rw [hPosition k, hPosition j]
      omega
  · intro hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hij, hl⟩ | ⟨hji, hq⟩
    · have hs := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
      rw [hPosition j] at hs
      have hbase : base ≤ i.val := by omega
      let k : Fin K := ⟨i.val - base, by have := j.isLt; omega⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine Or.inl ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr ?_), hl⟩
        change i.val - base + 1 = j.val
        omega
      · apply Fin.ext
        rw [hPosition k]
        change base + (i.val - base) = i.val
        omega
    · have hs := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji)
      rw [hPosition j] at hs
      have hbase : base ≤ i.val := by omega
      let k : Fin K := ⟨i.val - base, by omega⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine Or.inr ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr ?_), hq⟩
        change j.val + 1 = i.val - base
        omega
      · apply Fin.ext
        rw [hPosition k]
        change base + (i.val - base) = i.val
        omega

section OriginalWindow

variable {m n r N M : ℕ} {A B : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {left right : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (h : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words occ roots left right sideOcc sideRoots)
    {F : Fin M → Fin M → Prop} [DecidableRel F]
    {otherLengths : Fin M → ℕ} {otherCores : Fin M → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    (hother : RankCertificationFamilyHypotheses m n r M B F otherLengths otherCores otherCoreRoots
      otherWords otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles)

include h hother hm hn hbound hprev

/-- Completeness locates the actual root-preserving label at an interior
cut of the same literal window, with both external contexts allowed to differ. -/
theorem rank_original_label_in_common_middle
    (common oldHead oldTail newHead newTail : List (Fin m × Bool))
    (hA : A.toWord = oldHead ++ common ++ oldTail)
    (hB : B.toWord = newHead ++ common ++ newTail)
    (i : Fin N) (hLeft : oldHead.length < (occ ∅ i).1.length)
    (hRight : (occ ∅ i).1.length + (occ ∅ i).2.1.length < oldHead.length + common.length) :
    ∃ (j : Fin M) (P Q : List (Fin m × Bool)),
      common = P ++ (occ ∅ i).2.1 ++ Q ∧
      (occ ∅ i).1 = oldHead ++ P ∧ (occ ∅ i).2.2 = Q ++ oldTail ∧
      otherOcc ∅ j = (newHead ++ P, (occ ∅ i).2.1, Q ++ newTail) ∧
      otherRoots ∅ j = roots ∅ i ∧ otherLengths j = lengths i := by
  have hactive (q : Fin N) : q ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hmax : IsMaximalRankOccurrence n r A (occ ∅ i).1 (occ ∅ i).2.1 (occ ∅ i).2.2 := by
    simpa only [h.source] using (h.stage ∅).maximal i (hactive i)
  obtain ⟨P, Q, hcommon, _hP, _hQ, hL, hR, hnew⟩ :=
    hmax.in_common_middle m n hm hn hbound r hprev A B
      (occ ∅ i).1 (occ ∅ i).2.1 (occ ∅ i).2.2
      oldHead oldTail newHead newTail common hA hB hLeft hRight
  obtain ⟨K, hFraction⟩ := (h.stage ∅).fractional i (hactive i)
  obtain ⟨j, hj, _hUnique⟩ := exists_unique_rank_certification_label_index (by omega) hother
    (newHead ++ P, (occ ∅ i).2.1, Q ++ newTail) (roots ∅ i) K
    hnew ((h.stage ∅).relator i (hactive i)) hFraction
    (by simpa only [(h.stage ∅).period_length i (hactive i)] using (h.original_bounds i).1)
  have hlength := (hother.stage ∅).period_length j (by simp)
  rw [hj.2, (h.stage ∅).period_length i (hactive i)] at hlength
  exact ⟨j, P, Q, hcommon, hL, hR, hj.1, hj.2, hlength.symm⟩

/-- Actual complete enumeration fixes the label displacement throughout
one common interior window. The correspondence includes every original,
not only the displayed periodic guard occurrences. -/
theorem rank_original_label_value_in_common_middle
    (common oldHead oldTail newHead newTail : List (Fin m × Bool))
    (hA : A.toWord = oldHead ++ common ++ oldTail)
    (hB : B.toWord = newHead ++ common ++ newTail)
    (anchor : Fin N) (otherAnchor : Fin M)
    (hAnchorLeft : oldHead.length < (occ ∅ anchor).1.length)
    (hOtherAnchorLeft : newHead.length < (otherOcc ∅ otherAnchor).1.length)
    (hAnchorPosition : (occ ∅ anchor).1.length + newHead.length =
      (otherOcc ∅ otherAnchor).1.length + oldHead.length)
    (i : Fin N) (hAnchor : anchor ≤ i)
    (hRight : (occ ∅ i).1.length + (occ ∅ i).2.1.length < oldHead.length + common.length) :
    ∃ (j : Fin M) (P Q : List (Fin m × Bool)),
      j.val + anchor.val = i.val + otherAnchor.val ∧
      common = P ++ (occ ∅ i).2.1 ++ Q ∧
      (occ ∅ i).1 = oldHead ++ P ∧ (occ ∅ i).2.2 = Q ++ oldTail ∧
      otherOcc ∅ j = (newHead ++ P, (occ ∅ i).2.1, Q ++ newTail) ∧
      otherRoots ∅ j = roots ∅ i ∧ otherLengths j = lengths i := by
  classical
  have hLeft := hAnchorLeft.trans_le (h.ordered.monotone hAnchor)
  obtain ⟨j, P, Q, hCommon, hL, hR, hj, hRoot, hLength⟩ :=
    rank_original_label_in_common_middle h hother hm hn hbound hprev
      common oldHead oldTail newHead newTail hA hB i hLeft hRight
  have hPosition : (occ ∅ i).1.length + newHead.length =
      (otherOcc ∅ j).1.length + oldHead.length := by
    simp only [hL, hj, List.length_append]
    omega
  have hOtherAnchor : otherAnchor ≤ j := hother.ordered.le_iff_le.mp (by
    have ho := h.ordered.monotone hAnchor
    omega)
  have hOtherRight : (otherOcc ∅ j).1.length + (otherOcc ∅ j).2.1.length <
      newHead.length + common.length := by
    have hl := congrArg List.length hL
    simp only [hj, List.length_append] at hl ⊢
    omega
  have hactive (q : Fin N) : q ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hOtherActive (q : Fin M) : q ∈ Finset.univ \ (∅ : Finset (Fin M)) := by simp
  have hInside (q : Fin N) (hqA : anchor ≤ q) (hqi : q ≤ i) :
      oldHead.length < (occ ∅ q).1.length ∧
      (occ ∅ q).1.length + (occ ∅ q).2.1.length < oldHead.length + common.length := by
    refine ⟨hAnchorLeft.trans_le (h.ordered.monotone hqA), ?_⟩
    rcases eq_or_lt_of_le hqi with heq | hlt
    · simpa only [heq] using hRight
    · have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (h.stage ∅).maximal q
        (hactive q)).end_lt_of_start_lt
        (words ∅) _ _ _ _ _ _ ((h.stage ∅).maximal i (hactive i)) (h.ordered hlt)
      omega
  have hOtherInside (q : Fin M) (hqA : otherAnchor ≤ q) (hqj : q ≤ j) :
      newHead.length < (otherOcc ∅ q).1.length ∧
      (otherOcc ∅ q).1.length + (otherOcc ∅ q).2.1.length < newHead.length + common.length := by
    refine ⟨hOtherAnchorLeft.trans_le (hother.ordered.monotone hqA), ?_⟩
    rcases eq_or_lt_of_le hqj with heq | hlt
    · simpa only [heq] using hOtherRight
    · have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hother.stage ∅).maximal q
        (hOtherActive q)).end_lt_of_start_lt
        (otherWords ∅) _ _ _ _ _ _ ((hother.stage ∅).maximal j (hOtherActive j)) (hother.ordered
            hlt)
      omega
  have hGap := ordered_label_gap_eq_of_two_complete_windows
    (fun q : Fin N => (occ ∅ q).1.length) (fun q : Fin M => (otherOcc ∅ q).1.length)
    h.ordered hother.ordered oldHead.length newHead.length anchor i otherAnchor j
    hAnchorPosition hPosition
    (by
      intro q hqA hqi
      have hi := hInside q hqA hqi.le
      obtain ⟨q', P', _Q', _hc, hL', _hR', hq', _hr, _hl⟩ :=
        rank_original_label_in_common_middle h hother hm hn hbound hprev
          common oldHead oldTail newHead newTail hA hB q hi.1 hi.2
      refine ⟨q', ?_⟩
      simp only [hL', hq', List.length_append]
      omega)
    (by
      intro q hqA hqj
      have hi := hOtherInside q hqA hqj.le
      obtain ⟨q', P', _Q', _hc, hL', _hR', hq', _hr, _hl⟩ :=
        rank_original_label_in_common_middle hother h hm hn hbound hprev
          common newHead newTail oldHead oldTail hB hA q hi.1 hi.2
      refine ⟨q', ?_⟩
      simp only [hL', hq', List.length_append]
      omega)
  refine ⟨j, P, Q, ?_, hCommon, hL, hR, hj, hRoot, hLength⟩
  change anchor.val ≤ i.val at hAnchor
  change otherAnchor.val ≤ j.val at hOtherAnchor
  omega

end OriginalWindow

private theorem interior_toggle_image_of_injective {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) (T : Finset ι) (i : ι) :
    (if i ∈ T then T.erase i else insert i T).image f =
      if f i ∈ T.image f then (T.image f).erase (f i) else insert (f i) (T.image f) := by
  have hmem : f i ∈ T.image f ↔ i ∈ T := by
    constructor
    · rintro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
      exact hf hji ▸ hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  by_cases hi : i ∈ T
  · simp only [hi, hmem.mpr hi, ite_true, Finset.image_erase hf]
  · simp only [hi, show f i ∉ T.image f from fun h => hi (hmem.mp h), ite_false,
      Finset.image_insert]
section WindowRows

variable {m n r N M K : ℕ}
    {E : Fin N → Fin N → Prop} {F : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hOtherSigned : RankCertificationSignedFamilyHypotheses m n r M F otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots otherSignedLeft
          otherSignedRight
      otherSideCores otherSideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)

include hSigned hOtherSigned hTables hOtherTables in
/-- Reading all eight actual neighbour rows uses only the matched finite
cube, including the next label. The selected cores may be different. -/
theorem rank_neighbor_rows_eq_of_signed_window_cube
    (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hCube : ∀ T : Finset (Fin K), ∀ q : Fin K,
      (signedOcc (T.image (f)) (f q)).2.1 =
        (otherSignedOcc (T.image (g)) (g q)).2.1 ∧
      signedRoots (T.image (f)) (f q) =
        otherSignedRoots (T.image (g)) (g q))
    (j : Fin K)
    (hOldMask : ∀ l q : Bool,
      (Finset.univ.filter (fun i : Fin K => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true))).image f =
        Finset.univ.filter (fun i : Fin N => (i ⋖ f j ∧ l = true) ∨ (f j ⋖ i ∧ q = true)))
    (hNewMask : ∀ l q : Bool,
      (Finset.univ.filter (fun i : Fin K => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true))).image g =
        Finset.univ.filter (fun i : Fin M => (i ⋖ g j ∧ l = true) ∨ (g j ⋖ i ∧ q = true))) :
    lengths (f j) = otherLengths (g j) ∧
      ∀ own : Bool, ∀ p : Bool × Bool,
        (signedOcc (if own then insert (f j)
          (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ f j ∧ p.1 = true) ∨ (f j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ f j ∧ p.1 = true) ∨ (f j ⋖ i ∧ p.2 = true)))
          (f j)).2.1 =
        (otherSignedOcc (if own then insert (g j)
          (Finset.univ.filter (fun i : Fin M =>
            (i ⋖ g j ∧ p.1 = true) ∨ (g j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin M =>
            (i ⋖ g j ∧ p.1 = true) ∨ (g j ⋖ i ∧ p.2 = true)))
          (g j)).2.1 ∧
        otherCost (g j) p.1 own p.2 = cost (f j) p.1 own p.2 := by
  classical
  have hRoot := (hCube ∅ j).2
  simp only [Finset.image_empty] at hRoot
  have hLength : lengths (f j) = otherLengths (g j) := by
    rw [← (hSigned.side ∅ (f j)).period_length,
      ← (hOtherSigned.side ∅ (g j)).period_length, hRoot]
  refine ⟨hLength, ?_⟩
  intro own p
  let T := Finset.univ.filter (fun i : Fin K => (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))
  have hOld := hOldMask p.1 p.2
  have hNew := hNewMask p.1 p.2
  have hBody := (hCube (if own then insert j T else T) j).1
  have hImageOld : (if own then insert j T else T).image (f) =
      if own then insert (f j) (T.image (f))
        else T.image (f) := by
    cases own
    · rfl
    · exact Finset.image_insert (f) j T
  have hImageNew : (if own then insert j T else T).image (g) =
      if own then insert (g j) (T.image (g))
        else T.image (g) := by
    cases own
    · rfl
    · exact Finset.image_insert (g) j T
  rw [hImageOld, hImageNew] at hBody
  dsimp only [T] at hBody
  rw [hOld, hNew] at hBody
  refine ⟨hBody, ?_⟩
  rw [← rank_certification_measure_at_neighbor_mask hOtherTables (g j) own p,
    ← rank_certification_measure_at_neighbor_mask hTables (f j) own p,
    hBody, hLength]

include hSigned hOtherSigned in
private theorem interaction_of_signed_window_cube
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hCube : ∀ T : Finset (Fin K), ∀ q : Fin K,
      (signedOcc (T.image (f)) (f q)).2.1 =
        (otherSignedOcc (T.image (g)) (g q)).2.1)
    (i j : Fin K) (hInteraction : interacts (f i) (f j)) :
    otherInteracts (g i) (g j) := by
  classical
  obtain ⟨hne, T, hT, hchange⟩ := (rank_winner_interaction_iff_body_change
    hSigned sequence interacts allowedLeft allowedRight hPolicy (f i) (f j)).mp hInteraction
  let U := Finset.univ.filter (fun q : Fin K => f q ∈ T)
  have hU : U ⊆ {i, j} := by
    intro q hq
    have hmem := hT (Finset.mem_filter.mp hq).2
    rcases Finset.mem_insert.mp hmem with heq | heq
    · exact Finset.mem_insert.mpr (Or.inl (hf heq))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (hf (Finset.mem_singleton.mp heq))))
  have hImage : U.image f = T := by
    ext k
    constructor
    · intro hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hq).2
    · intro hk
      rcases Finset.mem_insert.mp (hT hk) with heq | heq
      · subst k
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · have heq' := Finset.mem_singleton.mp heq
        subst k
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have hToggle (k : Fin K) :
      (if k ∈ U then U.erase k else insert k U).image f =
        if f k ∈ T then T.erase (f k) else insert (f k) T := by
    simpa only [hImage] using interior_toggle_image_of_injective f hf U k
  apply (rank_winner_interaction_iff_body_change hOtherSigned sequence otherInteracts
    otherAllowedLeft otherAllowedRight hOtherPolicy (g i) (g j)).mpr
  refine ⟨fun heq => hne (congrArg f (hg heq)), U.image g, ?_, ?_⟩
  · simpa only [Finset.image_insert, Finset.image_singleton] using Finset.image_subset_image
      (f := g) hU
  · have hBase (k : Fin K) : (signedOcc T (f k)).2.1.length =
        (otherSignedOcc (U.image g) (g k)).2.1.length := by
      simpa only [hImage] using congrArg List.length (hCube U k)
    have hFlipped (k q : Fin K) :
        (signedOcc (if f k ∈ T then T.erase (f k) else insert (f k) T) (f q)).2.1.length =
        (otherSignedOcc (if g k ∈ U.image g then (U.image g).erase (g k)
          else insert (g k) (U.image g)) (g q)).2.1.length := by
      have hc := congrArg List.length (hCube (if k ∈ U then U.erase k else insert k U) q)
      change (signedOcc ((if k ∈ U then U.erase k else insert k U).image f) (f q)).2.1.length =
        (otherSignedOcc ((if k ∈ U then U.erase k else insert k U).image g) (g q)).2.1.length at hc
      rw [hToggle, interior_toggle_image_of_injective g hg] at hc
      exact hc
    rcases hchange with hj | hi
    · exact Or.inl (by simpa only [hBase j, hFlipped i j] using hj)
    · exact Or.inr (by simpa only [hBase i, hFlipped j i] using hi)

include hSigned hOtherSigned in
/-- Essential interaction is transported by the actual finite prefix
cube. No correspondence of the independently selected caps is needed. -/
theorem rank_interactions_eq_of_signed_window_cube
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hCube : ∀ T : Finset (Fin K), ∀ q : Fin K,
      (signedOcc (T.image (f)) (f q)).2.1 =
        (otherSignedOcc (T.image (g)) (g q)).2.1)
    (i j : Fin K) :
    interacts (f i) (f j) ↔
      otherInteracts (g i) (g j) := by
  constructor
  · exact interaction_of_signed_window_cube hSigned hOtherSigned sequence interacts otherInteracts
      allowedLeft allowedRight otherAllowedLeft otherAllowedRight hPolicy hOtherPolicy f g hf hg
          hCube i j
  · exact interaction_of_signed_window_cube hOtherSigned hSigned sequence otherInteracts interacts
      otherAllowedLeft otherAllowedRight allowedLeft allowedRight hOtherPolicy hPolicy g f hg hf
      (fun T q => (hCube T q).symm) i j

include hOtherSigned hTables hOtherTables in
theorem rank_right_allowed_of_matching_window_and_stopping_cut
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (f : Fin K → Fin N) (g : Fin K → Fin M) (oldBase newBase : ℕ)
    (hF : ∀ i, (f i).val = oldBase + i.val) (hG : ∀ i, (g i).val = newBase + i.val)
    (hRows : ∀ i : Fin K, 0 < i.val → i.val + 1 < K → ∀ l own q,
      otherCost (g i) l own q = cost (f i) l own q)
    (hEdges : ∀ i j : Fin K, interacts (f i) (f j) ↔ otherInteracts (g i) (g j))
    (j : Fin K) (hNext : j.val + 1 < K) (own : Bool)
    (hStop : ∀ (ha : (f j).val + 1 < N) (t : ℕ) (gChoice : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
      (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        (f j).val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0)
            gChoice mask W),
      ((signedOcc mask ⟨(f j).val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        lengths ⟨(f j).val + t, hScan.end_bound⟩ ≤
          ((n / 2 : ℕ) : ℚ) + 46 + (if sequence t then 31 else 0) →
        j.val + t + 1 < K)
    (hAllowed : allowedRight (f j) own) : otherAllowedRight (g j) own := by
  classical
  let next : Fin K := ⟨j.val + 1, hNext⟩
  have hFj := hF j
  have hGj := hG j
  have hFnext : (f next).val = (f j).val + 1 := by
    rw [hF next, hFj]
    change oldBase + (j.val + 1) = oldBase + j.val + 1
    omega
  have hGnext : (g next).val = (g j).val + 1 := by
    rw [hG next, hGj]
    change newBase + (j.val + 1) = newBase + j.val + 1
    omega
  have ha : (f j).val + 1 < N := by simpa only [hFnext] using (f next).isLt
  have hb : (g j).val + 1 < M := by simpa only [hGnext] using (g next).isLt
  have hCover : f j ⋖ f next := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hFnext.symm)
  rcases (hPolicy.right (f j) own).mp hAllowed with
      hnone | ⟨hfalse, hno⟩ | ⟨ha', t, gChoice, mask, W, hScan, hEssential, hLow⟩
  · exact False.elim (hnone _ hCover)
  · apply (hOtherPolicy.right (g j) own).mpr
    refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
    intro k hjk hInteraction
    have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)
    have hk : k = g next := Fin.ext (by omega)
    exact hno _ hCover ((hEdges j next).mpr (by simpa only [hk] using hInteraction))
  · have hCut := hStop ha' t gChoice mask W hScan hLow
    let last : Fin K := ⟨j.val + t + 1, by omega⟩
    have hFLast := hF last
    have hGLast := hG last
    have hLastOldBound := (f last).isLt
    have hLastNewBound := (g last).isLt
    have hOldNext : (f j).val + t + 1 < N := by
      change (f last).val = oldBase + (j.val + t + 1) at hFLast
      omega
    have hNewNext : (g j).val + t + 1 < M := by
      change (g last).val = newBase + (j.val + t + 1) at hGLast
      omega
    obtain ⟨gChoice', mask', W', hTarget, _hChoices, hTerminal⟩ :=
      exists_rank_certification_scan_on_matching_row_window hTables hOtherSigned hOtherTables
        (f j).val (g j).val t ha' hb own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) gChoice mask W hScan
        (by omega) (by
          constructor
          · intro _
            exact hNewNext
          · intro _
            exact hOldNext)
        (by
          intro q hq hqt l side right
          let k : Fin K := ⟨j.val + q, by omega⟩
          have hFk := hF k
          have hGk := hG k
          have hOldIndex : f k = (⟨(f j).val + q, by omega⟩ : Fin N) := Fin.ext (by
            change (f k).val = (f j).val + q
            change (f k).val = oldBase + (j.val + q) at hFk
            omega)
          have hNewIndex : g k = (⟨(g j).val + q, by omega⟩ : Fin M) := Fin.ext (by
            change (g k).val = (g j).val + q
            change (g k).val = newBase + (j.val + q) at hGk
            omega)
          have h := hRows k (by change 0 < j.val + q; omega)
            (by change j.val + q + 1 < K; omega) l side right
          simpa only [hOldIndex, hNewIndex] using h)
    apply (hOtherPolicy.right (g j) own).mpr
    refine Or.inr (Or.inr ⟨hb, t, gChoice', mask', W', hTarget, ?_, hTerminal.trans_le hLow⟩)
    intro i k hik hstart hend
    have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    have hiBase : newBase ≤ i.val := by omega
    have hkBase : newBase ≤ k.val := by omega
    let i₀ : Fin K := ⟨i.val - newBase, by omega⟩
    let k₀ : Fin K := ⟨k.val - newBase, by omega⟩
    have hFi := hF i₀
    have hFk := hF k₀
    change (f i₀).val = oldBase + (i.val - newBase) at hFi
    change (f k₀).val = oldBase + (k.val - newBase) at hFk
    have hOld : interacts (f i₀) (f k₀) := hEssential (f i₀) (f k₀)
      (Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr (by omega))) (by omega) (by omega)
    have hi : g i₀ = i := Fin.ext (by rw [hG i₀]; change newBase + (i.val - newBase) = i.val; omega)
    have hk : g k₀ = k := Fin.ext (by rw [hG k₀]; change newBase + (k.val - newBase) = k.val; omega)
    simpa only [hi, hk] using (hEdges i₀ k₀).mp hOld

include hOtherSigned hTables hOtherTables in
theorem rank_left_allowed_of_matching_window_and_stopping_cut
    [DecidableRel F]
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {B : FreeGroup (Fin m)} {otherCores : Fin M → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    (hOtherFamily : RankCertificationFamilyHypotheses m n r M B F otherLengths otherCores
        otherCoreRoots
      otherWords otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc
          otherSideRoots)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (f : Fin K → Fin N) (g : Fin K → Fin M) (oldBase newBase : ℕ)
    (hF : ∀ i, (f i).val = oldBase + i.val) (hG : ∀ i, (g i).val = newBase + i.val)
    (hRows : ∀ i : Fin K, 0 < i.val → i.val + 1 < K → ∀ l own q,
      otherCost (g i) l own q = cost (f i) l own q)
    (hEdges : ∀ i j : Fin K, interacts (f i) (f j) ↔ otherInteracts (g i) (g j))
    (j : Fin K) (hPrevious : 0 < j.val) (own : Bool)
    (hStop : ∀ (ha : (f j).rev.val + 1 < N) (t : ℕ) (gChoice : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
      (hScan : RankCertificationScanWordHypotheses m n r N (fun i => lengths i.rev)
        (fun T => (words (T.image Fin.rev))⁻¹)
        (fun T i => (FreeGroup.invRev (signedOcc (T.image Fin.rev) i.rev).2.2,
          FreeGroup.invRev (signedOcc (T.image Fin.rev) i.rev).2.1,
          FreeGroup.invRev (signedOcc (T.image Fin.rev) i.rev).1))
        (fun T i => (FreeGroup.mk (signedOcc (T.image Fin.rev) i.rev).2.1)⁻¹ *
          (signedRoots (T.image Fin.rev) i.rev)⁻¹ * FreeGroup.mk (signedOcc (T.image Fin.rev)
              i.rev).2.1)
        (f j).rev.val t ha own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) gChoice mask W),
      ((FreeGroup.invRev (signedOcc (mask.image Fin.rev)
          (⟨(f j).rev.val + t, hScan.end_bound⟩ : Fin N).rev).2.1).length : ℚ) /
        lengths (⟨(f j).rev.val + t, hScan.end_bound⟩ : Fin N).rev ≤
          ((n / 2 : ℕ) : ℚ) + 46 + (if sequence t then 31 else 0) →
        j.rev.val + t + 1 < K)
    (hAllowed : allowedLeft (f j) own) : otherAllowedLeft (g j) own := by
  classical
  let fInv : Fin K → Fin N := fun i => (f i.rev).rev
  let gInv : Fin K → Fin M := fun i => (g i.rev).rev
  let last : Fin K := ⟨K - 1, by have := j.isLt; omega⟩
  have hFLast := hF last
  have hGLast := hG last
  have hLastOldBound := (f last).isLt
  have hLastNewBound := (g last).isLt
  have hOldWindow : oldBase + K ≤ N := by
    change (f last).val = oldBase + (K - 1) at hFLast
    have := j.isLt
    omega
  have hNewWindow : newBase + K ≤ M := by
    change (g last).val = newBase + (K - 1) at hGLast
    have := j.isLt
    omega
  have hFInv (i : Fin K) : (fInv i).val = (N - (oldBase + K)) + i.val := by
    change N - ((f i.rev).val + 1) = N - (oldBase + K) + i.val
    rw [hF i.rev]
    change N - (oldBase + (K - (i.val + 1)) + 1) = N - (oldBase + K) + i.val
    have := i.isLt
    omega
  have hGInv (i : Fin K) : (gInv i).val = (M - (newBase + K)) + i.val := by
    change M - ((g i.rev).val + 1) = M - (newBase + K) + i.val
    rw [hG i.rev]
    change M - (newBase + (K - (i.val + 1)) + 1) = M - (newBase + K) + i.val
    have := i.isLt
    omega
  have hInv := rank_certification_signed_family_inv hm hn hbound hr hprev hOtherFamily hOtherSigned
  have hInvTables := rank_certification_measure_tables_inv hTables
  have hOtherInvTables := rank_certification_measure_tables_inv hOtherTables
  have hInvPolicy := rank_winner_certified_policy_inv sequence lengths words signedOcc signedRoots
    signedLeft signedRight interacts allowedLeft allowedRight hPolicy
  have hOtherInvPolicy := rank_winner_certified_policy_inv sequence otherLengths otherWords
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
    otherAllowedLeft otherAllowedRight hOtherPolicy
  dsimp only at hInv hInvPolicy hOtherInvPolicy
  have h := rank_right_allowed_of_matching_window_and_stopping_cut hInv hInvTables hOtherInvTables
    sequence (fun i k => interacts i.rev k.rev) (fun i k => otherInteracts i.rev k.rev)
    (fun i bit => allowedRight i.rev bit) (fun i bit => allowedLeft i.rev bit)
    (fun i bit => otherAllowedRight i.rev bit) (fun i bit => otherAllowedLeft i.rev bit)
    hInvPolicy hOtherInvPolicy fInv gInv (N - (oldBase + K)) (M - (newBase + K)) hFInv hGInv
    (by
      intro i hi0 hiNext l side q
      have h := hRows i.rev (by change 0 < K - (i.val + 1); omega)
        (by change K - (i.val + 1) + 1 < K; have := i.isLt; omega) q side l
      simpa only [fInv, gInv, Fin.rev_rev] using h)
    (fun i k => by simpa only [fInv, gInv, Fin.rev_rev] using hEdges i.rev k.rev)
    j.rev (by change K - (j.val + 1) + 1 < K; have := j.isLt; omega) own
    (by
      intro ha t gChoice mask W hScan hLow
      refine hStop (by simpa only [fInv, Fin.rev_rev] using ha) t gChoice mask W ?_ ?_
      · simpa only [fInv, Fin.rev_rev] using hScan
      · simpa only [fInv, Fin.rev_rev] using hLow)
    (by simpa only [fInv, Fin.rev_rev] using hAllowed)
  simpa only [gInv, Fin.rev_rev] using h

end WindowRows

section MatchedWindow

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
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
    (hData : RankWinnerComparisonDataHypotheses m n r N A lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
          minimum corners)


private theorem original_period_end_guards (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) (u : List (Fin m × Bool)) (Npow : ℕ)
    (hFraction : u <+: (List.replicate Npow b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ u.length) :
    (List.replicate 15 b.toWord).flatten <+: u ∧
    ∃ (c : FreeGroup (Fin m)) (copies : ℕ) (rest : List (Fin m × Bool)),
      c ^ n ∈ relators n r ∧ c.toWord.length = b.toWord.length ∧
      u = rest ++ (List.replicate copies c.toWord).flatten ∧
      (List.replicate 15 c.toWord).flatten <:+ u := by
  have hInitialGuard : (List.replicate 15 b.toWord).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix b.toWord (show 15 ≤ Npow + 15 by omega))
      (hFraction.trans (flatten_replicate_prefix b.toWord (show Npow ≤ Npow + 15 by omega)))
    simp only [PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨c, copies, rest, hc, hCPeriod, _hRest, hRestShort, hSuffixWord, _hPhase⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev b hb u Npow hFraction
  have hCopies : 15 ≤ copies := by
    have hlen := congrArg List.length hSuffixWord
    simp only [List.length_append, PowerRemainder.length_flatten_replicate, hCPeriod] at hlen
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right b.toWord.length (show copies ≤ 14 by omega)
    rw [hCPeriod] at hRestShort
    omega
  have hTerminalGuard : (List.replicate 15 c.toWord).flatten <:+ u := by
    have hPowerSplit : (List.replicate copies c.toWord).flatten =
        (List.replicate (copies - 15) c.toWord).flatten ++ (List.replicate 15 c.toWord).flatten
            := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hCopies]
    refine ⟨rest ++ (List.replicate (copies - 15) c.toWord).flatten, ?_⟩
    rw [hSuffixWord, hPowerSplit]
    simp only [List.append_assoc]
  exact ⟨hInitialGuard, c, copies, rest, hc, hCPeriod, hSuffixWord, hTerminalGuard⟩

private theorem prefix_guard_in_core {α : Type*} {u root lc core rc : List α}
    (hguard : (List.replicate 15 root).flatten <+: u) (hBody : u = lc ++ core ++ rc)
    (hCore : 16 * root.length ≤ core.length) : (List.replicate 15 root).flatten <+: lc ++ core := by
  exact List.prefix_of_prefix_length_le hguard ⟨rc, hBody.symm⟩ (by
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    omega)

private theorem suffix_guard_in_core {α : Type*} {u root lc core rc : List α}
    (hguard : (List.replicate 15 root).flatten <:+ u) (hBody : u = lc ++ core ++ rc)
    (hCore : 16 * root.length ≤ core.length) : (List.replicate 15 root).flatten <:+ core ++ rc := by
  exact List.suffix_of_suffix_length_le hguard
    ⟨lc, by simpa only [List.append_assoc] using hBody.symm⟩
    (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {M : ℕ} {B : FreeGroup (Fin m)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc otherSideOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots otherSideRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List
        (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ} {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool} {otherCorners : Fin M → Bool → Finset (Fin M)}
    (hOtherData : RankWinnerComparisonDataHypotheses m n r M B otherLengths otherCores
        otherCoreRoots otherWords
      otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
          otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
          otherAllowedLeft otherAllowedRight otherMinimum otherCorners)
    (common oldHead oldTail newHead newTail : List (Fin m × Bool))
    (hA : A.toWord = oldHead ++ common ++ oldTail)
    (hB : B.toWord = newHead ++ common ++ newTail)
    (leftLabel j rightLabel : Fin N)
    (hLeftMargin : leftLabel.val + 1 < j.val)
    (hRightMargin : j.val + 1 < rightLabel.val)

include hData hm hn hbound hr hprev hOtherData hA hB hLeftMargin hRightMargin in
private theorem exists_rank_actual_matched_window_cube.matched_cube_of_separated_guards
    (hOrder : leftLabel < rightLabel) (otherLeft : Fin M) (PL : List (Fin m × Bool))
    (QL : List (Fin m × Bool))
    (hCommonL : common = PL ++ (familyOcc ∅ leftLabel).2.1 ++ QL)
    (hLeftCut : (familyOcc ∅ leftLabel).1 = oldHead ++ PL)
    (hOtherLeft : otherOcc ∅ otherLeft = (newHead ++ PL, (familyOcc ∅ leftLabel).2.1, QL ++
      newTail))
    (_ : (familyOcc ∅ leftLabel).1.length + newHead.length = (otherOcc ∅ otherLeft).1.length +
      oldHead.length)
    (otherRight : Fin M) (PR : List (Fin m × Bool)) (QR : List (Fin m × Bool))
    (_ : (↑otherRight : ℕ) + (↑leftLabel : ℕ) = (↑rightLabel : ℕ) + (↑otherLeft : ℕ))
    (hRightTail : (familyOcc ∅ rightLabel).2.2 = QR ++ oldTail)
    (hOtherRight : otherOcc ∅ otherRight = (newHead ++ PR, (familyOcc ∅ rightLabel).2.1, QR ++
      newTail))
    (hOtherOrder : otherLeft < otherRight) :
    let K : ℕ := (↑rightLabel : ℕ) - (↑leftLabel : ℕ) - 1
    let oldBase : ℕ := (↑leftLabel : ℕ) + 1
    let newBase : ℕ := (↑otherLeft : ℕ) + 1
    let f : Fin K → Fin N := fun i => ⟨oldBase + (↑i : ℕ), (by omega)⟩
    let g : Fin K → Fin M := fun i => ⟨newBase + (↑i : ℕ), (by omega)⟩
    ∀ (_ : ∀ (i : Fin K), (↑(f i) : ℕ) = oldBase + (↑i : ℕ)),
    ∀ (_ : ∀ (i : Fin K), (↑(g i) : ℕ) = newBase + (↑i : ℕ)),
    ∀ (_ : StrictMono f),
    ∀ (_ : StrictMono g),
    ∀ (_ : ∀ (i : Fin K), leftLabel < f i ∧ f i < rightLabel),
    ∀ (_ : ∀ (i : Fin K), otherLeft < g i ∧ g i < otherRight),
    ∀ (_ : ∀ (i : Fin K),
      ∃ P Q,
        common = P ++ (familyOcc ∅ (f i)).2.1 ++ Q ∧
          (familyOcc ∅ (f i)).1 = oldHead ++ P ∧
            (familyOcc ∅ (f i)).2.2 = Q ++ oldTail ∧
              otherOcc ∅ (g i) = (newHead ++ P, (familyOcc ∅ (f i)).2.1, Q ++ newTail) ∧
                otherRoots ∅ (g i) = familyRoots ∅ (f i)),
    let b : FreeGroup (Fin m) := familyRoots ∅ leftLabel
    ∀ (_ : familyRoots ∅ leftLabel ^ n ∈ relators n r),
    ∀ (c : FreeGroup (Fin m)),
    ∀ (_ : ℕ),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : c ^ n ∈ relators n r),
    ∀ (_ : ∀ (i : Fin N), signedOcc ∅ i = familyOcc ∅ i ∧ signedRoots ∅ i = familyRoots ∅ i),
    ∀ (_ : ∀ (i : Fin M), otherSignedOcc ∅ i = otherOcc ∅ i ∧ otherSignedRoots ∅ i =
      otherRoots ∅ i),
    ∀ (_ : (List.replicate 15 b.toWord).flatten <+: signedLeft ∅ leftLabel ++ sideCores
      leftLabel false),
    ∀ (_ : (List.replicate 15 c.toWord).flatten <:+ sideCores rightLabel false ++ signedRight
      ∅ rightLabel),
    ∀ (_ : (List.replicate 15 b.toWord).flatten <+: otherSignedLeft ∅ otherLeft ++
      otherSideCores otherLeft false),
    ∀ (_ : (List.replicate 15 c.toWord).flatten <:+ otherSideCores otherRight false ++
      otherSignedRight ∅ otherRight),
    ∀ (_ : ¬((↑leftLabel : ℕ) + 1 = (↑rightLabel : ℕ) ∨ (↑rightLabel : ℕ) + 1 = (↑leftLabel :
      ℕ))),
    ∀ (_ : ¬((↑otherLeft : ℕ) + 1 = (↑otherRight : ℕ) ∨ (↑otherRight : ℕ) + 1 = (↑otherLeft :
      ℕ))),
    ∃ (K oldBase newBase : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (jK : Fin K),
      (∀ i, (f i).val = oldBase + i.val) ∧ (∀ i, (g i).val = newBase + i.val) ∧
      oldBase = leftLabel.val + 1 ∧ oldBase + K = rightLabel.val ∧
      StrictMono f ∧ StrictMono g ∧ f jK = j ∧ 0 < jK.val ∧ jK.val + 1 < K ∧
      (∀ i, ∃ P Q : List (Fin m × Bool),
        common = P ++ (familyOcc ∅ (f i)).2.1 ++ Q ∧
        (familyOcc ∅ (f i)).1 = oldHead ++ P ∧ (familyOcc ∅ (f i)).2.2 = Q ++ oldTail ∧
        otherOcc ∅ (g i) = (newHead ++ P, (familyOcc ∅ (f i)).2.1, Q ++ newTail) ∧
        otherRoots ∅ (g i) = familyRoots ∅ (f i)) ∧
      ∃ (b c : FreeGroup (Fin m)) (H H' R R' : List (Fin m × Bool)),
        b = familyRoots ∅ leftLabel ∧ b ^ n ∈ relators n r ∧ c ^ n ∈ relators n r ∧
        ∀ T : Finset (Fin K), ∃ middle : List (Fin m × Bool),
          (words (T.image f)).toWord = H ++ (List.replicate 15 b.toWord).flatten ++
            middle ++ (List.replicate 15 c.toWord).flatten ++ R ∧
          (otherWords (T.image g)).toWord = H' ++ (List.replicate 15 b.toWord).flatten ++
            middle ++ (List.replicate 15 c.toWord).flatten ++ R' ∧
          (∀ i, ∃ P : List (Fin m × Bool),
            (signedOcc (T.image f) (f i)).1 = H ++ P ∧
            (otherSignedOcc (T.image g) (g i)).1 = H' ++ P ∧
            (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
            signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i)) ∧
          (∀ i, H.length < (signedOcc (T.image f) (f i)).1.length ∧
            (signedOcc (T.image f) (f i)).1.length + (signedOcc (T.image f) (f i)).2.1.length <
              H.length + ((List.replicate 15 b.toWord).flatten ++ middle ++
                (List.replicate 15 c.toWord).flatten).length) ∧
          (∀ i, H'.length < (otherSignedOcc (T.image g) (g i)).1.length ∧
            (otherSignedOcc (T.image g) (g i)).1.length + (otherSignedOcc (T.image g)
                (g i)).2.1.length <
              H'.length + ((List.replicate 15 b.toWord).flatten ++ middle ++
                (List.replicate 15 c.toWord).flatten).length) := by
  classical
  intro K oldBase newBase f g hF hG hf hg hBetween hOtherBetween hMatch b hb c copies rest hc
    hOldEmpty hNewEmpty hLeftGuard hRightGuard hOtherLeftGuard hOtherRightGuard hNonedge
    hOtherNonedge
  let u : List (Fin m × Bool) := (familyOcc ∅ leftLabel).2.1
  have hSeparated : IsRankIsolatedToRight n r (words ∅) (signedOcc ∅ leftLabel) (signedOcc ∅
      rightLabel) := by
    simpa only [(hOldEmpty leftLabel).1, (hOldEmpty rightLabel).1] using
      (hData.family.stage ∅).separated leftLabel (by simp) rightLabel (by simp) hOrder hNonedge
  obtain ⟨baseMiddle, hBase⟩ := rank_exists_guarded_middle_at_separated_sentinels hData.signed
    (by omega) leftLabel rightLabel _ _ hLeftGuard hRightGuard ∅
    (by intro i hi; simp at hi) hSeparated
  have hCommonWord : common = PL ++ (List.replicate 15 b.toWord).flatten ++ baseMiddle ++
      (List.replicate 15 c.toWord).flatten ++ QR := by
    apply List.append_cancel_right (bs := oldTail)
    apply List.append_cancel_left (as := oldHead)
    simpa only [hData.family.source, hA, (hOldEmpty leftLabel).1, (hOldEmpty rightLabel).1,
      hLeftCut, hRightTail, List.append_assoc] using hBase
  have hOtherBase : (otherWords ∅).toWord = (otherSignedOcc ∅ otherLeft).1 ++
      (List.replicate 15 b.toWord).flatten ++ baseMiddle ++
      (List.replicate 15 c.toWord).flatten ++ (otherSignedOcc ∅ otherRight).2.2 := by
    simp only [hOtherData.family.source, hB, hCommonWord, (hNewEmpty otherLeft).1,
      (hNewEmpty otherRight).1, hOtherLeft, hOtherRight, List.append_assoc]
  have hInitial (i : Fin K) : ∃ U : List (Fin m × Bool),
      (signedOcc ∅ (f i)).1 = (signedOcc ∅ leftLabel).1 ++ U ∧
      (otherSignedOcc ∅ (g i)).1 = (otherSignedOcc ∅ otherLeft).1 ++ U ∧
      (signedOcc ∅ (f i)).2.1 = (otherSignedOcc ∅ (g i)).2.1 ∧
      signedRoots ∅ (f i) = otherSignedRoots ∅ (g i) := by
    obtain ⟨P, Q, hCommon, hL, _hR, hOcc, hRoot⟩ := hMatch i
    have hLow := hData.family.ordered (hBetween i).1
    change (familyOcc ∅ leftLabel).1.length < (familyOcc ∅ (f i)).1.length at hLow
    have hLeftLength := congrArg List.length hLeftCut
    have hLLength := congrArg List.length hL
    simp only [List.length_append] at hLeftLength hLLength
    obtain ⟨U, hU⟩ := List.prefix_of_prefix_length_le
      (show PL <+: common from ⟨u ++ QL, by simpa only [u, List.append_assoc] using
          hCommonL.symm⟩)
      (show P <+: common from ⟨(familyOcc ∅ (f i)).2.1 ++ Q, by simpa only [List.append_assoc]
          using hCommon.symm⟩) (by omega)
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · simp only [(hOldEmpty (f i)).1, (hOldEmpty leftLabel).1, hL, hLeftCut, ← hU,
        List.append_assoc]
    · simp only [(hNewEmpty (g i)).1, (hNewEmpty otherLeft).1, hOcc, hOtherLeft, ← hU,
        List.append_assoc]
    · simp only [(hOldEmpty (f i)).1, (hNewEmpty (g i)).1, hOcc]
    · simpa only [(hOldEmpty (f i)).2, (hNewEmpty (g i)).2] using hRoot.symm
  have hCube := rank_signed_window_cubes_eq_of_family_sentinels hData.signed hOtherData.signed
    (by intro T i hi; exact (hData.family.stage T).upper_le_n_sub_fortysix (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, hi⟩))
    hm hn hbound hr hprev hData.family hOtherData.family f g hf hg
    leftLabel rightLabel otherLeft otherRight hOrder hOtherOrder hNonedge hOtherNonedge
    hBetween hOtherBetween b c
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1
    (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1
    (relator_not_mem_earlier_of_definition n r (by omega) hr (b ^ n) hb)
    (relator_not_mem_earlier_of_definition n r (by omega) hr (c ^ n) hc)
    hLeftGuard hRightGuard hOtherLeftGuard hOtherRightGuard baseMiddle hBase hOtherBase hInitial
  let jK : Fin K := ⟨j.val - oldBase, by dsimp only [K, oldBase]; omega⟩
  have hjF : f jK = j := Fin.ext (by
    rw [hF jK]
    change oldBase + (j.val - oldBase) = j.val
    dsimp only [oldBase]
    omega)
  have hjPrev : 0 < jK.val := by change 0 < j.val - oldBase; dsimp only [oldBase]; omega
  have hjNext : jK.val + 1 < K := by
    change j.val - oldBase + 1 < K
    dsimp only [oldBase, K]
    omega
  refine ⟨K, oldBase, newBase, f, g, jK, hF, hG, rfl, ?_, hf, hg, hjF, hjPrev, hjNext, hMatch,
    b, c, (signedOcc ∅ leftLabel).1, (otherSignedOcc ∅ otherLeft).1,
    (signedOcc ∅ rightLabel).2.2, (otherSignedOcc ∅ otherRight).2.2, rfl, hb, hc, ?_⟩
  · dsimp only [oldBase, K]
    change leftLabel.val < rightLabel.val at hOrder
    omega
  · intro T
    obtain ⟨middle, hWord, hOtherWord, hMarks⟩ := hCube T
    refine ⟨middle, hWord, hOtherWord, hMarks, ?_, ?_⟩
    · intro i
      exact rank_signed_mark_inside_sentinel_window hData.signed leftLabel rightLabel (f i)
          (T.image f)
        (by intro k hk; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hk; exact hBetween q)
        (hBetween i).1 (hBetween i).2 _ (by simpa only [List.append_assoc] using hWord)
    · intro i
      exact rank_signed_mark_inside_sentinel_window hOtherData.signed otherLeft otherRight (g i)
          (T.image g)
        (by intro k hk; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hk; exact hOtherBetween q)
        (hOtherBetween i).1 (hOtherBetween i).2 _ (by simpa only [List.append_assoc] using
            hOtherWord)

end

include hData in
theorem exists_rank_actual_matched_window_cube
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {M : ℕ} {B : FreeGroup (Fin m)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc otherSideOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots otherSideRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List
        (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ} {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool} {otherCorners : Fin M → Bool → Finset (Fin M)}
    (hOtherData : RankWinnerComparisonDataHypotheses m n r M B otherLengths otherCores
        otherCoreRoots otherWords
      otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
          otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
          otherAllowedLeft otherAllowedRight otherMinimum otherCorners)
    (common oldHead oldTail newHead newTail : List (Fin m × Bool))
    (hA : A.toWord = oldHead ++ common ++ oldTail)
    (hB : B.toWord = newHead ++ common ++ newTail)
    (leftLabel j rightLabel : Fin N)
    (hLeftMargin : leftLabel.val + 1 < j.val)
    (hRightMargin : j.val + 1 < rightLabel.val)
    (hWindowLeft : oldHead.length < (familyOcc ∅ leftLabel).1.length)
    (hWindowRight : (familyOcc ∅ rightLabel).1.length + (familyOcc ∅ rightLabel).2.1.length <
      oldHead.length + common.length)
    (hSameBody : (familyOcc ∅ rightLabel).2.1 = (familyOcc ∅ leftLabel).2.1)
    (hSameRoot : familyRoots ∅ rightLabel = familyRoots ∅ leftLabel) :
    ∃ (K oldBase newBase : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (jK : Fin K),
      (∀ i, (f i).val = oldBase + i.val) ∧ (∀ i, (g i).val = newBase + i.val) ∧
      oldBase = leftLabel.val + 1 ∧ oldBase + K = rightLabel.val ∧
      StrictMono f ∧ StrictMono g ∧ f jK = j ∧ 0 < jK.val ∧ jK.val + 1 < K ∧
      (∀ i, ∃ P Q : List (Fin m × Bool),
        common = P ++ (familyOcc ∅ (f i)).2.1 ++ Q ∧
        (familyOcc ∅ (f i)).1 = oldHead ++ P ∧ (familyOcc ∅ (f i)).2.2 = Q ++ oldTail ∧
        otherOcc ∅ (g i) = (newHead ++ P, (familyOcc ∅ (f i)).2.1, Q ++ newTail) ∧
        otherRoots ∅ (g i) = familyRoots ∅ (f i)) ∧
      ∃ (b c : FreeGroup (Fin m)) (H H' R R' : List (Fin m × Bool)),
        b = familyRoots ∅ leftLabel ∧ b ^ n ∈ relators n r ∧ c ^ n ∈ relators n r ∧
        ∀ T : Finset (Fin K), ∃ middle : List (Fin m × Bool),
          (words (T.image f)).toWord = H ++ (List.replicate 15 b.toWord).flatten ++
            middle ++ (List.replicate 15 c.toWord).flatten ++ R ∧
          (otherWords (T.image g)).toWord = H' ++ (List.replicate 15 b.toWord).flatten ++
            middle ++ (List.replicate 15 c.toWord).flatten ++ R' ∧
          (∀ i, ∃ P : List (Fin m × Bool),
            (signedOcc (T.image f) (f i)).1 = H ++ P ∧
            (otherSignedOcc (T.image g) (g i)).1 = H' ++ P ∧
            (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
            signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i)) ∧
          (∀ i, H.length < (signedOcc (T.image f) (f i)).1.length ∧
            (signedOcc (T.image f) (f i)).1.length + (signedOcc (T.image f) (f i)).2.1.length <
              H.length + ((List.replicate 15 b.toWord).flatten ++ middle ++
                (List.replicate 15 c.toWord).flatten).length) ∧
          (∀ i, H'.length < (otherSignedOcc (T.image g) (g i)).1.length ∧
            (otherSignedOcc (T.image g) (g i)).1.length + (otherSignedOcc (T.image g)
                (g i)).2.1.length <
              H'.length + ((List.replicate 15 b.toWord).flatten ++ middle ++
                (List.replicate 15 c.toWord).flatten).length) := by
  classical
  have hOrder : leftLabel < rightLabel := by change leftLabel.val < rightLabel.val; omega
  have hLeftInside : (familyOcc ∅ leftLabel).1.length + (familyOcc ∅ leftLabel).2.1.length <
      oldHead.length + common.length := by
    have hEnd := (hData.original_mark leftLabel).1.end_lt_of_start_lt A _ _ _ _ _ _
      (hData.original_mark rightLabel).1 (hData.family.ordered hOrder)
    omega
  obtain ⟨otherLeft, PL, QL, hCommonL, hLeftCut, hLeftTail, hOtherLeft, hOtherLeftRoot,
      _hOtherLeftLength⟩ :=
    rank_original_label_in_common_middle hData.family hOtherData.family hm hn hbound hprev
      common oldHead oldTail newHead newTail hA hB leftLabel hWindowLeft hLeftInside
  have hOtherLeftInside : newHead.length < (otherOcc ∅ otherLeft).1.length := by
    have hlen := congrArg List.length hLeftCut
    simp only [hOtherLeft, List.length_append] at hlen ⊢
    omega
  have hAnchorPosition : (familyOcc ∅ leftLabel).1.length + newHead.length =
      (otherOcc ∅ otherLeft).1.length + oldHead.length := by
    simp only [hLeftCut, hOtherLeft, List.length_append]
    omega
  obtain ⟨otherRight, PR, QR, hGap, hCommonR, hRightCut, hRightTail,
    hOtherRight, hOtherRightRoot, _hOtherRightLength⟩ :=
    rank_original_label_value_in_common_middle hData.family hOtherData.family hm hn hbound hprev
      common oldHead oldTail newHead newTail hA hB leftLabel otherLeft
      hWindowLeft hOtherLeftInside hAnchorPosition rightLabel hOrder.le hWindowRight
  have hOtherOrder : otherLeft < otherRight := by
    change otherLeft.val < otherRight.val
    change leftLabel.val < rightLabel.val at hOrder
    omega
  let K := rightLabel.val - leftLabel.val - 1
  let oldBase := leftLabel.val + 1
  let newBase := otherLeft.val + 1
  let f : Fin K → Fin N := fun i => ⟨oldBase + i.val, by
    dsimp only [K, oldBase] at i ⊢
    have := i.isLt
    have := rightLabel.isLt
    omega⟩
  let g : Fin K → Fin M := fun i => ⟨newBase + i.val, by
    dsimp only [K, newBase] at i ⊢
    have := i.isLt
    have := otherRight.isLt
    omega⟩
  have hF (i : Fin K) : (f i).val = oldBase + i.val := rfl
  have hG (i : Fin K) : (g i).val = newBase + i.val := rfl
  have hf : StrictMono f := by
    intro i k hik
    change oldBase + i.val < oldBase + k.val
    exact Nat.add_lt_add_left hik oldBase
  have hg : StrictMono g := by
    intro i k hik
    change newBase + i.val < newBase + k.val
    exact Nat.add_lt_add_left hik newBase
  have hBetween (i : Fin K) : leftLabel < f i ∧ f i < rightLabel := by
    have hi := i.isLt
    change leftLabel.val < oldBase + i.val ∧ oldBase + i.val < rightLabel.val
    dsimp only [K, oldBase] at hi ⊢
    omega
  have hOtherBetween (i : Fin K) : otherLeft < g i ∧ g i < otherRight := by
    have hi := i.isLt
    change otherLeft.val < newBase + i.val ∧ newBase + i.val < otherRight.val
    dsimp only [K, newBase] at hi ⊢
    omega
  have hMatch (i : Fin K) : ∃ P Q : List (Fin m × Bool),
      common = P ++ (familyOcc ∅ (f i)).2.1 ++ Q ∧
      (familyOcc ∅ (f i)).1 = oldHead ++ P ∧ (familyOcc ∅ (f i)).2.2 = Q ++ oldTail ∧
      otherOcc ∅ (g i) = (newHead ++ P, (familyOcc ∅ (f i)).2.1, Q ++ newTail) ∧
      otherRoots ∅ (g i) = familyRoots ∅ (f i) := by
    have hi := hBetween i
    have hInside : (familyOcc ∅ (f i)).1.length + (familyOcc ∅ (f i)).2.1.length <
        oldHead.length + common.length :=
      ((hData.original_mark (f i)).1.end_lt_of_start_lt A _ _ _ _ _ _
        (hData.original_mark rightLabel).1 (hData.family.ordered hi.2)).trans hWindowRight
    obtain ⟨i', P, Q, hIndex, hCommon, hL, hR, hOcc, hRoot, _hLength⟩ :=
      rank_original_label_value_in_common_middle hData.family hOtherData.family hm hn hbound hprev
        common oldHead oldTail newHead newTail hA hB leftLabel otherLeft hWindowLeft
            hOtherLeftInside
        hAnchorPosition (f i) hi.1.le hInside
    have hi' : i' = g i := Fin.ext (by
      have hval := hF i
      have hval' := hG i
      dsimp only [oldBase, newBase] at hval hval'
      omega)
    exact ⟨P, Q, hCommon, hL, hR, by simpa only [hi'] using hOcc, by simpa only [hi'] using hRoot⟩
  let b := familyRoots ∅ leftLabel
  let u := (familyOcc ∅ leftLabel).2.1
  obtain ⟨_hMax, hb, hPeriod, ⟨Npow, hFraction⟩, hLong, _hMeasure⟩ := hData.original_mark leftLabel
  obtain ⟨hInitialGuard, c, copies, rest, hc, hCPeriod, _, hTerminalGuard⟩ :=
    original_period_end_guards m n hm hn hbound r hr hprev b hb u Npow hFraction hLong
  have hOldEmpty (i : Fin N) := (hData.signed.side ∅ i).unprocessed (by simp)
  have hNewEmpty (i : Fin M) := (hOtherData.signed.side ∅ i).unprocessed (by simp)
  have hOldLongL : 16 * b.toWord.length ≤ (sideCores leftLabel false).length := by
    simpa only [← hPeriod] using hData.signed.core_long leftLabel false
  have hOldLongR : 16 * b.toWord.length ≤ (sideCores rightLabel false).length := by
    have hp := (hData.original_mark rightLabel).2.2.1
    simpa only [← hp, hSameRoot] using hData.signed.core_long rightLabel false
  have hNewLongL : 16 * b.toWord.length ≤ (otherSideCores otherLeft false).length := by
    have hp := (hOtherData.original_mark otherLeft).2.2.1
    simpa only [← hp, hOtherLeftRoot] using hOtherData.signed.core_long otherLeft false
  have hNewLongR : 16 * b.toWord.length ≤ (otherSideCores otherRight false).length := by
    have hp := (hOtherData.original_mark otherRight).2.2.1
    simpa only [← hp, hOtherRightRoot, hSameRoot] using hOtherData.signed.core_long otherRight false
  have hLeftGuard := prefix_guard_in_core hInitialGuard (lc := signedLeft ∅ leftLabel)
      (rc := signedRight ∅ leftLabel)
    (by simpa only [(hOldEmpty leftLabel).1, Finset.notMem_empty, ite_false] using
        hData.signed.core_decomposition ∅ leftLabel) hOldLongL
  have hRightGuard := suffix_guard_in_core hTerminalGuard (lc := signedLeft ∅ rightLabel)
      (rc := signedRight ∅ rightLabel)
    (by simpa only [(hOldEmpty rightLabel).1, hSameBody, Finset.notMem_empty, ite_false] using
        hData.signed.core_decomposition ∅ rightLabel) (by simpa only [hCPeriod] using hOldLongR)
  have hOtherLeftGuard := prefix_guard_in_core hInitialGuard
      (lc := otherSignedLeft ∅ otherLeft) (rc := otherSignedRight ∅ otherLeft)
    (by simpa only [(hNewEmpty otherLeft).1, hOtherLeft, Finset.notMem_empty, ite_false] using
        hOtherData.signed.core_decomposition ∅ otherLeft) hNewLongL
  have hOtherRightGuard := suffix_guard_in_core hTerminalGuard
      (lc := otherSignedLeft ∅ otherRight) (rc := otherSignedRight ∅ otherRight)
    (by simpa only [(hNewEmpty otherRight).1, hOtherRight, hSameBody, Finset.notMem_empty,
        ite_false] using hOtherData.signed.core_decomposition ∅ otherRight)
    (by simpa only [hCPeriod] using hNewLongR)
  have hNonedge : ¬(leftLabel.val + 1 = rightLabel.val ∨ rightLabel.val + 1 = leftLabel.val) := by
      omega
  have hOtherNonedge : ¬(otherLeft.val + 1 = otherRight.val ∨ otherRight.val + 1 =
      otherLeft.val) := by omega
  exact exists_rank_actual_matched_window_cube.matched_cube_of_separated_guards
    hData hm hn hbound hr hprev hOtherData common oldHead oldTail newHead newTail hA hB
    leftLabel j rightLabel hLeftMargin hRightMargin hOrder otherLeft PL QL hCommonL hLeftCut
    hOtherLeft
    hAnchorPosition otherRight PR QR hGap hRightTail hOtherRight hOtherOrder hF hG hf hg
    hBetween hOtherBetween hMatch hb c copies rest hc hOldEmpty hNewEmpty hLeftGuard
    hRightGuard hOtherLeftGuard hOtherRightGuard hNonedge hOtherNonedge

end MatchedWindow

end BurnsideX.Proof

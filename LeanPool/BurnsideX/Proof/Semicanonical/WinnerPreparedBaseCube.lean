/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCentralFaceExtension
public import LeanPool.BurnsideX.Proof.Semicanonical.RebasedWinnerSideBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.ProcessedMeasureRows

/-! # Actual rebased corners for bounded prepared products and prefixes

The eligible maps and both missing-label rows are constructed from the
actual complete families. The base may contain several processed labels.
All those labels must be eligible, which the prepared input bound proves.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

private theorem prepared_isolated_complement_gt_of_cap
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 491 ≤ n) (j : Fin N) (cap reserve : ℚ)
    (hOriginal : cost j false false false ≤ (n : ℚ) / 2 + cap)
    (hBudget : cap + (reserve + 30) ≤ 245) :
    reserve < cost j false true false := by
  have hnum : (245 : ℚ) * 2 ≤ n := by
    have hnat : 245 * 2 ≤ n := (Nat.le_add_right 490 1).trans hn
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hnat
  have hhalf : (245 : ℚ) ≤ (n : ℚ) / 2 := (le_div_iff₀ zero_lt_two).mpr hnum
  have hcap : cost j false false false + reserve ≤ (n : ℚ) - 30 := by
    apply (le_sub_iff_add_le).mpr
    calc
      _ ≤ (((n : ℚ) / 2 + cap) + reserve) + 30 :=
        add_le_add (add_le_add hOriginal le_rfl) le_rfl
      _ = (n : ℚ) / 2 + (cap + (reserve + 30)) := by rw [add_assoc, add_assoc]
      _ ≤ (n : ℚ) / 2 + (n : ℚ) / 2 := add_le_add le_rfl (hBudget.trans hhalf)
      _ = _ := add_halves _
  exact lt_of_add_lt_add_left (hcap.trans_lt (hTables.complement_budget j false false).1)

/-- At the unchanged neighbours the complementary side has more than
123 periods throughout the prepared product source band `n / 2 + 92`. -/
theorem prepared_isolated_complement_gt
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 491 ≤ n) (j : Fin N) (hOriginal : cost j false false false ≤ (n : ℚ) / 2 + 92) :
    123 < cost j false true false := by
  have hBudget : (92 : ℚ) + (123 + 30) = 245 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℚ))
      (show 92 + (123 + 30) = 245 from rfl)
  exact prepared_isolated_complement_gt_of_cap hTables hn j 92 123 hOriginal hBudget.le

/-- The actual processed face has enough of its signed period for the
47-period body and gap transport, at every corner of a prepared product. -/
theorem prepared_processed_length_gt_fortyseven
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 491 ≤ n) (j : Fin N) (hOriginal : cost j false false false ≤ (n : ℚ) / 2 + 92)
    (T : Finset (Fin N)) (hj : j ∈ T) : 47 * lengths j < (signedOcc T j).2.1.length := by
  obtain ⟨l, q, hrow⟩ := hTables.exists_row_at_corner T j
  simp only [hj, ite_true] at hrow
  have hIsolated := prepared_isolated_complement_gt hTables hn j hOriginal
  have hChange := (hTables.diameter j true false false l q).1
  have hBudget : (47 : ℚ) + 62 ≤ 123 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr (show 47 + 62 ≤ 123 from Nat.le_add_right 109 14)
  have hLow := lt_of_add_lt_add_right (hBudget.trans_lt (hIsolated.trans hChange))
  rw [← hrow] at hLow
  have hLength := (lt_div_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j))).mp hLow
  apply (Nat.cast_lt (α := ℚ)).mp
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hLength

/-- The least processed label has no processed predecessor. Its complementary
measure can therefore lose at most one neighbour displacement at this mask. -/
theorem prepared_first_processed_length_gt_seventyeight
    {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 491 ≤ n) (j : Fin N) (hOriginal : cost j false false false ≤ (n : ℚ) / 2 + 92)
    (T : Finset (Fin N)) (hj : j ∈ T) (hFirst : ∀ k ∈ T, j ≤ k) :
    78 * lengths j < (signedOcc T j).2.1.length := by
  classical
  have hsub : T.erase j ⊆ Finset.univ.erase j := Finset.erase_subset_erase j (Finset.subset_univ T)
  have hleft (i : Fin N) (hi : i ⋖ j) : i ∈ T.erase j ↔ false = true := by
    simp only [Bool.false_eq_true, iff_false]
    exact fun h => (not_le_of_gt hi.lt) (hFirst i (Finset.mem_of_mem_erase h))
  have hzero (i : Fin N) : i ∈ (∅ : Finset (Fin N)) ↔ false = true := by
    simp only [Finset.notMem_empty, Bool.false_eq_true]
  have hsingle := hTables.represents j true ∅ false false (Finset.empty_subset _)
    (fun i _ => hzero i) (fun i _ => hzero i)
  simp only [ite_true, Finset.insert_empty] at hsingle
  have hisolated := prepared_isolated_complement_gt hTables hn j hOriginal
  have hactual : (78 : ℚ) < ((signedOcc T j).2.1.length : ℚ) / lengths j := by
    by_cases hhas : ∃ k ∈ T, j ⋖ k
    · obtain ⟨k, hk, hjk⟩ := hhas
      have hright (i : Fin N) (hi : j ⋖ i) : i ∈ T.erase j ↔ true = true := by
        exact iff_of_true (Finset.mem_erase.mpr ⟨hi.ne.symm, hjk.unique_right hi ▸ hk⟩) rfl
      have hT := hTables.represents j true (T.erase j) false true hsub hleft hright
      simp only [ite_true, Finset.insert_erase hj] at hT
      have hlocal := hTables.represents j true {k} false true
        (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hjk.ne.symm, Finset.mem_univ k⟩))
        (fun i hi => by simp only [Finset.mem_singleton, Bool.false_eq_true, iff_false]; exact
            (hi.lt.trans hjk.lt).ne)
        (fun i hi => by simp only [Finset.mem_singleton, iff_true]; exact hi.unique_right hjk)
      simp only [ite_true] at hlocal
      have hmove := (rank_certification_signed_toggle_measure_bounds hSigned hTables
          {j} k j hjk.ne.symm).1
      have hnot : k ∉ ({j} : Finset (Fin N)) := fun h => hjk.ne.symm (Finset.mem_singleton.mp h)
      simp only [hnot, ite_false, Finset.pair_comm k j, hsingle, hlocal] at hmove
      have hn109 : (78 : ℚ) + 31 ≤ 123 := by
        have hnat : 78 + 31 ≤ 123 := Nat.le_add_right 109 14
        simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hnat
      rw [hT]
      exact lt_of_add_lt_add_right (hn109.trans_lt (hisolated.trans hmove))
    · have hright (i : Fin N) (hi : j ⋖ i) : i ∈ T.erase j ↔ false = true := by
        simp only [Bool.false_eq_true, iff_false]
        exact fun h => hhas ⟨i, Finset.mem_of_mem_erase h, hi⟩
      have hT := hTables.represents j true (T.erase j) false false hsub hleft hright
      simp only [ite_true, Finset.insert_erase hj] at hT
      rw [hT]
      exact ((Nat.cast_le (α := ℚ)).mpr (Nat.le_add_right 78 45)).trans_lt hisolated
  have hmul := (lt_div_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j))).mp hactual
  apply (Nat.cast_lt (α := ℚ)).mp
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmul

/-- The literal prefix source has one free cap, yielding the band
`n / 2 + 61` and an eligible complementary side at every corner. -/
theorem rank_processed_sides_eligible_of_prefix_baseline
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 491 ≤ n)
    (hOriginal : ∀ j, cost j false false false ≤ (n : ℚ) / 2 + 61)
    (base : Finset (Fin N)) : ∀ j ∈ base,
      78 * lengths j ≤ (signedOcc base j).2.1.length := by
  intro j hj
  obtain ⟨l, q, hrow⟩ := hTables.exists_row_at_corner base j
  simp only [hj, ite_true] at hrow
  have hCapBudget : (61 : ℚ) + (154 + 30) = 245 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℚ))
      (show 61 + (154 + 30) = 245 from rfl)
  have hIsolated := prepared_isolated_complement_gt_of_cap hTables hn j 61 154
    (hOriginal j) hCapBudget.le
  have hChange := (hTables.diameter j true false false l q).1
  have hBudget : (78 : ℚ) + 62 ≤ 154 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr (show 78 + 62 ≤ 154 from Nat.le_add_right 140 14)
  have hLow := lt_of_add_lt_add_right (hBudget.trans_lt (hIsolated.trans hChange))
  rw [← hrow] at hLow
  have hLength := (lt_div_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j))).mp hLow
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hLength.le

private theorem reverse_window_indices_for_selected_base {α β γ δ : Type*}
    [LinearOrder α] [DecidableEq β] (S : Finset γ)
    (oldIndex : γ → α) (newIndex : γ → β) (reverseOld : δ → β) (reverseNew : δ → α)
    (start : α → ℕ) (hstart : StrictMono start) (d : δ) (hd : reverseOld d ∈ S.image newIndex)
    (hmatched : ∀ c, newIndex c = reverseOld d → start (reverseNew d) = start (oldIndex c)) :
    ∃ c ∈ S, newIndex c = reverseOld d ∧ reverseNew d = oldIndex c := by
  obtain ⟨c, hc, hcd⟩ := Finset.mem_image.mp hd
  exact ⟨c, hc, hcd, hstart.injective (hmatched c hcd)⟩

private theorem reverse_prepared_scan_base
  (N M : ℕ) (base : Finset (Fin N)) (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
  (hnew : StrictMono newIndex) (S : Finset (Fin K)) (hS : Finset.image oldIndex S = base) (P : ℕ)
  (reverseOld : Fin P → Fin M) (reverseNew : Fin P → Fin N) (D : Finset (Fin P))
  (hD : Finset.image reverseOld D = Finset.image newIndex S)
  (hbackIndices :
    ∀ (d : Fin P),
      reverseOld d ∈ S.image newIndex →
        ∃ c ∈ S, newIndex c = reverseOld d ∧ reverseNew d = oldIndex c) :
  Finset.image reverseNew D = base := by
  rw [← hS]
  ext i
  constructor
  · intro hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
    have hdBase : reverseOld d ∈ S.image newIndex := by
      rw [← hD]
      exact Finset.mem_image_of_mem reverseOld hd
    obtain ⟨c, hc, _hcd, heq⟩ := hbackIndices d hdBase
    exact Finset.mem_image.mpr ⟨c, hc, heq.symm⟩
  · intro hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    have hcBase : newIndex c ∈ S.image newIndex := Finset.mem_image_of_mem newIndex hc
    rw [← hD] at hcBase
    obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp hcBase
    have hdBase : reverseOld d ∈ S.image newIndex := by
      rw [hdc]
      exact Finset.mem_image_of_mem newIndex hc
    obtain ⟨c', _hc', hc'd, heq⟩ := hbackIndices d hdBase
    have hcc : c' = c := hnew.injective (hc'd.trans hdc)
    subst c'
    exact Finset.mem_image.mpr ⟨d, hd, heq⟩

/-- Reuse the existing arbitrary-base signed-cube uniqueness and the
eligible-label roundtrip. This constructs actual corners in both directions;
no completeness of the old signed family at its new base is assumed. -/
theorem exists_rank_prepared_base_rebased_corners_with_eligible_ranges (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (base : Finset (Fin N)) (hforward : words base = B)
    (hbase : ∀ i ∈ base, 78 * lengths i ≤ (signedOcc base i).2.1.length) :
    ∃ (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
      (otherBase : Finset (Fin M)),
      StrictMono oldIndex ∧ StrictMono newIndex ∧
      (∃ S : Finset (Fin K), S.image oldIndex = base ∧ S.image newIndex = otherBase) ∧
      (∀ T : Finset (Fin K),
        words (T.image oldIndex) = otherWords (otherBase ∆ T.image newIndex) ∧
        ∀ k, signedOcc (T.image oldIndex) (oldIndex k) =
            otherSignedOcc (otherBase ∆ T.image newIndex) (newIndex k) ∧
          signedRoots (T.image oldIndex) (oldIndex k) =
            otherSignedRoots (otherBase ∆ T.image newIndex) (newIndex k)) ∧
      (∀ k, lengths (oldIndex k) = otherLengths (newIndex k)) ∧
      (∀ i : Fin N, (∀ k, oldIndex k ≠ i) → ∃ l q, cost i l false q < 78) ∧
      (∀ i : Fin M, (∀ k, newIndex k ≠ i) → ∃ l q, otherCost i l false q < 78) ∧
      (∀ i : Fin N, i ∈ Set.range oldIndex ↔
        78 * lengths i ≤ (signedOcc base i).2.1.length) ∧
      (∀ i : Fin M, (∀ k, newIndex k ≠ i) →
        (otherSignedOcc otherBase i).2.1.length < 78 * otherLengths i) := by
  classical
  have hcores : ∀ t, t ≤ s - 1 → RankCoreHypotheses m n t triangles :=
    fun t ht => (hprev t ht).toRankCoreHypotheses
  obtain ⟨K, oldIndex, newIndex, hold, hnew, hrange, hmap, hperiods, hmarginal⟩ :=
    exists_rank_certification_eligible_label_enumeration (by omega : 16 ≤ n)
      hData.signed hData.tables base hbase
      (by simpa only [hforward] using hOtherData.family)
  have hsubset : base ⊆ Finset.univ.image oldIndex := by
    intro i hi
    obtain ⟨k, hk⟩ := (hrange i).mpr (hbase i hi)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  obtain ⟨S, hS⟩ := Finset.subset_univ_image_iff.mp hsubset
  let otherBase := S.image newIndex
  have hupper (T : Finset (Fin N)) (k : Fin N) (hk : k ∉ T) :=
    (hData.family.stage T).upper_le_n_sub_fortysix
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
  have hotherUpper (T : Finset (Fin M)) (k : Fin M) (hk : k ∉ T) :=
    (hOtherData.family.stage T).upper_le_n_sub_fortysix
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
  have hinitial (k : Fin K) :
      signedOcc base (oldIndex k) = otherSignedOcc ∅ (newIndex k) ∧
      signedRoots base (oldIndex k) = otherSignedRoots ∅ (newIndex k) := by
    have hside := (hOtherData.signed.side ∅ (newIndex k)).unprocessed (by simp)
    exact ⟨(hmap k).1.symm.trans hside.1.symm,
      (hmap k).2.symm.trans hside.2.symm⟩
  have hcube := rank_signed_cubes_eq_of_marked_base hData.signed hOtherData.signed
    hupper hotherUpper hm hn hbound (by omega : 0 < s) hcores
    oldIndex newIndex hold hnew base ∅
    (hforward.trans hOtherData.family.source.symm) hinitial
  have hfull (T : Finset (Fin K)) :
      words (T.image oldIndex) = otherWords (otherBase ∆ T.image newIndex) ∧
      ∀ k, signedOcc (T.image oldIndex) (oldIndex k) =
          otherSignedOcc (otherBase ∆ T.image newIndex) (newIndex k) ∧
        signedRoots (T.image oldIndex) (oldIndex k) =
          otherSignedRoots (otherBase ∆ T.image newIndex) (newIndex k) := by
    have hleft : base ∆ ((S ∆ T).image oldIndex) = T.image oldIndex := by
      rw [Finset.image_symmDiff _ _ hold.injective, hS, symmDiff_symmDiff_cancel_left]
    have hright : (∅ : Finset (Fin M)) ∆ ((S ∆ T).image newIndex) =
        otherBase ∆ T.image newIndex := by
      rw [Finset.image_symmDiff _ _ hnew.injective]
      simp [otherBase, Finset.symmDiff_def]
    simpa only [hleft, hright] using hcube (S ∆ T)
  have hzero : words ∅ = otherWords otherBase ∧ ∀ k,
      signedOcc ∅ (oldIndex k) = otherSignedOcc otherBase (newIndex k) ∧
      signedRoots ∅ (oldIndex k) = otherSignedRoots otherBase (newIndex k) := by
    simpa [Finset.symmDiff_def] using hfull ∅
  have hback : otherWords otherBase = A :=
    hzero.1.symm.trans hData.family.source
  have hbaseNew : ∀ i ∈ otherBase,
      78 * otherLengths i ≤ (otherSignedOcc otherBase i).2.1.length := by
    intro i hi
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hi
    have hside := (hData.signed.side ∅ (oldIndex k)).unprocessed (by simp)
    rw [← hperiods k, ← (hzero.2 k).1, hside.1]
    exact (hData.family.original_bounds (oldIndex k)).1
  obtain ⟨P, reverseOld, reverseNew, hreverseOld, hreverseNew,
    hrangeReverse, hmapReverse, _hperiodReverse, _⟩ :=
    exists_rank_certification_eligible_label_enumeration (by omega : 16 ≤ n)
      hOtherData.signed hOtherData.tables otherBase hbaseNew
      (by simpa only [hback] using hData.family)
  have hsubsetReverse : otherBase ⊆ Finset.univ.image reverseOld := by
    intro i hi
    obtain ⟨k, hk⟩ := (hrangeReverse i).mpr (hbaseNew i hi)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  obtain ⟨D, hD⟩ := Finset.subset_univ_image_iff.mp hsubsetReverse
  have hDOld := reverse_prepared_scan_base N M base K oldIndex newIndex hnew S hS P
    reverseOld reverseNew D hD (fun d hd => reverse_window_indices_for_selected_base S
      oldIndex newIndex reverseOld reverseNew _ hData.family.ordered d hd (by
        intro c hcd
        have hside := (hData.signed.side ∅ (oldIndex c)).unprocessed (by simp)
        exact congrArg (fun t => t.1.length)
          ((hmapReverse d).1.trans (by rw [← hcd, ← (hzero.2 c).1, hside.1]))))
  have hinitialReverse (d : Fin P) :
      otherSignedOcc otherBase (reverseOld d) = signedOcc ∅ (reverseNew d) ∧
      otherSignedRoots otherBase (reverseOld d) = signedRoots ∅ (reverseNew d) := by
    have hside := (hData.signed.side ∅ (reverseNew d)).unprocessed (by simp)
    exact ⟨(hmapReverse d).1.symm.trans hside.1.symm,
      (hmapReverse d).2.symm.trans hside.2.symm⟩
  have hreverseCube := rank_signed_cubes_eq_of_marked_base hOtherData.signed hData.signed
    hotherUpper hupper hm hn hbound (by omega : 0 < s) hcores
    reverseOld reverseNew hreverseOld hreverseNew otherBase ∅
    (hback.trans hData.family.source.symm) hinitialReverse
  have hround (d : Fin P) :
      otherSignedOcc ∅ (reverseOld d) = signedOcc base (reverseNew d) := by
    have h := ((hreverseCube D).2 d).1
    simp only [hD, hDOld] at h
    simpa [Finset.symmDiff_def] using h
  have hNewSmall (k : Fin M) (hnot : ∀ c, newIndex c ≠ k) :
      (otherSignedOcc otherBase k).2.1.length < 78 * otherLengths k := by
    by_contra hnotSmall
    have hlarge : 78 * otherLengths k ≤ (otherSignedOcc otherBase k).2.1.length := by omega
    obtain ⟨d, hd⟩ := (hrangeReverse k).mpr hlarge
    have hotherSide := (hOtherData.signed.side ∅ (reverseOld d)).unprocessed (by simp)
    have hperiodReverse : otherLengths (reverseOld d) = lengths (reverseNew d) :=
      _hperiodReverse d
    have heligible : 78 * lengths (reverseNew d) ≤
        (signedOcc base (reverseNew d)).2.1.length := by
      rw [← hperiodReverse, ← hround d, hotherSide.1]
      exact (hOtherData.family.original_bounds (reverseOld d)).1
    obtain ⟨c, hc⟩ := (hrange (reverseNew d)).mpr heligible
    have hmatched : newIndex c = k := by
      apply hOtherData.family.ordered.injective
      exact congrArg (fun t => t.1.length)
        ((hmap c).1.trans (by rw [hc, ← hround d, hotherSide.1, hd]))
    exact hnot c hmatched
  have hNewMarginal (k : Fin M) (hnot : ∀ c, newIndex c ≠ k) :
      ∃ l q, otherCost k l false q < 78 := by
    have hkbase : k ∉ otherBase := by
      intro hk
      obtain ⟨c, _hc, hck⟩ := Finset.mem_image.mp hk
      exact hnot c hck
    obtain ⟨l, q, hrow⟩ := hOtherData.tables.exists_original_row_at_corner otherBase k hkbase
    refine ⟨l, q, ?_⟩
    rw [← hrow]
    apply (div_lt_iff₀ (by exact_mod_cast hOtherData.tables.period_pos k :
      (0 : ℚ) < otherLengths k)).mpr
    exact_mod_cast hNewSmall k hnot
  exact ⟨K, oldIndex, newIndex, otherBase, hold, hnew, ⟨S, hS, rfl⟩,
    hfull, hperiods, hmarginal, hNewMarginal, hrange, hNewSmall⟩

end BurnsideX.Proof

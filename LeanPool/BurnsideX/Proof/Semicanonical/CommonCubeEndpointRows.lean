/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeBodyAdjacency
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeLocalRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonFaceReferenceRow
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonCubeInterface

/-! # Low endpoint rows when the next common label is absent or displaced -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- A common corner and all its later common toggles lying in a supplied set
yield an original-next row in that same set. Its opposite next row also lies there,
unless that next label is omitted and therefore marginal on its original
side. The statement retains the actual own and left mask bits. -/
theorem exists_rank_common_endpoint_rows_in_set_of_base_image_coverage {m n N M K : ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    (hOldOrder : StrictMono oldIndex) (hNewOrder : StrictMono newIndex)
    (hMarks : ∀ (U : Finset (Fin K)) (j : Fin K),
      signedOcc (U.image oldIndex) (oldIndex j) =
        otherSignedOcc (baseNew ∆ U.image newIndex) (newIndex j))
    (hPeriods : ∀ j, lengths (oldIndex j) = otherLengths (newIndex j))
    (hNewMarginal : ∀ i : Fin M, (∀ j, newIndex j ≠ i) →
      ∃ l q, otherCost i l false q < 78)
    (hBaseCovered : baseNew ⊆ Finset.univ.image newIndex)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (T : Finset (Fin K)) (j : Fin K) (good : Set ℚ) (own : Bool)
    (hown : newIndex j ∈ baseNew ∆ T.image newIndex ↔ own = true)
    (hlow : ((signedOcc (T.image oldIndex) (oldIndex j)).2.1.length : ℚ) /
      (lengths (oldIndex j) : ℚ) ∈ good)
    (hRightLow : ∀ i, j < i →
      ((signedOcc (if oldIndex i ∈ T.image oldIndex then (T.image oldIndex).erase (oldIndex i)
        else insert (oldIndex i) (T.image oldIndex)) (oldIndex j)).2.1.length : ℚ) /
          (lengths (oldIndex j) : ℚ) ∈ good) :
    ∃ left : Bool,
      (∀ k, k ⋖ newIndex j → (k ∈ baseNew ∆ T.image newIndex ↔ left = true)) ∧
      otherCost (newIndex j) left own false ∈ good ∧
      ∀ k, newIndex j ⋖ k → otherCost (newIndex j) left own true ∈ good ∨
        ∃ l q, otherCost k l false q < 78 := by
  classical
  let S := baseNew ∆ T.image newIndex
  obtain ⟨reference, hleft, hright, _hrep⟩ :=
    exists_rank_certification_mask_reference_row hOtherTables S (newIndex j)
  have hratio (U : Finset (Fin K)) :
      ((signedOcc (U.image oldIndex) (oldIndex j)).2.1.length : ℚ) /
        (lengths (oldIndex j) : ℚ) =
      ((otherSignedOcc (baseNew ∆ U.image newIndex) (newIndex j)).2.1.length : ℚ) /
        (otherLengths (newIndex j) : ℚ) := by
    rw [hMarks U j, hPeriods j]
  have hcurrentValue := rank_certification_measure_of_mask hOtherTables S (newIndex j)
    reference.1 own reference.2 hown hleft hright
  have hcurrent : otherCost (newIndex j) reference.1 own reference.2 ∈ good := by
    rw [← hcurrentValue, ← hratio T]
    exact hlow
  have hcovered : S ⊆ Finset.univ.image newIndex := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with hbase | himage
    · exact hBaseCovered hbase.1
    · obtain ⟨i, _hi, hxi⟩ := Finset.mem_image.mp himage.1
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi⟩
  have hnext : ∀ k, newIndex j ⋖ k →
      (otherCost (newIndex j) reference.1 own false ∈ good ∧
        otherCost (newIndex j) reference.1 own true ∈ good) ∨
      (reference.2 = false ∧ ∃ l q, otherCost k l false q < 78) := by
    intro k hcover
    by_cases hcommon : ∃ i, newIndex i = k
    · obtain ⟨i, rfl⟩ := hcommon
      have hji : j < i := hNewOrder.lt_iff_lt.mp hcover.lt
      have heq := hratio (if i ∈ T then T.erase i else insert i T)
      rw [image_signed_toggle oldIndex hOldOrder.injective,
        rebased_image_toggle_eq_toggle newIndex hNewOrder.injective] at heq
      have hturnedLow :
          ((otherSignedOcc (if newIndex i ∈ S then S.erase (newIndex i) else insert (newIndex i) S)
            (newIndex j)).2.1.length : ℚ) / (otherLengths (newIndex j) : ℚ) ∈ good := by
        rw [← heq]
        exact hRightLow i hji
      have hsame (x : Fin M) (hne : x ≠ newIndex i) :
          x ∈ (if newIndex i ∈ S then S.erase (newIndex i) else insert (newIndex i) S) ↔ x ∈ S := by
        by_cases hi : newIndex i ∈ S <;> simp [hi, hne]
      have hturnedRight : ∀ p, newIndex j ⋖ p →
          (p ∈ (if newIndex i ∈ S then S.erase (newIndex i) else insert (newIndex i) S) ↔
            !reference.2 = true) := by
        intro p hp
        have hpi : p = newIndex i := hp.unique_right hcover
        subst p
        have hbit := hright (newIndex i) hcover
        by_cases hi : newIndex i ∈ S
        · have hq : reference.2 = true := hbit.mp hi
          simp [hi, hq]
        · have hq : reference.2 = false := by
            cases hq : reference.2
            · rfl
            · exact False.elim (hi (hbit.mpr hq))
          simp [hi, hq]
      have hturnedValue := rank_certification_measure_of_mask hOtherTables
        (if newIndex i ∈ S then S.erase (newIndex i) else insert (newIndex i) S)
        (newIndex j) reference.1 own (!reference.2)
        ((hsame (newIndex j) (ne_of_lt hcover.lt)).trans hown)
        (fun p hp => (hsame p (ne_of_lt (hp.lt.trans hcover.lt))).trans (hleft p hp)) hturnedRight
      have hturned : otherCost (newIndex j) reference.1 own (!reference.2) ∈ good := by
        rw [← hturnedValue]
        exact hturnedLow
      left
      cases hq : reference.2
      · exact ⟨by simpa only [hq] using hcurrent,
          by simpa only [hq, Bool.not_false] using hturned⟩
      · exact ⟨by simpa only [hq, Bool.not_true] using hturned,
          by simpa only [hq] using hcurrent⟩
    · have hnot : k ∉ S := by
        intro hk
        obtain ⟨i, _hi, hik⟩ := Finset.mem_image.mp (hcovered hk)
        exact hcommon ⟨i, hik⟩
      have hq : reference.2 = false := by
        cases hq : reference.2
        · rfl
        · exact False.elim (hnot ((hright k hcover).mpr hq))
      exact Or.inr ⟨hq, hNewMarginal k (fun i hi => hcommon ⟨i, hi⟩)⟩
  have hfalse : otherCost (newIndex j) reference.1 own false ∈ good := by
    by_cases hhas : ∃ k, newIndex j ⋖ k
    · obtain ⟨k, hk⟩ := hhas
      rcases hnext k hk with hboth | hmissing
      · exact hboth.1
      · simpa only [hmissing.1] using hcurrent
    · have hboundary := hOtherTables.right_boundary (newIndex j)
        (fun k hk => hhas ⟨k, hk⟩) reference.1 own
      cases hq : reference.2
      · simpa only [hq] using hcurrent
      · rw [hboundary]
        simpa only [hq] using hcurrent
  refine ⟨reference.1, hleft, hfalse, ?_⟩
  intro k hk
  rcases hnext k hk with hboth | hmissing
  · exact Or.inl hboth.2
  · exact Or.inr hmissing.2

/-- The original low-row conclusion is the lower-set specialization. -/
theorem exists_rank_common_endpoint_low_rows_of_base_image_coverage {m n N M K : ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    (hOldOrder : StrictMono oldIndex) (hNewOrder : StrictMono newIndex)
    (hMarks : ∀ (U : Finset (Fin K)) (j : Fin K),
      signedOcc (U.image oldIndex) (oldIndex j) =
        otherSignedOcc (baseNew ∆ U.image newIndex) (newIndex j))
    (hPeriods : ∀ j, lengths (oldIndex j) = otherLengths (newIndex j))
    (hNewMarginal : ∀ i : Fin M, (∀ j, newIndex j ≠ i) →
      ∃ l q, otherCost i l false q < 78)
    (hBaseCovered : baseNew ⊆ Finset.univ.image newIndex)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (T : Finset (Fin K)) (j : Fin K) (θ : ℚ) (own : Bool)
    (hown : newIndex j ∈ baseNew ∆ T.image newIndex ↔ own = true)
    (hlow : ((signedOcc (T.image oldIndex) (oldIndex j)).2.1.length : ℚ) /
      (lengths (oldIndex j) : ℚ) ≤ θ)
    (hRightLow : ∀ i, j < i →
      ((signedOcc (if oldIndex i ∈ T.image oldIndex then (T.image oldIndex).erase (oldIndex i)
        else insert (oldIndex i) (T.image oldIndex)) (oldIndex j)).2.1.length : ℚ) /
          (lengths (oldIndex j) : ℚ) ≤ θ) :
    ∃ left : Bool,
      (∀ k, k ⋖ newIndex j → (k ∈ baseNew ∆ T.image newIndex ↔ left = true)) ∧
      otherCost (newIndex j) left own false ≤ θ ∧
      ∀ k, newIndex j ⋖ k → otherCost (newIndex j) left own true ≤ θ ∨
        ∃ l q, otherCost k l false q < 78 := by
  exact exists_rank_common_endpoint_rows_in_set_of_base_image_coverage
    hOldOrder hNewOrder hMarks hPeriods hNewMarginal hBaseCovered hOtherTables
    T j (Set.Iic θ) own hown hlow hRightLow

/-- The original singleton-base interface remains unchanged. -/
theorem exists_rank_common_endpoint_low_rows {m n N M K : ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    (hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc
        otherSignedOcc
      signedRoots otherSignedRoots lengths otherLengths cost otherCost oldIndex newIndex baseNew)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (T : Finset (Fin K)) (j : Fin K) (θ : ℚ) (own : Bool)
    (hown : newIndex j ∈ baseNew ∆ T.image newIndex ↔ own = true)
    (hlow : ((signedOcc (T.image oldIndex) (oldIndex j)).2.1.length : ℚ) /
      (lengths (oldIndex j) : ℚ) ≤ θ)
    (hRightLow : ∀ i, j < i →
      ((signedOcc (if oldIndex i ∈ T.image oldIndex then (T.image oldIndex).erase (oldIndex i)
        else insert (oldIndex i) (T.image oldIndex)) (oldIndex j)).2.1.length : ℚ) /
          (lengths (oldIndex j) : ℚ) ≤ θ) :
    ∃ left : Bool,
      (∀ k, k ⋖ newIndex j → (k ∈ baseNew ∆ T.image newIndex ↔ left = true)) ∧
      otherCost (newIndex j) left own false ≤ θ ∧
      ∀ k, newIndex j ⋖ k → otherCost (newIndex j) left own true ≤ θ ∨
        ∃ l q, otherCost k l false q < 78 := by
  apply exists_rank_common_endpoint_low_rows_of_base_image_coverage
    hComparison.old_order hComparison.new_order hComparison.marks
    hComparison.periods hComparison.new_marginal ?_
    hOtherTables T j θ own hown hlow hRightLow
  intro x hx
  rcases hComparison.base_face with hzero | ⟨i, hi⟩
  · exact False.elim (Finset.notMem_empty x (hzero ▸ hx))
  · have hxi : x = newIndex i := by simpa only [hi, Finset.mem_singleton] using hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi.symm⟩

end BurnsideX.Proof

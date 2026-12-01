/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationWordMasks

/-! # Local row identities read from the actual common marked cube -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Rebasing reverses precisely the membership bit carried by the base. -/
theorem mem_rebased_image_iff_toggle_bit {α β : Type*} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (base : Finset β) (T : Finset α)
    (k : α) (bit : Bool) (hbit : k ∈ T ↔ bit = true) :
    f k ∈ base ∆ T.image f ↔ (if f k ∈ base then !bit else bit) = true := by
  classical
  rw [Finset.mem_symmDiff, hf.mem_finset_image, hbit]
  by_cases hbase : f k ∈ base <;> cases bit <;> simp [hbase]

/-- Read a common physical marked corner in both measure tables. -/
theorem rank_common_mask_measure_row_eq {m n N M : ℕ}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (S : Finset (Fin N)) (T : Finset (Fin M)) (i : Fin N) (j : Fin M)
    (hperiod : lengths i = otherLengths j)
    (hbody : (signedOcc S i).2.1 = (otherSignedOcc T j).2.1)
    (l own q l' own' q' : Bool)
    (hown : i ∈ S ↔ own = true)
    (hleft : ∀ k, k ⋖ i → (k ∈ S ↔ l = true))
    (hright : ∀ k, i ⋖ k → (k ∈ S ↔ q = true))
    (hotherOwn : j ∈ T ↔ own' = true)
    (hotherLeft : ∀ k, k ⋖ j → (k ∈ T ↔ l' = true))
    (hotherRight : ∀ k, j ⋖ k → (k ∈ T ↔ q' = true)) :
    otherCost j l' own' q' = cost i l own q := by
  rw [← rank_certification_measure_of_mask hOtherTables T j l' own' q'
    hotherOwn hotherLeft hotherRight, ← hbody, ← hperiod]
  exact rank_certification_measure_of_mask hTables S i l own q hown hleft hright

/-- Three common labels which are consecutive in both families give the
entire local row identity, with precisely the base-face bit reversals.
Independent turns elsewhere in the base do not affect this calculation. -/
theorem rank_common_adjacent_triple_measure_rows {m n N M K : ℕ}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (hold : Function.Injective oldIndex) (hnew : Function.Injective newIndex)
    (base : Finset (Fin M)) (left j right : Fin K)
    (hOldLeft : oldIndex left ⋖ oldIndex j) (hOldRight : oldIndex j ⋖ oldIndex right)
    (hNewLeft : newIndex left ⋖ newIndex j) (hNewRight : newIndex j ⋖ newIndex right)
    (hperiod : lengths (oldIndex j) = otherLengths (newIndex j))
    (hmarks : ∀ T : Finset (Fin K),
      (signedOcc (T.image oldIndex) (oldIndex j)).2.1 =
        (otherSignedOcc (base ∆ T.image newIndex) (newIndex j)).2.1)
    (l own q : Bool) :
    otherCost (newIndex j) l own q = cost (oldIndex j)
      (if newIndex left ∈ base then !l else l)
      (if newIndex j ∈ base then !own else own)
      (if newIndex right ∈ base then !q else q) := by
  classical
  have hLJ : left ≠ j := fun heq => (ne_of_lt hOldLeft.lt) (congrArg oldIndex heq)
  have hJR : j ≠ right := fun heq => (ne_of_lt hOldRight.lt) (congrArg oldIndex heq)
  have hLR : left ≠ right := fun heq =>
    (ne_of_lt (hOldLeft.lt.trans hOldRight.lt)) (congrArg oldIndex heq)
  let oldL := if newIndex left ∈ base then !l else l
  let oldOwn := if newIndex j ∈ base then !own else own
  let oldQ := if newIndex right ∈ base then !q else q
  let T := Finset.univ.filter (fun k : Fin K =>
    if k = left then oldL = true else if k = j then oldOwn = true
      else k = right ∧ oldQ = true)
  have hTL : left ∈ T ↔ oldL = true := by simp only [T, Finset.mem_filter, Finset.mem_univ,
      true_and, ite_true]
  have hTO : j ∈ T ↔ oldOwn = true := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hLJ.symm, ite_false, ite_true]
  have hTQ : right ∈ T ↔ oldQ = true := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hLR.symm, hJR.symm,
      ite_false, true_and]
  have hOldImage (k : Fin K) : oldIndex k ∈ T.image oldIndex ↔ k ∈ T := by
    constructor
    · intro h
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h
      exact hold heq ▸ hp
    · intro h; exact Finset.mem_image.mpr ⟨k, h, rfl⟩
  have hNewBit (k : Fin K) (bit : Bool)
      (hbit : k ∈ T ↔ (if newIndex k ∈ base then !bit else bit) = true) :
      newIndex k ∈ base ∆ T.image newIndex ↔ bit = true := by
    have h := mem_rebased_image_iff_toggle_bit newIndex hnew base T k
      (if newIndex k ∈ base then !bit else bit) hbit
    by_cases hbase : newIndex k ∈ base <;> simpa only [hbase, ite_true, ite_false, Bool.not_not]
        using h
  apply rank_common_mask_measure_row_eq hTables hOtherTables
    (T.image oldIndex) (base ∆ T.image newIndex) (oldIndex j) (newIndex j) hperiod (hmarks T)
    oldL oldOwn oldQ l own q ((hOldImage j).trans hTO)
  · intro k hk
    have heq : k = oldIndex left := hk.unique_left hOldLeft
    rw [heq]
    exact (hOldImage left).trans hTL
  · intro k hk
    have heq : k = oldIndex right := hk.unique_right hOldRight
    rw [heq]
    exact (hOldImage right).trans hTQ
  · exact hNewBit j own hTO
  · intro k hk
    have heq : k = newIndex left := hk.unique_left hNewLeft
    rw [heq]
    exact hNewBit left l hTL
  · intro k hk
    have heq : k = newIndex right := hk.unique_right hNewRight
    rw [heq]
    exact hNewBit right q hTQ

/-- Adjacent common labels give the whole right-neighbour row at the
actual opposite reference bit, without requiring a common left neighbour. -/
theorem rank_common_adjacent_pair_right_measure_rows {m n N M K : ℕ}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (hold : Function.Injective oldIndex) (hnew : Function.Injective newIndex)
    (base : Finset (Fin M)) (j i : Fin K)
    (hOldCover : oldIndex j ⋖ oldIndex i) (hNewCover : newIndex j ⋖ newIndex i)
    (hperiod : lengths (oldIndex j) = otherLengths (newIndex j))
    (hmarks : ∀ T : Finset (Fin K),
      (signedOcc (T.image oldIndex) (oldIndex j)).2.1 =
        (otherSignedOcc (base ∆ T.image newIndex) (newIndex j)).2.1)
    (referenceLeft : Bool)
    (hreference : ∀ k, k ⋖ newIndex j → (k ∈ base ↔ referenceLeft = true))
    (own q : Bool) :
    otherCost (newIndex j) referenceLeft
      (if newIndex j ∈ base then !own else own) (if newIndex i ∈ base then !q else q) =
        cost (oldIndex j) false own q := by
  classical
  have hji : j ≠ i := fun heq => (ne_of_lt hOldCover.lt) (congrArg oldIndex heq)
  let T : Finset (Fin K) := (if own then {j} else ∅) ∪ (if q then {i} else ∅)
  have hTj : j ∈ T ↔ own = true := by cases own <;> cases q <;> simp [T, hji]
  have hTi : i ∈ T ↔ q = true := by cases own <;> cases q <;> simp [T, hji.symm]
  have hOldLeft : ∀ k, k ⋖ oldIndex j → (k ∈ T.image oldIndex ↔ false = true) := by
    intro k hk
    have hkj : k ≠ oldIndex j := ne_of_lt hk.lt
    have hki : k ≠ oldIndex i := ne_of_lt (hk.lt.trans hOldCover.lt)
    cases own <;> cases q <;> simp [T, hkj, hki]
  have hNewLeft : ∀ k, k ⋖ newIndex j → (k ∈ base ∆ T.image newIndex ↔ referenceLeft = true) := by
    intro k hk
    have hkj : k ≠ newIndex j := ne_of_lt hk.lt
    have hki : k ≠ newIndex i := ne_of_lt (hk.lt.trans hNewCover.lt)
    have hnot : k ∉ T.image newIndex := by
      cases own <;> cases q <;> simp [T, hkj, hki]
    simpa only [Finset.mem_symmDiff, hnot, not_false_eq_true, and_true, false_and, or_false] using
      hreference k hk
  apply rank_common_mask_measure_row_eq hTables hOtherTables
    (T.image oldIndex) (base ∆ T.image newIndex) (oldIndex j) (newIndex j) hperiod (hmarks T)
    false own q referenceLeft (if newIndex j ∈ base then !own else own)
      (if newIndex i ∈ base then !q else q)
  · exact hold.mem_finset_image.trans hTj
  · exact hOldLeft
  · intro k hk
    have heq : k = oldIndex i := hk.unique_right hOldCover
    rw [heq]
    exact hold.mem_finset_image.trans hTi
  · exact mem_rebased_image_iff_toggle_bit newIndex hnew base T j own hTj
  · exact hNewLeft
  · intro k hk
    have heq : k = newIndex i := hk.unique_right hNewCover
    rw [heq]
    exact mem_rebased_image_iff_toggle_bit newIndex hnew base T i q hTi

end BurnsideX.Proof

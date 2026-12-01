/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonCubeSymmetry
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeBodyAdjacency
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationRowBodyEffects

/-! # A newly adjacent common label gives a constant cost-row direction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If two common labels are adjacent only in the new family, the new
right-neighbour axis is constant. Any unequal row would have an actual
two-label body witness; reversing the common cube would then force those
same labels to have been adjacent in the old family. -/
theorem rank_common_right_axis_constant_of_old_nonadjacent
    {m n N M K : ℕ}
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
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (signedOcc (if i ∈ S then S.erase i else insert i S) j).2.1.length =
        (signedOcc S j).2.1.length)
    (i j : Fin K) (hcover : newIndex j ⋖ newIndex i)
    (hnot : ¬((oldIndex i).val + 1 = (oldIndex j).val ∨
      (oldIndex j).val + 1 = (oldIndex i).val)) :
    ∀ l own q, otherCost (newIndex j) l own q = otherCost (newIndex j) l own false := by
  classical
  obtain ⟨baseOld, hBack, _hBase⟩ := hComparison.symm
  have hconstant (own : Bool) : otherCost (newIndex j) false own false =
      otherCost (newIndex j) false own true := by
    by_contra hne
    obtain ⟨T, hT, hi, hchange⟩ := rank_certification_right_row_ne_body_effect
      hOtherTables (newIndex i) (newIndex j) hcover own hne
    have hsubset : T ⊆ Finset.univ.image newIndex := by
      intro k hk
      have hkj : k = newIndex j := Finset.mem_singleton.mp (hT hk)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hkj.symm⟩
    obtain ⟨U, hU⟩ := Finset.subset_univ_image_iff.mp hsubset
    have hiU : i ∉ U := by
      intro hmem
      apply hi
      rw [← hU]
      exact Finset.mem_image.mpr ⟨i, hmem, rfl⟩
    have hneij : i ≠ j := fun heq => (ne_of_gt hcover.lt) (congrArg newIndex heq)
    have hchange' :
        (otherSignedOcc ((insert i U).image newIndex) (newIndex j)).2.1.length ≠
          (otherSignedOcc (U.image newIndex) (newIndex j)).2.1.length := by
      rw [Finset.image_insert, hU]
      exact Ne.symm hchange
    have hadj := neighbour_of_common_cube_body_change
      (fun S k => (otherSignedOcc S k).2.1.length)
      (fun S k => (signedOcc S k).2.1.length) newIndex oldIndex hComparison.old_order.injective
      baseOld (fun S k => congrArg (fun x => x.2.1.length) (hBack.marks S k))
      hlocal U i j hiU hneij hchange'
    exact hnot hadj
  intro l own q
  have hbase := hconstant own
  have hrectangle := hOtherTables.rectangle (newIndex j) own
  cases l <;> cases q
  · rfl
  · exact hbase.symm
  · rfl
  · linarith only [hbase, hrectangle]

end BurnsideX.Proof

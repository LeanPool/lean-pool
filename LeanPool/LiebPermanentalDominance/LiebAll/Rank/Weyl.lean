/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Rectangular
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Relative Specht dimensions at arbitrary width -/

public section
namespace LiebAll.Rank
open Finset Lieb Lieb.SWD Lieb.Durfee Lieb.Durfee.HD7

theorem sliceWeight_spechtChar {s k b : ℕ}
    (γ : Nat.Partition s) (μ : Nat.Partition (s - k))
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 = b)
    {J : Finset (ℕ × ℕ)} (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J)
    (hJk : J.card = k) (hμ : YoungDiagram.ofPartition μ =
      removeDiag (YoungDiagram.ofPartition γ) J) :
    spechtChar μ 1 = (sliceWeight J (fullStrip (YoungDiagram.ofPartition γ)) : ℂ) *
      (∏ x ∈ J, ((b:ℂ)-boxContent x)) / (s.descFactorial k:ℂ) * spechtChar γ 1 := by
  have h := arbitrary_hook_ratio hrow hJ
  rw [YoungDiagram.card_ofPartition,hJk,← hμ,prod_inv_distrib] at h
  have hd : k ≤ s := by
    have hh := removeDiag_card hJ
    rw [YoungDiagram.card_ofPartition,hJk] at hh
    omega
  have hp : (∏ x ∈ J, ((b:ℚ)-boxContent x)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun x hx => ?_
    have hm := subset_fullStrip_of_isLegalRemoval hJ hx
    simp only [fullStrip,mem_image,mem_range] at hm
    obtain ⟨j,hj,rfl⟩ := hm
    have : (0:ℤ) < (b:ℤ)-boxContent ((YoungDiagram.ofPartition γ).colLen j-1,j) := by
      simp only [boxContent]; omega
    exact_mod_cast this.ne'
  have hD : (s.descFactorial k : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hd).ne'
  have hμ' : hookDimQ (YoungDiagram.ofPartition μ) ≠ 0 := by
    rw [hookDimQ_eq_finrank]
    exact Nat.cast_ne_zero.mpr (finrank_spechtSpace_pos μ).ne'
  have hq : hookDimQ (YoungDiagram.ofPartition μ) =
      sliceWeight J (fullStrip (YoungDiagram.ofPartition γ)) * (∏ x ∈ J, ((b:ℚ)-boxContent x)) /
        s.descFactorial k * hookDimQ (YoungDiagram.ofPartition γ) := by
    field_simp at h ⊢
    linarith
  have hv := congrArg (fun x : ℚ => (x:ℂ)) hq
  rw [hookDimQ_eq_finrank, hookDimQ_eq_finrank] at hv
  simpa [spechtChar_one_eq_natCast] using hv

end LiebAll.Rank

/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveAudit
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedSchmidt
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.Shift

/-! # Removing the first row in the coordinates of a certificate -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee

variable {γ : YoungDiagram}

theorem second_row (hw : γ.rowLen 0 = 12) (he : 22 ∉ (fullStrip γ).image (shift 12)) :
    γ.rowLen 1 = 12 := by
  have hu := γ.rowLen_anti 0 1 (by decide)
  by_contra h
  have h0 : 0 < γ.colLen 11 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have h1 : ¬1 < γ.colLen 11 := fun hh => by
    have : 11 < γ.rowLen 1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hh)
    omega
  apply he
  refine mem_image.mpr ⟨(γ.colLen 11 - 1, 11),mem_image.mpr ⟨11,mem_range.mpr (by omega),rfl⟩,?_⟩
  simp only [shift,boxContent]
  omega

theorem tail_col (γ : YoungDiagram) (j : ℕ) : (stripTail γ).colLen j = γ.colLen j - 1 := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,stripTail_rowLen,
    ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  omega

theorem tail_image (hw : γ.rowLen 0 = 12) (hw' : γ.rowLen 1 = 12) :
    (fullStrip γ).image (shift 12) = (fullStrip (stripTail γ)).image (shift 11) := by
  rw [fullStrip,fullStrip,stripTail_rowLen,hw,hw',image_image,image_image]
  refine image_congr fun j hj => ?_
  have h : 1 < γ.colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (hw' ▸ mem_range.mp hj))
  simp only [Function.comp_apply,shift,boxContent,tail_col]
  omega

theorem tail_spec (hc : γ.colLen 0 ≤ 10) :
    ∀ x ∈ fullStrip (stripTail γ), (shift 11 x : ℤ) = 11 - (1 : ℕ) + boxContent x := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have := γ.colLen_anti 0 j (Nat.zero_le _)
  simp only [shift,boxContent,tail_col]
  omega

theorem adjust_eq (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    {S : Finset (ℕ × ℕ)} (hs : IsLegalRemoval γ S) :
    adjust (S.image (shift 12)) 1 = filteredCost 12 S := by
  have hi := shift_inj (by decide) hc hw hs
  rw [adjust,ite_eq_right (by decide : (1 : ℕ) ≠ 0),card_image_of_injOn hi,prod_image
    hi,prod_image hi,
    Nat.cast_prod,Nat.cast_prod,mul_div_assoc, ← prod_div_distrib,filteredCost]
  congr 1
  refine prod_congr rfl fun x hx => ?_
  have := shift_spec (by decide) hc hw hs x hx
  have h : ((22-shift 12 x : ℕ) : ℚ) = (12 : ℚ) - 1 - boxContent x := by
    exact_mod_cast (by omega : ((22-shift 12 x : ℕ) : ℤ) = 12-1-boxContent x)
  have h' : ((23-shift 12 x : ℕ) : ℚ) = (12 : ℚ) - boxContent x := by
    exact_mod_cast (by omega : ((23-shift 12 x : ℕ) : ℤ) = 12-boxContent x)
  rw [h,h']
  norm_num

end LiebAll.Rank.Twelve

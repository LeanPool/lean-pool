/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddCompare
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddCases
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Shifted evaluation of the gain at an almost-full strip -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

variable {q : ℕ} {γ : YoungDiagram} {X Y : Finset (ℕ × ℕ)}

theorem sw_shift (hr : 10 < q) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q)
    (hy : IsLegalRemoval γ Y) (hx : X ⊆ Y) :
    sw (X.image (shift q)) (Y.image (shift q)) = sliceWeight X Y := by
  have hi := shift_inj hr hc hw hy
  rw [sw, ← image_sdiff_of_injOn hi hx, prod_image (hi.mono (coe_subset.mpr hx))]
  refine prod_congr rfl fun x h => ?_
  rw [prod_image (hi.mono (coe_subset.mpr sdiff_subset))]
  refine prod_congr rfl fun y h' => ?_
  rw [shift_cast hr hc hw hy x (hx h), shift_cast hr hc hw hy y (mem_sdiff.mp h').1]
  ring

theorem tw_shift (hr : 10 < q) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q)
    (hy : IsLegalRemoval γ Y) (hx : X ⊆ Y) :
    tw q (X.image (shift q)) (Y.image (shift q)) = tipWeight q X Y := by
  rw [tw, sw_shift hr hc hw hy hx, prod_image ((shift_inj hr hc hw hy).mono (coe_subset.mpr hx))]
  congr 1
  exact prod_congr rfl fun x h => by
    rw [shift_cast hr hc hw hy x (hx h), Nat.cast_sub (by omega : 1 ≤ 2*q)]
    push_cast
    ring

theorem oddGain_shift (hr : 10 < q) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q)
    (hy : IsLegalRemoval γ Y) (hx : X ⊆ Y) (hX : X.image (shift q) = {2*q-2}) :
    oddGain q (Y.image (shift q)) ((fullStrip γ).image (shift q)) =
      stripGain q X Y (fullStrip γ) := by
  have hi := shift_inj hr hc hw hy
  have hz := isLegalRemoval_fullStrip γ
  have hs := subset_fullStrip_of_isLegalRemoval hy
  unfold oddGain
  dsimp only
  rw [← hX, sw_shift hr hc hw hy hx, tw_shift hr hc hw hz hs,
    tw_shift hr hc hw hz (hx.trans hs), card_image_of_injOn hi, prod_image hi]
  have he : (∏ y ∈ Y, ((shift q y : ℚ)+1)) = ∏ y ∈ Y, ((q : ℚ)+boxContent y) :=
    prod_congr rfl fun y h => by rw [shift_cast hr hc hw hy y h]; ring
  rw [he]
  rfl

theorem ownFactor_shift (hr : 10 < q) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q)
    (hy : IsLegalRemoval γ Y) (hk : Y.card = q - 1) :
    ownFactor (Y.image (shift q)) = markedContractionFactor q Y Y := by
  rw [ownFactor, prod_image (shift_inj hr hc hw hy)]
  simp only [markedContractionFactor, Subset.refl, ite_true, sliceWeight, Finset.sdiff_self,
    prod_empty, prod_const_one, one_mul]
  refine prod_congr rfl fun y h => ?_
  rw [shift_cast hr hc hw hy y h, hk]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
  ring

theorem sw_ne_zero (hr : 10 < q) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = q)
    (hy : IsLegalRemoval γ Y) :
    sw (Y.image (shift q)) ((fullStrip γ).image (shift q)) ≠ 0 := by
  rw [sw_shift hr hc hw.le (isLegalRemoval_fullStrip γ) (subset_fullStrip_of_isLegalRemoval hy)]
  intro h
  have hh := sliceWeight_mul_hookDimQ_ratio hw (hc.trans_lt hr) hy
  rw [h, zero_mul] at hh
  apply (prod_ne_zero_iff.mpr ?_) hh.symm
  intro x hx
  have := shift_spec hr hc hw.le hy x hx
  exact inv_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (by omega : (q : ℤ) ≠ boxContent x)))

theorem singleton_legal (hy : IsLegalRemoval γ Y) (hx : X ⊆ Y)
    (hp : 0 < sliceWeight X Y) : IsLegalRemoval γ X := by
  by_contra h
  exact hp.ne' (sliceWeight_eq_zero_of_not_isLegalRemoval_subset hx hy h)

end LiebAll.Rank

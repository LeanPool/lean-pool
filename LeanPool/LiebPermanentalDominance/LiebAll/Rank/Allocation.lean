/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddBound
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Payment

/-! # Allocating the one-cell price by position in the full strip -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

theorem share_nonneg (j : ℕ) : 0 ≤ share j := by
  unfold share
  split_ifs <;> norm_num

theorem position_inj (T : Finset ℕ) : Set.InjOn (position T) T := by
  have h (x y : ℕ) (hx : x ∈ T) (hxy : x < y) : position T x < position T y := by
    apply card_lt_card
    refine ⟨fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_trans (mem_filter.mp hi).2 hxy⟩, ?_⟩
    intro hh
    exact (lt_irrefl x) (mem_filter.mp (hh (mem_filter.mpr ⟨hx,hxy⟩))).2
  intro x hx y hy he
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact False.elim ((h x y hx hlt).ne he)
  · exact heq
  exact False.elim ((h y x hy hgt).ne he.symm)

theorem share_sum {q : ℕ} {γ : YoungDiagram} (hr : 10 < q)
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q) :
    let Z := fullStrip γ
    let T := Z.image (shift q)
    ∑ u ∈ Z, share (position T (shift q u)) ≤ 1 := by
  intro Z T
  have hi := shift_inj hr hc hw (isLegalRemoval_fullStrip γ)
  rw [← sum_image hi (f := fun t => share (position T t)), ← sum_image (position_inj T)]
  have h : ∑ j ∈ range 3, share j = 1 := by decide +kernel
  rw [← h]
  apply le_trans (b := ∑ j ∈ (T.image (position T)).filter (· < 3), share j)
  · rw [sum_filter_of_ne (fun i _ hne => by
          by_contra! hge
          exact hne (by simp only [share]; split_ifs <;> first | omega | rfl))]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr (mem_filter.mp h).2)
    (fun j _ _ => share_nonneg j)

theorem almost_factor_nonneg {q : ℕ} {γ : YoungDiagram} {Y S : Finset (ℕ × ℕ)}
    (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 = q)
    (hk : Y.card = q - 1) (hs : IsLegalRemoval γ S) : 0 ≤ markedContractionFactor q Y S := by
  unfold markedContractionFactor
  split
  · rename_i hy
    have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw.le
    have hsw : 0 ≤ sliceWeight Y S := by
      by_cases he : S.card = q
      · rw [eq_fullStrip_of_card_eq hs (he.trans hw.symm)] at hy ⊢
        exact Rat.cast_nonneg (K := ℝ) |>.mp (weight_nonneg (mem_powersetCard.mpr ⟨hy,hk⟩))
      have h : Y = S := eq_of_subset_of_card_le hy (by omega)
      simp [h, sliceWeight]
    refine mul_nonneg hsw (prod_nonneg fun x hx => ?_)
    have := shift_spec hc le_rfl hw.le hs x (hy hx)
    apply div_nonneg
    · exact_mod_cast (by omega : (0 : ℤ) ≤ 2*q - S.card + boxContent x)
    exact_mod_cast (by omega : (0 : ℤ) ≤ q + boxContent x)
  exact le_rfl

end LiebAll.Rank

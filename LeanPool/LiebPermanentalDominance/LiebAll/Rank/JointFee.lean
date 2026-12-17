/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointRoot
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthCertificate
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthProduct
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # The share of a target bought by its own marked contraction -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

variable {q r k i : ℕ} {γ : YoungDiagram} {S Y : Finset (ℕ × ℕ)}

/-- The rational charge that converts reflected subset coefficients to the normalized strip scale. -/
def fee (q k : ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  (S.card.choose k : ℚ)^2 / reflCoeff S k q / q.choose S.card *
    ∏ x ∈ S, ((q : ℚ) + boxContent x)

theorem contraction_nonneg (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) (Y : Finset (ℕ × ℕ)) : 0 ≤ markedContractionFactor q Y S := by
  unfold markedContractionFactor
  split
  · rename_i hy
    have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
    refine mul_nonneg (Rat.cast_nonneg.mp
      (slice_nonneg (boxContent_injOn_of_isLegalRemoval hs) hy)) (prod_nonneg fun x hx => ?_)
    have := shift_spec hc le_rfl hw hs x (hy hx)
    apply div_nonneg
    · exact_mod_cast (by omega : (0 : ℤ) ≤ 2*q - S.card + boxContent x)
    exact_mod_cast (by omega : (0 : ℤ) ≤ q + boxContent x)
  exact le_rfl

theorem front_pos (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) : 0 < ∏ x ∈ S, ((q : ℚ) + boxContent x) := by
  refine prod_pos fun x hx => ?_
  have := shift_spec hc le_rfl hw hs x hx
  exact_mod_cast (by omega : (0 : ℤ) < q + boxContent x)

theorem own_contraction (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) :
    (∏ x ∈ S, ((q : ℚ) + boxContent x)) * markedContractionFactor q S S =
      ∏ x ∈ S, ((q : ℚ) + (q-S.card : ℕ) + boxContent x) := by
  have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  simp only [markedContractionFactor,Subset.refl,ite_true,sliceWeight,Finset.sdiff_self,
    prod_empty,prod_const_one,one_mul,← prod_mul_distrib]
  refine prod_congr rfl fun x hx => ?_
  have := shift_spec hc le_rfl hw hs x hx
  have h : (q : ℚ) + boxContent x ≠ 0 := by exact_mod_cast (by omega : (q : ℤ) + boxContent x ≠ 0)
  rw [mul_div_cancel₀ _ h]
  exact_mod_cast (by omega : 2 * (q : ℤ) - S.card + boxContent x =
    (q : ℤ) + (q-S.card : ℕ) + boxContent x)

theorem refl_pos_of_legal (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) (hk : k ≤ S.card) : 0 < reflCoeff S k q :=
  reflCoeff_pos (boxContent_injOn_of_isLegalRemoval hs)
    (fun x hx => (below_width hs x hx).trans_le (Nat.cast_le.mpr hw)) hk

theorem fee_nonneg (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) (hk : k ≤ S.card) : 0 ≤ fee q k S :=
  mul_nonneg (div_nonneg (div_nonneg (sq_nonneg _) (refl_pos_of_legal hw hs hk).le)
    (Nat.cast_nonneg _)) (front_pos hc hw hs).le

private theorem fee_price {P D I C A B U V E W M F G : ℚ}
    (hi : 0 < I) (hc : 0 < C) (hd : D = I * C) (hu : 0 < U) (hv : 0 < V)
    (he : 0 < E) (h : P * A / B * F / G ≤ W * M) (K : ℚ) :
    (U*V) * (P / D * I * K^2 * A / B * F / G / (U * E * V)) ≤
      (K^2 / E / C * W) * M := by
  rw [hd]
  refine le_trans (b := K^2 / E / C * (P * A / B * F / G)) (le_of_eq ?_) ?_
  · field_simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem fee_bound (hr : 1 ≤ r) (hrq : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) (hk : k ≤ S.card) :
    (up r k * ((q-k).choose (q-S.card) : ℚ)) * widthGain q r S k ≤
      fee q k S * markedContractionFactor q S S := by
  have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  have hd : down q S.card = S.card.factorial * q.choose S.card := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range]
    exact_mod_cast block_prod (fun j => q-j) S.card
  have hu := up_pos hr k
  have he := refl_pos_of_legal hw hs hk
  unfold widthGain negVal fee
  dsimp only
  refine fee_price (Nat.cast_pos.mpr (Nat.factorial_pos S.card))
    (Nat.cast_pos.mpr (Nat.choose_pos hi)) (by exact_mod_cast hd) hu
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) he ?_ _
  rw [own_contraction (hc.trans_lt hrq) hw hs]
  exact widthProduct_le hrq hc hw hs

theorem fees_cover (hr : 1 ≤ r) (hrq : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) (hk : k ≤ i) :
    (up r k * ((q-k).choose (q-i) : ℚ)) *
      (if S.card = i then widthGain q r S k else 0) ≤
        ∑ Y ∈ marks γ (fullStrip γ) i, fee q k Y * markedContractionFactor q Y S := by
  have hpos (Y) (hy : Y ∈ marks γ (fullStrip γ) i) :
      0 ≤ fee q k Y * markedContractionFactor q Y S := by
    obtain ⟨⟨_,he⟩,hY⟩ := marks_mem.mp hy
    exact mul_nonneg (fee_nonneg (hc.trans_lt hrq) hw hY (by omega))
      (contraction_nonneg (hc.trans_lt hrq) hw hs Y)
  split
  · rename_i he
    subst i
    exact le_trans (fee_bound hr hrq hc hw hs hk)
      (single_le_sum hpos (marks_mem.mpr ⟨⟨subset_fullStrip_of_isLegalRemoval hs,rfl⟩,hs⟩))
  rw [mul_zero]
  exact sum_nonneg hpos

end LiebAll.Rank

/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthCertificate
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.MassRules

/-! # Nonnegative Newton expansion of the positive sector value -/

public section

namespace LiebAll.Rank
namespace WidthMass
open Finset Lieb Lieb.Durfee

variable {q r k : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}

private theorem swap_content (x : ℕ × ℕ) : boxContent x.swap = -boxContent x := by
  simp [boxContent]

theorem newton_refl (hk : k ≤ S.card) :
    newtonCoeff q k S = reflCoeff (S.image Prod.swap) (S.card-k) (2*q-(S.card:ℚ)) := by
  rw [newtonCoeff, ite_eq_left hk, reflCoeff, one_div, div_eq_mul_inv, mul_comm]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [reflected, prod_image Prod.swap_injective.injOn]
  congr 1
  exact prod_congr rfl fun x _ => by rw [swap_content]; push_cast; ring

theorem newton_nonneg (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) (k : ℕ) : 0 ≤ newtonCoeff q k S := by
  by_cases hk : k ≤ S.card
  · rw [newton_refl hk]
    apply (reflCoeff_pos _ _ _).le
    · intro x hx y hy h
      obtain ⟨x,hxs,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hys,rfl⟩ := mem_image.mp hy
      rw [swap_content,swap_content,neg_inj] at h
      exact congrArg Prod.swap (boxContent_injOn_of_isLegalRemoval hs hxs hys h)
    · intro x hx
      obtain ⟨x,hxs,rfl⟩ := mem_image.mp hx
      rw [swap_content]
      have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
      have hh := shift_spec hc le_rfl hw hs x hxs
      exact_mod_cast (by omega : -boxContent x < 2*(q:ℤ)-S.card)
    · rw [card_image_of_injective _ Prod.swap_injective]
      exact Nat.sub_le _ _
  · rw [newtonCoeff, ite_eq_right hk]

theorem expansion (hr : 0 < r) (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) :
    posVal q r S = ∑ k ∈ range (q+1), newtonCoeff q k S / (up r k : ℚ) := by
  let P (i : ℕ) := ∏ j ∈ Ico i q, ((r:ℚ)+j)
  have h := dual_skewContentProd_eq_sum_newtonCoeff rfl hc hw hs (r : ℂ)
  rw [dual_skewContentProd_eq rfl hc hw hs] at h
  have h' : P S.card * (∏ x ∈ S, ((r : ℚ) + 2*q - 1 + boxContent x)) =
      ∑ k ∈ range (q+1), P k * newtonCoeff q k S := by
    apply Rat.cast_injective (α := ℂ)
    unfold P
    push_cast
    exact h
  have hp (k : ℕ) (hk : k ≤ q) : (up r q : ℚ) = up r k * P k := by
    rw [up_eq, up_eq]
    exact (prod_range_mul_prod_Ico _ hk).symm
  apply mul_left_cancel₀ (up_pos hr q).ne'
  rw [mul_sum]
  convert h' using 1
  · rw [posVal, hp S.card ((card_le_rowLen_of_isLegalRemoval hs).trans hw), mul_comm,
      ← mul_assoc, div_mul_cancel₀ _ (up_pos hr _).ne', mul_comm]
  · refine sum_congr rfl fun k hk => ?_
    rw [hp k (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_comm, ← mul_assoc,
      div_mul_cancel₀ _ (up_pos hr _).ne', mul_comm]

theorem proper_le (hr : 0 < r) (hc : γ.colLen 0 < q) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) :
    ∑ k ∈ Ico 1 q, newtonCoeff q k S / (up r k : ℚ) ≤ posVal q r S := by
  rw [expansion hr hc hw hs]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_range.mpr ((mem_Ico.mp hk).2.trans (Nat.lt_succ_self _))
  · exact fun k _ _ => div_nonneg (newton_nonneg hc hw hs k) (Nat.cast_nonneg _)

end WidthMass

end LiebAll.Rank

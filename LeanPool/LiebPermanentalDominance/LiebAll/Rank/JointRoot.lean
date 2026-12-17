/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointPrice
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointPrice
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jensen
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # The reciprocal moment in the joint comparison -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix

variable {s n k q : ℕ} {γ : Nat.Partition s}
    {a : (Fin s → Fin (n + 2)) → ℂ} {w : (Fin (n + 2) → Fin (n + 2)) → ℂ}
    {J S : Finset (ℕ × ℕ)}

theorem below_width {α : YoungDiagram} (hS : IsLegalRemoval α S) :
    ∀ x ∈ S, (boxContent x : ℚ) < α.rowLen 0 := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (subset_fullStrip_of_isLegalRemoval hS hx)
  have := mem_range.mp hj
  exact_mod_cast (by unfold boxContent; omega :
    boxContent (α.colLen j - 1,j) < (α.rowLen 0 : ℤ))

private theorem price_factor (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ q)
    (hS : IsLegalRemoval (YoungDiagram.ofPartition γ) S)
    (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hj : J ⊆ S) :
    let α := YoungDiagram.ofPartition γ
    (sliceWeight J S : ℝ) * (stripPrice α S : ℝ) ≤
      (sliceWeight (S \ J) (fullStrip α \ J) : ℝ) * (stripPrice α J : ℝ) *
        (reflected (S \ J) q : ℝ) := by
  intro α
  simp only [← Rat.cast_mul]
  apply Rat.cast_le.mpr
  let Z := fullStrip α
  have hz := boxContent_injOn_of_isLegalRemoval (isLegalRemoval_fullStrip α)
  have hw₁ : 0 ≤ sliceWeight J Z :=
    Rat.cast_nonneg.mp (slice_nonneg hz (subset_fullStrip_of_isLegalRemoval hJ))
  have hw₂ : 0 ≤ sliceWeight (S \ J) (Z \ J) :=
    Rat.cast_nonneg.mp (slice_nonneg (hz.mono (coe_subset.mpr sdiff_subset))
      (sdiff_subset_sdiff (subset_fullStrip_of_isLegalRemoval hS) Subset.rfl))
  have hf : 0 < reflected J (α.rowLen 0) := refl_pos (below_width hJ)
  have hg : reflected (S \ J) (α.rowLen 0) ≤ reflected (S \ J) q :=
    prod_le_prod₀ (fun x hx => (sub_pos.mpr (below_width hS x (mem_sdiff.mp hx).1)).le)
      (fun x _ => sub_le_sub (by exact_mod_cast hw) le_rfl)
  change sliceWeight J S * (sliceWeight S Z * reflected S (α.rowLen 0)) ≤
    sliceWeight (S \ J) (Z \ J) * (sliceWeight J Z * reflected J (α.rowLen 0)) * _
  rw [← mul_assoc,sliceWeight_mul_sliceWeight hj (subset_fullStrip_of_isLegalRemoval hS)]
  have he : reflected S (α.rowLen 0) = reflected (S \ J) (α.rowLen 0) * reflected J (α.rowLen 0) :=
    (prod_sdiff hj).symm
  rw [he]
  calc
    _ = sliceWeight (S \ J) (Z \ J) * (sliceWeight J Z * reflected J (α.rowLen 0)) *
        reflected (S \ J) (α.rowLen 0) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

private theorem root_eq (γ : YoungDiagram) (q k : ℕ) (hS : IsLegalRemoval γ S) :
    (∑ J ∈ marks γ S k, (Real.sqrt (reflected (S \ J) q))⁻¹ *
      ((sliceWeight J S : ℝ) / S.card.choose k)) = recipRoot S k q / S.card.choose k := by
  classical
  rw [recipRoot,sum_div]
  unfold marks
  rw [sum_filter]
  refine sum_congr rfl fun J hj => ?_
  split
  · ring
  · rename_i hn
    rw [sliceWeight_eq_zero_of_not_isLegalRemoval_subset (mem_powersetCard.mp hj).1 hS hn]
    simp

private theorem priced_term {m j b u v c : ℝ} (hm : 0 < m) (hj : 0 < j) (hc : 0 < c)
    (h : b * v ≤ u * j * m) :
    (Real.sqrt m)⁻¹ ^ 2 * (b/c) * (v/j) ≤ u/c := by
  rw [inv_pow,Real.sq_sqrt hm.le]
  field_simp
  linarith only [h]

private theorem joint_finish {c d m root P V : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hm : 0 < m) (hp : 0 ≤ P)
    (h : c ^ 3 / m ≤ root ^ 2) (h' : (root / c) ^ 2 * P ≤ d * (V / c)) :
    c^2 / m * P / d ≤ V := by
  have hh := le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h (sq_nonneg c)) hp) (by rw [← div_pow]; exact h' :
      root ^ 2 / c ^ 2 * P ≤ d * (V/c))
  field_simp at hh ⊢
  linarith only [hh]

theorem joint_root
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hp : IsSymProd w)
    (hS : IsLegalRemoval (YoungDiagram.ofPartition γ) S) (hk : k ≤ S.card) :
    let α := YoungDiagram.ofPartition γ
    let Z := fullStrip α
    (S.card.choose k : ℝ)^2 / (reflCoeff S k (n+2:ℕ) : ℝ) * pool γ a w S /
      (n+2).choose S.card ≤ ∑ J ∈ marks α S k, (sliceWeight (S \ J) (Z \ J) : ℝ) *
        pool γ a w J := by
  intro α Z
  have hi := boxContent_injOn_of_isLegalRemoval hS
  have ht : ∀ x ∈ S, (boxContent x : ℚ) < (n+2:ℕ) :=
    fun x hx => (below_width hS x hx).trans_le (Nat.cast_le.mpr hw)
  have hq := (card_le_rowLen_of_isLegalRemoval hS).trans hw
  have hp' := isSymT_of_isSymProd hp
  have hC : 0 < (S.card.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  refine joint_finish hC (Nat.cast_pos.mpr (Nat.choose_pos hq))
    (Rat.cast_pos.mpr (reflCoeff_pos hi ht hk)) (pool_nonneg hc hw ha hp' hS)
    (recip_square hi ht hk) ?_
  rw [← root_eq _ _ _ hS]
  refine (joint_price hc hw ha hp hS hk _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [sum_div]
  refine sum_le_sum fun J hJ => ?_
  obtain ⟨⟨hj,_⟩,hle⟩ := marks_mem.mp hJ
  have hm : 0 < (reflected (S \ J) (n+2:ℕ) : ℝ) := Rat.cast_pos.mpr
    (refl_pos fun x hx => ht x (mem_sdiff.mp hx).1)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (priced_term hm (Rat.cast_pos.mpr (price_pos hle)) hC
    (price_factor hw hS hle hj)) (pool_nonneg hc hw ha hp' hle)

end LiebAll.Rank

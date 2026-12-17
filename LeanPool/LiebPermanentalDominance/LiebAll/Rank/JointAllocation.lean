/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointMass
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jensen

/-! # Sharing one Newton coefficient among all targets of a fixed size -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix

variable {α : YoungDiagram} {i k q : ℕ}
    {J S Z : Finset (ℕ × ℕ)}

theorem allocation_total (hc : Set.InjOn boxContent Z)
    (hi : i ≤ Z.card) (hw : Z.card ≤ q) (hk : k ≤ i)
    (hj : J ⊆ Z) (hcard : J.card = k) :
    (∑ S ∈ (marks α Z i).filter (J ⊆ ·), (sliceWeight (S \ J) (Z \ J) : ℝ)) ≤
      (q-k).choose (q-i) := by
  have hd : (Z \ J).card = Z.card-k := by rw [card_sdiff_of_subset hj,hcard]
  have hu := hc.mono (coe_subset.mpr (sdiff_subset : Z \ J ⊆ Z))
  let E := (marks α Z i).filter (J ⊆ ·)
  have hs : E.image (· \ J) ⊆ (Z \ J).powersetCard (i-k) := by
    intro X hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hjs⟩ := mem_filter.mp hS
    obtain ⟨⟨hs,he⟩,_⟩ := marks_mem.mp hm
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs Subset.rfl,by
      rw [card_sdiff_of_subset hjs,he,hcard]⟩
  have hinj : Set.InjOn (· \ J) E := by
    intro S hS T hT he
    dsimp only at he
    exact calc
      S = S \ J ∪ J := (sdiff_union_of_subset (mem_filter.mp hS).2).symm
      _ = T \ J ∪ J := by rw [he]
      _ = T := sdiff_union_of_subset (mem_filter.mp hT).2
  have h := sum_le_sum_of_subset_of_nonneg (f := fun X => (sliceWeight X (Z \ J) : ℝ)) hs
    (fun _ h _ => slice_nonneg hu (mem_powersetCard.mp h).1)
  have hsum := congrArg (fun x : ℚ => (x : ℝ)) (sum_sliceWeight_powersetCard hu (by omega : i-k ≤
    (Z \ J).card))
  simp only [Rat.cast_sum,Rat.cast_natCast] at hsum
  rw [sum_image hinj,hsum,hd] at h
  refine h.trans ?_
  rw [show q-i = q-k-(i-k) by omega,Nat.choose_symm (by omega)]
  exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))

theorem allocation_bound (hc : Set.InjOn boxContent Z)
    (hi : i ≤ Z.card) (hw : Z.card ≤ q) (hk : k ≤ i)
    (f : Finset (ℕ × ℕ) → ℝ) (hf : ∀ J ∈ marks α Z k, 0 ≤ f J) :
    (∑ S ∈ marks α Z i, ∑ J ∈ marks α S k, (sliceWeight (S \ J) (Z \ J) : ℝ) * f J) ≤
      ((q-k).choose (q-i) : ℝ) * ∑ J ∈ marks α Z k, f J := by
  have he (S) (hS : S ∈ marks α Z i) : marks α S k = (marks α Z k).filter (· ⊆ S) := by
    have hs := (marks_mem.mp hS).1.1
    ext J
    simp only [mem_filter,marks_mem]
    exact ⟨fun ⟨⟨h,t⟩,u⟩ => ⟨⟨⟨h.trans hs,t⟩,u⟩,h⟩,fun ⟨⟨⟨_,t⟩,u⟩,h⟩ => ⟨⟨h,t⟩,u⟩⟩
  simp_rw [sum_congr (rfl : marks α Z i = _) (fun S hS => show
    (∑ J ∈ marks α S k, (sliceWeight (S \ J) (Z \ J) : ℝ) * f J) = _ from
      by rw [he S hS,sum_filter])]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun J hj => ?_
  rw [← sum_filter,← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (allocation_total hc hi hw hk (marks_mem.mp hj).1.1 (marks_mem.mp hj).1.2) (hf J hj)

end LiebAll.Rank

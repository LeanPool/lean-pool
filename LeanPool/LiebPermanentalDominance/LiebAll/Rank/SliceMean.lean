/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Gain

/-!
# The first moment of the contents under the slice weights

Inserting a new cell shifts the first moment of singleton weights by its content
plus the old size. We then condition a singleton on a larger slice.
-/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

private theorem singleton_mass {S : Finset (ℕ × ℕ)} (hi : Set.InjOn boxContent S) :
    ∑ x ∈ S, sliceWeight {x} S = (S.card : ℚ) := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  have he : S.powersetCard 1 = S.image (fun x => {x}) := by
    ext T
    rw [mem_powersetCard, mem_image, card_eq_one]
    constructor
    · rintro ⟨hs,x,rfl⟩
      exact ⟨x,singleton_subset_iff.mp hs,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨singleton_subset_iff.mpr hx,x,rfl⟩
  have hs := sum_sliceWeight_powersetCard hi (show 1 ≤ S.card from card_pos.mpr h)
  rw [he, sum_image (fun _ _ _ _ he => singleton_inj.mp he), Nat.choose_one_right] at hs
  exact hs

theorem singleton_first_moment {S : Finset (ℕ × ℕ)} (hi : Set.InjOn boxContent S) :
    ∑ x ∈ S, sliceWeight {x} S * (boxContent x : ℚ) =
      (∑ x ∈ S, (boxContent x : ℚ)) + S.card * ((S.card : ℚ)-1) / 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hi' := hi.mono (coe_subset.mpr (subset_insert a S))
    have h (x : ℕ × ℕ) (hx : x ∈ S) :
        sliceWeight {x} (insert a S) * ((boxContent x : ℚ) - boxContent a) =
          sliceWeight {x} S * (boxContent x : ℚ) + sliceWeight {x} S * (1 - boxContent a) := by
      have hne : x ≠ a := by rintro rfl; exact ha hx
      have hc : (boxContent x : ℚ) - boxContent a ≠ 0 := sub_ne_zero.mpr
        (fun e => hne (hi (mem_insert_of_mem hx) (mem_insert_self _ _) (Int.cast_injective e)))
      have he : insert a S \ {x} = insert a (S \ {x}) := by ext; simp; grind
      rw [sliceWeight, sliceWeight, prod_singleton, prod_singleton, he,
        prod_insert (fun h => ha (mem_sdiff.mp h).1)]
      field_simp
      ring
    have hsum := sum_congr (s₁ := S) rfl h
    simp only [mul_sub, sum_sub_distrib, sum_add_distrib, ← sum_mul, singleton_mass hi'] at hsum
    have hmass := singleton_mass hi
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at hmass
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linear_combination hsum + (boxContent a : ℚ) * hmass + ih hi'

theorem slice_factor {S J : Finset (ℕ × ℕ)} {x : ℕ × ℕ} (hj : J ⊆ S) (hx : x ∈ J) :
    sliceWeight J S * sliceWeight {x} J =
    sliceWeight {x} S * sliceWeight (J.erase x) (S.erase x) := by
  have he : S.erase x \ J.erase x = S \ J := by
    ext y
    simp only [mem_sdiff, mem_erase]
    grind
  have hsd : S \ {x} = (S \ J) ∪ (J \ {x}) := by
    ext y
    simp only [mem_sdiff, mem_union, mem_singleton]
    grind
  have hd : Disjoint (S \ J) (J \ {x}) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  simp only [sliceWeight, prod_singleton, he, hsd, prod_union hd]
  rw [← mul_prod_erase J _ hx]
  ring

private theorem sum_over_slices {S : Finset (ℕ × ℕ)} {k : ℕ}
    (f : Finset (ℕ × ℕ) → ℕ × ℕ → ℚ) :
    ∑ J ∈ S.powersetCard (k+1), ∑ x ∈ J, f J x =
      ∑ x ∈ S, ∑ K ∈ (S.erase x).powersetCard k, f (insert x K) x := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,x⟩ hp
    obtain ⟨hJ,hx⟩ := mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hJ
    refine mem_sigma.mpr ⟨hs hx,mem_powersetCard.mpr ⟨erase_subset_erase _ hs, ?_⟩⟩
    exact Nat.succ.inj ((card_erase_add_one hx).trans hc)
  · rintro ⟨x,K⟩ hp
    obtain ⟨hx,hK⟩ := mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hK
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx (hs.trans (erase_subset _ _)),
      ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hs h)), hc]
  · rintro ⟨J,x⟩ hp
    simp only [insert_erase (mem_sigma.mp hp).2]
  · rintro ⟨x,K⟩ hp
    have hs := (mem_powersetCard.mp (mem_sigma.mp hp).2).1
    simp only [erase_insert (show x ∉ K from fun h => notMem_erase _ _ (hs h))]
  rintro ⟨J,x⟩ hp
  rw [insert_erase (mem_sigma.mp hp).2]

theorem slice_first_moment {S : Finset (ℕ × ℕ)} {k : ℕ}
    (hi : Set.InjOn boxContent S) (hk : k + 1 ≤ S.card) :
    ∑ J ∈ S.powersetCard (k+1), sliceWeight J S * ∑ x ∈ J, (boxContent x : ℚ) =
      ((S.card-1).choose k : ℚ) *
        ((∑ x ∈ S, (boxContent x : ℚ)) + S.card * ((S.card : ℚ)-1) / 2) -
        (S.card.choose (k+1) : ℚ) * (k+1) * k / 2 := by
  let f (J : Finset (ℕ × ℕ)) (x : ℕ × ℕ) :=
    sliceWeight J S * (sliceWeight {x} J * (boxContent x : ℚ))
  have h₁ : ∑ J ∈ S.powersetCard (k+1), ∑ x ∈ J, f J x =
      (∑ J ∈ S.powersetCard (k+1), sliceWeight J S * ∑ x ∈ J, (boxContent x : ℚ)) +
        (S.card.choose (k+1) : ℚ) * ((k+1) * k / 2) := by
    rw [← sum_sliceWeight_powersetCard hi hk, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hJ
    unfold f
    rw [← mul_sum, singleton_first_moment (hi.mono (coe_subset.mpr hs)), hc]
    push_cast
    ring
  have h₂ : ∑ x ∈ S, ∑ K ∈ (S.erase x).powersetCard k, f (insert x K) x =
      ((S.card-1).choose k : ℚ) * ∑ x ∈ S, sliceWeight {x} S * (boxContent x : ℚ) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← card_erase_of_mem hx,
      ← sum_sliceWeight_powersetCard (hi.mono (coe_subset.mpr (erase_subset x S)))
        (by rw [card_erase_of_mem hx]; omega), sum_mul]
    refine sum_congr rfl fun K hK => ?_
    have hs := (mem_powersetCard.mp hK).1
    have hne : x ∉ K := fun h => notMem_erase _ _ (hs h)
    unfold f
    rw [← mul_assoc, slice_factor (insert_subset hx (hs.trans (erase_subset _ _)))
      (mem_insert_self _ _), erase_insert hne]
    ring
  rw [sum_over_slices f, h₂, singleton_first_moment hi] at h₁
  linear_combination -h₁

end LiebAll.Rank

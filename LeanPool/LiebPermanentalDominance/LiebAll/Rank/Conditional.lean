/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jensen
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jensen

/-! # Refinement by conditioning on the first removed site -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

private theorem sum_real_slices {S : Finset (ℕ × ℕ)} {k : ℕ}
    (f : Finset (ℕ × ℕ) → ℕ × ℕ → ℝ) :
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

variable {S : Finset (ℕ × ℕ)} {q k : ℕ} {t : ℚ}

private theorem singleton_real {J : Finset (ℕ × ℕ)} (hi : Set.InjOn boxContent J) :
    ∑ x ∈ J, (sliceWeight {x} J : ℝ) = J.card := by
  rcases J.eq_empty_or_nonempty with rfl | h
  · simp
  have he : J.powersetCard 1 = J.image (fun x => {x}) := by
    ext T
    rw [mem_powersetCard, mem_image, card_eq_one]
    constructor
    · rintro ⟨hs,x,rfl⟩
      exact ⟨x,singleton_subset_iff.mp hs,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨singleton_subset_iff.mpr hx,x,rfl⟩
  have hs := sum_sliceWeight_powersetCard hi (show 1 ≤ J.card from card_pos.mpr h)
  rw [he, sum_image (fun _ _ _ _ he => singleton_inj.mp he), Nat.choose_one_right] at hs
  rw [← Rat.cast_sum,hs,Rat.cast_natCast]

theorem condition_root (hi : Set.InjOn boxContent S) (k : ℕ) (t : ℚ) :
    ((k+1 : ℕ) : ℝ) * recipRoot S (k+1) t =
      ∑ x ∈ S, (sliceWeight {x} S : ℝ) * recipRoot (S.erase x) k t := by
  let f (J : Finset (ℕ × ℕ)) (x : ℕ × ℕ) :=
    (sliceWeight J S : ℝ) * sliceWeight {x} J / Real.sqrt (reflected (S \ J) t)
  have he : ∑ J ∈ S.powersetCard (k+1), ∑ x ∈ J, f J x =
      ((k+1 : ℕ) : ℝ) * recipRoot S (k+1) t := by
    rw [recipRoot, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
    unfold f
    rw [← sum_div, ← mul_sum, singleton_real (hi.mono (coe_subset.mpr hj)), hc]
    ring
  rw [← he, sum_real_slices]
  refine sum_congr rfl fun x hx => ?_
  rw [recipRoot, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  have hs := (mem_powersetCard.mp hK).1
  have hne : x ∉ K := fun h => notMem_erase _ _ (hs h)
  have hj : insert x K ⊆ S := insert_subset hx (hs.trans (erase_subset _ _))
  have hsd : S \ insert x K = S.erase x \ K := by ext; simp; grind
  unfold f
  rw [← Rat.cast_mul,slice_factor hj (mem_insert_self x K), erase_insert hne, hsd, Rat.cast_mul,
    mul_div_assoc]

theorem conditional_root (hi : Set.InjOn boxContent S) (ht : ∀ x ∈ S, (boxContent x : ℚ) < t)
    (hk : k + 1 ≤ S.card) (u : ℕ × ℕ → ℚ)
    (hu : ∀ x ∈ S, 0 ≤ u x ∧ (u x) ^ 2 * reflCoeff (S.erase x) k t ≤
      ((S.card - 1).choose k : ℚ) ^ 3) :
    ((∑ x ∈ S, sliceWeight {x} S * u x : ℚ) : ℝ) ≤
      ((k+1 : ℕ) : ℝ) * recipRoot S (k+1) t := by
  rw [condition_root hi, Rat.cast_sum]
  refine sum_le_sum fun x hx => ?_
  rw [Rat.cast_mul]
  have hi' := hi.mono (coe_subset.mpr (erase_subset x S))
  have ht' : ∀ y ∈ S.erase x, (boxContent y : ℚ) < t := fun y hy => ht y (mem_erase.mp hy).2
  have hk' : k ≤ (S.erase x).card := by rw [card_erase_of_mem hx]; omega
  apply mul_le_mul_of_nonneg_left _ (slice_nonneg hi (singleton_subset_iff.mpr hx))
  have hn : 0 ≤ recipRoot (S.erase x) k t :=
    sum_nonneg fun _ h => div_nonneg (slice_nonneg hi' (mem_powersetCard.mp h).1)
      (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ hn
  refine le_trans ?_ (recip_square hi' ht' hk')
  apply (le_div_iff₀ (Rat.cast_pos.mpr (reflCoeff_pos hi' ht' hk'))).mpr
  rw [card_erase_of_mem hx]
  exact_mod_cast (hu x hx).2

theorem root_relation (ht : ∀ x ∈ S, (boxContent x : ℚ) < q) (k : ℕ) :
    rootSum q k S = recipRoot S k q * Real.sqrt (reflected S q) := by
  rw [rootSum,recipRoot,sum_mul]
  refine sum_congr rfl fun J hJ => ?_
  have hj := (mem_powersetCard.mp hJ).1
  have he : reflected S q = reflected (S \ J) q * reflected J q := (prod_sdiff hj).symm
  have hp : 0 < (reflected (S \ J) q : ℝ) :=
    Rat.cast_pos.mpr (refl_pos fun x hx => ht x (mem_sdiff.mp hx).1)
  rw [he, Rat.cast_mul, Real.sqrt_mul hp.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
  simp only [reflected,Rat.cast_prod,Rat.cast_sub,Rat.cast_natCast,Rat.cast_intCast]

theorem root_transfer (ht : ∀ x ∈ S, (boxContent x : ℚ) < q) {D : ℚ}
    (h : (D : ℝ) * q.choose k ≤ (recipRoot S k q) ^ 2) :
    (D : ℝ) * (∏ x ∈ S, ((q : ℝ) - boxContent x)) * q.choose k ≤ (rootSum q k S)^2 := by
  have hp : 0 < (reflected S q : ℝ) := Rat.cast_pos.mpr (refl_pos ht)
  rw [root_relation ht, mul_pow, Real.sq_sqrt hp.le, mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hp.le)
  simp only [reflected,Rat.cast_prod,Rat.cast_sub,Rat.cast_natCast,Rat.cast_intCast,le_refl]

end LiebAll.Rank

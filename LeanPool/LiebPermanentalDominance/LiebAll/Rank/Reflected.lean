/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SliceMean
public import Mathlib.Algebra.Group.ForwardDiff
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SliceMean

/-! # Forward differences at the reflected contents

The first forward difference deletes one site with its singleton weight.
Iteration gives the weighted complementary products by the slice factorization.
-/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The product of the factors t minus box content over all selected cells. -/
@[expose] def reflected (S : Finset (ℕ × ℕ)) (t : ℚ) := ∏ x ∈ S, (t - boxContent x)

private theorem reflected_insert {a : ℕ × ℕ} {S : Finset (ℕ × ℕ)} (ha : a ∉ S) (t : ℚ) :
    reflected (insert a S) t = (t - boxContent a) * reflected S t :=
  prod_insert ha

private theorem reflected_step {a : ℕ × ℕ} {S : Finset (ℕ × ℕ)} (ha : a ∉ S)
    (hi : Set.InjOn boxContent (↑(insert a S) : Set (ℕ × ℕ))) (t : ℚ) (x : ℕ × ℕ) (hx : x ∈ S) :
    sliceWeight {x} (insert a S) * reflected ((insert a S).erase x) t =
    (t+1-boxContent a) * (sliceWeight {x} S * reflected (S.erase x) t) +
      (sliceWeight {x} (insert a S) - sliceWeight {x} S) * reflected S t := by
  have hne : x ≠ a := by rintro rfl; exact ha hx
  have hc : (boxContent x : ℚ) - boxContent a ≠ 0 := sub_ne_zero.mpr
    (fun e => hne (hi (mem_insert_of_mem hx) (mem_insert_self _ _) (Int.cast_injective e)))
  have he : insert a S \ {x} = insert a (S \ {x}) := by ext; simp; grind
  have hR : reflected S t = (t - boxContent x) * reflected (S.erase x) t := by
    exact (mul_prod_erase S (fun y => t - (boxContent y : ℚ)) hx).symm
  rw [erase_insert_of_ne hne.symm, reflected_insert (fun h => ha (mem_erase.mp h).2), hR,
    sliceWeight, sliceWeight, prod_singleton, prod_singleton, he,
    prod_insert (fun h => ha (mem_sdiff.mp h).1)]
  field_simp
  ring

theorem reflected_diff {S : Finset (ℕ × ℕ)} (hi : Set.InjOn boxContent S) (t : ℚ) :
    fwdDiff 1 (reflected S) t =
      ∑ x ∈ S, sliceWeight {x} S * reflected (S.erase x) t := by
  induction S using Finset.induction_on with
  | empty => simp [fwdDiff, reflected]
  | @insert a S ha ih =>
    have hi' := hi.mono (coe_subset.mpr (subset_insert a S))
    have hsum := sum_congr (s₁ := S) rfl (reflected_step ha hi t)
    rw [sum_add_distrib, ← mul_sum, ← ih hi', ← sum_mul, sum_sub_distrib,
      singleton_mass hi'] at hsum
    have he := singleton_mass hi
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at he
    rw [sum_insert ha, erase_insert ha, hsum]
    simp only [fwdDiff, reflected_insert ha]
    linear_combination -reflected S t * he

private theorem reflected_shift {S : Finset (ℕ × ℕ)} (hi : Set.InjOn boxContent S)
    (k : ℕ) (t : ℚ) :
    (fwdDiff 1)^[k+1] (reflected S) t =
      ∑ x ∈ S, sliceWeight {x} S * (fwdDiff 1)^[k] (reflected (S.erase x)) t := by
  rw [Function.iterate_succ_apply, fwdDiff_iter_eq_sum_shift]
  simp_rw [reflected_diff hi, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [fwdDiff_iter_eq_sum_shift,mul_sum]
  exact sum_congr rfl fun i _ => by simp only [zsmul_eq_mul]; ring

theorem reflected_iter {S : Finset (ℕ × ℕ)} (hi : Set.InjOn boxContent S)
    (k : ℕ) (t : ℚ) :
    (fwdDiff 1)^[k] (reflected S) t =
      (k.factorial : ℚ) * ∑ J ∈ S.powersetCard k, sliceWeight J S * reflected (S \ J) t := by
  induction k generalizing S with
  | zero => simp [sliceWeight]
  | succ k ih =>
    let f (J : Finset (ℕ × ℕ)) (x : ℕ × ℕ) :=
      sliceWeight J S * sliceWeight {x} J * reflected (S \ J) t
    have he : ∑ J ∈ S.powersetCard (k+1), ∑ x ∈ J, f J x = ((k+1 : ℕ) : ℚ) *
        ∑ J ∈ S.powersetCard (k+1), sliceWeight J S * reflected (S \ J) t := by
      rw [mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
      unfold f
      rw [← sum_mul, ← mul_sum, singleton_mass (hi.mono (coe_subset.mpr hj)), hc]
      ring
    rw [reflected_shift hi, Nat.factorial_succ, Nat.cast_mul, mul_comm _ (k.factorial : ℚ),
      mul_assoc, ← he, sum_over_slices, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [ih (hi.mono (coe_subset.mpr (erase_subset x S))), mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun K hK => ?_
    have hs := (mem_powersetCard.mp hK).1
    have hne : x ∉ K := fun h => notMem_erase _ _ (hs h)
    have hj : insert x K ⊆ S := insert_subset hx (hs.trans (erase_subset _ _))
    have hsd : S \ insert x K = S.erase x \ K := by ext; simp; grind
    unfold f
    rw [slice_factor hj (mem_insert_self x K),
      erase_insert hne, hsd, mul_assoc]

end LiebAll.Rank

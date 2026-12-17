/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveAudit

/-! # Conditional gains for either choice of the first row -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee

variable {S : Finset (ℕ × ℕ)} {b k : ℕ} {f : ℕ × ℕ → ℕ}

theorem estimate_bound (T : Finset ℕ) (b k x : ℕ) :
    0 ≤ estimate T b (k+1) x ∧
    (estimate T b (k+1) x)^2 * moment (T.erase x) b k ≤ (((11 : ℕ).choose k : ℚ))^3 := by
  simp only [estimate,Nat.add_sub_cancel]
  split
  · simp
  split
  · exact ⟨by positivity,by assumption⟩
  · simp

theorem shifted_moment (hb : b ≤ 1) (hi : Set.InjOn f S)
    (hf : ∀ x ∈ S, (f x : ℤ) = 11 - b + boxContent x)
    (ht : ∀ x ∈ S, (boxContent x : ℚ) < 12) (k : ℕ) :
    moment (S.image f) b k = reflCoeff S k 12 := by
  rw [moment,reflCoeff]
  congr 1
  refine sum_congr rfl fun i _ => congrArg ((-1 : ℚ)^(k-i) * (k.choose i) * ·) ?_
  rw [reflected, prod_image hi,Nat.cast_prod]
  refine prod_congr rfl fun x hx => ?_
  have h := hf x hx
  have h' : boxContent x < 12 := by exact_mod_cast ht x hx
  exact_mod_cast (by omega : ((23-b+i-f x : ℕ) : ℤ) = 12+i-boxContent x)

theorem shifted_sw (hi : Set.InjOn f S) (hf : ∀ x ∈ S, (f x : ℤ) = 11 - b + boxContent x)
    {x : ℕ × ℕ} (hx : x ∈ S) : sw {f x} (S.image f) = sliceWeight {x} S := by
  have hs : ({x} : Finset _) ⊆ S := singleton_subset_iff.mpr hx
  rw [← image_singleton,sw,← image_sdiff_of_injOn hi hs, prod_image (hi.mono (coe_subset.mpr hs))]
  refine prod_congr rfl fun y hy => ?_
  rw [prod_image (hi.mono (coe_subset.mpr sdiff_subset))]
  refine prod_congr rfl fun z hz => ?_
  have h : (f y : ℚ) - f z = (boxContent y : ℚ) - boxContent z := by
    exact_mod_cast (by have := hf y (hs hy); have := hf z (mem_sdiff.mp hz).1; omega :
      (f y : ℤ) - f z = boxContent y - boxContent z)
  rw [h]

theorem gain_bound (hb : b ≤ 1) (hi : Set.InjOn f S)
    (hf : ∀ x ∈ S, (f x : ℤ) = 11 - b + boxContent x)
    (ht : ∀ x ∈ S, (boxContent x : ℚ) < 12)
    (hc : Set.InjOn boxContent S) (hsize : S.card = 12) (hk : 0 < k) (hk' : k ≤ 12) :
    (gain (S.image f) b k : ℝ) * (∏ x ∈ S, ((12 : ℝ) - boxContent x)) *
      (12 : ℕ).choose k ≤ (rootSum 12 k S)^2 := by
  cases k with
  | zero => omega
  | succ k =>
    let T := S.image f
    let u := fun x => estimate T b (k+1) (f x)
    have he : ∀ x ∈ S, 0 ≤ u x ∧ (u x)^2 * reflCoeff (S.erase x) k 12 ≤
        ((S.card-1).choose k : ℚ)^3 := by
      intro x hx
      have hsub := erase_subset x S
      have h1 : (S.erase x).image f = T.erase (f x) := by
        rw [← sdiff_singleton_eq_erase,← sdiff_singleton_eq_erase,← image_singleton,
          image_sdiff_of_injOn hi (singleton_subset_iff.mpr hx)]
      rw [← shifted_moment hb (hi.mono (coe_subset.mpr hsub)) (fun y hy => hf y (hsub hy))
        (fun y hy => ht y (hsub hy)),h1,hsize]
      exact estimate_bound T b k (f x)
    have hh := conditional_root hc ht (by omega : k+1 ≤ S.card) u he
    have hn : 0 ≤ ∑ x ∈ S, sliceWeight {x} S * u x :=
      sum_nonneg fun _ hx => mul_nonneg
        (Rat.cast_nonneg.mp (slice_nonneg hc (singleton_subset_iff.mpr hx))) (he _ hx).1
    have hs : (∑ y ∈ T, if y+1 ∈ T then 0 else sw {y} T * estimate T b (k+1) y) =
        ∑ x ∈ S, sliceWeight {x} S * u x := by
      unfold T u
      rw [sum_image hi]
      refine sum_congr rfl fun x hx => ?_
      rw [shifted_sw hi hf hx]
      split
      · rename_i hm; simp only [estimate,T,hm,ite_true,mul_zero]
      · rfl
    have hp : 0 < (((12 : ℕ).choose (k+1)) : ℝ) := by exact_mod_cast Nat.choose_pos hk'
    apply root_transfer (q := 12) (by simpa using ht)
    rw [gain,hs,Rat.cast_div,Rat.cast_natCast,div_mul_cancel₀ _ hp.ne',Rat.cast_pow,Rat.cast_div,
      Rat.cast_natCast]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity),mul_comm]
    simpa using hh

end LiebAll.Rank.Twelve

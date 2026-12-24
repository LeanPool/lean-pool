/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Reflected

/-! # A reciprocal-square-root bound for a family of reflected slices -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The Newton coefficient of the reflected content polynomial at shift t. -/
@[expose] def reflCoeff (S : Finset (ℕ × ℕ)) (k : ℕ) (t : ℚ) : ℚ :=
  (∑ i ∈ range (k+1), (-1 : ℚ)^(k-i) * (k.choose i) * reflected S (t+i)) / k.factorial

theorem reflCoeff_eq {S : Finset (ℕ × ℕ)} (hi : Set.InjOn boxContent S) (k : ℕ) (t : ℚ) :
    reflCoeff S k t = ∑ J ∈ S.powersetCard k, sliceWeight J S * reflected (S \ J) t := by
  rw [reflCoeff, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    mul_comm _ (k.factorial : ℚ),
    ← reflected_iter hi, fwdDiff_iter_eq_sum_shift]
  simp [zsmul_eq_mul]

/-- The reciprocal-root average over complements of marked subsets. -/
noncomputable def recipRoot (S : Finset (ℕ × ℕ)) (k : ℕ) (t : ℚ) : ℝ :=
  ∑ J ∈ S.powersetCard k, (sliceWeight J S : ℝ) / Real.sqrt (reflected (S \ J) t)

theorem slice_nonneg {S : Finset (ℕ × ℕ)} (hi : Set.InjOn boxContent S)
    {J : Finset (ℕ × ℕ)} (hj : J ⊆ S) :
    0 ≤ (sliceWeight J S : ℝ) := by
  apply Rat.cast_nonneg.mpr
  refine prod_nonneg fun x hx => prod_nonneg fun y hy => ?_
  have hne : boxContent x ≠ boxContent y := fun h =>
    (mem_sdiff.mp hy).2 ((hi (hj hx) (mem_sdiff.mp hy).1 h) ▸ hx)
  let z := boxContent x - boxContent y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have he : ((boxContent x : ℚ)-boxContent y) = z := by simp [z]
  rw [he, ← div_self (Int.cast_ne_zero.mpr hz : (z : ℚ) ≠ 0)]
  rw [div_self (Int.cast_ne_zero.mpr hz), show (1 : ℚ) + 1 / z = (z+1 : ℚ)/z by
    have h : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    field_simp]
  rcases lt_or_gt_of_ne hz with h|h
  · exact div_nonneg_of_nonpos (by exact_mod_cast (by omega : z+1 ≤ 0)) (by exact_mod_cast h.le)
  exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ z+1)) (by exact_mod_cast h.le)

private theorem recip_tangent {u y : ℝ} (hu : 0 ≤ u) (hy : 0 < y) :
    (3*u - u^3*y)/2 ≤ 1/Real.sqrt y := by
  have hs := Real.sqrt_pos.mpr hy
  apply (le_div_iff₀ hs).mpr
  have he := mul_nonneg (sq_nonneg (1-u*Real.sqrt y)) (by positivity : 0 ≤ 2+u*Real.sqrt y)
  have hh := Real.sq_sqrt hy.le
  have hv : y * Real.sqrt y = (Real.sqrt y)^3 := by rw [pow_succ,Real.sq_sqrt hy.le]
  linear_combination he / 2 - u^3 * hv / 2

variable {S : Finset (ℕ × ℕ)} {k : ℕ} {t : ℚ}

theorem refl_pos (ht : ∀ x ∈ S, (boxContent x : ℚ) < t) : 0 < reflected S t :=
  prod_pos fun x hx => sub_pos.mpr (ht x hx)

theorem recip_ge (hi : Set.InjOn boxContent S) (ht : ∀ x ∈ S, (boxContent x : ℚ) < t)
    (hk : k ≤ S.card) {u : ℝ} (hu : 0 ≤ u)
    (h : u ^ 2 * (reflCoeff S k t : ℝ) ≤ S.card.choose k) :
    S.card.choose k * u ≤ recipRoot S k t := by
  have hc : ∑ J ∈ S.powersetCard k, (sliceWeight J S : ℝ) = S.card.choose k := by
    rw [← Rat.cast_sum,sum_sliceWeight_powersetCard hi hk,Rat.cast_natCast]
  have hm : ∑ J ∈ S.powersetCard k,
      (sliceWeight J S : ℝ) * reflected (S \ J) t = (reflCoeff S k t : ℝ) := by
    rw [reflCoeff_eq hi,Rat.cast_sum]
    simp only [Rat.cast_mul]
  refine le_trans (b := ∑ J ∈ S.powersetCard k,
    (sliceWeight J S : ℝ) * ((3*u-u^3*reflected (S \ J) t)/2)) ?_ ?_
  · calc
      _ ≤ (S.card.choose k * (3*u) - u^3*(reflCoeff S k t : ℝ)) / 2 := by
        nlinarith only [mul_le_mul_of_nonneg_left h hu]
      _ = _ := by
        rw [← hm, ← hc, sum_mul, mul_sum, ← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun _ _ => by ring
  refine sum_le_sum fun J hJ => ?_
  rw [div_eq_mul_one_div (sliceWeight J S : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (recip_tangent hu (Rat.cast_pos.mpr (refl_pos fun x hx => ht x (mem_sdiff.mp hx).1)))
    (slice_nonneg hi (mem_powersetCard.mp hJ).1)

theorem reflCoeff_pos (hi : Set.InjOn boxContent S) (ht : ∀ x ∈ S, (boxContent x : ℚ) < t)
    (hk : k ≤ S.card) : 0 < reflCoeff S k t := by
  rw [reflCoeff_eq hi]
  have hw : 0 < ∑ J ∈ S.powersetCard k, sliceWeight J S := by
    rw [sum_sliceWeight_powersetCard hi hk]
    exact Nat.cast_pos.mpr (Nat.choose_pos hk)
  obtain ⟨J,hJ,hp⟩ : ∃ J ∈ S.powersetCard k, 0 < sliceWeight J S := by
    by_contra! hn
    exact hw.not_ge (sum_nonpos hn)
  refine sum_pos' (fun K hK => mul_nonneg ?_ ?_) ⟨J,hJ,mul_pos hp ?_⟩
  · exact Rat.cast_nonneg (K := ℝ) |>.mp (slice_nonneg hi (mem_powersetCard.mp hK).1)
  · exact (refl_pos fun x hx => ht x (mem_sdiff.mp hx).1).le
  exact refl_pos fun x hx => ht x (mem_sdiff.mp hx).1

theorem recip_square (hi : Set.InjOn boxContent S) (ht : ∀ x ∈ S, (boxContent x : ℚ) < t)
    (hk : k ≤ S.card) :
    ((S.card.choose k : ℝ)^3 / (reflCoeff S k t : ℝ)) ≤ (recipRoot S k t)^2 := by
  let u := Real.sqrt (S.card.choose k / (reflCoeff S k t : ℝ))
  have hpos : 0 < (reflCoeff S k t : ℝ) := Rat.cast_pos.mpr (reflCoeff_pos hi ht hk)
  have he : u^2 = S.card.choose k / (reflCoeff S k t : ℝ) := Real.sq_sqrt (by positivity)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have h := recip_ge hi ht hk hu (by rw [he,div_mul_cancel₀ _ hpos.ne'])
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h 2)
  rw [mul_pow,he]
  ring

end LiebAll.Rank

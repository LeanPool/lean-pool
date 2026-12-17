/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Support

/-!
# Bounding a character moment using the mean size of a support

At step k+1 the mass on permutations that move the last letter is the increment of
the moment. The first moment of the support size is k+1 times that increment.
This gives the additional short-support bound used to propagate the estimates.
-/

public section

namespace Lieb.Tableau
open Finset
variable {n k : ℕ}

/-- The derangement mass, extended by zero for impossible support sizes. -/
@[expose] noncomputable def mass (p : Nat.Partition n) (j : ℕ) : ℝ :=
  if h : j ≤ n then supportMass p h else 0

theorem mass_nonneg (p : Nat.Partition n) (j : ℕ) : 0 ≤ mass p j := by
  unfold mass
  split
  · exact supportMass_nonneg ..
  · exact le_rfl

theorem moment_range (p : Nat.Partition n) (hk : k ≤ n) :
    moment p hk = ∑ j ∈ range (k+1), (k.descFactorial j : ℝ) * mass p j := by
  rw [moment_eq_sum_supportMass, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [mass, dite_eq_left ((Nat.le_of_lt_succ j.isLt).trans hk)]

theorem moment_increment (p : Nat.Partition n) (hk : k + 1 ≤ n) :
    ∑ j ∈ range (k+2), (j : ℝ) * ((Nat.descFactorial (k+1) j : ℝ) * mass p j) =
      (k+1 : ℝ) * (moment p hk - moment p (Nat.le_of_succ_le hk)) := by
  have he : moment p (Nat.le_of_succ_le hk) =
      ∑ j ∈ range (k+2), (k.descFactorial j : ℝ) * mass p j := by
    rw [moment_range, sum_range_succ (n := k+1), Nat.descFactorial_of_lt (Nat.lt_succ_self k)]
    simp
  rw [he, moment_range, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hle : j ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp hj)
  have hd := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.succ_descFactorial k j)
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hd
  linear_combination -mass p j * hd

/-- Truncating after H loses only nonpositive terms in the difference of moments. -/
theorem truncate_moment (p : Nat.Partition n) (hk : k + 1 ≤ n) (H : ℕ) :
    (H+1 : ℝ) * moment p hk - (k+1 : ℝ) * (moment p hk - moment p (Nat.le_of_succ_le hk)) ≤
      ∑ j ∈ range (H+1), (H+1 - j : ℝ) * ((Nat.descFactorial (k+1) j : ℝ) * mass p j) := by
  rw [← moment_increment p hk, moment_range, mul_sum, ← sum_sub_distrib]
  simp only [← sub_mul]
  let f := fun j : ℕ => (H+1 - j : ℝ) * ((Nat.descFactorial (k+1) j : ℝ) * mass p j)
  rcases le_total (H+1) (k+2) with h | h
  · rw [← sum_sdiff (f := f) (range_mono h)]
    apply add_le_of_nonpos_left
    refine sum_nonpos fun j hj => ?_
    have hj' := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hj).2)
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hj'))
    exact mul_nonneg (Nat.cast_nonneg _) (mass_nonneg p j)
  · refine sum_le_sum_of_subset_of_nonneg (range_mono h) ?_
    intro j hj _
    apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hj).le))
    exact mul_nonneg (Nat.cast_nonneg _) (mass_nonneg p j)

/-- A second upper bound given any multiplicative growth bound and bounds for the
derangement masses through H. -/
theorem moment_le_of_mean (p : Nat.Partition n) (hk : k + 1 ≤ n) (H : ℕ)
    {χ : ℝ} (hχ : 0 ≤ χ) (hg : moment p hk ≤ (1 + χ) * moment p (Nat.le_of_succ_le hk))
    (hcut : (k + 1 : ℝ) * χ / (1 + χ) < H + 1)
    (E : ℕ → ℝ) (hE : ∀ j ≤ H, mass p j ≤ E j) :
    moment p hk ≤ (∑ j ∈ range (H+1),
      (H+1 - j : ℝ) * ((Nat.descFactorial (k+1) j : ℝ) * E j)) /
        (H+1 - (k+1 : ℝ) * χ / (1 + χ)) := by
  have hinc : (k+1 : ℝ) * (moment p hk - moment p (Nat.le_of_succ_le hk)) ≤
      (k+1 : ℝ) * χ / (1 + χ) * moment p hk := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1 + χ)]
    linear_combination (k+1 : ℝ) * hg
  rw [le_div_iff₀ (sub_pos.mpr hcut), mul_comm, sub_mul]
  refine (sub_le_sub_left hinc _).trans ((truncate_moment p hk H).trans ?_)
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hE j (Nat.le_of_lt_succ hj')) (Nat.cast_nonneg _))
    (sub_nonneg.mpr (by exact_mod_cast hj'.le))

end Lieb.Tableau

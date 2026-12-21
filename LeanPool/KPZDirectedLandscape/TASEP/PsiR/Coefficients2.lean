/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.NegativeMode
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal

/-! Identification of nonnegative terminal modes with finite Schütz differences. -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

private theorem psiMode_sum_range_choose (t : ℝ) (k : ℕ) {d : ℤ} (hd : 0 ≤ d) :
    (∑ j ∈ Finset.range (d.toNat + 1),
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * poissonCoeff t (d - j)) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * poissonCoeff t (d - j) := by
  by_cases h : d.toNat ≤ k
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro j _ hj
    have hlt : d.toNat < j := by simp only [Finset.mem_range] at hj; omega
    have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    rw [poissonCoeff, ite_eq_right (by omega), mul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hlt : k < j := by simp only [Finset.mem_range] at hj; omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]

private theorem psiMode_reflect_sign (k j : ℕ) (hj : j ≤ k) :
    (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ j := by
  rw [← pow_add, show k + (k - j) = j + 2 * (k - j) by omega, pow_add, pow_mul]
  norm_num

theorem psiMode_nat_eq_schutzF (t : ℝ≥0) (k : ℕ) (y x : ℤ) :
    (2 : ℝ) ^ (x - y) * psiMode t (k : ℤ) y x =
      (-1 : ℝ) ^ k * schutzF (-(k : ℤ)) t (x - y) := by
  by_cases hd : 0 ≤ x + (k : ℤ) - y
  · rw [psiMode, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (x - y) + (y - x) = 0 by omega, zpow_zero, one_mul, schutzF_neg_nat]
    simp_rw [polyChoose_natCast]
    rw [psiMode_sum_range_choose (t : ℝ) k hd, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj hij
      simp only [Finset.mem_range] at hi hj
      omega
    · intro j hj
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact ⟨k - j, Finset.mem_range.mpr (by omega), Nat.sub_sub_self hj'⟩
    · intro j hj
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [← mul_assoc, ← mul_assoc, psiMode_reflect_sign k j hj', Nat.choose_symm hj',
        Nat.cast_sub hj', show x - y + ((k : ℤ) - j) = x + k - y - j by omega]
  · rw [psiMode_eq_zero_of_lt (t : ℝ) (k : ℤ) y x (by omega),
      schutzF_eq_zero_of_lt (by omega : -(k : ℤ) ≤ 0) (by omega : x - y < -(k : ℤ)) t,
      mul_zero, mul_zero]

end KPZDirectedLandscape.TASEP

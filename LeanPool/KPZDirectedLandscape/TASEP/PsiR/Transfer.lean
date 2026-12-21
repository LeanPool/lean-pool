/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients
import Mathlib.Data.Int.Interval

/-! One-step propagation through the strictly descending geometric kernel. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private theorem psiMode_weighted_step (t : ℝ) (k y x z : ℤ) :
    (2 : ℝ) ^ (z - x) * psiMode t (k + 1) y z =
      (2 : ℝ) ^ (z + 1 - x) * psiMode t k y (z + 1) -
        (2 : ℝ) ^ (z - x) * psiMode t k y z := by
  rw [psiMode_succ, mul_sub, ← mul_assoc]
  have hw : (2 : ℝ) ^ (z - x) * 2 = 2 ^ (z + 1 - x) := by
    calc
      _ = (2 : ℝ) ^ (z - x) * 2 ^ (1 : ℤ) := by rw [zpow_one]
      _ = _ := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (z - x) + 1 = z + 1 - x by omega]
  rw [hw]

theorem hasSum_qPower_one_mul_psiMode (t : ℝ) (k y x : ℤ) :
    HasSum (fun z : ℤ => qPower 1 x z * psiMode t (k + 1) y z) (psiMode t k y x) := by
  let L : ℤ := y - (k + 1)
  have hs : HasSum (fun z : ℤ => qPower 1 x z * psiMode t (k + 1) y z)
      (∑ z ∈ Finset.Ico L x, qPower 1 x z * psiMode t (k + 1) y z) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro z hz
    rw [Finset.mem_Ico] at hz
    rcases not_and_or.mp hz with hl | hr
    · rw [psiMode_eq_zero_of_lt t (k + 1) y z (by dsimp [L] at hl; omega), mul_zero]
    · rw [qPower_one, ite_eq_right hr, zero_mul]
  convert hs using 1
  by_cases hx : L ≤ x
  · let n := (x - L).toNat
    have hn : (n : ℤ) = x - L := Int.toNat_of_nonneg (by omega)
    let f (z : ℤ) := (2 : ℝ) ^ (z - x) * psiMode t k y z
    have hReindex :
        (∑ j ∈ Finset.range n, qPower 1 x (L + (j : ℤ)) *
          psiMode t (k + 1) y (L + (j : ℤ))) =
          ∑ z ∈ Finset.Ico L x, qPower 1 x z * psiMode t (k + 1) y z := by
      refine Finset.sum_bij (fun j _ => L + (j : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i _ j _ hij
        omega
      · intro z hz
        obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hz
        have hzcast : ((z - L).toNat : ℤ) = z - L := Int.toNat_of_nonneg (by omega)
        exact ⟨(z - L).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rfl
    have hFirst : f L = 0 := by
      dsimp only [f]
      rw [psiMode_eq_zero_of_lt t k y L (by dsimp [L]; omega), mul_zero]
    have hLast : f (L + (n : ℤ)) = psiMode t k y x := by
      rw [show L + (n : ℤ) = x by omega]
      simp [f]
    rw [← hReindex, ← hLast]
    symm
    calc
      _ = ∑ j ∈ Finset.range n, (f (L + ((j + 1 : ℕ) : ℤ)) - f (L + (j : ℤ))) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [qPower_one, ite_eq_left (by omega), psiMode_weighted_step]
        dsimp only [f]
        rw [show L + ((j + 1 : ℕ) : ℤ) = L + (j : ℤ) + 1 by omega]
      _ = f (L + (n : ℤ)) - f L := by
        simpa only [Nat.cast_zero, add_zero] using
          Finset.sum_range_sub (fun j : ℕ => f (L + (j : ℤ))) n
      _ = _ := by rw [hFirst, sub_zero]
  · rw [psiMode_eq_zero_of_lt t k y x (by dsimp [L] at hx; omega),
      Finset.Ico_eq_empty_of_le (by omega : x ≤ L), Finset.sum_empty]

end KPZDirectedLandscape.TASEP

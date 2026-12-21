/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal

/-! Lower support and the binomial coefficient recurrence for integer terminal modes. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private noncomputable def modeCoeff (t : ℝ) (k d : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (d.toNat + 1), (-1 : ℝ) ^ j * polyChoose k j * poissonCoeff t (d - j)

private theorem modeCoeff_of_neg (t : ℝ) (k : ℤ) {d : ℤ} (h : d < 0) :
    modeCoeff t k d = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [poissonCoeff, ite_eq_right (by omega), mul_zero]

theorem psiMode_eq_zero_of_lt (t : ℝ) (k y x : ℤ) (h : x + k < y) :
    psiMode t k y x = 0 := by
  unfold psiMode
  rw [show (∑ j ∈ Finset.range ((x + k - y).toNat + 1),
    (-1 : ℝ) ^ j * polyChoose k j * poissonCoeff t (x + k - y - j)) =
      modeCoeff t k (x + k - y) from rfl, modeCoeff_of_neg t k (by omega), mul_zero]

private theorem modeCoeff_zero (t : ℝ) (k : ℤ) :
    modeCoeff t k 0 = poissonCoeff t 0 := by
  simp [modeCoeff, polyChoose]

private theorem modeCoeff_pascal_nat (t : ℝ) (k : ℤ) (n : ℕ) :
    modeCoeff t (k + 1) ((n : ℤ) + 1) =
      modeCoeff t k ((n : ℤ) + 1) - modeCoeff t k (n : ℤ) := by
  let d : ℤ := (n : ℤ) + 1
  let a (j : ℕ) := (-1 : ℝ) ^ j * polyChoose k j * poissonCoeff t (d - j)
  let b (j : ℕ) := (-1 : ℝ) ^ j * polyChoose k j * poissonCoeff t ((n : ℤ) - j)
  have hd : d.toNat = n + 1 := by
    rw [show d = ((n + 1 : ℕ) : ℤ) by simp [d], Int.toNat_natCast]
  have hzero : (1 : ℝ) * polyChoose (k + 1) 0 * poissonCoeff t d = a 0 := by
    simp [a, polyChoose]
  have hstep (j : ℕ) :
      (-1 : ℝ) ^ (j + 1) * polyChoose (k + 1) (j + 1) *
        poissonCoeff t (d - ((j + 1 : ℕ) : ℤ)) = a (j + 1) - b j := by
    rw [polyChoose_pascal]
    have hindex : d - ((j : ℤ) + 1) = (n : ℤ) - j := by dsimp [d]; omega
    dsimp [a, b]
    rw [hindex, pow_succ]
    ring
  change modeCoeff t (k + 1) d = modeCoeff t k d - modeCoeff t k (n : ℤ)
  simp only [modeCoeff, hd, Int.toNat_natCast]
  rw [Finset.sum_range_succ' (f := fun j =>
    (-1 : ℝ) ^ j * polyChoose (k + 1) j * poissonCoeff t (d - j))]
  simp only [hstep, pow_zero, Nat.cast_zero, sub_zero, hzero, Finset.sum_sub_distrib]
  change ((∑ j ∈ Finset.range (n + 1), a (j + 1)) -
    ∑ j ∈ Finset.range (n + 1), b j) + a 0 =
      (∑ j ∈ Finset.range (n + 1 + 1), a j) - ∑ j ∈ Finset.range (n + 1), b j
  rw [Finset.sum_range_succ' (f := a)]
  ring

private theorem modeCoeff_pascal (t : ℝ) (k d : ℤ) :
    modeCoeff t (k + 1) (d + 1) = modeCoeff t k (d + 1) - modeCoeff t k d := by
  by_cases hd : 0 ≤ d
  · rw [← Int.toNat_of_nonneg hd]
    exact modeCoeff_pascal_nat t k d.toNat
  · by_cases h : d + 1 = 0
    · rw [h, modeCoeff_zero, modeCoeff_zero, modeCoeff_of_neg t k (by omega), sub_zero]
    · rw [modeCoeff_of_neg t (k + 1) (by omega), modeCoeff_of_neg t k (by omega : d + 1 < 0),
        modeCoeff_of_neg t k (by omega : d < 0), sub_zero]

/-- Multiplication by `1 - w` gives the same spatial difference for every integer mode. -/
theorem psiMode_succ (t : ℝ) (k y x : ℤ) :
    psiMode t (k + 1) y x = 2 * psiMode t k y (x + 1) - psiMode t k y x := by
  change (2 : ℝ) ^ (y - x) * modeCoeff t (k + 1) (x + (k + 1) - y) =
    2 * ((2 : ℝ) ^ (y - (x + 1)) * modeCoeff t k (x + 1 + k - y)) -
      (2 : ℝ) ^ (y - x) * modeCoeff t k (x + k - y)
  rw [show x + (k + 1) - y = x + k - y + 1 by omega, modeCoeff_pascal,
    show x + 1 + k - y = x + k - y + 1 by omega]
  have hweight : (2 : ℝ) * 2 ^ (y - (x + 1)) = 2 ^ (y - x) := by
    calc
      _ = (2 : ℝ) ^ (1 : ℤ) * 2 ^ (y - (x + 1)) := by rw [zpow_one]
      _ = _ := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show 1 + (y - (x + 1)) = y - x by omega]
  rw [← mul_assoc, hweight, mul_sub]

end KPZDirectedLandscape.TASEP

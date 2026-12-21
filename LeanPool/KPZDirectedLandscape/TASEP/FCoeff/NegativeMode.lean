/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs2

/-! Finite differences and lower support for the nonpositive Schütz modes. -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

theorem schutzF_neg_nat (k : ℕ) (t : ℝ≥0) (d : ℤ) :
    schutzF (-(k : ℤ)) t d = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * poissonCoeff t (d + j) := by
  rw [schutzF_nonpos_def (neg_nonpos.mpr (Int.natCast_nonneg k)), neg_neg, Int.toNat_natCast]

private theorem schutzF_nonpos_summand_eq_zero_of_lt {n d : ℤ}
    (hn : n ≤ 0) (hd : d < n) (t : ℝ≥0) (j : ℕ) :
    (-1 : ℝ) ^ j * ((-n).toNat.choose j : ℝ) * poissonCoeff t (d + j) = 0 := by
  by_cases hj : j ≤ (-n).toNat
  · have hjcast : (j : ℤ) ≤ -n := by
      have hcast : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (neg_nonneg.mpr hn)
      exact hcast ▸ (Int.ofNat_le.mpr hj)
    have hneg : ¬ 0 ≤ d + (j : ℤ) := by omega
    rw [poissonCoeff, ite_eq_right hneg, mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj), Nat.cast_zero, mul_zero, zero_mul]

theorem schutzF_eq_zero_of_lt {n d : ℤ} (hn : n ≤ 0) (hd : d < n) (t : ℝ≥0) :
    schutzF n t d = 0 := by
  rw [schutzF_nonpos_def hn]
  exact Finset.sum_eq_zero (fun j _ => schutzF_nonpos_summand_eq_zero_of_lt hn hd t j)

end KPZDirectedLandscape.TASEP

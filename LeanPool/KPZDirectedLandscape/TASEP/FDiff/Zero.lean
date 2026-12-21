/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.PositiveTail2
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.Spatial

/-! At time zero only the zeroth Poisson coefficient survives. This gives
the positive-mode cutoff and the finite signed binomial coefficients used in
the initial condition for the Schütz determinant. See Schütz (2.14). -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

theorem poissonCoeff_time_zero (d : ℤ) :
    poissonCoeff 0 d = if d = 0 then 1 else 0 := by
  by_cases hd : d = 0
  · subst d
    simp [poissonCoeff]
  · rw [ite_eq_right hd]
    by_cases h : 0 ≤ d
    · have hnat : d.toNat ≠ 0 := by omega
      simp only [poissonCoeff, ite_eq_left h, zero_pow hnat, mul_zero, zero_div]
    · rw [poissonCoeff, ite_eq_right h]

theorem schutzF_time_zero_zero_mode (d : ℤ) :
    schutzF 0 0 d = if d = 0 then 1 else 0 := by
  rw [schutzF_zero_mode, NNReal.coe_zero, poissonCoeff_time_zero]

theorem schutzF_time_zero_pos {n : ℤ} (hn : 0 < n) (d : ℤ) :
    schutzF n 0 d = if d ≤ 0 then polyChoose (-d + n - 1) (n.toNat - 1) else 0 := by
  let p : ℕ+ := ⟨n.toNat, by omega⟩
  have hpn : p.val = n.toNat := rfl
  have hs := hasSum_schutzF_pos p 0 d
  have hz : ∀ m : ℕ, m ≠ 0 →
      (if d ≤ (m : ℤ) then poissonCoeff (0 : ℝ≥0) m *
        polyChoose ((m : ℤ) - d + p.val - 1) (p.val - 1) else 0) = 0 := by
    intro m hm
    have hm' : (m : ℤ) ≠ 0 := by omega
    rw [NNReal.coe_zero, poissonCoeff_time_zero, ite_eq_right hm', zero_mul, ite_self]
  have h := hs.unique (hasSum_single 0 hz)
  simpa only [hpn, Int.toNat_of_nonneg hn.le, Int.natCast_zero, Int.toNat_natCast, zero_sub,
    NNReal.coe_zero,
    poissonCoeff_time_zero, ite_true, one_mul] using h

theorem schutzF_time_zero_nonpos {n : ℤ} (hn : n ≤ 0) (d : ℤ) :
    schutzF n 0 d =
      if d ≤ 0 then (-1 : ℝ) ^ (-d).toNat * ((-n).toNat.choose (-d).toNat : ℝ) else 0 := by
  rw [schutzF_nonpos_def hn]
  simp only [NNReal.coe_zero, poissonCoeff_time_zero]
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd]
    have hzero : d + ((-d).toNat : ℤ) = 0 := by omega
    rw [Finset.sum_eq_single (-d).toNat]
    · rw [ite_eq_left hzero, mul_one]
    · intro j _ hj
      rw [ite_eq_right (by omega : d + (j : ℤ) ≠ 0), mul_zero]
    · intro hj
      have hlt : (-n).toNat < (-d).toNat := by
        simpa only [Finset.mem_range, not_lt, Nat.add_one_le_iff] using hj
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun j _ => by
      rw [ite_eq_right (by omega : d + (j : ℤ) ≠ 0), mul_zero]

end KPZDirectedLandscape.TASEP

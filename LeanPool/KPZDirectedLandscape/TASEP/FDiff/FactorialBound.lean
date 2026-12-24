/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-! Factorial series estimates for the Schütz coefficients and their time
derivatives. Polynomial weights can be absorbed by enlarging the time bound. -/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- The factorial term `s ^ m / m!` in the bound for the Schütz kernel. -/
noncomputable def schutzFactorialTerm (s : ℝ) (m : ℕ) : ℝ :=
  s ^ m / (m.factorial : ℝ)

theorem schutzFactorialTerm_nonneg {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    0 ≤ schutzFactorialTerm R m :=
  div_nonneg (pow_nonneg hR _) (Nat.cast_nonneg _)

theorem abs_schutzFactorialTerm_le {s R : ℝ} (h : |s| ≤ R) (m : ℕ) :
    |schutzFactorialTerm s m| ≤ schutzFactorialTerm R m := by
  rw [schutzFactorialTerm, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial),
    schutzFactorialTerm]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (Nat.cast_nonneg _)

theorem schutzFactorialTerm_add_le {R : ℝ} (hR : 0 ≤ R) (a b : ℕ) :
    schutzFactorialTerm R (a + b) ≤ schutzFactorialTerm R a * schutzFactorialTerm R b := by
  have h : (a.factorial : ℝ) * (b.factorial : ℝ) ≤ ((a + b).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  simp only [schutzFactorialTerm, pow_add, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hR _) (pow_nonneg hR _))
    (by positivity) h

theorem summable_schutzFactorialTerm_weighted {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    Summable (fun m : ℕ => (1 + (m : ℝ)) ^ k * schutzFactorialTerm R m) := by
  refine (Real.summable_pow_div_factorial (2 ^ k * R)).of_norm_bounded ?_
  intro m
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
    (schutzFactorialTerm_nonneg hR m))]
  have hm : 1 + (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have hn : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt m.lt_two_pow_self
    rw [add_comm]
    exact_mod_cast hn
  calc
    _ ≤ ((2 : ℝ) ^ m) ^ k * schutzFactorialTerm R m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _)
        (schutzFactorialTerm_nonneg hR m)
    _ = (2 ^ k * R) ^ m / (m.factorial : ℝ) := by
      rw [schutzFactorialTerm, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m k, mul_div_assoc]

theorem poissonCoeff_nat_eq_schutzFactorialTerm (s : ℝ) (m : ℕ) :
    poissonCoeff s (m : ℤ) = Real.exp (-s) * schutzFactorialTerm s m := by
  rw [poissonCoeff, ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast,
    schutzFactorialTerm, mul_div_assoc]

/-- The factor left after stripping the Poisson coefficient from a positive mode. -/
noncomputable def schutzPositiveWeight (n : ℕ+) (d : ℤ) (m : ℕ) : ℝ :=
  if d ≤ (m : ℤ) then polyChoose ((m : ℤ) - d + n.val - 1) (n.val - 1) else 0

theorem schutzPositiveWeight_eq_choose (n : ℕ+) {d : ℤ} {m : ℕ} (hm : d ≤ (m : ℤ)) :
    schutzPositiveWeight n d m =
      (((m - d : ℤ).toNat + (n.val - 1)).choose (n.val - 1) : ℝ) := by
  have hp := n.pos
  have h : (m : ℤ) - d + n.val - 1 =
      ((((m - d : ℤ).toNat + (n.val - 1)) : ℕ) : ℤ) := by omega
  rw [schutzPositiveWeight, ite_eq_left hm, h, polyChoose_natCast]

theorem schutzPositiveWeight_nonneg (n : ℕ+) (d : ℤ) (m : ℕ) :
    0 ≤ schutzPositiveWeight n d m := by
  by_cases hm : d ≤ (m : ℤ)
  · rw [schutzPositiveWeight_eq_choose n hm]
    positivity
  · rw [schutzPositiveWeight, ite_eq_right hm]

theorem schutzPositiveWeight_le (n : ℕ+) (d : ℤ) (m : ℕ) :
    schutzPositiveWeight n d m ≤ ((1 + d.natAbs : ℕ) : ℝ) ^ (n.val - 1) *
      (1 + (m : ℝ)) ^ (n.val - 1) := by
  by_cases hm : d ≤ (m : ℤ)
  · rw [schutzPositiveWeight_eq_choose n hm, ← mul_pow]
    have hchoose : ((((m - d : ℤ).toNat + (n.val - 1)).choose (n.val - 1) : ℕ) : ℝ) ≤
        (1 + ((m - d : ℤ).toNat : ℝ)) ^ (n.val - 1) := by
      have h := Nat.choose_add_le_add_one_pow (m - d : ℤ).toNat (n.val - 1)
      have h' := (Nat.cast_le (α := ℝ)).mpr h
      rw [add_comm 1]
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h'
    refine hchoose.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hmd : (m - d : ℤ).toNat ≤ m + d.natAbs := by omega
    have hc : ((m - d : ℤ).toNat : ℝ) ≤ (m : ℝ) + d.natAbs := by exact_mod_cast hmd
    push_cast
    nlinarith only [hc, mul_nonneg (Nat.cast_nonneg (α := ℝ) d.natAbs) (Nat.cast_nonneg m)]
  · rw [schutzPositiveWeight, ite_eq_right hm]
    positivity

end KPZDirectedLandscape.TASEP

/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.PolynomialClock
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Literal logarithmic patch design and sparse contact budget -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
/-- A concrete sparse budget with the ceiling convention; all logs are natural. -/
def logBudget (d : ℕ) : ℕ :=
  ⌈(d : ℝ) / Real.log ((d : ℝ) + 2)⌉₊
/-- The log-budget physical clock meets the open-interval and polynomial-read
hypotheses with explicit constants, rather than assuming a logarithmic span. -/
theorem logBudget_spec {d : ℕ} (hd : 0 < d) :
    0 < logBudget d ∧
      logBudget d ≤ d ∧
        (logBudget d : ℝ) < (d : ℝ) / Real.log ((d : ℝ) + 2) + 1 ∧
          ((5 * (1 + d / logBudget d) : ℕ) : ℝ) ≤ 10 * Real.log ((d : ℝ) + 2) :=
  by
  let D : ℝ := d + 2
  let l := Real.log D
  have dpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < D := by dsimp [D]; positivity
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 1 ≤ l :=
    (Real.le_log_iff_exp_le hD).mpr (Real.exp_one_lt_three.le.trans (by dsimp [D]; linarith))
  have lpos : 0 < l := by linarith
  let m := logBudget d
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos dpos lpos)
  have hmd : m ≤ d :=
    Nat.ceil_le.mpr
      (by
        apply (div_le_iff₀ lpos).mpr
        exact le_mul_of_one_le_right dpos.le hl)
  have hx : (d : ℝ) ≤ (m : ℝ) * l := (div_le_iff₀ lpos).mp (Nat.le_ceil _)
  have hmul : (d / m : ℕ) * m ≤ d := Nat.div_mul_le_self d m
  have hy : ((d / m : ℕ) : ℝ) * (m : ℝ) ≤ d := by exact_mod_cast hmul
  have hz : ((d / m : ℕ) : ℝ) ≤ l :=
    (le_of_mul_le_mul_right (hy.trans (by linarith only [hx, mul_comm (m : ℝ) l]))
      (by exact_mod_cast hm : (0 : ℝ) < m))
  refine ⟨hm, hmd, Nat.ceil_lt_add_one (by positivity : 0 ≤ (d : ℝ) / l), ?_⟩
  change ((5 * (1 + d / m) : ℕ) : ℝ) ≤ 10 * l
  push_cast; linarith
/-- A concrete signed physical scheduler with inverse-polynomial contact intensity
has an explicit inverse-polynomial effective rate at every nonempty depth. -/
theorem logBudget_clock {d : ℕ} (hd : 0 < d) {T η p : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hη1 : η ≤ 1) (hfloor : ((d : ℝ) + 2) ^ (-p) ≤ η) :
    ((d : ℝ) + 2) ^ (-(p + 10 * costSlope T)) / rateScale T ≤
      (2 * clockBase d (logBudget d) η) *
        (rate (5 * (1 + d / logBudget d)) T
            (ENNReal.ofReal (η / clockBase d (logBudget d) η)) :
          ℝ) :=
  by
  simpa only [mul_comm (costSlope T) 10] using
    polynomial_clock (5 * (1 + d / logBudget d)) d (logBudget d) hT hη hη1
      (logBudget_spec hd).2.2.2 hfloor
end C200.Physical.Patch.Array

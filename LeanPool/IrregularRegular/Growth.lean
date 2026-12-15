/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Uniform numerical comparison of candidate supply and disjoint selection cost. -/

public section

open Filter

namespace IrregularRegular

/-- The growth condition in Theorem 2.1 absorbs any fixed multiplicative constant
in the comparison of `d^6` with `√n`. The threshold is uniform in `d`. -/
theorem eventually_pow_six_lt_sqrt (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
      (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      C * (d : ℝ) ^ (6 : ℕ) < Real.sqrt (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (6 * ε)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * ε)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop C))
  refine ⟨max 1 N, ?_⟩
  intro n hn d hd
  have hnposNat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hbig : C < (n : ℝ) ^ (6 * ε) := hN n ((le_max_right 1 N).trans hn)
  have hp : (d : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) ^ ((1 / 12 - ε) * 6) := by
    rw [Real.rpow_mul hnpos.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hd _
  have he : ((1 : ℝ) / 12 - ε) * 6 + 6 * ε = 1 / 2 := by ring
  calc
    C * (d : ℝ) ^ (6 : ℕ) ≤ C * ((n : ℝ) ^ ((1 / 12 - ε) * 6)) :=
      mul_le_mul_of_nonneg_left hp hC.le
    _ < (n : ℝ) ^ (6 * ε) * (n : ℝ) ^ ((1 / 12 - ε) * 6) :=
      mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hnpos _)
    _ = Real.sqrt (n : ℝ) := by
      rw [mul_comm, ← Real.rpow_add hnpos, he, Real.sqrt_eq_rpow]

end IrregularRegular

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Ring

/-! Cubic polynomials and a geometric tail for the two logarithms of the Airy phase. -/

public section

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem airy_log_cubic_bound (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)‖ ≤ 2 * ‖z‖ ^ 4 := by
  let f (n : ℕ) : ℂ := (-1) ^ (n + 1) * z ^ n / n
  have hz' : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hpoly : ∑ j ∈ Finset.range 4, f j = z - z ^ 2 / 2 + z ^ 3 / 3 := by
    norm_num [Finset.sum_range_succ, f]
    ring
  have htail : HasSum (fun n : ℕ => f (n + 4))
      (Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)) := by
    rw [← hpoly]
    exact (hasSum_nat_add_iff' 4).mpr (Complex.hasSum_taylorSeries_log hz')
  have hg (n : ℕ) : ‖f (n + 4)‖ ≤ ‖z‖ ^ 4 * ‖z‖ ^ n := by
    simp only [f, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, pow_add, mul_comm (‖z‖ ^ n)]
    exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n + 4 by omega))
  have hgeom : Summable (fun n : ℕ => ‖z‖ ^ 4 * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz').mul_left _
  have hs : Summable (fun n : ℕ => ‖f (n + 4)‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hg
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z‖) (by norm_num : (0 : ℝ) < 2)]
    norm_num
    linarith
  calc
    _ = ‖∑' n : ℕ, f (n + 4)‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖f (n + 4)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, ‖z‖ ^ 4 * ‖z‖ ^ n := hs.tsum_mono hgeom hg
    _ = ‖z‖ ^ 4 * (1 - ‖z‖)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz']
    _ ≤ 2 * ‖z‖ ^ 4 := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)

/-- The signed log combination has even coefficient from `A + B` and odd
coefficients from `A - B`. The tail starts at degree four. -/
theorem airy_log_pair_cubic_bound (A B z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖A * Complex.log (1 + z) + B * Complex.log (1 - z) -
      ((A - B) * z - (A + B) * z ^ 2 / 2 + (A - B) * z ^ 3 / 3)‖ ≤
        2 * (‖A‖ + ‖B‖) * ‖z‖ ^ 4 := by
  have hp := airy_log_cubic_bound z hz
  have hm := airy_log_cubic_bound (-z) (by simpa only [norm_neg] using hz)
  rw [show A * Complex.log (1 + z) + B * Complex.log (1 - z) -
        ((A - B) * z - (A + B) * z ^ 2 / 2 + (A - B) * z ^ 3 / 3) =
      A * (Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)) +
      B * (Complex.log (1 + -z) - (-z - (-z) ^ 2 / 2 + (-z) ^ 3 / 3)) by
    rw [← sub_eq_add_neg]
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg] at *
  calc
    _ ≤ ‖A‖ * (2 * ‖z‖ ^ 4) + ‖B‖ * (2 * ‖z‖ ^ 4) :=
      add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    _ = _ := by ring

end KPZDirectedLandscape.KPZFixedPoint

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Real.Sqrt

/-! Uniform conversion from the list count to its exponential cost. -/

public section

open scoped ENNReal

namespace FPPLattice

theorem corTube_log_list_base_le {m : ℕ} (hm : 0 < m) :
    Real.log (4 * (2 * (m : ℝ) + 1) ^ 2 * m) ≤ 12 * Real.sqrt m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbase : 4 * (2 * (m : ℝ) + 1) ^ 2 * m ≤ (4 * (m : ℝ)) ^ 3 := by
    calc
      _ ≤ 4 * (3 * (m : ℝ)) ^ 2 * m := by gcongr; linarith
      _ ≤ _ := by nlinarith only [show 0 ≤ (m : ℝ) ^ 3 by positivity]
  refine (Real.log_le_log (by positivity) hbase).trans ?_
  rw [Real.log_pow]
  push_cast
  have hl := Real.log_le_rpow_div (x := 4 * (m : ℝ)) (by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hl
  linarith only [hl]

theorem corTube_record_entropy_le {m Q T : ℕ} (hm : 0 < m) {N H M ε : ℝ}
    (hN : 0 ≤ N) (hQ : (Q : ℝ) ≤ H * N / m) (hT : (T : ℝ) ≤ M * N)
    (hε : (12 * H + M) / Real.sqrt m ≤ ε) :
    ((4 * (2 * m + 1) ^ 2 * m) ^ Q * 2 ^ (T / m) : ℕ) ≤
      ENNReal.ofReal (Real.exp (N * ε)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hroot : 1 ≤ Real.sqrt m := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm'
  have hroot_pos : 0 < Real.sqrt m := by linarith only [hroot]
  have hroot_sq := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hroot_le : Real.sqrt m ≤ m := by
    nlinarith only [hroot_sq, mul_nonneg (show 0 ≤ Real.sqrt m - 1 by linarith only [hroot])
      (Real.sqrt_nonneg (m : ℝ))]
  have hdiv : ((T / m : ℕ) : ℝ) ≤ (T : ℝ) / m := by
    apply (le_div_iff₀ (by positivity : 0 < (m : ℝ))).mpr
    exact_mod_cast Nat.div_mul_le_self T m
  have hb : 0 < 4 * (2 * (m : ℝ) + 1) ^ 2 * m := by positivity
  have hfirst : (Q : ℝ) * Real.log (4 * (2 * (m : ℝ) + 1) ^ 2 * m) ≤
      (12 * H) * N / Real.sqrt m := by
    calc
      _ ≤ (Q : ℝ) * (12 * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (corTube_log_list_base_le hm) (Nat.cast_nonneg _)
      _ ≤ (H * N / (m : ℝ)) * (12 * Real.sqrt m) :=
        mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = _ := by
        apply (eq_div_iff hroot_pos.ne').mpr
        have hmk : (m : ℝ) ≠ 0 := by positivity
        field_simp
        nlinarith only [congrArg (fun x : ℝ => H * N * x) hroot_sq]
  have hsecond : ((T / m : ℕ) : ℝ) * Real.log 2 ≤ M * N / Real.sqrt m := by
    have hMN := (Nat.cast_nonneg T).trans hT
    calc
      _ ≤ ((T / m : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
          (Nat.cast_nonneg _)
      _ ≤ M * N / (m : ℝ) := by
        rw [mul_one]
        exact hdiv.trans (div_le_div_of_nonneg_right hT (Nat.cast_nonneg _))
      _ ≤ _ := div_le_div_of_nonneg_left hMN hroot_pos hroot_le
  let B : ℝ := 4 * (2 * (m : ℝ) + 1) ^ 2 * m
  have hlog : Real.log (B ^ Q * 2 ^ (T / m)) ≤ N * ε := by
    rw [Real.log_mul (pow_ne_zero _ hb.ne') (pow_ne_zero _ (by norm_num)),
      Real.log_pow, Real.log_pow]
    calc
      _ ≤ (12 * H) * N / Real.sqrt m + M * N / Real.sqrt m := add_le_add hfirst hsecond
      _ = N * ((12 * H + M) / Real.sqrt m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hε hN
  have hreal := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by dsimp [B]; positivity)] at hreal
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  simpa [B] using hreal

end FPPLattice

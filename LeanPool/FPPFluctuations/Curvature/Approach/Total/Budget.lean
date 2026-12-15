/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Integration
import LeanPool.FPPFluctuations.Curvature.Approach.Total.SumMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Absorbing the logarithmic number of radii and the exceptional-set term in the moment bound. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace FPPCurvature

theorem lintegral_encounter_pow_le_of_fine_bounds {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℝ≥0∞) (R : Finset ι) (M : ι → ℕ)
    (n N j : ℕ) (hj : 1 ≤ j) (hn : (1 : ℝ) ≤ n)
    (ε β Cbad CM : ℝ) (hε : 0 < ε) (hCbad : 0 < Cbad) (hCM : 0 < CM)
    (hpower : 4 * β + ε / (2 * j) ≤ ε / j)
    (hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / (2 * j)))
    (hAcard : N ≤ 12 * n ^ 5)
    (hR₂ : (R.card : ℝ) ≤ (3 / Real.log 2) * Real.log (n : ℝ))
    (hMle : ∀ b ∈ R, (M b : ℝ) ≤ 4 * (n : ℝ) ^ (4 * β))
    (Bprob : ℝ≥0∞)
    (hBad : Bprob ≤ ENNReal.ofReal (Cbad * (n : ℝ) ^ (-(6 * (j : ℝ)))))
    (hroot : encounterMomentRoot P j V ≤ (N : ℝ≥0∞) * Bprob ^ (1 / (j : ℝ)) +
        ∑ b ∈ R, (M b : ℝ≥0∞) * (ENNReal.ofReal CM) ^ (1 / (j : ℝ))) :
    let Csum := 12 * Cbad ^ (1 / (j : ℝ)) +
      (12 / Real.log 2) * CM ^ (1 / (j : ℝ))
    (∫⁻ ω, V ω ^ j ∂P) ≤ ENNReal.ofReal (Csum ^ j * (n : ℝ) ^ ε) := by
  dsimp only
  let D := 6 * (j : ℝ)
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbadpart : (N : ℝ≥0∞) * Bprob ^ (1 / (j : ℝ)) ≤
      ENNReal.ofReal (12 * Cbad ^ (1 / (j : ℝ)) * (n : ℝ) ^ (ε / j)) := by
    refine (mul_le_mul' (show (N : ℝ≥0∞) ≤ (12 : ℝ≥0∞) * (n : ℝ≥0∞) ^ 5 by
      exact_mod_cast hAcard) (ENNReal.rpow_le_rpow hBad (by positivity))).trans ?_
    have heN : (12 : ℝ≥0∞) * (n : ℝ≥0∞) ^ 5 = ENNReal.ofReal (12 * (n : ℝ) ^ (5 : ℕ)) := by
      simp only [ENNReal.ofReal_mul (show 0 ≤ (12 : ℝ) by norm_num),
        ENNReal.ofReal_pow (show 0 ≤ (n : ℝ) by positivity), ENNReal.ofReal_natCast]
      norm_num
    rw [heN, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn₀.le]
    rw [show 12 * (n : ℝ) ^ (5 : ℕ) * (Cbad ^ (1 / (j : ℝ)) *
        (n : ℝ) ^ (-D * (1 / (j : ℝ)))) =
        12 * Cbad ^ (1 / (j : ℝ)) * ((n : ℝ) ^ (5 : ℕ) * (n : ℝ) ^ (-D * (1 / (j : ℝ)))) by ring,
      ← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_add hn₀]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn ?_) (by positivity)
    have hD' : -D * (1 / (j : ℝ)) = -6 := by dsimp only [D]; field_simp
    rw [hD']
    have hh : 0 ≤ ε / (j : ℝ) := by positivity
    push_cast
    linarith only [hh]
  have hsum : (∑ b ∈ R, (M b : ℝ≥0∞) * (ENNReal.ofReal CM) ^ (1 / (j : ℝ))) ≤
      ENNReal.ofReal ((12 / Real.log 2) * CM ^ (1 / (j : ℝ)) * (n : ℝ) ^ (ε / j)) := by
    have hrootCM : (ENNReal.ofReal CM) ^ (1 / (j : ℝ)) = ENNReal.ofReal (CM ^ (1 / (j : ℝ))) :=
      ENNReal.ofReal_rpow_of_nonneg hCM.le (by positivity)
    have hle (b : ι) (hb : b ∈ R) : (M b : ℝ≥0∞) * (ENNReal.ofReal CM) ^ (1 / (j : ℝ)) ≤
        ENNReal.ofReal (4 * (n : ℝ) ^ (4 * β) * CM ^ (1 / (j : ℝ))) := by
      rw [hrootCM, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hMle b hb)) le_rfl
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hbnd := hR₂.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    calc
      _ ≤ ((3 / Real.log 2) * (n : ℝ) ^ (ε / (2 * j))) *
          (4 * (n : ℝ) ^ (4 * β) * CM ^ (1 / (j : ℝ))) := by gcongr
      _ = (12 / Real.log 2) * CM ^ (1 / (j : ℝ)) *
          ((n : ℝ) ^ (4 * β) * (n : ℝ) ^ (ε / (2 * j))) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hn₀]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hpower) (by positivity)
  have hroot' := hroot.trans (add_le_add hbadpart hsum)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul] at hroot'
  have hres := lintegral_encounter_pow_le_of_root_le P V
    (show 0 < j by omega) hroot'
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow,
    ← Real.rpow_natCast ((n : ℝ) ^ (ε / j)) j, ← Real.rpow_mul hn₀.le,
    div_mul_cancel₀ _ hj₀.ne'] at hres
  exact hres

end FPPCurvature

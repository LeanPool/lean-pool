/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Estimates for the joined-test errors at the scales used in l:compact and l:short. -/

public section

namespace FPPCurvature

/-- The height dependence of the logarithmic error is sublinear. -/
theorem compact_log_error_bound {C H₀ : ℝ} (hC : 0 < C) (hH₀ : 1 ≤ H₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ Z M H : ℝ, 0 ≤ Z → 0 ≤ M → 1 ≤ H →
      H ≤ H₀ * (1 + M) → (Z + Real.log H) ^ C ≤
        K * (1 + Z) ^ C * (1 + M) ^ (1 / 2 : ℝ) := by
  let d : ℝ := 1 / (2 * C)
  have hd : 0 < d := by dsimp [d]; positivity
  let A : ℝ := 1 + H₀ ^ d / d
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A ^ C, by positivity, ?_⟩
  intro Z M H hZ hM hH hle
  have hbase : 1 ≤ (1 + M) ^ d := Real.one_le_rpow (by linarith) hd.le
  have hlog : Real.log H ≤ (H₀ ^ d / d) * (1 + M) ^ d := calc
    Real.log H ≤ H ^ d / d := Real.log_le_rpow_div (by linarith) hd
    _ ≤ (H₀ * (1 + M)) ^ d / d :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) hle hd.le) hd.le
    _ = _ := by rw [Real.mul_rpow (by linarith : 0 ≤ H₀) (by linarith : 0 ≤ 1 + M)]; ring
  have hsum : Z + Real.log H ≤ (A * (1 + Z)) * (1 + M) ^ d := calc
    _ ≤ Z * (1 + M) ^ d + (H₀ ^ d / d) * (1 + M) ^ d :=
      add_le_add (le_mul_of_one_le_right hZ hbase) hlog
    _ ≤ _ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [A]
      nlinarith only [mul_nonneg hZ (show 0 ≤ H₀ ^ d / d by positivity)]
  have he : d * C = 1 / 2 := by dsimp [d]; field_simp
  calc
    _ ≤ ((A * (1 + Z)) * (1 + M) ^ d) ^ C :=
      Real.rpow_le_rpow (add_nonneg hZ (Real.log_nonneg hH)) hsum hC.le
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ A * (1 + Z)) (by positivity : 0 ≤ (1 + M) ^ d),
        Real.mul_rpow hA.le (by positivity : 0 ≤ 1 + Z),
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + M), he]

/-- Absorb the logarithmic height error after splitting at a visit of maximal height. -/
theorem compact_absorb_height {M A D : ℝ} (hM : 0 ≤ M)
    (h : M ≤ A + D * (1 + M) ^ (1 / 2 : ℝ)) :
    M ≤ (1 + 2 * A + D ^ 2) := by
  rw [← Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt (show 0 ≤ 1 + M by linarith)
  nlinarith only [h, hs, sq_nonneg (Real.sqrt (1 + M) - D)]

/-- A negative power of the relative length from the joined tests is absorbed by scale growth. -/
theorem compact_length_error_bound {D γ : ℝ} (hD : 1 ≤ D)
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 20) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → x ≤ 2 * D →
      (1 + D / x) ^ γ * x ^ (1 / 10 : ℝ) ≤ K * x ^ (1 / 20 : ℝ) := by
  refine ⟨(3 * D) ^ γ * (2 * D) ^ (1 / 20 - γ), by positivity, ?_⟩
  intro x hx hlen
  have he : 1 + D / x ≤ (3 * D) / x := by
    apply (le_div_iff₀ hx).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
    linarith
  calc
    _ ≤ ((3 * D) / x) ^ γ * x ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) he hγ.le) (by positivity)
    _ = (3 * D) ^ γ * x ^ (1 / 20 - γ) * x ^ (1 / 20 : ℝ) := by
      rw [Real.div_rpow (by positivity : 0 ≤ 3 * D) hx.le,
        show (1 / 10 : ℝ) = (1 / 20 - γ + γ) + 1 / 20 by ring,
        Real.rpow_add hx, Real.rpow_add hx]
      field_simp
    _ ≤ _ := by
      gcongr

end FPPCurvature

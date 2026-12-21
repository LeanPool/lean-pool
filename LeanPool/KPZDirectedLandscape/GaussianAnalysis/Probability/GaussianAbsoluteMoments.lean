/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Probability.Moments.IntegrableExpMul

/-! # Absolute moments and absolute exponential moments of real Gaussians -/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Absolute moments for a real Gaussian, with a constant depending only on the order.
The zero variance case is the mass at the mean. This is an internal Gaussian estimate
for the finite-dimensional part of `lem:BBest`. -/
theorem gaussianReal_abs_rpow_moment_le :
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℝ) (v : ℝ≥0),
        Integrable (fun w : ℝ => |w| ^ p) (gaussianReal m v) ∧
          (∫ w : ℝ, |w| ^ p ∂gaussianReal m v) ≤
            C * ((v : ℝ) ^ (p / 2) + |m| ^ p) := by
  intro p hp
  have hp0 : 0 ≤ p := le_trans zero_le_one hp.le
  have hint (m : ℝ) (v : ℝ≥0) :
      Integrable (fun w : ℝ => |w| ^ p) (gaussianReal m v) := by
    simpa only [Real.norm_eq_abs, id_eq, ENNReal.toReal_ofReal hp0] using
      (memLp_id_gaussianReal' (μ := m) (v := v) (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow'
  let I : ℝ := ∫ w : ℝ, |w| ^ p ∂gaussianReal 0 1
  let K : ℝ := (2 : ℝ) ^ (p - 1)
  have hI : 0 ≤ I := integral_nonneg (fun w => Real.rpow_nonneg (abs_nonneg w) p)
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨K * (I + 1), mul_pos hK (by linarith), ?_⟩
  intro m v
  refine ⟨hint m v, ?_⟩
  have hv : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) * 1 = v := by
    ext
    change (Real.sqrt (v : ℝ)) ^ 2 * 1 = (v : ℝ)
    rw [mul_one]
    exact Real.sq_sqrt v.coe_nonneg
  have hmap : (gaussianReal 0 1).map (fun w : ℝ => m + Real.sqrt (v : ℝ) * w) =
      gaussianReal m v := by
    calc
      _ = ((gaussianReal 0 1).map (Real.sqrt (v : ℝ) * ·)).map (m + ·) :=
        (Measure.map_map (by fun_prop) (by fun_prop)).symm
      _ = gaussianReal m v := by
        rw [gaussianReal_map_const_mul, hv, mul_zero, gaussianReal_map_const_add, zero_add]
  have hcomp : Integrable (fun w : ℝ => |m + Real.sqrt (v : ℝ) * w| ^ p)
      (gaussianReal 0 1) := by
    have hi : Integrable (fun w : ℝ => |w| ^ p)
        ((gaussianReal 0 1).map (fun w : ℝ => m + Real.sqrt (v : ℝ) * w)) :=
      hmap.symm ▸ hint m v
    exact hi.comp_aemeasurable (by fun_prop)
  have hpoint (w : ℝ) : |m + Real.sqrt (v : ℝ) * w| ^ p ≤
      K * (|m| ^ p + (v : ℝ) ^ (p / 2) * |w| ^ p) := by
    calc
      _ ≤ (|m| + |Real.sqrt (v : ℝ) * w|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0
      _ ≤ K * (|m| ^ p + |Real.sqrt (v : ℝ) * w| ^ p) := by
        exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
          (⟨|m|, abs_nonneg _⟩ : ℝ≥0)
          (⟨|Real.sqrt (v : ℝ) * w|, abs_nonneg _⟩ : ℝ≥0) hp.le
      _ = K * (|m| ^ p + (v : ℝ) ^ (p / 2) * |w| ^ p) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _),
          ← Real.rpow_div_two_eq_sqrt p v.coe_nonneg]
  calc
    _ = ∫ w : ℝ, |m + Real.sqrt (v : ℝ) * w| ^ p ∂gaussianReal 0 1 := by
      rw [← hmap]
      exact integral_map (by fun_prop) (by fun_prop)
    _ ≤ ∫ w : ℝ, K * (|m| ^ p + (v : ℝ) ^ (p / 2) * |w| ^ p)
        ∂gaussianReal 0 1 := by
      exact integral_mono hcomp (((integrable_const _).add
        ((hint 0 1).const_mul _)).const_mul _) hpoint
    _ = K * (|m| ^ p + (v : ℝ) ^ (p / 2) * I) := by
      rw [integral_const_mul, integral_add (integrable_const _)
        ((hint 0 1).const_mul _), integral_const, integral_const_mul]
      simp only [probReal_univ, one_smul, I]
    _ ≤ K * (I + 1) * ((v : ℝ) ^ (p / 2) + |m| ^ p) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK.le
      have hV := Real.rpow_nonneg v.coe_nonneg (p / 2)
      have hM := Real.rpow_nonneg (abs_nonneg m) p
      nlinarith

/-- A centered Gaussian has an absolute exponential moment bounded by twice its
MGF, for every real coefficient and every nonnegative variance, including zero.
This is the scalar Gaussian estimate used in [BI-4.5] and [BI-4.6]. -/
theorem integral_exp_mul_abs_gaussianReal_le (q : ℝ≥0) (b : ℝ) :
    Integrable (fun z : ℝ => Real.exp (b * |z|)) (gaussianReal 0 q) ∧
    (∫ z : ℝ, Real.exp (b * |z|) ∂gaussianReal 0 q) ≤ 2 * Real.exp ((q : ℝ) * b ^ 2 / 2) := by
  have hplus := integrable_exp_mul_gaussianReal b (μ := 0) (v := q)
  have hminus := integrable_exp_mul_gaussianReal (-b) (μ := 0) (v := q)
  -- Dominate the absolute exponential by the two signed exponentials.
  have hi := integrable_exp_mul_abs hplus hminus
  have he (a : ℝ) : (∫ z : ℝ, Real.exp (a * z) ∂gaussianReal 0 q) =
      Real.exp ((q : ℝ) * a ^ 2 / 2) := by
    simpa only [mgf, zero_mul, zero_add] using
      congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := q)) a
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z : ℝ, (Real.exp (b * z) + Real.exp (-b * z)) ∂gaussianReal 0 q := by
      apply integral_mono hi (hplus.add hminus)
      intro z
      change Real.exp (b * |z|) ≤ Real.exp (b * z) + Real.exp (-b * z)
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    _ = _ := by rw [integral_add hplus hminus, he b, he (-b), neg_sq]; ring

end GaussianAnalysis

end

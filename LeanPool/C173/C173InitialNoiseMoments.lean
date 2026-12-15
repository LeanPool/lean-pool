/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173GibbsMoments
public import Mathlib.Probability.BrownianMotion.Basic

/-! Moment inputs for a Gibbs start and additive Brownian noise in C173. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped ENNReal NNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- A Gibbs initial state has integrable squared-radius powers of all nonnegative orders. -/
theorem integrable_initialEnergy_rpow {μ : Measure Ω} {Y : Ω → ι → ℝ}
    (g h : ι → ℝ) (K : ι → ι → ℝ) (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T)
    (hLaw : HasLaw Y (gibbsMeasure g h K T) μ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun w => (∑ i, Y w i ^ 2) ^ q) μ := by
  let P : MvPolynomial ι ℝ := ∑ i, X i ^ 2
  have he (x : ι → ℝ) : eval x P = ∑ i, x i ^ 2 := by simp [P]
  have hn (x : ι → ℝ) : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hi : Integrable (fun x : ι → ℝ => (∑ i, x i ^ 2) ^ q) (gibbsMeasure g h K T) := by
    simpa only [he, Real.norm_of_nonneg (hn _)] using
      integrable_gibbsPolynomial_rpow g h K hg hT P hq
  exact hLaw.integrable_comp hi

private theorem integrable_gaussian_abs_rpow (v : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : ℝ => |x| ^ q) (gaussianReal 0 v) := by
  have hi := (memLp_id_gaussianReal' (μ := 0) (v := v) (ENNReal.ofReal q)
    ENNReal.ofReal_ne_top).integrable_norm_rpow'
  simpa only [ENNReal.toReal_ofReal hq, id_eq, Real.norm_eq_abs] using hi

/-- An amplified centered Gaussian with bounded variance has all nonnegative absolute moments,
controlled by the standard normal moment. -/
theorem scaledGaussian_abs_rpow_moment {μ : Measure Ω} {Y : Ω → ℝ}
    {s H : ℝ≥0} (hY : HasLaw Y (gaussianReal 0 s) μ) (c : ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hsH : s ≤ H) :
    Integrable (fun w => |c * Y w| ^ q) μ ∧
      (∫ w, |c * Y w| ^ q ∂μ) ≤
        (|c| * Real.sqrt (H : ℝ)) ^ q * ∫ x, |x| ^ q ∂gaussianReal 0 1 := by
  have hcont : Continuous (fun x : ℝ => |c * x| ^ q) :=
    (Real.continuous_rpow_const hq).comp ((continuous_const.mul continuous_id).abs)
  have hl : HasLaw (fun x : ℝ => Real.sqrt (s : ℝ) * x)
      (gaussianReal 0 s) (gaussianReal 0 1) := by
    refine ⟨(by fun_prop), ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt s.coe_nonneg
  have hnorm (r x : ℝ) (hr : 0 ≤ r) : |c * (r * x)| ^ q = (|c| * r) ^ q * |x| ^ q := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr, ← mul_assoc,
      Real.mul_rpow (mul_nonneg (abs_nonneg _) hr) (abs_nonneg _)]
  have hcoord := integrable_gaussian_abs_rpow s hq
  have hi : Integrable (fun x : ℝ => |c * x| ^ q) (gaussianReal 0 s) := by
    have hs (x : ℝ) : |c * x| ^ q = |c| ^ q * |x| ^ q := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    simpa only [← hs] using hcoord.const_mul (|c| ^ q)
  refine ⟨hY.integrable_comp hi, ?_⟩
  calc
    _ = ∫ x, |c * x| ^ q ∂gaussianReal 0 s := hY.integral_comp
      hcont.aestronglyMeasurable
    _ = ∫ x, (|c| * Real.sqrt (s : ℝ)) ^ q * |x| ^ q ∂gaussianReal 0 1 := by
      rw [← hl.integral_comp hcont.aestronglyMeasurable]
      simp only [Function.comp_apply, hnorm _ _ (Real.sqrt_nonneg _)]
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_right _
        (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
      apply Real.rpow_le_rpow (by positivity) _ hq
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hsH)) (abs_nonneg _)

/-- The Brownian marginal bound uses the centered normal law with variance equal to time. -/
theorem scaledBrownian_abs_rpow_moment {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W μ) (c : ℝ) {q : ℝ} (hq : 0 ≤ q)
    {s H : ℝ≥0} (hsH : s ≤ H) :
    Integrable (fun w => |c * W s w| ^ q) μ ∧
      (∫ w, |c * W s w| ^ q ∂μ) ≤
        (|c| * Real.sqrt (H : ℝ)) ^ q * ∫ x, |x| ^ q ∂gaussianReal 0 1 :=
  scaledGaussian_abs_rpow_moment (hW.hasLaw_eval s) c hq hsH

end C173

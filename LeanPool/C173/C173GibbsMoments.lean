/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173GibbsTail
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Every polynomial evaluation has finite moments for the normalized C173 Gibbs law. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C173

variable {ι : Type*} [Fintype ι]

/-- On the normalized Gibbs law, every coordinate monomial is integrable. -/
theorem integrable_gibbsMonomial (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) (d : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ i, x i ^ d i) (gibbsMeasure g h K T) := by
  obtain ⟨C, hC⟩ := gibbsWeight_le_gaussian g h K hg hT 1
  let Z := gibbsNormalizer g h K T
  have hZ : 0 < Z := gibbsNormalizer_pos g h K hg hT
  have hc : Continuous (fun x => gibbsWeight g h K T x / Z) :=
    (continuous_gibbsWeight g h K T).div_const Z
  have hZweight (x : ι → ℝ) : 0 ≤ gibbsWeight g h K T x / Z :=
    div_nonneg (Real.exp_pos _).le hZ.le
  have hi (i : ι) : Integrable (fun u : ℝ => |u| ^ d i * Real.exp (-1 * u ^ 2)) := by
    have hmono := integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (s := (d i : ℝ))
      (by linarith [show (0 : ℝ) ≤ d i from Nat.cast_nonneg _])
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)] using hmono.norm
  have hG : Integrable (fun x : ι → ℝ =>
      (∏ i, |x i| ^ d i) * Real.exp (-1 * radiusSq x)) := by
    rw [volume_pi]
    simpa only [radiusSq, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib] using
      (Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ)) hi)
  change Integrable _ (volume.withDensity (fun x => ENNReal.ofReal (gibbsWeight g h K T x / Z)))
  rw [integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply (hG.const_mul (Real.exp (C / T) / Z)).mono'
  · simp_rw [ENNReal.toReal_ofReal (hZweight _), smul_eq_mul]
    have hd : Continuous (fun x : ι → ℝ => ∏ i, x i ^ d i) := by fun_prop
    exact (hc.mul hd).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    rw [ENNReal.toReal_ofReal (hZweight x), smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZweight x),
      Finset.abs_prod]
    simp only [abs_pow]
    calc
      gibbsWeight g h K T x / Z * (∏ i, |x i| ^ d i) ≤
          (Real.exp (C / T) * Real.exp (-1 * radiusSq x) / Z) * (∏ i, |x i| ^ d i) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hC x) hZ.le) (by positivity)
      _ = Real.exp (C / T) / Z * ((∏ i, |x i| ^ d i) * Real.exp (-1 * radiusSq x)) := by ring

/-- Evaluations of all real multivariate polynomials are integrable under the Gibbs law. -/
theorem integrable_gibbsPolynomial (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) (P : MvPolynomial ι ℝ) :
    Integrable (fun x => MvPolynomial.eval x P) (gibbsMeasure g h K T) := by
  simp_rw [MvPolynomial.eval_eq']
  exact integrable_finsetSum P.support (fun d _ =>
    (integrable_gibbsMonomial g h K hg hT d).const_mul (P.coeff d))

omit [Fintype ι] in
private theorem continuous_gibbsPolynomial [Finite ι] (P : MvPolynomial ι ℝ) :
    Continuous (fun x => MvPolynomial.eval x P) := by
  let := Fintype.ofFinite ι
  simp_rw [MvPolynomial.eval_eq']
  fun_prop

/-- The absolute value of any polynomial has every finite nonnegative real moment. -/
theorem integrable_gibbsPolynomial_rpow (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) (P : MvPolynomial ι ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x => ‖MvPolynomial.eval x P‖ ^ q) (gibbsMeasure g h K T) := by
  let : IsProbabilityMeasure (gibbsMeasure g h K T) :=
    isProbabilityMeasure_gibbsMeasure g h K hg hT
  obtain ⟨n, hn⟩ := exists_nat_gt q
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hqn : q ≤ ((2 * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hp : Integrable (fun x => ‖MvPolynomial.eval x P‖ ^ ((2 * n : ℕ) : ℝ))
      (gibbsMeasure g h K T) := by
    convert integrable_gibbsPolynomial g h K hg hT (P ^ (2 * n)) using 1
    ext x
    simp only [Real.rpow_natCast, map_pow, Real.norm_eq_abs, pow_mul, sq_abs]
  exact integrable_norm_rpow_of_le (continuous_gibbsPolynomial P).aestronglyMeasurable
    hq (Nat.cast_nonneg _) hqn hp

/-- Polynomial evaluations belong to every positive finite Gibbs-space exponent. -/
theorem memLp_gibbsPolynomial (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) (P : MvPolynomial ι ℝ)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ⊤) :
    MemLp (fun x => MvPolynomial.eval x P) q (gibbsMeasure g h K T) :=
  (integrable_norm_rpow_iff (continuous_gibbsPolynomial P).aestronglyMeasurable hq0 hq).mp
    (integrable_gibbsPolynomial_rpow g h K hg hT P ENNReal.toReal_nonneg)

end C173

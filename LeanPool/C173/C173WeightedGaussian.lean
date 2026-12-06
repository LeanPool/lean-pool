/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Weighted Gaussian coefficients of the frozen Langevin step

The time interval variance can be used directly, or set to one for a normalized increment.
The scalar coefficient can be any integrable function of the state and the past readout.
Independence here is between that entire coefficient and the future noise vector.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173WeightedGaussian

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → ι → ℝ} {v : ℝ≥0}

/-- A centered coordinate contributes zero against any independent integrable past weight. -/
theorem weighted_noise_coordinate {A : Ω → ℝ} (hA : Integrable A P)
    (hPast : IndepFun A Z P) (i : ι)
    (hLaw : HasLaw (fun ω => Z ω i) (gaussianReal 0 v) P) :
    (∫ ω, A ω * Z ω i ∂P) = 0 := by
  have hi : IndepFun A (fun ω => Z ω i) P := hPast.comp measurable_id (measurable_pi_apply i)
  rw [hi.integral_fun_mul_eq_mul_integral hA.aestronglyMeasurable
    hLaw.aemeasurable.aestronglyMeasurable, hLaw.integral_eq, integral_id_gaussianReal, mul_zero]

/-- Independent centered real Gaussian coordinates have the stated diagonal second moment. -/
theorem noise_pair [DecidableEq ι] (i j : ι)
    (hLaw : ∀ k, HasLaw (fun ω => Z ω k) (gaussianReal 0 v) P)
    (hCoord : iIndepFun (fun k ω => Z ω k) P) :
    (∫ ω, Z ω i * Z ω j ∂P) = if i = j then (v : ℝ) else 0 := by
  have hmean (k : ι) : (∫ ω, Z ω k ∂P) = 0 :=
    (hLaw k).integral_eq.trans integral_id_gaussianReal
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hv : Var[fun ω => Z ω i; P] = (v : ℝ) :=
      (hLaw i).variance_eq.trans variance_id_gaussianReal
    rw [variance_eq_integral (hLaw i).aemeasurable] at hv
    simpa only [hmean, sub_zero, pow_two] using hv
  · rw [ite_eq_right hij, (hCoord.indepFun hij).integral_fun_mul_eq_mul_integral
      (hLaw i).aemeasurable.aestronglyMeasurable (hLaw j).aemeasurable.aestronglyMeasurable,
      hmean, zero_mul]

/-- Each weighted Hessian coefficient has only its diagonal Gaussian contribution. -/
theorem weighted_noise_pair [DecidableEq ι] {A : Ω → ℝ} (hA : Integrable A P)
    (hPast : IndepFun A Z P) (i j : ι)
    (hLaw : ∀ k, HasLaw (fun ω => Z ω k) (gaussianReal 0 v) P)
    (hCoord : iIndepFun (fun k ω => Z ω k) P) :
    (∫ ω, A ω * (Z ω i * Z ω j) ∂P) =
      if i = j then (∫ ω, A ω ∂P) * (v : ℝ) else 0 := by
  have hPair : IndepFun A (fun ω => Z ω i * Z ω j) P :=
    hPast.comp measurable_id ((measurable_pi_apply i).mul (measurable_pi_apply j))
  have hMeas : AEMeasurable (fun ω => Z ω i * Z ω j) P :=
    (hLaw i).aemeasurable.mul (hLaw j).aemeasurable
  rw [hPair.integral_fun_mul_eq_mul_integral hA.aestronglyMeasurable
    hMeas.aestronglyMeasurable, noise_pair i j hLaw hCoord]
  split_ifs <;> simp

open MvPolynomial

/-- The full weighted linear and quadratic Taylor terms of a Gaussian increment.
Each coefficient is a polynomial in the present state times an arbitrary past weight. -/
theorem weighted_polynomial_noise [Fintype ι] {A : Ω → ℝ} {Y : Ω → ι → ℝ}
    (hPast : IndepFun (fun ω ↦ (A ω, Y ω)) Z P)
    (hLaw : ∀ i, HasLaw (fun ω => Z ω i) (gaussianReal 0 v) P)
    (hCoord : iIndepFun (fun i ω => Z ω i) P)
    (hC : ∀ p : MvPolynomial ι ℝ, Integrable (fun ω ↦ A ω * eval (Y ω) p) P)
    (hZ : ∀ i, Integrable (fun ω ↦ Z ω i) P)
    (hZZ : ∀ i j, Integrable (fun ω ↦ Z ω i * Z ω j) P)
    (p : MvPolynomial ι ℝ) :
    (∫ ω, A ω * ∑ i, eval (Y ω) (pderiv i p) * Z ω i ∂P) = 0 ∧
      (∫ ω, A ω * ∑ i, ∑ j, eval (Y ω) (pderiv i (pderiv j p)) *
          (Z ω i * Z ω j) ∂P) =
        (v : ℝ) * ∫ ω, A ω * ∑ i, eval (Y ω) (pderiv i (pderiv i p)) ∂P := by
  classical
  have hInd (q : MvPolynomial ι ℝ) : IndepFun (fun ω ↦ A ω * eval (Y ω) q) Z P := by
    exact hPast.comp (measurable_fst.mul ((continuous_eval q).measurable.comp measurable_snd))
      measurable_id
  have hI (q : MvPolynomial ι ℝ) (i : ι) :
      Integrable (fun ω ↦ A ω * eval (Y ω) q * Z ω i) P :=
    ((hInd q).comp measurable_id (measurable_pi_apply i)).integrable_mul (hC q) (hZ i)
  have hII (q : MvPolynomial ι ℝ) (i j : ι) :
      Integrable (fun ω ↦ A ω * eval (Y ω) q * (Z ω i * Z ω j)) P :=
    ((hInd q).comp measurable_id
      ((measurable_pi_apply i).mul (measurable_pi_apply j))).integrable_mul (hC q) (hZZ i j)
  constructor
  · simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hI (pderiv i p) i)]
    simp only [weighted_noise_coordinate (hC _) (hInd _) _ (hLaw _), Finset.sum_const_zero]
  · have assoc (a b c d : ℝ) : a * (b * (c * d)) = (a * b) * (c * d) :=
      (mul_assoc a b (c * d)).symm
    simp_rw [Finset.mul_sum, assoc]
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ (fun j _ ↦ hII (pderiv i (pderiv j p)) i j))]
    simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hII (pderiv _ (pderiv j p)) _ j),
      weighted_noise_pair (hC _) (hInd _) _ _ hLaw hCoord]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hC (pderiv i (pderiv i p))), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _

end C173WeightedGaussian

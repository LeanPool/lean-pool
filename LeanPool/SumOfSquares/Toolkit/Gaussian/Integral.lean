/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hermite
public import LeanPool.SumOfSquares.Toolkit.Distributions.Integral
public import TauCeti.Probability.Distributions.Gaussian.Moments
import LeanPool.SumOfSquares.GaussianComparison.Basic

/-!
# The Gaussian expectation as an integral

The algebraic Gaussian expectation `expect` of `SumOfSquares.Toolkit.Gaussian.Hermite`, defined by
the Wick moments, is the integral against the standard Gaussian measure
`Measure.pi fun _ ↦ gaussianReal 0 1` on `ℝ^ι` (`expect_eq_integral`, with polynomial coefficients
evaluated at a point in `eval_expect_eq_integral`). It identifies the definition, and gives
positivity: Reznick's theorem uses it for `E_g[F(g) H(g)²] ≥ 0` when `F ≥ 0` pointwise.

## Main results

* `integral_pow_gaussianReal`: the moments `∫ xᵏ dN(0, 1) = moment1 k`.
* `integrable_eval_gaussianReal`, `integrable_eval_pi_gaussianReal`: real polynomials are
  integrable against `N(0, 1)` and `N(0, 1)^ι`; in particular `‖x‖^{2k}`
  (`integrable_sum_sq_pow_pi_gaussianReal`).
* `integral_eval_gaussianReal`: `∫ p dN(0, 1) = E[p(g)]` for a univariate polynomial `p`.
* `expect_eq_integral`: `expect F = ∫ F dN(0, 1)^ι` for a real polynomial `F`.
* `measureMoment_pi_gaussianReal`, `momentExpect_measureMoment_pi_gaussianReal`: the moments of the
  measure `N(0, 1)^ι` (`SoS.measureMoment`) are `moment`, so `momentExpect` of them is `expect`.

## Proof sketch

The one-dimensional moments come from `TauCeti.Probability.Distributions.Gaussian.Moments`; Fubini
over the coordinates integrates each monomial, and linearity gives every polynomial. Polynomials
are integrable as the coordinates have finite moments of every order
(`ProbabilityTheory.memLp_eval_gaussianPi`, `MvPolynomial.integrable_eval_of_memLp`).
-/

@[expose] public section

namespace SoS

namespace Gaussian

open MvPolynomial MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The moments of the standard Gaussian: `∫ xᵏ dN(0, 1) = E[gᵏ]`, that is, `(k - 1)!!` for even
`k` and `0` for odd `k`. -/
theorem integral_pow_gaussianReal (k : ℕ) : ∫ x, x ^ k ∂gaussianReal 0 1 = moment1 k := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h
    rw [h, moment1, ite_eq_left (even_two_mul n)]
  · have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq, integral_id_gaussianReal,
      sub_zero] at h
    rw [h, moment1, ite_eq_right (Nat.not_even_two_mul_add_one n)]

/-- Powers are integrable against a real Gaussian measure. -/
theorem integrable_pow_gaussianReal {μ : ℝ} {v : ℝ≥0} (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal μ v) := by
  have h := (memLp_id_gaussianReal' (μ := μ) (v := v) k
    (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).mp ?_
  simpa only [id_eq, norm_pow] using h

/-- Real polynomials are integrable against the standard Gaussian measure `N(0, 1)`. -/
theorem integrable_eval_gaussianReal (p : Polynomial ℝ) :
    Integrable (fun x ↦ p.eval x) (gaussianReal 0 1) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_pow_gaussianReal i).const_mul _

/-- `∫ p dN(0, 1) = E[p(g)]` for a univariate polynomial `p`. -/
theorem integral_eval_gaussianReal (p : Polynomial ℝ) :
    ∫ z, p.eval z ∂gaussianReal 0 1 =
      expect (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℝ) p) := by
  simp_rw [Polynomial.eval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_pow_gaussianReal i).const_mul _, expect_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_pow_gaussianReal, smul_eq_C_mul, expect_C_mul, expect_X_pow]

variable {ι : Type*} [Fintype ι]

private theorem eval_monomial_eq_prod (x : ι → ℝ) (β : ι →₀ ℕ) (r : ℝ) :
    eval x (monomial β r) = r * ∏ c, x c ^ β c := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]

/-- Real polynomials are integrable against the standard Gaussian measure `N(0, 1)^ι`, whose
coordinates have finite moments of every order. -/
theorem integrable_eval_pi_gaussianReal (F : MvPolynomial ι ℝ) :
    Integrable (fun x ↦ eval x F) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  integrable_eval_of_memLp (fun i ↦ memLp_eval_gaussianPi i _ (ENNReal.natCast_ne_top _)) le_rfl

/-- **The algebraic Gaussian expectation is the Gaussian integral**: for a real polynomial `F`,
`E_g[F(g)] = ∫ F dγ` for the standard Gaussian measure `γ = N(0, 1)^ι` on `ℝ^ι`. -/
theorem expect_eq_integral (F : MvPolynomial ι ℝ) :
    expect F = ∫ x, eval x F ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  induction F using MvPolynomial.induction_on' with
  | monomial β r =>
    simp_rw [eval_monomial_eq_prod]
    rw [expect_monomial, smul_eq_mul, integral_const_mul,
      integral_fintype_prod_eq_prod (fun c y ↦ y ^ β c), mul_comm, moment,
      Finsupp.prod_fintype _ _ fun _ ↦ moment1_zero]
    simp only [integral_pow_gaussianReal]
  | add F G hF hG =>
    simp only [map_add]
    rw [integral_add (integrable_eval_pi_gaussianReal F) (integrable_eval_pi_gaussianReal G),
      expect_add, hF, hG]

/-- For coefficients that are polynomials in other indeterminates, evaluating them at a point `a`
commutes with the expectation: `E_g[F(a, g)] = ∫ F(a, x) dγ(x)`. -/
theorem eval_expect_eq_integral {σ : Type*} (a : σ → ℝ) (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    eval a (expect F) =
      ∫ x, eval x (F.map (eval a)) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [← expect_eq_integral]
  exact (expect_map_algHom (aeval a) F).symm

/-- The moments of the standard Gaussian measure `N(0, 1)^ι` are the Gaussian moments. -/
theorem measureMoment_pi_gaussianReal :
    measureMoment (Measure.pi fun _ : ι ↦ gaussianReal 0 1) = moment := by
  funext β
  have e := expect_eq_integral (monomial β (1 : ℝ))
  rw [expect_monomial, smul_eq_mul, mul_one] at e
  rw [e, measureMoment]
  simp [eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]

/-- The expectation from the moments of `N(0, 1)^ι` is the Gaussian expectation. -/
theorem momentExpect_measureMoment_pi_gaussianReal {R : Type*} [CommRing R] [Algebra ℝ R]
    (F : MvPolynomial ι R) :
    momentExpect (measureMoment (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) F = expect F := by
  rw [measureMoment_pi_gaussianReal]
  rfl

/-- `∫ ‖x‖^{2k} dN(0, 1)^ι < ∞`. -/
theorem integrable_sum_sq_pow_pi_gaussianReal (k : ℕ) :
    Integrable (fun x : ι → ℝ ↦ (∑ i, x i ^ 2) ^ k)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_eval_pi_gaussianReal
    ((∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ k)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [map_pow, map_sum, eval_X]

end Gaussian

end SoS

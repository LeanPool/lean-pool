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

public import LeanPool.SumOfSquares.PseudoExpectation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expectations as pseudo-expectations

For a probability measure on `σ → ℝ` whose coordinates have finite moments of order `ℓ`, the
expectation `f ↦ E f(x)` on the polynomials of degree at most `ℓ` is a pseudo-expectation of
degree `ℓ` (`SoS.PseudoExpectation.ofMeasure`), which satisfies every system whose constraints
hold almost surely (`SoS.PseudoExpectation.satisfies_ofMeasure`).

* `MvPolynomial.integrable_eval_of_memLp`: when the coordinates have finite moments of order `ℓ`
  under a finite measure, every polynomial of degree at most `ℓ` is integrable. A function `f` has
  a finite moment of order `n` when `‖f‖ⁿ` is integrable
  (`MeasureTheory.memLp_of_integrable_norm_pow`).
* `SoS.riesz_integral_apply`: the Riesz functional of the moments `y α = ∫ x^α dμ` of a measure is
  the integral on the polynomials whose monomials are integrable. On real polynomials, the
  expectation from moments (`SoS.momentExpect`) is the Riesz functional
  (`SoS.momentExpect_eq_riesz`).
* `SoS.integral_eval_monomial_zero`, `SoS.isPosSemidef_riesz_integral`: the moments
  `y α = E x^α` of such a probability measure have `y 0 = 1`, and their Riesz functional is
  positive semidefinite in degree `ℓ`; `SoS.PseudoExpectation.ofMeasure` is
  `SoS.PseudoExpectation.ofMoments y`, and it agrees with the expectation on the polynomials of
  degree at most `ℓ` (`SoS.PseudoExpectation.ofMeasure_apply`).

## References

* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
-/

@[expose] public section

namespace MeasureTheory

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-- A function `f` has a finite moment of order `n` (`MemLp f n μ`) when `‖f‖ⁿ` is integrable. -/
theorem memLp_of_integrable_norm_pow {f : α → E} {n : ℕ} (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ n) μ) : MemLp f n μ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsFiniteMeasure μ := (integrable_const_iff.1 (by simpa using hint)).resolve_left
      one_ne_zero
    simpa only [Nat.cast_zero] using memLp_zero_iff.2 ⟨hf, measure_lt_top _ _⟩
  · refine (integrable_norm_rpow_iff hf (by exact_mod_cast hn) (by simp)).1 ?_
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hint

end MeasureTheory

namespace MvPolynomial

open MeasureTheory

variable {σ : Type*} {ℓ : ℕ}

/-- A monomial of degree at most `ℓ` is integrable when the coordinates have finite moments of
order `ℓ`: it is at most `(1 + ∑ᵢ |xᵢ|)^ℓ` in absolute value. -/
private theorem integrable_prod_pow {μ : Measure (σ → ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ i, MemLp (fun x : σ → ℝ ↦ x i) ℓ μ) {m : σ →₀ ℕ} (hm : m.degree ≤ ℓ) :
    Integrable (fun x : σ → ℝ ↦ ∏ i ∈ m.support, x i ^ m i) μ := by
  have hu : MemLp (fun x : σ → ℝ ↦ 1 + ∑ i ∈ m.support, ‖x i‖) ℓ μ :=
    (memLp_const 1).add (memLp_finsetSum _ fun i _ ↦ (hμ i).norm)
  have hmeas : Measurable fun x : σ → ℝ ↦ ∏ i ∈ m.support, x i ^ m i :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const _
  refine hu.integrable_norm_pow'.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hsum : 0 ≤ ∑ i ∈ m.support, ‖x i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have h1 : 1 ≤ 1 + ∑ i ∈ m.support, ‖x i‖ := le_add_of_nonneg_right hsum
  rw [norm_prod, Real.norm_of_nonneg (zero_le_one.trans h1)]
  calc ∏ i ∈ m.support, ‖x i ^ m i‖ ≤ ∏ i ∈ m.support, (1 + ∑ j ∈ m.support, ‖x j‖) ^ m i := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        exact (Finset.single_le_sum (f := fun j ↦ ‖x j‖) (fun j _ ↦ norm_nonneg _) hi).trans
          (le_add_of_nonneg_left zero_le_one)
    _ = (1 + ∑ j ∈ m.support, ‖x j‖) ^ m.degree := by
        rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    _ ≤ (1 + ∑ j ∈ m.support, ‖x j‖) ^ ℓ := pow_le_pow_right₀ h1 hm

/-- When the coordinates have finite moments of order `ℓ` under a finite measure, every polynomial
of degree at most `ℓ` is integrable. -/
theorem integrable_eval_of_memLp {μ : Measure (σ → ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ i, MemLp (fun x : σ → ℝ ↦ x i) ℓ μ) {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ ℓ) :
    Integrable (fun x ↦ eval x f) μ := by
  simp only [eval_eq]
  exact integrable_finsetSum _ fun m hm ↦
    (integrable_prod_pow hμ ((le_totalDegree hm).trans hf)).const_mul _

end MvPolynomial

namespace SoS

open MvPolynomial MeasureTheory

variable {σ : Type*} {ℓ : ℕ}

/-- **The Riesz functional of the moments of a measure is the integral**: for the moments
`y α = ∫ x^α dμ` of a measure `μ`, `riesz y f = ∫ f dμ` for every polynomial `f` whose monomials
are integrable. -/
theorem riesz_integral_apply {μ : Measure (σ → ℝ)} {f : MvPolynomial σ ℝ}
    (hf : ∀ m ∈ f.support, Integrable (fun x ↦ eval x (monomial m 1)) μ) :
    riesz (fun m ↦ ∫ x, eval x (monomial m 1) ∂μ) f = ∫ x, eval x f ∂μ := by
  have hmono : ∀ (x : σ → ℝ) (m : σ →₀ ℕ), eval x (monomial m 1) = ∏ i ∈ m.support, x i ^ m i :=
    fun x m ↦ by rw [eval_monomial, one_mul, Finsupp.prod]
  simp only [hmono] at hf
  simp only [riesz_apply, hmono, eval_eq, ← integral_const_mul]
  exact (integral_finsetSum _ fun m hm ↦ (hf m hm).const_mul _).symm

/-- The monomials of a polynomial of degree at most `ℓ` are integrable when the coordinates have
finite moments of order `ℓ` under a finite measure. -/
private theorem integrable_eval_monomial {μ : Measure (σ → ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ i, MemLp (fun x : σ → ℝ ↦ x i) ℓ μ) {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ ℓ)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) : Integrable (fun x ↦ eval x (monomial m (1 : ℝ))) μ :=
  integrable_eval_of_memLp hμ
    ((totalDegree_monomial_le m (1 : ℝ)).trans ((le_totalDegree hm).trans hf))

/-- The moment `E x^0` of a probability measure is `1`. -/
theorem integral_eval_monomial_zero (μ : Measure (σ → ℝ)) [IsProbabilityMeasure μ] :
    ∫ x, eval x (monomial (0 : σ →₀ ℕ) (1 : ℝ)) ∂μ = 1 := by
  simp

/-- The Riesz functional of the moments `y α = E x^α` of a finite measure whose coordinates have
finite moments of order `ℓ` is positive semidefinite in degree `ℓ`.

Known; the expectation over a random vector is a pseudo-expectation of every degree [BBHKSZ12, §3,
after Definition 3.2], and the moment matrix of a measure with moments up to order `2t` is positive
semidefinite [Lau09, Lemma 4.2(i)]. -/
theorem isPosSemidef_riesz_integral (μ : Measure (σ → ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ i, MemLp (fun x : σ → ℝ ↦ x i) ℓ μ) :
    IsPosSemidef (riesz fun m ↦ ∫ x, eval x (monomial m 1) ∂μ) ℓ := by
  intro g hg
  have hdeg : (g * g).totalDegree ≤ ℓ := (totalDegree_mul g g).trans (by omega)
  rw [riesz_integral_apply fun m hm ↦ integrable_eval_monomial hμ hdeg hm]
  exact integral_nonneg fun x ↦ by rw [eval_mul]; exact mul_self_nonneg _

namespace PseudoExpectation

/-- **The expectation over a probability measure** `μ` on `σ → ℝ` whose coordinates have finite
moments of order `ℓ`: the pseudo-expectation of degree `ℓ` whose moments `𝔼 x^α`, `|α| ≤ ℓ`, are
those of `μ`. -/
noncomputable def ofMeasure (ℓ : ℕ) (μ : Measure (σ → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ i, MemLp (fun x : σ → ℝ ↦ x i) ℓ μ) : PseudoExpectation σ ℓ :=
  ofMoments (fun m ↦ ∫ x, eval x (monomial m 1) ∂μ) (integral_eval_monomial_zero μ)
    (isPosSemidef_riesz_integral μ hμ)

/-- On the polynomials of degree at most `ℓ`, `SoS.PseudoExpectation.ofMeasure` is the
expectation.

Known; the expectation over a random vector is a pseudo-expectation of every degree [BBHKSZ12, §3,
after Definition 3.2], and the moment matrix of a measure with moments up to order `2t` is positive
semidefinite [Lau09, Lemma 4.2(i)]. -/
theorem ofMeasure_apply (μ : Measure (σ → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ i, MemLp (fun x : σ → ℝ ↦ x i) ℓ μ) {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ ℓ) :
    ofMeasure ℓ μ hμ f = ∫ x, eval x f ∂μ := by
  rw [ofMeasure, ofMoments_apply]
  exact riesz_integral_apply fun m hm ↦ integrable_eval_monomial hμ hf hm

/-- The expectation over a probability measure satisfies every system whose constraints hold almost
surely.

Known; for satisfaction, the localizing matrix of a measure supported by `{g ≥ 0}` is positive
semidefinite [Lau09, Lemma 4.2(ii)], applied to `g = ∏_{p ∈ S} p`, and an equality that holds almost
surely has `𝔼[r h] = 0`. -/
theorem satisfies_ofMeasure {A : System σ} (μ : Measure (σ → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ i, MemLp (fun x : σ → ℝ ↦ x i) ℓ μ) (hA : ∀ p ∈ A.ineq, ∀ᵐ x ∂μ, 0 ≤ eval x p)
    (hH : ∀ h ∈ A.eq, ∀ᵐ x ∂μ, eval x h = 0) : (ofMeasure ℓ μ hμ).Satisfies A := by
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · have hdeg : (s * ∏ p ∈ S, p).totalDegree ≤ ℓ :=
      (totalDegree_mul _ _).trans ((Nat.add_le_add_left (totalDegree_finsetProd _ _) _).trans hd)
    rw [ofMeasure_apply μ hμ hdeg]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(Filter.eventually_all_finset S).2 fun p hp ↦ hA p (hS hp)] with x hx
    rw [Pi.zero_apply, eval_mul, map_prod]
    exact mul_nonneg (hs.map (eval x)).nonneg (Finset.prod_nonneg hx)
  · rw [ofMeasure_apply μ hμ ((totalDegree_mul _ _).trans hd)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hH h hh] with x hx
    rw [eval_mul, hx, mul_zero, Pi.zero_apply]

end PseudoExpectation

end SoS

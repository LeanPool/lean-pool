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

public import LeanPool.SumOfSquares.Toolkit.Distributions.Basic
public import LeanPool.SumOfSquares.Expectation

/-!
# Moments of a measure

The moments of a measure `μ` on `ℝ^ι` are `E[X^β] = ∫ x^β dμ` (`SoS.measureMoment`), the moments
of `SoS.PseudoExpectation.ofMeasure` (`SoS.measureMoment_eq_integral_eval_monomial`), and the
expectation from these moments (`SoS.momentExpect`) is the integral against `μ`: for a real
polynomial `F` whose monomials are integrable, `E[F] = ∫ F dμ` (`SoS.momentExpect_measureMoment`),
and with polynomial coefficients evaluated at a point in `SoS.eval_momentExpect_measureMoment`.

## Main results

* `SoS.integrable_monomial_of_integrable`: for a finite measure with `∫ ‖x‖^{2k} dμ < ∞`, every
  coordinate has a finite moment of order `2k` (`SoS.memLp_apply_of_integrable_sum_sq_pow`), so
  the monomials of degree at most `2k` are integrable, and so is `(1 + ‖x‖²)^k`
  (`SoS.integrable_one_add_sum_sq_pow`); for a random vector `Y` on a finite measure space,
  `E ‖Y‖^{2k} < ∞` for `k ≤ N` when `E ‖Y‖^{2N} < ∞` (`SoS.integrable_sum_sq_pow_of_le`).
* `SoS.momentExpect_measureMoment`: `E[F] = ∫ F dμ`.
* `SoS.momentExpect_measureMoment_sq_nonneg`: `E[p²] ≥ 0` for `p` of degree at most `k`, so the
  moments of a measure are positive on squares.
* `SoS.eval_momentExpect_measureMoment_pairing_pow`: `E[⟨a, X⟩^{2t}]` at a real point `v` is
  `∫ ⟨v, x⟩^{2t} dμ`, for `t ≤ k`.

## Proof sketch

`|xᵢ|^{2k} ≤ ‖x‖^{2k}`, so the coordinates have finite moments of order `2k`, and the monomials of
degree at most `2k` are integrable (`MvPolynomial.integrable_eval_of_memLp`). On real polynomials
the expectation from moments is the Riesz functional of the moments (`SoS.momentExpect_eq_riesz`),
so `E[F] = ∫ F dμ` (`SoS.riesz_integral_apply`), and `E[p²] ≥ 0` is the positivity of the Riesz
functional of the moments of `μ` (`SoS.isPosSemidef_riesz_integral`).
-/

@[expose] public section

namespace SoS

open MvPolynomial MeasureTheory Finset

variable {ι : Type*} [Fintype ι]

/-- The **moments of a measure** `μ` on `ℝ^ι`: `E[X^β] = ∫ x^β dμ`. -/
noncomputable def measureMoment (μ : Measure (ι → ℝ)) (β : ι →₀ ℕ) : ℝ :=
  ∫ x, ∏ i, x i ^ β i ∂μ

/-- The monomial `x^β` evaluates as `∏ᵢ xᵢ^{βᵢ}`. -/
private theorem eval_monomial_one (x : ι → ℝ) (β : ι →₀ ℕ) :
    eval x (monomial β (1 : ℝ)) = ∏ i, x i ^ β i := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun i ↦ pow_zero _]

/-- The moments of `μ` are the integrals of the monomials, the moments of
`SoS.PseudoExpectation.ofMeasure`. -/
theorem measureMoment_eq_integral_eval_monomial (μ : Measure (ι → ℝ)) :
    measureMoment μ = fun β ↦ ∫ x, eval x (monomial β 1) ∂μ := by
  simp_rw [eval_monomial_one]
  rfl

variable {μ : Measure (ι → ℝ)}

/-- For `∫ ‖x‖^{2k} dμ < ∞`, every coordinate has a finite moment of order `2k`. -/
theorem memLp_apply_of_integrable_sum_sq_pow {k : ℕ}
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) (i : ι) :
    MemLp (fun x ↦ x i) (2 * k : ℕ) μ := by
  refine memLp_of_integrable_norm_pow (measurable_pi_apply i).aestronglyMeasurable
    (hint.mono' ((continuous_apply i).norm.pow _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
  rw [norm_pow, norm_norm, pow_mul, Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (sq_nonneg _) (single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i)) k

/-- For a finite measure with `∫ ‖x‖^{2k} dμ < ∞`, the monomials `x^β` of degree at most `2k` are
integrable. -/
theorem integrable_monomial_of_integrable [IsFiniteMeasure μ] {k : ℕ}
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) {β : ι →₀ ℕ} (hβ : β.degree ≤ 2 * k) :
    Integrable (fun x ↦ ∏ i, x i ^ β i) μ := by
  simpa only [eval_monomial_one] using integrable_eval_of_memLp
    (memLp_apply_of_integrable_sum_sq_pow hint) ((totalDegree_monomial_le β (1 : ℝ)).trans hβ)

/-- For a finite measure with `∫ ‖x‖^{2k} dμ < ∞`, also `∫ (1 + ‖x‖²)^k dμ < ∞`. -/
theorem integrable_one_add_sum_sq_pow [IsFiniteMeasure μ] {k : ℕ}
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) :
    Integrable (fun x ↦ (1 + ∑ i, x i ^ 2) ^ k) μ := by
  refine (((integrable_const 1).add hint).const_mul (2 ^ k)).mono'
    (by fun_prop : Continuous fun x : ι → ℝ ↦ (1 + ∑ i, x i ^ 2) ^ k).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  set S := ∑ i, x i ^ 2
  have hS : 0 ≤ S := sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have h1 : 1 + S ≤ 2 * max 1 S := by linarith [le_max_left 1 S, le_max_right 1 S]
  have h2 : max 1 S ^ k ≤ 1 + S ^ k := by
    rcases le_total S 1 with h | h
    · rw [max_eq_left h, one_pow]
      linarith [pow_nonneg hS k]
    · rw [max_eq_right h]
      linarith
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  calc (1 + S) ^ k ≤ (2 * max 1 S) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * max 1 S ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (1 + S ^ k) := by gcongr

/-- `E ‖Y‖^{2k} < ∞` for `k ≤ N` when `E ‖Y‖^{2N} < ∞`, for a random vector `Y` on a finite
measure space. -/
theorem integrable_sum_sq_pow_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ι → ℝ} (hY : AEMeasurable Y P) {N k : ℕ}
    (hint : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ N) P) (hk : k ≤ N) :
    Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ k) P := by
  refine ((integrable_const (1 : ℝ)).add hint).mono'
    ((by fun_prop : Continuous fun y : ι → ℝ ↦ (∑ i, y i ^ 2) ^ k).measurable.comp_aemeasurable
      hY).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hS : 0 ≤ ∑ i, Y ω i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hS k), Pi.add_apply]
  rcases le_total (∑ i, Y ω i ^ 2) 1 with h | h
  · linarith [pow_le_one₀ hS h (n := k), pow_nonneg hS N]
  · linarith [pow_le_pow_right₀ h hk]

/-- **The expectation from the moments of a measure is the integral**: `E[F] = ∫ F dμ` for a real
polynomial `F` whose monomials are integrable. -/
theorem momentExpect_measureMoment (F : MvPolynomial ι ℝ)
    (hF : ∀ β ∈ F.support, Integrable (fun x ↦ ∏ i, x i ^ β i) μ) :
    momentExpect (measureMoment μ) F = ∫ x, eval x F ∂μ := by
  rw [momentExpect_eq_riesz, measureMoment_eq_integral_eval_monomial]
  exact riesz_integral_apply fun β hβ ↦ by simpa only [eval_monomial_one] using hF β hβ

/-- For coefficients that are polynomials in indeterminates `a`, evaluating them at a point
commutes with the expectation: `E[F(a, X)] = ∫ F(a, x) dμ(x)`, when the monomials of `F` are
integrable. -/
theorem eval_momentExpect_measureMoment {σ : Type*} (a : σ → ℝ)
    (F : MvPolynomial ι (MvPolynomial σ ℝ))
    (hF : ∀ β ∈ F.support, Integrable (fun x ↦ ∏ i, x i ^ β i) μ) :
    eval a (momentExpect (measureMoment μ) F) = ∫ x, eval x (F.map (eval a)) ∂μ := by
  rw [← momentExpect_measureMoment _ fun β hβ ↦ hF β (support_map_subset _ _ hβ)]
  exact (momentExpect_map_algHom _ (aeval a) F).symm

/-- **Positivity on squares**: for a finite measure with `∫ ‖x‖^{2k} dμ < ∞`, `E[p²] ≥ 0` for real
polynomials `p` of degree at most `k`. -/
theorem momentExpect_measureMoment_sq_nonneg [IsFiniteMeasure μ] {k : ℕ}
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ k) : 0 ≤ momentExpect (measureMoment μ) (p ^ 2) := by
  rw [momentExpect_eq_riesz, measureMoment_eq_integral_eval_monomial, sq]
  exact isPosSemidef_riesz_integral μ (memLp_apply_of_integrable_sum_sq_pow hint) p (by omega)

/-- `E_μ ⟨v, x⟩^{2t}` at a real point `v` is `∫ ⟨v, x⟩^{2t} dμ`, for `∫ ‖x‖^{2k} dμ < ∞` and
`t ≤ k`. -/
theorem eval_momentExpect_measureMoment_pairing_pow {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {t k : ℕ} (htk : t ≤ k) (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) (v : ι → ℝ) :
    eval v (momentExpect (measureMoment μ) (pairing ^ (2 * t))) =
      ∫ x, (∑ i, v i * x i) ^ (2 * t) ∂μ := by
  rw [eval_momentExpect_measureMoment v _ fun β hβ ↦ integrable_monomial_of_integrable hint
    ((le_totalDegree hβ).trans ((totalDegree_pairing_pow_le _).trans (by omega)))]
  simp [pairing]

end SoS

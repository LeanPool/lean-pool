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

public import LeanPool.SumOfSquares.Toolkit.Distributions.Subgaussian.Convex
public import LeanPool.SumOfSquares.Toolkit.Distributions.Subgaussian.Truncation
public import LeanPool.SumOfSquares.Toolkit.Distributions.Positive
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality

/-!
# Moments of subgaussian distributions

Let `μ` be a probability measure on `ℝ^ι`, `n = |ι|`, and `t ≥ 0`.

* **Moments of subgaussian distributions**, moment generating function form
  (`SoS.Derives.moment_le_of_mgf_le`): if `e^{⟨h, x⟩}` is integrable and
  `∫ e^{⟨h, x⟩} dμ ≤ e^{σ² ‖h‖²/2}` for every real `h`, then `E_μ ⟨a, x⟩^{2t} ≤ K ‖a‖^{2t}` with
  `K = (384 σ)^{2t} (2t - 1)!!` for indeterminates `a`, from no hypotheses, in degree `2t` and size
  `K (n^t + n^{2t})`.
* **Moments of subgaussian distributions** (`SoS.Derives.moment_le_of_subgaussian`): with
  `k = max(⌈n/2⌉, 4t)`, if `∫ ‖x‖^{2k} dμ < ∞` and `∫ ⟨v, x⟩^{2j} dμ ≤ (2j s² ‖v‖²)^j` for all
  `j ≤ k` and real `v`, then `E_μ ⟨a, x⟩^{2t} ≤ (3072 s √(2t))^{2t} ‖a‖^{2t}` for indeterminates
  `a`, from no hypotheses, in degree `2t` and size `(2t)^t s^{2t} (3072^{2t} n^t + n^{2t})`.

The moments are not centered; for a distribution with mean `m`, apply them to `x - m`. The orders
`(C σ √(2t))^{2t}` and `(C s √(2t))^{2t}` are those of the Gaussian, and the degree `2t` is the
least possible.

**Proof.**
* The form `f = K ‖v‖^{2t} - E_μ ⟨v, x⟩^{2t}` of degree `2t` has `𝔼 f ≥ 0` for every
  degree-`2t` pseudo-expectation `𝔼` on the sphere (`SoS.Subgaussian.apply_momentExpect_le`), so
  it is a sum of squares by duality on the sphere
  (`SoS.isSumSq_of_forall_nonneg_pseudoExpectation_sphere`, `SoS.Subgaussian.isSumSq_of_mgf_le`).
  The size:
  `‖E_μ ⟨a, x⟩^{2t}‖₁ ≤ n^{2t} maxᵢ ∫ xᵢ^{2t} dμ ≤ K n^{2t}`
  (`SoS.coeffNorm1_momentExpect_pairing_pow_le`).
* For `s = 1`, the truncation `ν` of `μ` at radius `√(32k)` (`SoS.Subgaussian.trunc`) has
  `∫ e^{⟨h, x⟩} dν ≤ e^{8² ‖h‖²/2}`, so `3072^{2t} (2t - 1)!! ‖v‖^{2t} - E_ν ⟨v, x⟩^{2t}` is a
  sum of squares, and so is `(2t)^t ‖v‖^{2t} + E_ν ⟨v, x⟩^{2t} - E_μ ⟨v, x⟩^{2t}` by the tail
  estimate (`SoS.Subgaussian.isSumSq_tail`). Adding them gives
  `3072^{2t} (2t)^t ‖v‖^{2t} - E_μ ⟨v, x⟩^{2t}` (`SoS.Subgaussian.isSumSq_core`), as
  `(2t)^t + 3072^{2t} (2t - 1)!! ≤ 3072^{2t} (2t)^t` by `2^t (2t - 1)!! ≤ (2t)^t`. For
  `s ≠ 0`, rescale `μ` by `s⁻¹`; for `s = 0` the hypothesis at `j = t` makes the moments vanish.
  The size as above, with `∫ xᵢ^{2t} dμ ≤ (2t s²)^t`.

[DHPT25] proves the existence of these squares by duality and Talagrand's majorizing measures,
with an unspecified constant; here the convex comparison of `SumOfSquares.GaussianComparison`
gives the constant.

## References

* [I. Diakonikolas, S. B. Hopkins, A. Pensia, and S. Tiegel, *SoS certifiability of subgaussian
  distributions and its algorithmic applications*][DHPT25]
-/

@[expose] public section

namespace SoS

open MvPolynomial MeasureTheory Finset
open scoped Nat

variable {ι : Type*} [Fintype ι]

namespace Subgaussian

variable {μ : Measure (ι → ℝ)}

/-! ### Sizes -/

/-- `‖c ‖v‖^{2t}‖₁ ≤ c n^t`. -/
private theorem coeffNorm1_C_mul_sum_X_sq_pow_le {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    coeffNorm1 (C c * (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) ≤ c * (Fintype.card ι : ℝ) ^ t := by
  refine (coeffNorm1_mul_le_of_le (coeffNorm1_C c).le
    (coeffNorm1_pow_le_of_le coeffNorm1_sum_X_sq.le t)).trans_eq ?_
  rw [abs_of_nonneg hc]

/-- `‖E_μ ⟨a, x⟩^{2t}‖₁ ≤ K n^{2t}` when `∫ xᵢ^{2t} dμ ≤ K` for every `i`, and `K = 1` for
`t = 0`. -/
private theorem coeffNorm1_momentExpect_le [IsProbabilityMeasure μ] {t k : ℕ} (htk : t ≤ k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) {K : ℝ}
    (hK : ∀ i, measureMoment μ (Finsupp.single i (2 * t)) ≤ K) (h0 : t = 0 → K = 1) :
    coeffNorm1 (momentExpect (measureMoment μ) (pairing ^ (2 * t))) ≤
      K * (Fintype.card ι : ℝ) ^ (2 * t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [h0 rfl, momentExpect_one, measureMoment]
  exact coeffNorm1_momentExpect_pairing_pow_le
    (fun p hp ↦ momentExpect_measureMoment_sq_nonneg hint (hp.trans htk)) ht hK

private theorem totalDegree_le (c : ℝ) (t : ℕ) :
    (C c * (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t -
      momentExpect (measureMoment μ) (pairing ^ (2 * t))).totalDegree ≤ 2 * t := by
  refine (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
    (totalDegree_pow_le_of_le t (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X_pow i 2).le)))
    (totalDegree_momentExpect_pairing_pow_le _ (2 * t))).trans ?_
  rw [mul_comm t 2, max_self]

private theorem measureMoment_single (μ : Measure (ι → ℝ)) (i : ι) (m : ℕ) :
    measureMoment μ (Finsupp.single i m) = ∫ x, x i ^ m ∂μ := by
  classical
  simp [measureMoment, Finsupp.single_apply, pow_ite]

private theorem sum_single_mul [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    ∑ j, (Pi.single i 1 : ι → ℝ) j * x j = x i := by
  simp [Pi.single_apply]

private theorem sum_single_sq [DecidableEq ι] (i : ι) :
    ∑ j, (Pi.single i 1 : ι → ℝ) j ^ 2 = 1 := by
  simp [Pi.single_apply]

/-! ### The moment generating function form -/

section MGF

variable [IsProbabilityMeasure μ] {σ : ℝ}
  (hint : ∀ h : ι → ℝ, Integrable (fun x ↦ Real.exp (∑ i, h i * x i)) μ)
  (hmgf : ∀ h : ι → ℝ,
    ∫ x, Real.exp (∑ i, h i * x i) ∂μ ≤ Real.exp (σ ^ 2 * (∑ i, h i ^ 2) / 2))
include hint hmgf

/-- **The sum of squares for subgaussian moments**, moment generating function form: for a
probability measure `μ` on `ℝ^ι` with `e^{⟨h, x⟩}` integrable and
`∫ e^{⟨h, x⟩} dμ ≤ e^{σ² ‖h‖²/2}` for every real `h`, the polynomial
`(384 σ)^{2t} (2t - 1)!! ‖v‖^{2t} - E_μ ⟨v, x⟩^{2t}` in the indeterminates `v` is a sum of
squares. -/
theorem isSumSq_of_mgf_le (t : ℕ) :
    IsSumSq (C ((384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ)) * (∑ i, X i ^ 2) ^ t -
      momentExpect (measureMoment μ) (pairing ^ (2 * t))) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · convert isSumSq_C (σ := ι) (le_refl (0 : ℝ)) using 1
    simp [momentExpect_one, measureMoment]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [pairing, zero_pow (show t ≠ 0 by omega), zero_pow (show 2 * t ≠ 0 by omega)]
  have hint' := integrable_normSq_pow_of_integrable_exp hint t
  have hf : (C ((384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ)) * (∑ i, X i ^ 2) ^ t -
      momentExpect (measureMoment μ) (pairing ^ (2 * t))).IsHomogeneous (2 * t) := by
    rw [momentExpect_pairing_pow_eq_kernelPoly hint']
    exact ((isHomogeneous_sum_X_sq.pow t).C_mul _).sub (isHomogeneous_kernelPoly t _)
  refine isSumSq_of_forall_nonneg_pseudoExpectation_sphere hf fun E hE ↦ ?_
  have h := apply_momentExpect_le μ hint hmgf E
  rw [Duality.apply_sum_X_sq_pow hE, mul_one] at h
  rw [map_sub, E.map_C_mul, Duality.apply_sum_X_sq_pow hE, mul_one]
  linarith

/-- `‖K ‖v‖^{2t} - E_μ ⟨v, x⟩^{2t}‖₁ ≤ K (n^t + n^{2t})`. -/
private theorem coeffNorm1_le_of_mgf_le (t : ℕ) :
    coeffNorm1 (C ((384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ)) * (∑ i, X i ^ 2) ^ t -
      momentExpect (measureMoment μ) (pairing ^ (2 * t))) ≤
    (384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ) *
      ((Fintype.card ι : ℝ) ^ t + (Fintype.card ι : ℝ) ^ (2 * t)) := by
  have hσ : 0 ≤ (384 * σ) ^ (2 * t) := (even_two_mul t).pow_nonneg _
  have hK : ∀ i, measureMoment μ (Finsupp.single i (2 * t)) ≤
      (384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ) := fun i ↦ by
    classical
    have h := integral_pairing_pow_le μ hint hmgf t (Pi.single i 1)
    simp only [sum_single_mul, sum_single_sq, one_pow, mul_one] at h
    rwa [measureMoment_single]
  refine (coeffNorm1_sub_le_of_le (coeffNorm1_C_mul_sum_X_sq_pow_le (by positivity) t)
    (coeffNorm1_momentExpect_le le_rfl (integrable_normSq_pow_of_integrable_exp hint t) hK
      fun ht ↦ by simp [ht])).trans_eq ?_
  ring

end MGF

/-! ### The moment form -/

/-- `2^t (2t - 1)!! ≤ (2t)^t`. -/
private theorem doubleFactorial_mul_two_pow_le (t : ℕ) : (2 * t - 1)‼ * 2 ^ t ≤ (2 * t) ^ t := by
  rcases t with _ | m
  · simp
  have e : (2 * (m + 1))! = (m + 1)! * ((2 * m + 1)‼ * 2 ^ (m + 1)) := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Nat.doubleFactorial_two_mul]
    ring
  have h := Nat.factorial_mul_descFactorial (show m + 1 ≤ 2 * (m + 1) by omega)
  rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega, e] at h
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos (m + 1))
  rw [← h]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

private theorem const_le {t : ℕ} (ht : 1 ≤ t) :
    (2 * t : ℝ) ^ t + 3072 ^ (2 * t) * ((2 * t - 1)‼ : ℝ) ≤
      3072 ^ (2 * t) * (2 * t) ^ t := by
  have hD : ((2 * t - 1)‼ : ℝ) * 2 ^ t ≤ (2 * t) ^ t := by
    exact_mod_cast doubleFactorial_mul_two_pow_le t
  have h2 : (2 : ℝ) ≤ 2 ^ t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht
  have hc : (4 : ℝ) ≤ 3072 ^ (2 * t) :=
    (by norm_num : (4 : ℝ) ≤ 3072 ^ 1).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hD0 : (0 : ℝ) ≤ (2 * t - 1)‼ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (2 * t) ^ t := by positivity
  have h1 : 2 * ((2 * t - 1)‼ : ℝ) ≤ (2 * t) ^ t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3072 ^ (2 * t)),
    mul_le_mul_of_nonneg_right hc hB0]

/-- **The sum of squares for subgaussian moments**: for a probability measure `μ` on `ℝ^ι` with
`∫ ‖x‖^{2k} dμ < ∞` and `∫ ⟨v, x⟩^{2j} dμ ≤ (2j ‖v‖²)^j` for every `j ≤ k`, where `4t ≤ k`,
`|ι| ≤ 2k`, and `t ≥ 1`, the polynomial `3072^{2t} (2t)^t ‖v‖^{2t} - E_μ ⟨v, x⟩^{2t}` in the
indeterminates `v` is a sum of squares. -/
theorem isSumSq_core (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {t k : ℕ} (ht : 1 ≤ t)
    (hk : 4 * t ≤ k) (hn : Fintype.card ι ≤ 2 * k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * ∑ i, v i ^ 2) ^ j) :
    IsSumSq (C (3072 ^ (2 * t) * (2 * t) ^ t : ℝ) * (∑ i, X i ^ 2) ^ t -
      momentExpect (measureMoment μ) (pairing ^ (2 * t))) := by
  have := isProbabilityMeasure_trunc (μ := μ) (radius k)
  have h1 := isSumSq_tail ht hk hn hint hsub
  have h2 := isSumSq_of_mgf_le (μ := trunc μ (radius k)) (σ := 8)
    (fun h ↦ integrable_exp_trunc _ h) (fun h ↦ (integral_exp_trunc_le hint hsub h).trans_eq (by
      simp only [dotProduct, ← sq]
      ring_nf)) t
  rw [show (384 * 8 : ℝ) = 3072 by norm_num] at h2
  have hN : IsSumSq ((∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) :=
    (IsSumSq.sum_sq univ fun i ↦ (X i : MvPolynomial ι ℝ)).pow t
  convert (h1.add h2).add (isSumSq_C_mul (sub_nonneg.2 (const_le ht)) hN) using 1
  simp only [map_add, map_sub, map_mul]
  ring

/-! ### Rescaling -/

variable {s : ℝ} {k : ℕ}

/-- The image of `μ` under `x ↦ s⁻¹ x`. -/
private noncomputable def rescale (μ : Measure (ι → ℝ)) (s : ℝ) : Measure (ι → ℝ) :=
  μ.map fun x ↦ s⁻¹ • x

omit [Fintype ι] in
private theorem measurable_smul [Finite ι] (s : ℝ) : Measurable fun x : ι → ℝ ↦ s⁻¹ • x :=
  (continuous_const_smul s⁻¹).measurable

omit [Fintype ι] in
private theorem isProbabilityMeasure_rescale [IsProbabilityMeasure μ] (s : ℝ) :
    IsProbabilityMeasure (rescale μ s) := by
  unfold rescale
  infer_instance

omit [Fintype ι] in
private theorem integral_rescale [Finite ι] (s : ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂rescale μ s = ∫ x, f (s⁻¹ • x) ∂μ :=
  integral_map (measurable_smul s).aemeasurable hf.aestronglyMeasurable

private theorem integrable_rescale (s : ℝ) (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) :
    Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) (rescale μ s) := by
  rw [rescale, integrable_map_measure
    (by fun_prop : Continuous fun x : ι → ℝ ↦ (∑ i, x i ^ 2) ^ k).aestronglyMeasurable
    (measurable_smul s).aemeasurable]
  refine (hint.const_mul ((s⁻¹ ^ 2) ^ k)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]

private theorem integral_rescale_le (hs : s ≠ 0)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * s ^ 2 * ∑ i, v i ^ 2) ^ j)
    (j : ℕ) (hj : j ≤ k) (v : ι → ℝ) :
    ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂rescale μ s ≤ (2 * j * ∑ i, v i ^ 2) ^ j := by
  rw [integral_rescale s (by fun_prop)]
  convert hsub j hj fun i ↦ s⁻¹ * v i using 2
  · simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (v _), mul_assoc]
  · simp only [mul_pow, ← mul_sum]
    field_simp

/-- `E_μ ⟨v, x⟩^{2t} = s^{2t} E_{μ'} ⟨v, x⟩^{2t}` for the image `μ'` of `μ` under `x ↦ s⁻¹ x`. -/
private theorem momentExpect_rescale [IsProbabilityMeasure μ] (hs : s ≠ 0) {t : ℕ} (htk : t ≤ k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) :
    momentExpect (measureMoment μ) (pairing ^ (2 * t)) =
      C (s ^ (2 * t)) * momentExpect (measureMoment (rescale μ s)) (pairing ^ (2 * t)) := by
  have := isProbabilityMeasure_rescale (μ := μ) s
  refine MvPolynomial.funext fun v ↦ ?_
  rw [map_mul, eval_C, eval_momentExpect_measureMoment_pairing_pow htk hint,
    eval_momentExpect_measureMoment_pairing_pow htk (integrable_rescale s hint),
    integral_rescale s (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (v _), ← mul_sum]
  rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_mul]

/-- For `s = 0`, `E_μ ⟨v, x⟩^{2t}` vanishes. -/
private theorem momentExpect_eq_zero [IsFiniteMeasure μ] {t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * (0 : ℝ) ^ 2 * ∑ i, v i ^ 2) ^ j) :
    momentExpect (measureMoment μ) (pairing ^ (2 * t)) = 0 := by
  refine MvPolynomial.funext fun v ↦ ?_
  rw [eval_momentExpect_measureMoment_pairing_pow htk hint, map_zero]
  refine le_antisymm ((hsub t htk v).trans_eq ?_) (integral_nonneg fun x ↦ ?_)
  · rw [sq, mul_zero, mul_zero, zero_mul, zero_pow (by omega)]
  · exact (even_two_mul t).pow_nonneg _

/-- The sum of squares, for any `s`. -/
private theorem isSumSq_sub [IsProbabilityMeasure μ] {t : ℕ} (ht : 1 ≤ t) (hk : 4 * t ≤ k)
    (hn : Fintype.card ι ≤ 2 * k) (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * s ^ 2 * ∑ i, v i ^ 2) ^ j) :
    IsSumSq (C (3072 ^ (2 * t) * (2 * t) ^ t * s ^ (2 * t) : ℝ) * (∑ i, X i ^ 2) ^ t -
      momentExpect (measureMoment μ) (pairing ^ (2 * t))) := by
  have htk : t ≤ k := by omega
  rcases eq_or_ne s 0 with rfl | hs
  · rw [momentExpect_eq_zero ht htk hint hsub, zero_pow (by omega), mul_zero, map_zero,
      zero_mul, sub_zero]
    exact .zero
  have := isProbabilityMeasure_rescale (μ := μ) s
  have h := isSumSq_core (rescale μ s) ht hk hn (integrable_rescale s hint)
    (integral_rescale_le hs hsub)
  rw [momentExpect_rescale hs htk hint]
  convert isSumSq_C_mul ((even_two_mul t).pow_nonneg s) h using 1
  simp only [map_mul, mul_sub]
  ring

/-- `E_μ[xᵢ^{2t}] ≤ (2t s²)^t`. -/
private theorem measureMoment_single_le {t : ℕ} (htk : t ≤ k)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * s ^ 2 * ∑ i, v i ^ 2) ^ j) (i : ι) :
    measureMoment μ (Finsupp.single i (2 * t)) ≤ (2 * t * s ^ 2) ^ t := by
  classical
  have h := hsub t htk (Pi.single i 1)
  simp only [sum_single_mul, sum_single_sq, mul_one] at h
  rwa [measureMoment_single]

end Subgaussian

namespace Derives

/-- **Moments of subgaussian distributions**, moment generating function form: for a probability
measure `μ` on `ℝ^ι` with `e^{⟨h, x⟩}` integrable and `∫ e^{⟨h, x⟩} dμ ≤ e^{σ² ‖h‖²/2}` for every
real `h`, `E_μ ⟨a, x⟩^{2t} ≤ K ‖a‖^{2t}` with `K = (384 σ)^{2t} (2t - 1)!!` for indeterminates
`aᵢ = X i`, from no hypotheses, in degree `2t` and size `K (n^t + n^{2t})`, `n = |ι|`.

Extends [DHPT25, Theorem 1.6] (an unspecified constant, assuming moment bounds of every order): the
explicit constants `384` and `3072`, and for the second form moments only up to the order `2
max(⌈n/2⌉, 4t)`. -/
theorem moment_le_of_mgf_le (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (σ : ℝ) (t : ℕ)
    (hint : ∀ h : ι → ℝ, Integrable (fun x ↦ Real.exp (∑ i, h i * x i)) μ)
    (hmgf : ∀ h : ι → ℝ,
      ∫ x, Real.exp (∑ i, h i * x i) ∂μ ≤ Real.exp (σ ^ 2 * (∑ i, h i ^ 2) / 2)) :
    Derives (∅ : System ι) (2 * t) 0
      ((384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ) *
        ((Fintype.card ι : ℝ) ^ t + (Fintype.card ι : ℝ) ^ (2 * t)))
      (C ((384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ)) * (∑ i, X i ^ 2) ^ t -
        momentExpect (measureMoment μ) ((∑ i, C (X i) * X i) ^ (2 * t))) :=
  of_isSumSq ∅ (Subgaussian.isSumSq_of_mgf_le hint hmgf t) (Subgaussian.totalDegree_le _ t)
    (Subgaussian.coeffNorm1_le_of_mgf_le hint hmgf t)

/-- **Moments of subgaussian distributions**: for a probability measure `μ` on `ℝ^ι` with
`∫ ‖x‖^{2k} dμ < ∞` and `∫ ⟨v, x⟩^{2j} dμ ≤ (2j s² ‖v‖²)^j` for all `j ≤ k` and real `v`, where
`k = max(⌈n/2⌉, 4t)` and `n = |ι|`, `E_μ ⟨a, x⟩^{2t} ≤ (3072 s √(2t))^{2t} ‖a‖^{2t}` for
indeterminates `aᵢ = X i`, from no hypotheses, in degree `2t` and size
`(2t)^t s^{2t} (3072^{2t} n^t + n^{2t})`.

Extends [DHPT25, Theorem 1.6] (an unspecified constant, assuming moment bounds of every order): the
explicit constants `384` and `3072`, and for the second form moments only up to the order `2
max(⌈n/2⌉, 4t)`. -/
theorem moment_le_of_subgaussian (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (s : ℝ) (t : ℕ)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ max ((Fintype.card ι + 1) / 2) (4 * t)) μ)
    (hsub : ∀ j ≤ max ((Fintype.card ι + 1) / 2) (4 * t), ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * s ^ 2 * ∑ i, v i ^ 2) ^ j) :
    Derives (∅ : System ι) (2 * t) 0
      ((2 * t : ℝ) ^ t * s ^ (2 * t) *
        (3072 ^ (2 * t) * (Fintype.card ι : ℝ) ^ t + (Fintype.card ι : ℝ) ^ (2 * t)))
      (C (3072 ^ (2 * t) * (2 * t) ^ t * s ^ (2 * t) : ℝ) * (∑ i, X i ^ 2) ^ t -
        momentExpect (measureMoment μ) ((∑ i, C (X i) * X i) ^ (2 * t))) := by
  set k := max ((Fintype.card ι + 1) / 2) (4 * t)
  have hk : 4 * t ≤ k := le_max_right _ _
  have hn : Fintype.card ι ≤ 2 * k := by
    have := le_max_left ((Fintype.card ι + 1) / 2) (4 * t)
    omega
  change Derives ∅ (2 * t) 0 _ (_ - momentExpect (measureMoment μ) (pairing ^ (2 * t)))
  obtain rfl | ht := Nat.eq_zero_or_pos t
  · have e : (C (3072 ^ (2 * 0) * (2 * ((0 : ℕ) : ℝ)) ^ 0 * s ^ (2 * 0)) * (∑ i, X i ^ 2) ^ 0 -
        momentExpect (measureMoment μ) (pairing ^ (2 * 0)) : MvPolynomial ι ℝ) = 0 := by
      simp [momentExpect_one, measureMoment]
    rw [e]
    exact zero ∅ _ 0 (by norm_num)
  have htk : t ≤ k := by omega
  refine of_isSumSq ∅ (Subgaussian.isSumSq_sub ht hk hn hint hsub)
    (Subgaussian.totalDegree_le _ t) ?_
  refine (coeffNorm1_sub_le_of_le (Subgaussian.coeffNorm1_C_mul_sum_X_sq_pow_le
    (mul_nonneg (by positivity) ((even_two_mul t).pow_nonneg s)) t)
    (Subgaussian.coeffNorm1_momentExpect_le htk hint (Subgaussian.measureMoment_single_le htk hsub)
      fun h ↦ absurd h (by omega))).trans_eq ?_
  ring

end Derives

end SoS

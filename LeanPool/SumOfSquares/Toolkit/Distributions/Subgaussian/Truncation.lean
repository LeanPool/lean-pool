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

public import LeanPool.SumOfSquares.Toolkit.Distributions.Subgaussian.Tensor
public import LeanPool.SumOfSquares.Toolkit.Distributions.Integral
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Integral
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Hobson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncating a subgaussian distribution

Let `μ` be a probability measure on `ℝ^ι`, `n = |ι|`, with `∫ ‖x‖^{2k} dμ < ∞` and subgaussian
directional moments up to order `2k`: `∫ ⟨v, x⟩^{2j} dμ ≤ (2j ‖v‖²)^j` for `j ≤ k`.

* `SoS.Subgaussian.integral_normSq_pow_le`: `∫ ‖x‖^{2k} dμ ≤ (8k)^k` when `n ≤ 2k`, by averaging
  the hypothesis over a Gaussian direction `v`: `E_g ⟨g, x⟩^{2k} = (2k - 1)!! ‖x‖^{2k}` and
  `E_g ‖g‖^{2k} = ∏_{j < k} (n + 2j) ≤ 4^k (2k - 1)!!`.
* `SoS.Subgaussian.integral_tail_le`: for `R² = 32k` (`SoS.Subgaussian.radius`) and `4t ≤ k`,
  `∫_{‖x‖ > R} ⟨x^{⊗t}, e⟩² dμ ≤ (2t)^t ‖e‖²`, from
  `∫_{‖x‖ > R} ‖x‖^{2t} dμ ≤ R^{2t - 2k} (8k)^k ≤ (2t)^t`.
* The symmetrized truncation `ν = ½ (μ ∘ cut⁻¹ + μ ∘ (-cut)⁻¹)` (`SoS.Subgaussian.trunc`), with
  `cut x = x` on the ball of radius `R` and `0` outside, is a probability measure on the ball, has
  the same tensor moments as `μ` up to the tail (`SoS.Subgaussian.integral_tens_mul_tens_eq`), and
  `∫ e^{⟨h, x⟩} dν ≤ e^{32 ‖h‖²}` (`SoS.Subgaussian.integral_exp_trunc_le`): by symmetry this is
  `∑_j ∫ ⟨h, x⟩^{2j} dν / (2j)!`, and `∫ ⟨h, x⟩^{2j} dν ≤ (32 j ‖h‖²)^j` for every `j`, from the
  hypothesis for `j ≤ k` and from `⟨h, x⟩² ≤ 32k ‖h‖²` on the ball for `j > k`.
* `SoS.Subgaussian.isSumSq_tail`: for `4t ≤ k`, `n ≤ 2k`, and `t ≥ 1`,
  `(2t)^t ‖v‖^{2t} + E_ν ⟨v, x⟩^{2t} - E_μ ⟨v, x⟩^{2t}` is a sum of squares in the indeterminates
  `v`: it is the form of the kernel `(2t)^t δ_{l l'} - ∫_{‖x‖ > R} x^{⊗t}_l x^{⊗t}_{l'} dμ`, whose
  quadratic form is nonnegative by the tail estimate.
-/

@[expose] public section

namespace SoS

namespace Subgaussian

open MeasureTheory Finset Matrix ProbabilityTheory
open scoped ENNReal Nat

variable {ι : Type*} [Fintype ι]

/-- The truncation radius `R = √(32 k)`. -/
noncomputable def radius (k : ℕ) : ℝ := √(32 * k)

/-- `x` on the closed ball of radius `R`, and `0` outside. -/
noncomputable def cut (R : ℝ) (x : ι → ℝ) : ι → ℝ :=
  if ∑ i, x i ^ 2 ≤ R ^ 2 then x else 0

/-- The symmetrized truncation `½ (μ ∘ cut⁻¹ + μ ∘ (-cut)⁻¹)`: the law of `ε · cut(X)` for an
independent uniform sign `ε`. -/
noncomputable def trunc (μ : Measure (ι → ℝ)) (R : ℝ) : Measure (ι → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (μ.map (cut R) + μ.map fun x ↦ -cut R x)

/-! ### Elementary inequalities -/

private theorem pow_le_one_add_pow {a : ℝ} (ha : 0 ≤ a) {t k : ℕ} (htk : t ≤ k) :
    a ^ t ≤ 1 + a ^ k := by
  rcases le_total a 1 with h | h
  · linarith [pow_le_one₀ (n := t) ha h, pow_nonneg ha k]
  · linarith [pow_le_pow_right₀ h htk]

private theorem sq_le_sum_sq (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
  single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i)

private theorem dotProduct_sq_le (h y : ι → ℝ) : (h ⬝ᵥ y) ^ 2 ≤ (h ⬝ᵥ h) * ∑ i, y i ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq univ h y
  simpa only [dotProduct, ← sq] using this

private theorem dotProduct_self_nonneg' (h : ι → ℝ) : 0 ≤ h ⬝ᵥ h :=
  sum_nonneg fun i _ ↦ mul_self_nonneg (h i)

private theorem continuous_dot (h : ι → ℝ) : Continuous fun y : ι → ℝ ↦ h ⬝ᵥ y :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

omit [Fintype ι] in
private theorem tens_neg_mul_tens_neg (t : ℕ) (x : ι → ℝ) (l l' : Fin t → ι) :
    tens t (-x) l * tens t (-x) l' = tens t x l * tens t x l' := by
  simp only [tens, Pi.neg_apply, prod_neg, card_univ, Fintype.card_fin]
  have h : ((-1 : ℝ)) ^ t * (-1) ^ t = 1 := by rw [← mul_pow]; norm_num
  linear_combination (∏ j, x (l j)) * (∏ j, x (l' j)) * h

omit [Fintype ι] in
private theorem tens_zero {t : ℕ} (ht : 1 ≤ t) (l : Fin t → ι) : tens t 0 l = 0 :=
  prod_eq_zero (mem_univ ⟨0, ht⟩) rfl

/-! ### The ball and the truncation -/

private theorem measurableSet_ball (R : ℝ) :
    MeasurableSet {y : ι → ℝ | ∑ i, y i ^ 2 ≤ R ^ 2} :=
  measurableSet_le (by fun_prop) measurable_const

private theorem isCompact_ball (R : ℝ) : IsCompact {y : ι → ℝ | ∑ i, y i ^ 2 ≤ R ^ 2} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    ((Metric.isBounded_closedBall (x := 0) (r := |R|)).subset fun y hy ↦ ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
  exact fun i ↦ (Real.norm_eq_abs _).trans_le (sq_le_sq.1 ((sq_le_sum_sq y i).trans hy))

private theorem measurable_cut (R : ℝ) : Measurable (cut (ι := ι) R) :=
  Measurable.ite (measurableSet_ball R) measurable_id measurable_const

private theorem measurable_neg_cut (R : ℝ) : Measurable fun x : ι → ℝ ↦ -cut R x :=
  (measurable_cut R).neg

private theorem sum_sq_cut_le (R : ℝ) (x : ι → ℝ) : ∑ i, cut R x i ^ 2 ≤ R ^ 2 := by
  unfold cut
  split_ifs with h
  · exact h
  · simpa using sq_nonneg R

variable {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem ae_map_cut (R : ℝ) : ∀ᵐ y ∂μ.map (cut R), ∑ i, y i ^ 2 ≤ R ^ 2 :=
  (ae_map_iff (measurable_cut R).aemeasurable (measurableSet_ball R)).2
    (ae_of_all _ (sum_sq_cut_le R))

omit [IsProbabilityMeasure μ] in
private theorem ae_map_neg_cut (R : ℝ) :
    ∀ᵐ y ∂μ.map (fun x ↦ -cut R x), ∑ i, y i ^ 2 ≤ R ^ 2 :=
  (ae_map_iff (measurable_neg_cut R).aemeasurable (measurableSet_ball R)).2
    (ae_of_all _ fun x ↦ by simpa only [Pi.neg_apply, neg_sq] using sum_sq_cut_le R x)

omit [IsProbabilityMeasure μ] in
private theorem ae_trunc (R : ℝ) : ∀ᵐ y ∂trunc μ R, ∑ i, y i ^ 2 ≤ R ^ 2 :=
  Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨ae_map_cut R, ae_map_neg_cut R⟩) _

/-- Continuous functions are integrable against a finite measure on a ball. -/
private theorem integrable_of_ae_ball {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν] {R : ℝ}
    (hν : ∀ᵐ y ∂ν, ∑ i, y i ^ 2 ≤ R ^ 2) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {y | ∑ i, y i ^ 2 ≤ R ^ 2}) (μ := ν) hν]
  exact hf.continuousOn.integrableOn_compact (isCompact_ball R)

private theorem integrable_comp_cut (R : ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun x ↦ f (cut R x)) μ :=
  (integrable_map_measure hf.aestronglyMeasurable (measurable_cut R).aemeasurable).1
    (integrable_of_ae_ball (ae_map_cut R) hf)

private theorem integrable_comp_neg_cut (R : ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun x ↦ f (-cut R x)) μ :=
  (integrable_map_measure hf.aestronglyMeasurable (measurable_neg_cut R).aemeasurable).1
    (integrable_of_ae_ball (ae_map_neg_cut R) hf)

private theorem integral_trunc (R : ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂trunc μ R = 2⁻¹ * (∫ x, f (cut R x) ∂μ + ∫ x, f (-cut R x) ∂μ) := by
  rw [trunc, integral_smul_measure, integral_add_measure
    (integrable_of_ae_ball (ae_map_cut R) hf) (integrable_of_ae_ball (ae_map_neg_cut R) hf),
    integral_map (measurable_cut R).aemeasurable hf.aestronglyMeasurable,
    integral_map (measurable_neg_cut R).aemeasurable hf.aestronglyMeasurable]
  simp [ENNReal.toReal_inv]

/-- The truncation is a probability measure. -/
theorem isProbabilityMeasure_trunc (R : ℝ) : IsProbabilityMeasure (trunc μ R) := by
  constructor
  rw [trunc, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-! ### Gaussian averages -/

/-- `E_g ⟨g, x⟩^{2k} = (2k - 1)!! ‖x‖^{2k}` for the standard Gaussian. -/
private theorem integral_pairing_pow (k : ℕ) (x : ι → ℝ) :
    ∫ g, (∑ i, g i * x i) ^ (2 * k) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ((2 * k - 1)‼ : ℝ) * (∑ i, x i ^ 2) ^ k := by
  have h := Gaussian.eval_expect_eq_integral x
    (pairing ^ (2 * k) : MvPolynomial ι (MvPolynomial ι ℝ))
  rw [Gaussian.expect_pairing_pow] at h
  simp only [map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, pairing,
    MvPolynomial.map_C, MvPolynomial.map_X] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  simp only [mul_comm]

private theorem expect_normSq_pow (k : ℕ) :
    Gaussian.expect (Reznick.normSq ^ k : MvPolynomial ι ℝ) =
      ∏ j ∈ range k, ((Fintype.card ι + 2 * j : ℕ) : ℝ) := by
  induction k with
  | zero => simp [Gaussian.expect_one]
  | succ k ih =>
    rw [pow_succ', Reznick.expect_normSq_mul (Reznick.isHomogeneous_normSq.pow k), ih,
      prod_range_succ, smul_eq_mul, mul_comm]

/-- `E_g ‖g‖^{2k} = ∏_{j < k} (n + 2j)` for the standard Gaussian. -/
private theorem integral_normSq_pow_gaussian (k : ℕ) :
    ∫ g, (∑ i, g i ^ 2) ^ k ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∏ j ∈ range k, ((Fintype.card ι + 2 * j : ℕ) : ℝ) := by
  rw [← expect_normSq_pow, Gaussian.expect_eq_integral]
  simp [Reznick.normSq]

omit [IsProbabilityMeasure μ] in
private theorem integrable_pairing_pow_prod {k : ℕ}
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) :
    Integrable (Function.uncurry fun (x g : ι → ℝ) ↦ (∑ i, g i * x i) ^ (2 * k))
      (μ.prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) := by
  refine (hint.mul_prod (Gaussian.integrable_sum_sq_pow_pi_gaussianReal k)).mono' ?_
    (ae_of_all _ fun z ↦ ?_)
  · exact (by fun_prop : Continuous fun z : (ι → ℝ) × (ι → ℝ) ↦
      (∑ i, z.2 i * z.1 i) ^ (2 * k)).aestronglyMeasurable
  · change ‖(∑ i, z.2 i * z.1 i) ^ (2 * k)‖ ≤ (∑ i, z.1 i ^ 2) ^ k * (∑ i, z.2 i ^ 2) ^ k
    rw [Real.norm_eq_abs, abs_of_nonneg ((even_two_mul k).pow_nonneg _), pow_mul, ← mul_pow,
      mul_comm (∑ i, z.1 i ^ 2)]
    exact pow_le_pow_left₀ (sq_nonneg _) (sum_mul_sq_le_sq_mul_sq univ z.2 z.1) k

private theorem prod_mul_factorial_le {n : ℕ} (k : ℕ) (hn : n ≤ 2 * k) :
    (∏ j ∈ range k, (n + 2 * j)) * k ! ≤ 2 ^ k * (2 * k)! := by
  have h1 : ∏ j ∈ range k, (n + 2 * j) ≤ ∏ j ∈ range k, 2 * (k + 1 + j) :=
    prod_le_prod fun j _ ↦ by omega
  rw [prod_mul_distrib, prod_const, card_range, ← Nat.ascFactorial_eq_prod_range] at h1
  calc _ ≤ 2 ^ k * (k + 1).ascFactorial k * k ! := Nat.mul_le_mul_right _ h1
    _ = 2 ^ k * (2 * k)! := by
      rw [mul_assoc, mul_comm _ (k !), Nat.factorial_mul_ascFactorial, two_mul]

/-- **The norm moment**: `∫ ‖x‖^{2k} dμ ≤ (8k)^k` for `n ≤ 2k`. -/
theorem integral_normSq_pow_le {k : ℕ} (hn : Fintype.card ι ≤ 2 * k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * ∑ i, v i ^ 2) ^ j) :
    ∫ x, (∑ i, x i ^ 2) ^ k ∂μ ≤ (8 * k) ^ k := by
  have h1 := integral_integral_swap (integrable_pairing_pow_prod hint)
  simp_rw [integral_pairing_pow] at h1
  rw [integral_const_mul] at h1
  have h2 : ∫ g, ∫ x, (∑ i, g i * x i) ^ (2 * k) ∂μ ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (2 * k) ^ k * ∏ j ∈ range k, ((Fintype.card ι + 2 * j : ℕ) : ℝ) := by
    rw [← integral_normSq_pow_gaussian, ← integral_const_mul]
    refine integral_mono_of_nonneg
      (ae_of_all _ fun g ↦ integral_nonneg fun x ↦ (even_two_mul k).pow_nonneg _)
      ((Gaussian.integrable_sum_sq_pow_pi_gaussianReal k).const_mul _) (ae_of_all _ fun g ↦ ?_)
    have := hsub k le_rfl g
    rwa [mul_pow] at this
  have hc := Gaussian.doubleFactorial_two_mul_sub_one_eq k
  have hc0 : (0 : ℝ) < (2 * k - 1)‼ := by rw [hc]; positivity
  have hP : ∏ j ∈ range k, ((Fintype.card ι + 2 * j : ℕ) : ℝ) ≤
      4 ^ k * ((2 * k - 1)‼ : ℝ) := by
    have h' : (∏ j ∈ range k, ((Fintype.card ι + 2 * j : ℕ) : ℝ)) * k ! ≤ 2 ^ k * (2 * k)! := by
      exact_mod_cast prod_mul_factorial_le k hn
    rw [hc, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc _ = 2 ^ k * ((∏ j ∈ range k, ((Fintype.card ι + 2 * j : ℕ) : ℝ)) * k !) := by ring
      _ ≤ 2 ^ k * (2 ^ k * (2 * k)!) := by gcongr
      _ = 4 ^ k * (2 * k)! := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  refine le_of_mul_le_mul_left ?_ hc0
  rw [h1]
  calc _ ≤ _ := h2
    _ ≤ (2 * k) ^ k * (4 ^ k * ((2 * k - 1)‼ : ℝ)) := by gcongr
    _ = _ := by rw [show (8 : ℝ) * k = 2 * k * 4 by ring, mul_pow (2 * (k : ℝ)) 4 k]; ring

/-! ### The tail -/

/-- The tensor moments of order `2t ≤ 2k` split into the truncation and the tail. -/
theorem integral_tens_mul_tens_eq {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) (R : ℝ) (l l' : Fin t → ι) :
    ∫ x, tens t x l * tens t x l' ∂μ =
      ∫ x, tens t x l * tens t x l' ∂trunc μ R +
        ∫ x in {x | R ^ 2 < ∑ i, x i ^ 2}, tens t x l * tens t x l' ∂μ := by
  have hB := measurableSet_ball (ι := ι) R
  have hfi : Integrable (fun x ↦ tens t x l * tens t x l') μ :=
    ((integrable_const 1).add hint).mono'
      ((continuous_tens t l).mul (continuous_tens t l')).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le ((abs_tens_mul_tens_le t x l l').trans
        (pow_le_one_add_pow (sum_nonneg fun i _ ↦ sq_nonneg (x i)) htk)))
  have hcut : ∀ x, tens t (cut R x) l * tens t (cut R x) l' =
      {y : ι → ℝ | ∑ i, y i ^ 2 ≤ R ^ 2}.indicator (fun y ↦ tens t y l * tens t y l') x := by
    intro x
    by_cases hx : ∑ i, x i ^ 2 ≤ R ^ 2
    · simp [cut, hx]
    · simp [cut, hx, tens_zero ht]
  have hcompl : {x : ι → ℝ | R ^ 2 < ∑ i, x i ^ 2} = {y | ∑ i, y i ^ 2 ≤ R ^ 2}ᶜ := by
    ext x; simp
  rw [integral_trunc R (f := fun y ↦ tens t y l * tens t y l')
    ((continuous_tens t l).mul (continuous_tens t l'))]
  simp_rw [tens_neg_mul_tens_neg, hcut]
  rw [integral_indicator hB, hcompl, ← integral_add_compl hB hfi]
  ring

/-- `(k + 1)^t ≤ 4 k^t` for `4t ≤ k`, by Bernoulli's inequality for `(1 - 1/(k + 1))^t`. -/
private theorem succ_pow_le {t k : ℕ} (hk : 4 * t ≤ k) : ((k : ℝ) + 1) ^ t ≤ 4 * (k : ℝ) ^ t := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hkt : (4 * t : ℝ) ≤ k := by exact_mod_cast hk
  have hB := one_add_mul_le_pow (a := -1 / ((k : ℝ) + 1)) (by rw [le_div_iff₀ hk1]; linarith) t
  have e1 : 1 + -1 / ((k : ℝ) + 1) = k / (k + 1) := by field_simp; ring
  have e2 : (t : ℝ) / (k + 1) ≤ 3 / 4 := by rw [div_le_iff₀ hk1]; linarith
  have e3 : (t : ℝ) * (-1 / (k + 1)) = -(t / (k + 1)) := by ring
  rw [e1, div_pow, e3, le_div_iff₀ (by positivity)] at hB
  nlinarith [pow_nonneg hk1.le t]

/-- `(16 k)^t ≤ 4^k t^t` for `4t ≤ k`. -/
private theorem sixteen_mul_pow_le {t k : ℕ} (hk : 4 * t ≤ k) :
    (16 * k : ℝ) ^ t ≤ 4 ^ k * (t : ℝ) ^ t := by
  induction k, hk using Nat.le_induction with
  | base =>
    push_cast
    rw [show (16 : ℝ) * (4 * t) = 64 * t by ring, mul_pow, pow_mul]
    gcongr
    norm_num
  | succ k hk ih =>
    calc (16 * ((k + 1 : ℕ) : ℝ)) ^ t = 16 ^ t * ((k : ℝ) + 1) ^ t := by push_cast; rw [mul_pow]
      _ ≤ 16 ^ t * (4 * (k : ℝ) ^ t) := by gcongr; exact succ_pow_le hk
      _ = 4 * (16 * k : ℝ) ^ t := by rw [mul_pow]; ring
      _ ≤ 4 * (4 ^ k * t ^ t) := by gcongr
      _ = 4 ^ (k + 1) * t ^ t := by ring

/-- `(8k)^k ≤ (2t)^t (32k)^{k-t}` for `4t ≤ k`. -/
private theorem eight_mul_pow_le {t k : ℕ} (hk : 4 * t ≤ k) :
    (8 * k : ℝ) ^ k ≤ (2 * t) ^ t * (32 * k) ^ (k - t) := by
  have h1 : (32 * k : ℝ) ^ t ≤ 4 ^ k * (2 * t) ^ t := by
    calc (32 * k : ℝ) ^ t = 2 ^ t * (16 * k) ^ t := by rw [← mul_pow]; ring
      _ ≤ 2 ^ t * (4 ^ k * t ^ t) := by gcongr; exact sixteen_mul_pow_le hk
      _ = 4 ^ k * (2 * t) ^ t := by rw [mul_pow]; ring
  have h2 : (4 : ℝ) ^ k * (8 * k) ^ k = (32 * k) ^ t * (32 * k) ^ (k - t) := by
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' (by omega : t ≤ k)]
    congr 1
    ring
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 ^ k)
  rw [h2]
  calc _ ≤ (4 : ℝ) ^ k * (2 * t) ^ t * (32 * k) ^ (k - t) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- On the tail `‖x‖² > 32k`: `(32k)^{k-t} ⟨x^{⊗t}, e⟩² ≤ ‖e‖² ‖x‖^{2k}`. -/
private theorem tail_pointwise {t k : ℕ} (htk : t ≤ k) {x : ι → ℝ} (hx : 32 * k < ∑ i, x i ^ 2)
    (e : (Fin t → ι) → ℝ) :
    (32 * k : ℝ) ^ (k - t) * (∑ l, tens t x l * e l) ^ 2 ≤
      (∑ l, e l ^ 2) * (∑ i, x i ^ 2) ^ k := by
  have hS : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hCS : (∑ l, tens t x l * e l) ^ 2 ≤ (∑ i, x i ^ 2) ^ t * ∑ l, e l ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun l ↦ tens t x l) e
    rwa [sum_tens_sq] at h
  have hpow : (32 * k : ℝ) ^ (k - t) * (∑ i, x i ^ 2) ^ t ≤ (∑ i, x i ^ 2) ^ k := by
    calc _ ≤ (∑ i, x i ^ 2) ^ (k - t) * (∑ i, x i ^ 2) ^ t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx.le _) (pow_nonneg hS _)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel htk]
  calc _ ≤ (32 * k : ℝ) ^ (k - t) * ((∑ i, x i ^ 2) ^ t * ∑ l, e l ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = ((32 * k : ℝ) ^ (k - t) * (∑ i, x i ^ 2) ^ t) * ∑ l, e l ^ 2 := by ring
    _ ≤ (∑ i, x i ^ 2) ^ k * ∑ l, e l ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sum_nonneg fun l _ ↦ sq_nonneg (e l))
    _ = _ := mul_comm _ _

/-- **The tail**: `∫_{‖x‖ > R} ⟨x^{⊗t}, e⟩² dμ ≤ (2t)^t ‖e‖²` for `R² = 32k`, `4t ≤ k`. -/
theorem integral_tail_le {t k : ℕ} (hk : 4 * t ≤ k) (hn : Fintype.card ι ≤ 2 * k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * ∑ i, v i ^ 2) ^ j)
    (e : (Fin t → ι) → ℝ) :
    ∫ x in {x | radius k ^ 2 < ∑ i, x i ^ 2}, (∑ l, tens t x l * e l) ^ 2 ∂μ ≤
      (2 * t) ^ t * ∑ l, e l ^ 2 := by
  have hR2 : radius k ^ 2 = 32 * k := Real.sq_sqrt (by positivity)
  have hT : MeasurableSet {x : ι → ℝ | radius k ^ 2 < ∑ i, x i ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hE : 0 ≤ ∑ l, e l ^ 2 := sum_nonneg fun l _ ↦ sq_nonneg (e l)
  have hpos : (0 : ℝ) < (32 * k) ^ (k - t) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · positivity
  have hpt : ∀ x ∈ {x : ι → ℝ | radius k ^ 2 < ∑ i, x i ^ 2},
      (32 * k : ℝ) ^ (k - t) * (∑ l, tens t x l * e l) ^ 2 ≤
        (∑ l, e l ^ 2) * (∑ i, x i ^ 2) ^ k := fun x hx ↦
    tail_pointwise (by omega) (hR2 ▸ hx) e
  have h1 : (32 * k : ℝ) ^ (k - t) *
      ∫ x in {x | radius k ^ 2 < ∑ i, x i ^ 2}, (∑ l, tens t x l * e l) ^ 2 ∂μ ≤
        (∑ l, e l ^ 2) * (8 * k) ^ k := by
    rw [← integral_const_mul]
    calc _ ≤ ∫ x in {x | radius k ^ 2 < ∑ i, x i ^ 2}, (∑ l, e l ^ 2) * (∑ i, x i ^ 2) ^ k ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity)
            (hint.const_mul _).restrict (ae_restrict_of_forall_mem hT hpt)
      _ ≤ ∫ x, (∑ l, e l ^ 2) * (∑ i, x i ^ 2) ^ k ∂μ :=
          setIntegral_le_integral (hint.const_mul _)
            (ae_of_all _ fun x ↦ mul_nonneg hE (by positivity))
      _ = (∑ l, e l ^ 2) * ∫ x, (∑ i, x i ^ 2) ^ k ∂μ := integral_const_mul _ _
      _ ≤ (∑ l, e l ^ 2) * (8 * k) ^ k :=
          mul_le_mul_of_nonneg_left (integral_normSq_pow_le hn hint hsub) hE
  refine le_of_mul_le_mul_left ?_ hpos
  calc _ ≤ _ := h1
    _ ≤ (∑ l, e l ^ 2) * ((2 * t) ^ t * (32 * k) ^ (k - t)) :=
        mul_le_mul_of_nonneg_left (eight_mul_pow_le hk) hE
    _ = _ := by ring

/-! ### The moment generating function of the truncation -/

/-- Exponentials of linear forms are integrable against the truncation. -/
theorem integrable_exp_trunc (R : ℝ) (h : ι → ℝ) :
    Integrable (fun x ↦ Real.exp (h ⬝ᵥ x)) (trunc μ R) := by
  have := isProbabilityMeasure_trunc (μ := μ) R
  exact integrable_of_ae_ball (ae_trunc R) (Real.continuous_exp.comp (continuous_dot h))

/-- By symmetry, `∫ e^{⟨h, x⟩} dν = ∫ cosh ⟨h, cut x⟩ dμ`. -/
private theorem integral_exp_trunc_eq (R : ℝ) (h : ι → ℝ) :
    ∫ y, Real.exp (h ⬝ᵥ y) ∂trunc μ R = ∫ x, Real.cosh (h ⬝ᵥ cut R x) ∂μ := by
  have hc : Continuous fun y : ι → ℝ ↦ Real.exp (h ⬝ᵥ y) :=
    Real.continuous_exp.comp (continuous_dot h)
  rw [integral_trunc R hc, ← integral_add (integrable_comp_cut R hc)
    (integrable_comp_neg_cut R hc), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [dotProduct_neg, Real.cosh_eq]
  ring

private theorem dot_cut_pow_le (R : ℝ) (h x : ι → ℝ) (j : ℕ) :
    (h ⬝ᵥ cut R x) ^ (2 * j) ≤ (h ⬝ᵥ x) ^ (2 * j) := by
  unfold cut
  split_ifs
  · exact le_rfl
  · rw [dotProduct_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [zero_pow (by omega)]
      exact (even_two_mul j).pow_nonneg _

private theorem integrable_dot_pow {k j : ℕ} (hj : j ≤ k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ) (h : ι → ℝ) :
    Integrable (fun x ↦ (∑ i, h i * x i) ^ (2 * j)) μ := by
  refine (((integrable_const 1).add hint).const_mul ((h ⬝ᵥ h) ^ j)).mono'
    ((continuous_dot h).pow _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖(h ⬝ᵥ x) ^ (2 * j)‖ ≤ (h ⬝ᵥ h) ^ j * (1 + (∑ i, x i ^ 2) ^ k)
  rw [Real.norm_eq_abs, abs_of_nonneg ((even_two_mul j).pow_nonneg _), pow_mul]
  calc ((h ⬝ᵥ x) ^ 2) ^ j ≤ ((h ⬝ᵥ h) * ∑ i, x i ^ 2) ^ j :=
        pow_le_pow_left₀ (sq_nonneg _) (dotProduct_sq_le h x) j
    _ = (h ⬝ᵥ h) ^ j * (∑ i, x i ^ 2) ^ j := mul_pow _ _ _
    _ ≤ (h ⬝ᵥ h) ^ j * (1 + (∑ i, x i ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left (pow_le_one_add_pow (sum_nonneg fun i _ ↦ sq_nonneg (x i)) hj)
          (pow_nonneg (dotProduct_self_nonneg' h) j)

/-- `∫ ⟨h, cut x⟩^{2j} dμ ≤ (32 j ‖h‖²)^j` for every `j`. -/
private theorem integral_dot_cut_pow_le {k : ℕ} (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * ∑ i, v i ^ 2) ^ j)
    (h : ι → ℝ) (j : ℕ) :
    ∫ x, (h ⬝ᵥ cut (radius k) x) ^ (2 * j) ∂μ ≤ (32 * j * (h ⬝ᵥ h)) ^ j := by
  have ha := dotProduct_self_nonneg' h
  have hR2 : radius k ^ 2 = 32 * k := Real.sq_sqrt (by positivity)
  have hcont : Continuous fun y : ι → ℝ ↦ (h ⬝ᵥ y) ^ (2 * j) := (continuous_dot h).pow _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases le_or_gt j k with hj | hj
  · calc ∫ x, (h ⬝ᵥ cut (radius k) x) ^ (2 * j) ∂μ ≤ ∫ x, (∑ i, h i * x i) ^ (2 * j) ∂μ :=
          integral_mono (integrable_comp_cut _ hcont) (integrable_dot_pow hj hint h)
            fun x ↦ dot_cut_pow_le _ h x j
      _ ≤ (2 * j * ∑ i, h i ^ 2) ^ j := hsub j hj h
      _ ≤ (32 * j * (h ⬝ᵥ h)) ^ j := by
          rw [show ∑ i, h i ^ 2 = h ⬝ᵥ h by simp [dotProduct, sq]]
          exact pow_le_pow_left₀ (by positivity) (by nlinarith) j
  · calc ∫ x, (h ⬝ᵥ cut (radius k) x) ^ (2 * j) ∂μ ≤ ∫ _x, (32 * j * (h ⬝ᵥ h)) ^ j ∂μ :=
          integral_mono (integrable_comp_cut _ hcont) (integrable_const _) fun x ↦ ?_
      _ = (32 * j * (h ⬝ᵥ h)) ^ j := by simp
    rw [pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ j
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast hj.le
    calc (h ⬝ᵥ cut (radius k) x) ^ 2 ≤ (h ⬝ᵥ h) * ∑ i, cut (radius k) x i ^ 2 :=
          dotProduct_sq_le h _
      _ ≤ (h ⬝ᵥ h) * radius k ^ 2 := mul_le_mul_of_nonneg_left (sum_sq_cut_le _ x) ha
      _ ≤ 32 * j * (h ⬝ᵥ h) := by rw [hR2]; nlinarith

/-- `j^j j! ≤ (2j)!`. -/
private theorem pow_mul_factorial_le (j : ℕ) : j ^ j * j ! ≤ (2 * j)! := by
  calc j ^ j * j ! ≤ (j + 1).ascFactorial j * j ! :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ j) j).trans
          (Nat.pow_succ_le_ascFactorial _ _))
    _ = (2 * j)! := by rw [mul_comm, Nat.factorial_mul_ascFactorial, two_mul]

private theorem term_le (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (32 * j * a) ^ j / (2 * j)! ≤ (32 * a) ^ j / j ! := by
  have hf : ((j : ℝ) ^ j * j ! ≤ (2 * j)!) := by exact_mod_cast pow_mul_factorial_le j
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (32 * j * a) ^ j * j ! = (32 * a) ^ j * ((j : ℝ) ^ j * j !) := by
        rw [show (32 : ℝ) * j * a = j * (32 * a) by ring, mul_pow]; ring
    _ ≤ (32 * a) ^ j * (2 * j)! := mul_le_mul_of_nonneg_left hf (by positivity)

/-- **The truncation is subgaussian**: `∫ e^{⟨h, x⟩} dν ≤ e^{32 ‖h‖²}`. -/
theorem integral_exp_trunc_le {k : ℕ} (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * ∑ i, v i ^ 2) ^ j)
    (h : ι → ℝ) :
    ∫ x, Real.exp (h ⬝ᵥ x) ∂trunc μ (radius k) ≤ Real.exp (32 * (h ⬝ᵥ h)) := by
  have ha := dotProduct_self_nonneg' h
  have hnn : ∀ (j : ℕ) (x : ι → ℝ), 0 ≤ (h ⬝ᵥ cut (radius k) x) ^ (2 * j) / ((2 * j)! : ℝ) :=
    fun j x ↦ div_nonneg ((even_two_mul j).pow_nonneg _) (by positivity)
  have hF : ∀ j : ℕ, Integrable
      (fun x ↦ (h ⬝ᵥ cut (radius k) x) ^ (2 * j) / ((2 * j)! : ℝ)) μ := fun j ↦
    integrable_comp_cut _ (f := fun y ↦ (h ⬝ᵥ y) ^ (2 * j) / ((2 * j)! : ℝ))
      (((continuous_dot h).pow _).div_const _)
  have hle : ∀ j : ℕ, ∫ x, (h ⬝ᵥ cut (radius k) x) ^ (2 * j) / ((2 * j)! : ℝ) ∂μ ≤
      (32 * (h ⬝ᵥ h)) ^ j / j ! := fun j ↦ by
    rw [integral_div]
    exact (div_le_div_of_nonneg_right (integral_dot_cut_pow_le hint hsub h j)
      (by positivity)).trans (term_le j ha)
  have hsum : Summable fun j : ℕ ↦
      ∫ x, ‖(h ⬝ᵥ cut (radius k) x) ^ (2 * j) / ((2 * j)! : ℝ)‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun x ↦ norm_nonneg _)
      (fun j ↦ ?_) (Real.summable_pow_div_factorial (32 * (h ⬝ᵥ h)))
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_le (hle j)
    exact Real.norm_of_nonneg (hnn j x)
  have he : Real.exp (32 * (h ⬝ᵥ h)) = ∑' j : ℕ, (32 * (h ⬝ᵥ h)) ^ j / j ! := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [integral_exp_trunc_eq, he]
  simp_rw [Real.cosh_eq_tsum]
  rw [← integral_tsum_of_summable_integral_norm hF hsum]
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun j ↦ integral_nonneg (hnn j)) hle
      (Real.summable_pow_div_factorial _))
    (Real.summable_pow_div_factorial _)


/-! ### The comparison with the truncation -/

omit [IsProbabilityMeasure μ] in
/-- The kernel `(2t)^t δ_{l l'} - ∫_{‖x‖ > R} x^{⊗t}_l x^{⊗t}_{l'} dμ` is symmetric. -/
private theorem tailKernel_symm [DecidableEq ι] (t : ℕ) (R : ℝ) (l l' : Fin t → ι) :
    (2 * t : ℝ) ^ t * (if l = l' then 1 else 0) -
        ∫ x in {x | R ^ 2 < ∑ i, x i ^ 2}, tens t x l * tens t x l' ∂μ =
      (2 * t : ℝ) ^ t * (if l' = l then 1 else 0) -
        ∫ x in {x | R ^ 2 < ∑ i, x i ^ 2}, tens t x l' * tens t x l ∂μ := by
  simp_rw [mul_comm (tens t _ l) (tens t _ l'), eq_comm (a := l)]

open MvPolynomial in
/-- **The comparison with the truncation**: for `ν` the truncation at `R² = 32k`, with `4t ≤ k`,
`n ≤ 2k`, and `t ≥ 1`, `(2t)^t ‖v‖^{2t} + E_ν ⟨v, x⟩^{2t} - E_μ ⟨v, x⟩^{2t}` is a sum of squares in
the indeterminates `v`. -/
theorem isSumSq_tail {t k : ℕ} (ht : 1 ≤ t) (hk : 4 * t ≤ k) (hn : Fintype.card ι ≤ 2 * k)
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ)
    (hsub : ∀ j ≤ k, ∀ v : ι → ℝ,
      ∫ x, (∑ i, v i * x i) ^ (2 * j) ∂μ ≤ (2 * j * ∑ i, v i ^ 2) ^ j) :
    IsSumSq (C ((2 * t : ℝ) ^ t) * (∑ i, X i ^ 2) ^ t +
      momentExpect (measureMoment (trunc μ (radius k))) (pairing ^ (2 * t)) -
      momentExpect (measureMoment μ) (pairing ^ (2 * t))) := by
  classical
  have htk : t ≤ k := by omega
  have := isProbabilityMeasure_trunc (μ := μ) (radius k)
  have hμ : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ t) μ :=
    integrable_sum_sq_pow_of_le aemeasurable_id hint htk
  have hν : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ t) (trunc μ (radius k)) :=
    integrable_of_ae_ball (ae_trunc _) (by fun_prop)
  have hT : (fun l l' ↦ ∫ x in {x | radius k ^ 2 < ∑ i, x i ^ 2}, tens t x l * tens t x l' ∂μ) =
      fun l l' ↦ (∫ x, tens t x l * tens t x l' ∂μ) -
        ∫ x, tens t x l * tens t x l' ∂trunc μ (radius k) := by
    funext l l'
    rw [integral_tens_mul_tens_eq ht htk hint (radius k)]
    ring
  have h := isSumSq_kernelPoly t (tailKernel_symm (μ := μ) t (radius k)) fun e ↦ by
    rw [qf_sub, qf_const_mul_delta, qf_integral _ (fun l x ↦ tens t x l)
      fun l l' ↦ (integrable_tens_mul_tens hμ l l').restrict]
    linarith [integral_tail_le hk hn hint hsub e]
  rw [kernelPoly_sub, kernelPoly_const_mul_delta, hT, kernelPoly_sub,
    ← momentExpect_pairing_pow_eq_kernelPoly hμ,
    ← momentExpect_pairing_pow_eq_kernelPoly hν] at h
  convert h using 1
  ring

end Subgaussian

end SoS

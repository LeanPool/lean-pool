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
public import LeanPool.SumOfSquares.GaussianComparison
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Integral
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Hobson
public import LeanPool.SumOfSquares.PseudoExpectation

/-!
# Pseudo-expectations of subgaussian moments

Let `μ` be a probability measure on `ℝ^ι` with `e^{⟨h, x⟩}` integrable and
`∫ e^{⟨h, x⟩} dμ ≤ e^{σ² ‖h‖²/2}` for every real `h`, and `K = (384 σ)^{2t} (2t - 1)!!`.

* `SoS.Subgaussian.apply_momentExpect_le`: `𝔼 E_μ ⟨v, x⟩^{2t} ≤ K 𝔼 ‖v‖^{2t}` for every
  degree-`2t` pseudo-expectation `𝔼` in the indeterminates `v`.
* `SoS.Subgaussian.integral_pairing_pow_le`: `∫ ⟨v, x⟩^{2t} dμ ≤ K ‖v‖^{2t}` for real `v` (`𝔼` the
  evaluation at `v`).
* `SoS.Subgaussian.integrable_normSq_pow_of_integrable_exp`: exponential moments give
  `∫ ‖x‖^{2k} dμ < ∞` for every `k`.

**Proof.** The function `φ(x) = 𝔼 ⟨v, x⟩^{2t}` of real `x` is a polynomial, and
`𝔼 E_μ ⟨v, x⟩^{2t} = ∫ φ dμ` by linearity. It lies above its tangent planes: for `a = ⟨v, x⟩` and
`b = ⟨v, y⟩`, `φ(y) - φ(x) - 2t 𝔼[a^{2t-1} ⟨v, y - x⟩]` is
`𝔼[b^{2t} - 2t a^{2t-1} b + (2t - 1) a^{2t}] ≥ 0`, the polynomial being a sum of squares
(`SoS.isSumSq_pow_tangent`); so `φ` is convex. The convex comparison of subgaussian and
Gaussian vectors (`ProbabilityTheory.integral_comp_le_of_convexOn_of_mgf_le`) gives
`∫ φ dμ ≤ ∫ φ(384 σ g) dγ = (384 σ)^{2t} 𝔼 E_g ⟨v, g⟩^{2t}`, and
`E_g ⟨v, g⟩^{2t} = (2t - 1)!! ‖v‖^{2t}` (`SoS.Gaussian.expect_pairing_pow`).
-/

@[expose] public section

namespace SoS

namespace Subgaussian

open MvPolynomial MeasureTheory Finset ProbabilityTheory
open scoped Nat

variable {ι : Type*} [Fintype ι]

/-! ### Polynomial moments from exponential moments -/

private theorem abs_pow_le (y : ℝ) (m : ℕ) : |y| ^ m ≤ m ! * (Real.exp y + Real.exp (-y)) := by
  have h := Real.pow_div_factorial_le_exp _ (abs_nonneg y) m
  rw [div_le_iff₀ (by positivity)] at h
  have he : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (-y)]
    · rw [abs_of_nonpos hy]
      linarith [Real.exp_pos y]
  calc |y| ^ m ≤ Real.exp |y| * m ! := h
    _ ≤ (Real.exp y + Real.exp (-y)) * m ! := by gcongr
    _ = _ := mul_comm _ _

/-- **Polynomial moments from exponential moments**: if every `e^{⟨h, x⟩}` is integrable against a
finite measure `μ`, then so is `‖x‖^{2k}`. -/
theorem integrable_normSq_pow_of_integrable_exp {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (hint : ∀ h : ι → ℝ, Integrable (fun x ↦ Real.exp (∑ i, h i * x i)) μ) (k : ℕ) :
    Integrable (fun x ↦ (∑ i, x i ^ 2) ^ k) μ := by
  classical
  rcases k with _ | m
  · simp
  have he : ∀ (i : ι) (c : ℝ), Integrable (fun x ↦ Real.exp (c * x i)) μ := fun i c ↦ by
    simpa [Pi.single_apply] using hint (Pi.single i c)
  refine (integrable_finsetSum univ fun i _ ↦ ((he i 1).add (he i (-1))).const_mul
    ((Fintype.card ι : ℝ) ^ m * (2 * (m + 1))!)).mono'
    (by fun_prop : Continuous fun x : ι → ℝ ↦ (∑ i, x i ^ 2) ^ (m + 1)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (pow_sum_le_card_mul_sum_pow (fun i _ ↦ sq_nonneg (x i)) m).trans ?_
  rw [card_univ, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have h := abs_pow_le (x i) (2 * (m + 1))
  rw [pow_mul, sq_abs] at h
  simp only [one_mul, neg_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### The function `x ↦ 𝔼 ⟨v, x⟩^{2t}` -/

/-- `φ(x) = 𝔼 ⟨v, x⟩^{2t}` for a pseudo-expectation `𝔼` in the indeterminates `v`. -/
private noncomputable def pexp {ℓ : ℕ} (E : PseudoExpectation ι ℓ) (t : ℕ) (x : ι → ℝ) : ℝ :=
  E ((∑ i, C (x i) * X i) ^ (2 * t))

variable {ℓ : ℕ}

/-- `φ` is a polynomial: `φ(x) = ∑_{l, l'} 𝔼[v^{⊗t}_l v^{⊗t}_{l'}] x^{⊗t}_l x^{⊗t}_{l'}`. -/
private theorem pexp_eq (E : PseudoExpectation ι ℓ) (t : ℕ) (x : ι → ℝ) :
    pexp E t x = ∑ l, ∑ l', E (tensPoly t l * tensPoly t l') * (tens t x l * tens t x l') := by
  rw [pexp, pow_mul', ← sum_tensPoly_mul_C_tens, sq, sum_mul_sum, map_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun l' _ ↦ ?_
  rw [show tensPoly t l * C (tens t x l) * (tensPoly t l' * C (tens t x l')) =
      C (tens t x l * tens t x l') * (tensPoly t l * tensPoly t l') by rw [map_mul]; ring,
    E.map_C_mul, mul_comm]

private theorem pexp_smul (E : PseudoExpectation ι ℓ) (t : ℕ) (c : ℝ) (x : ι → ℝ) :
    pexp E t (c • x) = c ^ (2 * t) * pexp E t x := by
  have h : ∑ i, C ((c • x) i) * X i = C c * ∑ i, C (x i) * X i := by
    simp [mul_sum, mul_assoc]
  rw [pexp, h, mul_pow, ← map_pow, E.map_C_mul, pexp]

private theorem integrable_pexp {μ : Measure (ι → ℝ)} (E : PseudoExpectation ι ℓ) {t : ℕ}
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ t) μ) : Integrable (pexp E t) μ := by
  rw [show pexp E t = _ from funext (pexp_eq E t)]
  exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun l' _ ↦
    (integrable_tens_mul_tens hint l l').const_mul _

/-- `∫ φ dμ = 𝔼 E_μ ⟨v, x⟩^{2t}`. -/
private theorem integral_pexp {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (E : PseudoExpectation ι ℓ) {t : ℕ} (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ t) μ) :
    ∫ x, pexp E t x ∂μ = E (momentExpect (measureMoment μ) (pairing ^ (2 * t))) := by
  rw [momentExpect_pairing_pow_eq_kernelPoly hint, kernelPoly, map_sum]
  simp_rw [pexp_eq, map_sum, E.map_C_mul]
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun l' _ ↦
    (integrable_tens_mul_tens hint l l').const_mul _]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum _ fun l' _ ↦ (integrable_tens_mul_tens hint l l').const_mul _]
  refine sum_congr rfl fun l' _ ↦ ?_
  rw [integral_const_mul, mul_comm]

/-! ### Convexity -/

/-- A function above its tangent planes `y ↦ f(x) + ∑ᵢ (yᵢ - xᵢ) Dᵢ(x)` is convex. -/
private theorem convexOn_of_add_le {f : (ι → ℝ) → ℝ} (D : (ι → ℝ) → ι → ℝ)
    (h : ∀ x y, f x + ∑ i, (y i - x i) * D x i ≤ f y) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have h0 : a * ∑ i, (x i - z i) * D z i + b * ∑ i, (y i - z i) * D z i = 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun i _ ↦ ?_
    have hz : z i = a * x i + b * y i := by simp [z]
    rw [hz]
    linear_combination (-(D z i) * (a * x i + b * y i)) * hab
  have h1 := mul_le_mul_of_nonneg_left (h z x) ha
  have h2 := mul_le_mul_of_nonneg_left (h z y) hb
  have hf : f z = a * f z + b * f z := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- The tangent inequality `φ(x) + ∑ᵢ (yᵢ - xᵢ) 2t 𝔼[⟨v, x⟩^{2t-1} vᵢ] ≤ φ(y)`. -/
private theorem pexp_add_le {t : ℕ} (E : PseudoExpectation ι (2 * t)) (x y : ι → ℝ) :
    pexp E t x + ∑ i, (y i - x i) *
      E (C (2 * t : ℝ) * (∑ j, C (x j) * X j) ^ (2 * t - 1) * X i) ≤ pexp E t y := by
  set a : MvPolynomial ι ℝ := ∑ j, C (x j) * X j
  set b : MvPolynomial ι ℝ := ∑ j, C (y j) * X j
  have hsum : ∑ i, (y i - x i) * E (C (2 * t : ℝ) * a ^ (2 * t - 1) * X i) =
      E (C (2 * t : ℝ) * a ^ (2 * t - 1) * (b - a)) := by
    rw [show b - a = ∑ i, C (y i - x i) * X i by simp [a, b, ← sum_sub_distrib, sub_mul],
      mul_sum, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, E.map_C_mul]
  rw [hsum]
  unfold pexp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have ha1 : a.totalDegree ≤ 1 := totalDegree_finsetSum_le fun j _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
  have hb1 : b.totalDegree ≤ 1 := totalDegree_finsetSum_le fun j _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
  have hdeg : (b ^ (2 * t) - C (2 * t : ℝ) * a ^ (2 * t - 1) * b +
      C (2 * t - 1 : ℝ) * a ^ (2 * t)).totalDegree ≤ 2 * t :=
    (totalDegree_add_le_of_le (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le _ hb1)
      (totalDegree_mul_le_of_le ((totalDegree_C_mul_le _ _).trans
        (totalDegree_pow_le_of_le _ ha1)) hb1))
      ((totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le _ ha1))).trans (by omega)
  have h0 := E.nonneg_of_isSumSq (isSumSq_pow_tangent b a ht) hdeg
  have ha : a ^ (2 * t - 1) * a = a ^ (2 * t) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have e1 : E (C (2 * t : ℝ) * a ^ (2 * t - 1) * (b - a)) =
      E (C (2 * t : ℝ) * a ^ (2 * t - 1) * b) - 2 * t * E (a ^ (2 * t)) := by
    rw [mul_sub, map_sub, mul_assoc (C _) (a ^ (2 * t - 1)) a, ha, E.map_C_mul]
  rw [map_add, map_sub, E.map_C_mul] at h0
  linarith

private theorem convexOn_pexp {t : ℕ} (E : PseudoExpectation ι (2 * t)) :
    ConvexOn ℝ Set.univ (pexp E t) :=
  convexOn_of_add_le _ (pexp_add_le E)

/-! ### The comparison -/

/-- **Pseudo-expectations of subgaussian moments**: for a probability measure `μ` on `ℝ^ι` with
`e^{⟨h, x⟩}` integrable and `∫ e^{⟨h, x⟩} dμ ≤ e^{σ² ‖h‖²/2}` for every real `h`, every
degree-`2t` pseudo-expectation `𝔼` in the indeterminates `v` has
`𝔼 E_μ ⟨v, x⟩^{2t} ≤ (384 σ)^{2t} (2t - 1)!! 𝔼 ‖v‖^{2t}`. -/
theorem apply_momentExpect_le (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {σ : ℝ}
    (hint : ∀ h : ι → ℝ, Integrable (fun x ↦ Real.exp (∑ i, h i * x i)) μ)
    (hmgf : ∀ h : ι → ℝ,
      ∫ x, Real.exp (∑ i, h i * x i) ∂μ ≤ Real.exp (σ ^ 2 * (∑ i, h i ^ 2) / 2))
    {t : ℕ} (E : PseudoExpectation ι (2 * t)) :
    E (momentExpect (measureMoment μ) (pairing ^ (2 * t))) ≤
      (384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ) * E ((∑ i, X i ^ 2) ^ t) := by
  have hμ := integrable_normSq_pow_of_integrable_exp hint t
  have hγ : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ t) (gaussianPi ι) :=
    Gaussian.integrable_sum_sq_pow_pi_gaussianReal t
  have hcmp := integral_comp_le_of_convexOn_of_mgf_le (μ := μ) (W := id) measurable_id
    (σ := σ) (fun h ↦ by simpa only [dotProduct, id] using hint h)
    (fun h ↦ by simpa only [dotProduct, id, sq] using hmgf h) (convexOn_pexp E)
    (integrable_pexp E hμ)
    (((integrable_pexp E hγ).const_mul ((384 * σ) ^ (2 * t))).congr
      (ae_of_all _ fun g ↦ (pexp_smul E t _ g).symm))
  rw [← integral_pexp E hμ]
  refine hcmp.trans_eq ?_
  simp_rw [pexp_smul]
  rw [integral_const_mul, integral_pexp E hγ, gaussianPi,
    Gaussian.momentExpect_measureMoment_pi_gaussianReal, Gaussian.expect_pairing_pow, E.map_C_mul,
    mul_assoc]

/-- **Moments of a subgaussian measure**: for a probability measure `μ` on `ℝ^ι` with
`e^{⟨h, x⟩}` integrable and `∫ e^{⟨h, x⟩} dμ ≤ e^{σ² ‖h‖²/2}` for every real `h`,
`∫ ⟨v, x⟩^{2t} dμ ≤ (384 σ)^{2t} (2t - 1)!! ‖v‖^{2t}` for real `v`. -/
theorem integral_pairing_pow_le (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {σ : ℝ}
    (hint : ∀ h : ι → ℝ, Integrable (fun x ↦ Real.exp (∑ i, h i * x i)) μ)
    (hmgf : ∀ h : ι → ℝ,
      ∫ x, Real.exp (∑ i, h i * x i) ∂μ ≤ Real.exp (σ ^ 2 * (∑ i, h i ^ 2) / 2))
    (t : ℕ) (v : ι → ℝ) :
    ∫ x, (∑ i, v i * x i) ^ (2 * t) ∂μ ≤
      (384 * σ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ) * (∑ i, v i ^ 2) ^ t := by
  have h := apply_momentExpect_le μ hint hmgf (PseudoExpectation.ofPoint (2 * t) v)
  rw [PseudoExpectation.ofPoint_apply, PseudoExpectation.ofPoint_apply,
    eval_momentExpect_measureMoment_pairing_pow le_rfl
      (integrable_normSq_pow_of_integrable_exp hint t)] at h
  simpa using h

end Subgaussian

end SoS

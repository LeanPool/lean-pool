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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace.Orthogonality
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace.Transfer
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The Laplace box majorant

For `a, δ > 0` let `λ = a/64`, `M = ⌊1/(aδ)⌋`, `n = 2^M`
(`SoS.AntiConcentration.laplaceIndex`), `n ≤ 2^{1/(aδ)}`
(`SoS.AntiConcentration.laplaceIndex_le`). With the sech-orthonormal polynomials `L_k`,
`a_j = 4^{-j} C(2j, j)`, `K = ∑_{j ≤ n} a_j²`, and `P = K⁻¹ ∑_{j ≤ n} (-1)^j a_j L_{2j}`
(`SoS.AntiConcentration.sechKernelPoly`, see `…AntiConcentration.Laplace.Basic`), the **Laplace
box majorant** is `q(t) = ((3/2) P(λt))²` (`SoS.AntiConcentration.laplaceMajorant`). It is an even
square of degree at most `4n` (`SoS.AntiConcentration.isSumSq_laplaceMajorant`,
`SoS.AntiConcentration.eval_neg_laplaceMajorant`,
`SoS.AntiConcentration.totalDegree_laplaceMajorant_le`), and:

* **The interval bound** (`SoS.Derives.one_le_laplaceMajorant`): `{δ² - x² ≥ 0} ⊢ q ≥ 1`, in
  degree `4n`, with at most one hypothesis in each term of the proof, and size `16 n e^{1/(2δ)}`,
  for `δ ≤ 1` and `aδ ≤ 1`;
* **the weighted integral** (`SoS.AntiConcentration.integral_laplaceMajorant_mul_exp_le`):
  `∫ q(t) e^{-a|t|} dt ≤ 1152 δ`;
* **the envelope** (`SoS.AntiConcentration.abs_eval_iterate_pderiv_laplaceMajorant_le`):
  `|q^{(r)}(t)| ≤ 2^{12-3r} δ^{-r} e^{a|t|}` for `r ≤ 2` and `aδ ≤ 1`.

Derivatives are `pderiv 0` iterated, and `q(t)` is the evaluation at `fun _ ↦ t`.

**Proof.** `P(x) = P⁺(-x²)` with `P⁺` of degree at most `n`, nonnegative coefficients,
`P⁺(0) = 1`, and `P⁺(μ²) ≤ e^{6μ(M + 1)}`; so `p(t) = P(λt) = ∑_k (-1)^k b_k t^{2k}` with
`b_0 = 1`, `b_k ≥ 0`, `∑_{k ≥ 1} b_k δ^{2k} = P⁺(λ²δ²) - 1 ≤ e^{3/16} - 1 ≤ 3/13`, and the
identity `q - 1 = ((3/2) p - 1)² + 3B + ∑_{k even} 3 b_k (δ^{2k} + t^{2k}) +
(δ² - t²) ∑_{k odd} ∑_{ℓ < k} 3 b_k δ^{2(k-1-ℓ)} t^{2ℓ}`, `B = 1/3 - ∑_{k ≥ 1} b_k δ^{2k}`, is the
certificate (`SoS.AntiConcentration.derives_nine_fourths_mul_sq_sub_one`). For the integral,
`e^{-a|t|} ≤ 1/cosh(πλt)` and orthonormality give
`∫ q(t) e^{-a|t|} dt ≤ (9/4) λ⁻¹ ∫ P(x)²/cosh(πx) dx = 9/(4λK)`, and `1/K < 8aδ`. The envelope
follows from `|P(x)| ≤ 32 e^{7|x|}` and the bounds on `P'` and `P''` of
`…AntiConcentration.Laplace.Transfer`, with `λ(M + 1) ≤ 1/(32δ)`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace AntiConcentration

/-- `p(t) = P_n(λt)`, the rescaled sech kernel of `SoS.AntiConcentration.sechKernelPoly`, with
`λ = a/64` and `n = 2^M`, `M = ⌊1/(aδ)⌋`. -/
noncomputable def laplacePoly (a δ : ℝ) : MvPolynomial (Fin 1) ℝ :=
  Polynomial.aeval (C (a / 64) * X 0) (sechKernelPoly (laplaceIndex a δ))

/-- The Laplace box majorant `q(t) = ((3/2) P_n(λt))²`, `λ = a/64`, `n = 2^{⌊1/(aδ)⌋}`. -/
noncomputable def laplaceMajorant (a δ : ℝ) : MvPolynomial (Fin 1) ℝ :=
  C (9 / 4) * laplacePoly a δ ^ 2

/-- The Laplace box majorant is a square. -/
theorem isSumSq_laplaceMajorant (a δ : ℝ) : IsSumSq (laplaceMajorant a δ) :=
  (isSumSq_C (by norm_num)).mul (IsSumSq.sq _)

/-! ### Evaluation, derivatives, and coefficients -/

private theorem eval_aeval_C_mul_X (p : Polynomial ℝ) (c : ℝ) (x : Fin 1 → ℝ) :
    eval x (Polynomial.aeval (C c * X 0 : MvPolynomial (Fin 1) ℝ) p) = p.eval (c * x 0) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) (C c * X 0) p
  simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  rfl

private theorem pderiv_aeval_C_mul_X (p : Polynomial ℝ) (c : ℝ) :
    pderiv 0 (Polynomial.aeval (C c * X 0 : MvPolynomial (Fin 1) ℝ) p) =
      C c * Polynomial.aeval (C c * X 0) (Polynomial.derivative p) := by
  rw [Derivation.map_aeval, pderiv_C_mul, pderiv_X_self, mul_one, smul_eq_mul, mul_comm]

/-- `q(t) = (9/4) P_n(λt)²`. -/
theorem eval_laplaceMajorant (a δ : ℝ) (x : Fin 1 → ℝ) :
    eval x (laplaceMajorant a δ) =
      9 / 4 * (sechKernelPoly (laplaceIndex a δ)).eval (a / 64 * x 0) ^ 2 := by
  rw [laplaceMajorant, map_mul, eval_C, map_pow, laplacePoly, eval_aeval_C_mul_X]

private theorem eval_const_laplaceMajorant (a δ t : ℝ) :
    eval (fun _ ↦ t) (laplaceMajorant a δ) =
      9 / 4 * (sechKernelPoly (laplaceIndex a δ)).eval (a / 64 * t) ^ 2 :=
  eval_laplaceMajorant a δ _

/-- The Laplace box majorant is even. -/
theorem eval_neg_laplaceMajorant (a δ : ℝ) (x : Fin 1 → ℝ) :
    eval (-x) (laplaceMajorant a δ) = eval x (laplaceMajorant a δ) := by
  rw [eval_laplaceMajorant, eval_laplaceMajorant, sechKernelPoly_eq_comp]
  simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X,
    Pi.neg_apply, mul_neg, neg_sq]

/-- The coefficient `b_k = [y^k] P⁺_n · λ^{2k}` of `(-1)^k t^{2k}` in `p`. -/
private noncomputable def lcoef (a δ : ℝ) (k : ℕ) : ℝ :=
  (posKernel (laplaceIndex a δ)).coeff k * (a / 64) ^ (2 * k)

private theorem lcoef_nonneg (a δ : ℝ) (k : ℕ) : 0 ≤ lcoef a δ k :=
  mul_nonneg (coeff_posKernel_nonneg _ _) (by rw [pow_mul]; positivity)

private theorem lcoef_zero (a δ : ℝ) : lcoef a δ 0 = 1 := by
  rw [lcoef, Polynomial.coeff_zero_eq_eval_zero, eval_zero_posKernel, mul_zero, pow_zero,
    mul_one]

private theorem laplacePoly_eq_sum (a δ : ℝ) : laplacePoly a δ =
    ∑ k ∈ range (laplaceIndex a δ + 1), C ((-1) ^ k * lcoef a δ k) * X 0 ^ (2 * k) := by
  set n := laplaceIndex a δ
  rw [laplacePoly, sechKernelPoly_eq_comp, Polynomial.aeval_comp,
    (posKernel n).as_sum_range' (n + 1) (Nat.lt_succ_of_le (natDegree_posKernel_le n)), map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_neg, map_pow,
    Polynomial.aeval_X, neg_pow, ← pow_mul, mul_pow, lcoef]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- `p` has degree at most `2n`. -/
theorem totalDegree_laplacePoly_le (a δ : ℝ) :
    (laplacePoly a δ).totalDegree ≤ 2 * laplaceIndex a δ := by
  rw [laplacePoly_eq_sum]
  exact totalDegree_sum_C_mul_X_pow_two_mul_le _ _

/-- The Laplace box majorant has degree at most `4n`. -/
theorem totalDegree_laplaceMajorant_le (a δ : ℝ) :
    (laplaceMajorant a δ).totalDegree ≤ 4 * laplaceIndex a δ := by
  refine (totalDegree_C_mul_le _ _).trans ?_
  refine (totalDegree_pow_le_of_le 2 (totalDegree_laplacePoly_le a δ)).trans ?_
  omega

/-- `n = 2^{⌊1/(aδ)⌋} ≤ 2^{1/(aδ)}`. -/
theorem laplaceIndex_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (laplaceIndex a δ : ℝ) ≤ 2 ^ (1 / (a * δ)) := by
  rw [laplaceIndex, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))

private theorem one_le_laplaceIndex (a δ : ℝ) : 1 ≤ laplaceIndex a δ :=
  Nat.one_le_two_pow

/-! ### Coefficient sums -/

private theorem sum_lcoef_mul_eq (a δ : ℝ) (d : ℝ) :
    ∑ k ∈ range (laplaceIndex a δ + 1), lcoef a δ k * d ^ k =
      (posKernel (laplaceIndex a δ)).eval ((a / 64) ^ 2 * d) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_posKernel_le _))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [lcoef, mul_pow, pow_mul]
  ring

/-- `λ (M + 1) ≤ 1/(32δ)` for `aδ ≤ 1`. -/
private theorem mul_floor_add_one_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (haδ : a * δ ≤ 1) :
    a / 64 * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1) ≤ 1 / (32 * δ) := by
  have hM : (⌊1 / (a * δ)⌋₊ : ℝ) ≤ 1 / (a * δ) := Nat.floor_le (by positivity)
  have h1 : a * (⌊1 / (a * δ)⌋₊ : ℝ) ≤ 1 / δ := by
    calc a * (⌊1 / (a * δ)⌋₊ : ℝ) ≤ a * (1 / (a * δ)) := by gcongr
      _ = 1 / δ := by field_simp
  have h2 : a ≤ 1 / δ := by rw [le_div_iff₀ hδ]; exact haδ
  have h3 : 1 / (32 * δ) = (1 / δ + 1 / δ) / 64 := by field_simp; norm_num
  rw [h3]
  nlinarith

/-- `∑_k b_k = P⁺_n(λ²) ≤ e^{3/(16δ)}`. -/
private theorem sum_lcoef_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (haδ : a * δ ≤ 1) :
    ∑ k ∈ range (laplaceIndex a δ + 1), lcoef a δ k ≤ Real.exp (3 / (16 * δ)) := by
  have h := sum_lcoef_mul_eq a δ 1
  simp only [one_pow, mul_one] at h
  rw [h, laplaceIndex]
  refine (eval_sq_posKernel_le (by positivity) _).trans (Real.exp_le_exp.2 ?_)
  have := mul_floor_add_one_le ha hδ haδ
  have e : 3 / (16 * δ) = 6 * (1 / (32 * δ)) := by field_simp; norm_num
  rw [e]
  linarith

/-- `∑_{k ≥ 1} b_k δ^{2k} = P⁺_n(η²) - 1 ≤ 3/13`, `η = λδ`. -/
private theorem sum_lcoef_succ_mul_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (haδ : a * δ ≤ 1) :
    ∑ j ∈ range (laplaceIndex a δ), lcoef a δ (j + 1) * (δ ^ 2) ^ (j + 1) ≤ 3 / 13 := by
  have h := sum_lcoef_mul_eq a δ (δ ^ 2)
  rw [sum_range_succ', lcoef_zero, pow_zero, mul_one,
    show (a / 64) ^ 2 * δ ^ 2 = (a / 64 * δ) ^ 2 by ring] at h
  have hb : (posKernel (laplaceIndex a δ)).eval ((a / 64 * δ) ^ 2) ≤
      Real.exp (6 * (a / 64 * δ) * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1)) :=
    eval_sq_posKernel_le (μ := a / 64 * δ) (by positivity) ⌊1 / (a * δ)⌋₊
  have hM := mul_floor_add_one_le ha hδ haδ
  have hexp : 6 * (a / 64 * δ) * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1) ≤ 3 / 16 := by
    have : a / 64 * δ * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1) ≤ 1 / 32 := by
      calc a / 64 * δ * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1)
          = δ * (a / 64 * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1)) := by ring
        _ ≤ δ * (1 / (32 * δ)) := by gcongr
        _ = 1 / 32 := by field_simp
    linarith
  have h316 : Real.exp (3 / 16) ≤ 16 / 13 := by
    have := Real.add_one_le_exp (-(3 / 16))
    rw [Real.exp_neg] at this
    have hpos := Real.exp_pos (3 / 16)
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_inv_cancel₀ hpos.ne']
  have := (hb.trans (Real.exp_le_exp.2 hexp)).trans h316
  linarith

/-! ### The interval certificate -/

/-- The size bound `((3/2) S + 1)² + 1 + 6n S ≤ 16 n e^{1/(2δ)}` for `1 ≤ S ≤ e^{3/(16δ)}`. -/
private theorem interval_size_le {δ S : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n) (hS1 : 1 ≤ S)
    (hS : S ≤ Real.exp (3 / (16 * δ))) :
    (3 / 2 * S + 1) ^ 2 + 1 + 3 * (2 * n) * S ≤ 16 * n * Real.exp (1 / (2 * δ)) := by
  have hE2 : S ^ 2 ≤ Real.exp (1 / (2 * δ)) := by
    calc S ^ 2 ≤ Real.exp (3 / (16 * δ)) ^ 2 := pow_le_pow_left₀ (by linarith) hS 2
      _ = Real.exp (3 / (8 * δ)) := by
          rw [sq, ← Real.exp_add]
          congr 1
          field_simp
          norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hSS : S ≤ S ^ 2 := by nlinarith
  have h1 : (3 / 2 * S + 1) ^ 2 + 1 + 3 * (2 * n) * S ≤ (29 / 4 + 6 * n) * S ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hSS (by positivity : (0 : ℝ) ≤ n)]
  calc _ ≤ (29 / 4 + 6 * n) * S ^ 2 := h1
    _ ≤ (16 * n) * Real.exp (1 / (2 * δ)) := by
        have : 29 / 4 + 6 * (n : ℝ) ≤ 16 * n := by linarith
        exact mul_le_mul this hE2 (sq_nonneg _) (by positivity)

/-! ### The weighted integral -/

/-- `e^{-a|t|} ≤ 1/cosh(πλt)`, as `πλ ≤ a`. -/
private theorem exp_neg_mul_abs_le_inv_cosh {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.exp (-(a * |t|)) ≤ (Real.cosh (Real.pi * (a / 64 * t)))⁻¹ := by
  set y := Real.pi * (a / 64 * t)
  rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (Real.cosh_pos _)]
  have hy : Real.cosh y ≤ Real.exp |y| := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.2 (le_abs_self y)
    have := Real.exp_le_exp.2 (neg_le_abs y)
    linarith
  refine hy.trans (Real.exp_le_exp.2 ?_)
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < a / 64)]
  have h : Real.pi * (a / 64 * |t|) ≤ 4 * (a / 64 * |t|) :=
    mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity)
  have : 0 ≤ a * |t| := by positivity
  linarith

/-- **The weighted integral**: `∫ q(t) e^{-a|t|} dt ≤ 1152 δ` for `a, δ > 0`. -/
theorem integral_laplaceMajorant_mul_exp_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∫ t : ℝ, eval (fun _ ↦ t) (laplaceMajorant a δ) * Real.exp (-(a * |t|)) ≤ 1152 * δ := by
  set P := sechKernelPoly (laplaceIndex a δ)
  set g : ℝ → ℝ := fun x ↦ P.eval x ^ 2 / Real.cosh (Real.pi * x) with hg
  have hl : 0 < a / 64 := by positivity
  have hgi : MeasureTheory.Integrable fun t : ℝ ↦ 9 / 4 * g (a / 64 * t) := by
    have h := Real.integrable_eval_div_cosh
      (Polynomial.C (9 / 4) * (P ^ 2).comp (Polynomial.C (a / 64) * Polynomial.X))
      (c := Real.pi * (a / 64)) (by positivity)
    refine h.congr (MeasureTheory.ae_of_all _ fun t ↦ ?_)
    simp only [hg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring_nf
  have hK := laplaceKernel_pos (laplaceIndex a δ)
  have hKi := inv_laplaceKernel_lt ha hδ
  calc ∫ t : ℝ, eval (fun _ ↦ t) (laplaceMajorant a δ) * Real.exp (-(a * |t|))
      ≤ ∫ t : ℝ, 9 / 4 * g (a / 64 * t) := by
        refine MeasureTheory.integral_mono_of_nonneg
          (MeasureTheory.ae_of_all _ fun t ↦ ?_) hgi (MeasureTheory.ae_of_all _ fun t ↦ ?_)
        · simp only [Pi.zero_apply, eval_laplaceMajorant]
          positivity
        · change eval (fun _ ↦ t) (laplaceMajorant a δ) * Real.exp (-(a * |t|)) ≤
            9 / 4 * (P.eval (a / 64 * t) ^ 2 / Real.cosh (Real.pi * (a / 64 * t)))
          rw [eval_const_laplaceMajorant]
          calc 9 / 4 * P.eval (a / 64 * t) ^ 2 * Real.exp (-(a * |t|))
              ≤ 9 / 4 * P.eval (a / 64 * t) ^ 2 * (Real.cosh (Real.pi * (a / 64 * t)))⁻¹ :=
                mul_le_mul_of_nonneg_left (exp_neg_mul_abs_le_inv_cosh ha t) (by positivity)
            _ = _ := by ring
    _ = 9 / 4 * (64 / a) * (laplaceKernel (laplaceIndex a δ))⁻¹ := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left g,
          hg, integral_eval_sechKernelPoly_sq_div_cosh, abs_of_pos (inv_pos.2 hl), smul_eq_mul]
        field_simp
    _ ≤ 9 / 4 * (64 / a) * (8 * a * δ) := by gcongr
    _ = 1152 * δ := by field_simp; norm_num

/-! ### Pointwise bounds -/

private theorem pderiv_laplacePoly (a δ : ℝ) : pderiv 0 (laplacePoly a δ) =
    C (a / 64) * Polynomial.aeval (C (a / 64) * X 0)
      (Polynomial.derivative (sechKernelPoly (laplaceIndex a δ))) :=
  pderiv_aeval_C_mul_X _ _

private theorem eval_pderiv_laplaceMajorant (a δ t : ℝ) :
    eval (fun _ ↦ t) (pderiv 0 (laplaceMajorant a δ)) =
      9 / 2 * (a / 64) * ((sechKernelPoly (laplaceIndex a δ)).eval (a / 64 * t) *
        (Polynomial.derivative (sechKernelPoly (laplaceIndex a δ))).eval (a / 64 * t)) := by
  rw [laplaceMajorant, pderiv_C_mul, sq, Derivation.leibniz, pderiv_laplacePoly]
  simp only [smul_eq_mul, map_mul, map_add, eval_C, laplacePoly, eval_aeval_C_mul_X]
  ring

private theorem eval_pderiv_pderiv_laplaceMajorant (a δ t : ℝ) :
    eval (fun _ ↦ t) (pderiv 0 (pderiv 0 (laplaceMajorant a δ))) =
      9 / 2 * (a / 64) ^ 2 *
        ((Polynomial.derivative (sechKernelPoly (laplaceIndex a δ))).eval (a / 64 * t) ^ 2 +
          (sechKernelPoly (laplaceIndex a δ)).eval (a / 64 * t) *
            (Polynomial.derivative (Polynomial.derivative
              (sechKernelPoly (laplaceIndex a δ)))).eval (a / 64 * t)) := by
  simp only [laplaceMajorant, sq, Derivation.leibniz, smul_eq_mul, map_add, map_mul, pderiv_C,
    mul_zero, add_zero, pderiv_aeval_C_mul_X, eval_C,
    laplacePoly, eval_aeval_C_mul_X]
  ring

/-- `λ (2(M + 1) + 16|λt|) ≤ e^{4|λt|}/(16δ)` for `aδ ≤ 1`. -/
private theorem mul_bound_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (haδ : a * δ ≤ 1) (t : ℝ) :
    a / 64 * (2 * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1) + 16 * |a / 64 * t|) ≤
      Real.exp (4 * |a / 64 * t|) / (16 * δ) := by
  have h1 := mul_floor_add_one_le ha hδ haδ
  have h2 : a / 64 ≤ 1 / (64 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h3 := Real.add_one_le_exp (4 * |a / 64 * t|)
  have hx := abs_nonneg (a / 64 * t)
  have e1 : 1 / (16 * δ) = 2 * (1 / (32 * δ)) := by field_simp; norm_num
  have e2 : Real.exp (4 * |a / 64 * t|) / (16 * δ) =
      Real.exp (4 * |a / 64 * t|) * (1 / (16 * δ)) := by ring
  have h4 : a / 64 * (16 * |a / 64 * t|) ≤ 4 * |a / 64 * t| * (1 / (16 * δ)) := by
    have : 4 * |a / 64 * t| * (1 / (16 * δ)) = 16 * |a / 64 * t| * (1 / (64 * δ)) := by
      field_simp
      ring
    rw [this]
    nlinarith
  rw [e2, mul_add, mul_left_comm, e1]
  have h5 : 0 ≤ 1 / (32 * δ) := by positivity
  nlinarith

private theorem exp_mul_abs_le {a : ℝ} (ha : 0 < a) {c : ℝ} (hc : c ≤ 64) (t : ℝ) :
    Real.exp (c * |a / 64 * t|) ≤ Real.exp (a * |t|) := by
  refine Real.exp_le_exp.2 ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a / 64)]
  have := abs_nonneg t
  have : c * (a / 64 * |t|) ≤ 64 * (a / 64 * |t|) := by gcongr
  linarith

private theorem sq_le_of_abs_le {u b : ℝ} (h : |u| ≤ b) : u ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem exp_sq_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.exp (7 * |a / 64 * t|) ^ 2 ≤ Real.exp (a * |t| / 4) := by
  rw [sq, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a / 64)]
  have := abs_nonneg t
  nlinarith

/-- `9/4 · (32 e^{7|λt|})² ≤ 2^12 e^{a|t|/4}`. -/
private theorem nine_fourths_mul_sq_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    9 / 4 * (32 * Real.exp (7 * |a / 64 * t|)) ^ 2 ≤ 2 ^ 12 * Real.exp (a * |t| / 4) := by
  have hE := exp_sq_le ha t
  nlinarith

/-- `λ²(16 + 2B²) ≤ 3 e^{8|λt|}/(256 δ²)` for `B = 2(M + 1) + 16|λt|`. -/
private theorem sq_mul_bound_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (haδ : a * δ ≤ 1) (t : ℝ) :
    (a / 64) ^ 2 * (16 + 2 * (2 * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1) + 16 * |a / 64 * t|) ^ 2) ≤
      3 * Real.exp (8 * |a / 64 * t|) / (256 * δ ^ 2) := by
  have h := mul_bound_le ha hδ haδ t
  set B := 2 * ((⌊1 / (a * δ)⌋₊ : ℝ) + 1) + 16 * |a / 64 * t|
  have hB : 0 ≤ a / 64 * B := by positivity
  have hB2 : (a / 64 * B) ^ 2 ≤ Real.exp (8 * |a / 64 * t|) / (256 * δ ^ 2) := by
    have := pow_le_pow_left₀ hB h 2
    have e : (Real.exp (4 * |a / 64 * t|) / (16 * δ)) ^ 2 =
        Real.exp (8 * |a / 64 * t|) / (256 * δ ^ 2) := by
      rw [div_pow, ← Real.exp_natCast_mul]
      congr 2 <;> ring
    linarith
  have h2 : a / 64 ≤ 1 / (64 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hl2 : (a / 64) ^ 2 * 16 ≤ 1 / (256 * δ ^ 2) := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    have e : (1 / (64 * δ)) ^ 2 * 16 = 1 / (256 * δ ^ 2) := by field_simp; norm_num
    nlinarith
  have h1 : 1 ≤ Real.exp (8 * |a / 64 * t|) := Real.one_le_exp (by positivity)
  have e3 : 3 * Real.exp (8 * |a / 64 * t|) / (256 * δ ^ 2) =
      1 / (256 * δ ^ 2) * Real.exp (8 * |a / 64 * t|) +
        2 * (Real.exp (8 * |a / 64 * t|) / (256 * δ ^ 2)) := by ring
  have h4 : 1 / (256 * δ ^ 2) ≤ 1 / (256 * δ ^ 2) * Real.exp (8 * |a / 64 * t|) :=
    le_mul_of_one_le_right (by positivity) h1
  rw [e3]
  nlinarith

/-- **The envelope of the Laplace box majorant**: `|q^{(r)}(t)| ≤ 2^{12-3r} δ^{-r} e^{a|t|}` for
`r ≤ 2`, `a, δ > 0`, and `aδ ≤ 1`. -/
theorem abs_eval_iterate_pderiv_laplaceMajorant_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (haδ : a * δ ≤ 1) {r : ℕ} (hr : r ≤ 2) (t : ℝ) :
    |eval (fun _ ↦ t) ((pderiv 0)^[r] (laplaceMajorant a δ))| ≤
      2 ^ (12 - 3 * r) / δ ^ r * Real.exp (a * |t|) := by
  set M := ⌊1 / (a * δ)⌋₊
  set x := a / 64 * t
  set P := sechKernelPoly (laplaceIndex a δ)
  set E := Real.exp (7 * |x|)
  set B := 2 * ((M : ℝ) + 1) + 16 * |x|
  have hE : 0 < E := Real.exp_pos _
  have hB : 0 ≤ B := by positivity
  have h0 : |P.eval x| ≤ 32 * E := abs_eval_sechKernelPoly_le _ x
  have h1 : |(Polynomial.derivative P).eval x| ≤ 32 * E * B :=
    abs_eval_derivative_sechKernelPoly_le M x
  have h2 : |(Polynomial.derivative (Polynomial.derivative P)).eval x| ≤ 32 * E * (16 + B ^ 2) :=
    abs_eval_derivative_derivative_sechKernelPoly_le M x
  have hl : 0 < a / 64 := by positivity
  interval_cases r
  · rw [Function.iterate_zero_apply, eval_const_laplaceMajorant, pow_zero, div_one,
      abs_of_nonneg (by positivity)]
    have h0' := sq_le_of_abs_le h0
    calc 9 / 4 * P.eval x ^ 2 ≤ 9 / 4 * (32 * E) ^ 2 := by gcongr
      _ ≤ 2 ^ 12 * Real.exp (a * |t| / 4) := nine_fourths_mul_sq_le ha t
      _ ≤ _ := by
          gcongr
          have := abs_nonneg t
          nlinarith
  · rw [Function.iterate_one, eval_pderiv_laplaceMajorant, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 9 / 2 * (a / 64))]
    have hs := mul_bound_le ha hδ haδ t
    have hpp : |P.eval x * (Polynomial.derivative P).eval x| ≤ 32 * E * (32 * E * B) := by
      rw [abs_mul]
      exact mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
    have h18 : E ^ 2 * Real.exp (4 * |x|) ≤ Real.exp (a * |t|) := by
      calc E ^ 2 * Real.exp (4 * |x|) = Real.exp (18 * |x|) := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
        _ ≤ _ := exp_mul_abs_le ha (by norm_num) t
    calc 9 / 2 * (a / 64) * |P.eval x * (Polynomial.derivative P).eval x|
        ≤ 9 / 2 * (a / 64) * (32 * E * (32 * E * B)) := by gcongr
      _ = 4608 * E ^ 2 * (a / 64 * B) := by ring
      _ ≤ 4608 * E ^ 2 * (Real.exp (4 * |x|) / (16 * δ)) := by gcongr
      _ = 288 / δ * (E ^ 2 * Real.exp (4 * |x|)) := by field_simp; ring
      _ ≤ 288 / δ * Real.exp (a * |t|) := by gcongr
      _ ≤ _ := by
          rw [pow_one]
          gcongr
          norm_num
  · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
      eval_pderiv_pderiv_laplaceMajorant, abs_mul, abs_of_pos (by positivity : (0 : ℝ) <
        9 / 2 * (a / 64) ^ 2)]
    have hs := sq_mul_bound_le ha hδ haδ t
    have hpp : |(Polynomial.derivative P).eval x ^ 2 +
        P.eval x * (Polynomial.derivative (Polynomial.derivative P)).eval x| ≤
          (32 * E) ^ 2 * (16 + 2 * B ^ 2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow, abs_mul]
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have := mul_le_mul h0 h2 (abs_nonneg _) (by positivity)
      nlinarith
    have h22 : E ^ 2 * Real.exp (8 * |x|) ≤ Real.exp (a * |t|) := by
      calc E ^ 2 * Real.exp (8 * |x|) = Real.exp (22 * |x|) := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
        _ ≤ _ := exp_mul_abs_le ha (by norm_num) t
    calc 9 / 2 * (a / 64) ^ 2 * |(Polynomial.derivative P).eval x ^ 2 +
          P.eval x * (Polynomial.derivative (Polynomial.derivative P)).eval x|
        ≤ 9 / 2 * (a / 64) ^ 2 * ((32 * E) ^ 2 * (16 + 2 * B ^ 2)) := by gcongr
      _ = 4608 * E ^ 2 * ((a / 64) ^ 2 * (16 + 2 * B ^ 2)) := by ring
      _ ≤ 4608 * E ^ 2 * (3 * Real.exp (8 * |x|) / (256 * δ ^ 2)) := by gcongr
      _ = 54 / δ ^ 2 * (E ^ 2 * Real.exp (8 * |x|)) := by field_simp; ring
      _ ≤ 54 / δ ^ 2 * Real.exp (a * |t|) := by gcongr
      _ ≤ _ := by
          gcongr
          norm_num

end AntiConcentration

namespace Derives

open AntiConcentration

/-- **The Laplace box majorant is at least `1` on `[-δ, δ]`**: `{δ² - x² ≥ 0} ⊢ q ≥ 1`, in degree
`4n`, `n = 2^{⌊1/(aδ)⌋}`, with at most one hypothesis in each term of the proof, and size
`16 n e^{1/(2δ)}`, for `a, δ > 0`, `δ ≤ 1`, and `aδ ≤ 1`. -/
theorem one_le_laplaceMajorant {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (haδ : a * δ ≤ 1) :
    Derives (System.ineqs {C (δ ^ 2) - X 0 ^ 2} : System (Fin 1)) (4 * laplaceIndex a δ) 1
      (16 * laplaceIndex a δ * Real.exp (1 / (2 * δ))) (laplaceMajorant a δ - 1) := by
  have hS1 : 1 ≤ ∑ j ∈ range (laplaceIndex a δ + 1), lcoef a δ j := by
    rw [sum_range_succ', lcoef_zero]
    have := sum_nonneg fun j (_ : j ∈ range (laplaceIndex a δ)) ↦ lcoef_nonneg a δ (j + 1)
    linarith
  rw [laplaceMajorant, laplacePoly_eq_sum]
  exact (derives_nine_fourths_mul_sq_sub_one hδ hδ1 (lcoef_nonneg a δ) (lcoef_zero a δ)
    ((sum_lcoef_succ_mul_le ha hδ haδ).trans (by norm_num))).mono_size
      (interval_size_le hδ (one_le_laplaceIndex a δ) hS1 (sum_lcoef_le ha hδ haδ))

end Derives

end SoS

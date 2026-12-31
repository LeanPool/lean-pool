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
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Integral
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Envelopes of the Gaussian box majorant

Pointwise bounds on the box majorant `q_δ = (9/4) P_n²` of
`SumOfSquares.Toolkit.Distributions.AntiConcentration` and on its derivatives, from bounds on the
normalized Hermite polynomials `h_j = He_j/√(j!)` (`SoS.Gaussian.hermite`) under the standard
Gaussian measure `N(0, 1)`.

## Hermite polynomials

* **The finite Mehler bound** (`SoS.Gaussian.sum_pow_mul_eval_hermite_sq_le`):
  `∑_{j ≤ N} r^j h_j(x)² ≤ e^{r x²/(1 + r)}/√(1 - r²)` for `0 ≤ r < 1`; hence
  `∑_{j ≤ 2n} h_j(x)² ≤ 3 √(n + 1) e^{x²/2}` (`SoS.Gaussian.sum_eval_hermite_sq_le`).
* **The Hermite expansion** (`SoS.Gaussian.exists_eq_sum_C_mul_hermite`): a polynomial of degree at
  most `N` is `∑_{i ≤ N} a_i h_i`. Hence the **Christoffel bound**
  (`SoS.Gaussian.sq_eval_le_integral_mul_sum_eval_hermite_sq`)
  `p(x)² ≤ E[p(g)²] ∑_{i ≤ N} h_i(x)²` and the **Gaussian Markov inequality**
  (`SoS.Gaussian.integral_eval_derivative_sq_le`,
  `SoS.Gaussian.integral_eval_iterate_derivative_sq_le`)
  `E[p^{(r)}(g)²] ≤ N (N - 1) ⋯ (N - r + 1) E[p(g)²]`, for `deg p ≤ N`.

## The box majorant

With `n = ⌊1/(8δ²)⌋` and `K_n = (2n + 1)!/(4^n (n!)²)` (`SoS.AntiConcentration.boxKernel`):

* `E[P_n^{(r)}(g)²] ≤ (2n)^r/K_n` (`SoS.AntiConcentration.expect_iterate_pderiv_boxPoly_sq_le`);
* `P_n^{(r)}(x)² ≤ 3 (2n)^r e^{x²/2}` (`SoS.AntiConcentration.sq_eval_iterate_pderiv_boxPoly_le`);
* **The envelope** (`SoS.AntiConcentration.abs_eval_iterate_pderiv_boxMajorant_le`):
  `|q_δ^{(r)}(x)| ≤ (27/4) δ^{-r} e^{x²/2}` for `r ≤ 2` and `δ > 0`. It is scale-free: the
  rescaled majorant `q(t) = q_{δ/u}(t/u)` has `|q^{(r)}(t)| ≤ (27/4) δ^{-r} e^{t²/(2u²)}`.

Derivatives are `pderiv 0` iterated, and `P_n^{(r)}(x)` is the evaluation at `fun _ ↦ x`.

## Proof sketch

For `ρ² + s² = 1`, `E[h_j(ρx + s g)] = ρ^j h_j(x)`, by the three-term recurrence and Gaussian
integration by parts. Let `c_j = ρ^j h_j(x)` and `p = ∑_{j ≤ N} c_j h_j`, so that
`E[p(ρx + s g)] = ∑_j c_j² = E[p(g)²]`. The law `N(ρx, s²)` of `ρx + s g` has a density `H` with
respect to `N(0, 1)`, and `E[H(g)²] = e^{ρ²x²/(1 + ρ²)}/(s √(1 + ρ²))`, since `H² φ` is a multiple
of a Gaussian density; Cauchy–Schwarz `E[p H]² ≤ E[p²] E[H²]` is the Mehler bound for `r = ρ²`.
For `r = √(n/(n + 1))`: `1/√(1 - r²) = √(n + 1)`, `r^j ≥ (n/(n + 1))^n ≥ 1/e` for `j ≤ 2n`,
`r/(1 + r) ≤ 1/2`, and `e ≤ 3`. The Hermite expansion is an induction on the degree; the
Christoffel bound is Cauchy–Schwarz in it, and the Markov inequality is `h_i' = √i h_{i-1}` with
Parseval. For the box majorant, `E[P_n(g)²] = 1/K_n`, `K_n ≥ √(n + 1)`, and `deg P_n ≤ 2n` give
`P_n^{(r)}(x)² ≤ (2n)^r/K_n · 3 √(n + 1) e^{x²/2}`; then `q = (9/4) P²`, `q' = (9/2) P P'`,
`q'' = (9/2) (P'² + P P'')`, and `2n ≤ 1/(4δ²)`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset MeasureTheory ProbabilityTheory
open scoped Nat

namespace Gaussian

/-! ### Univariate polynomials under the standard Gaussian measure -/

/-- `∫ p(a + s z) dN(0, 1)(z) = E[p(a + s g)]`. -/
private theorem integral_eval_add_mul_gaussianReal (p : Polynomial ℝ) (a s : ℝ) :
    ∫ z, p.eval (a + s * z) ∂gaussianReal 0 1 =
      expect (Polynomial.aeval (C a + C s * X 0 : MvPolynomial (Fin 1) ℝ) p) := by
  have h := integral_eval_gaussianReal (p.comp (Polynomial.C a + Polynomial.C s * Polynomial.X))
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.aeval_comp, map_add, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, algebraMap_eq] at h
  exact h

private theorem integral_eval_sq_eq_expect (p : Polynomial ℝ) :
    ∫ z, p.eval z ^ 2 ∂gaussianReal 0 1 =
      expect (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℝ) p ^ 2) := by
  rw [← map_pow, ← integral_eval_gaussianReal]
  simp_rw [Polynomial.eval_pow]

/-- **Parseval's identity**: `E[(∑_i a_i h_i(g))²] = ∑_i a_i²`. -/
private theorem integral_sum_hermite_sq (N : ℕ) (a : ℕ → ℝ) :
    ∫ z, (∑ i ∈ range N, Polynomial.C (a i) * hermite i).eval z ^ 2 ∂gaussianReal 0 1 =
      ∑ i ∈ range N, a i ^ 2 := by
  have h := expect_sum_C_mul_hermiteMv_sq (R := ℝ)
    ((range N).map ⟨_, Finsupp.single_injective (0 : Fin 1)⟩) fun α ↦ a (α 0)
  simp only [sum_map, Function.Embedding.coeFn_mk, Finsupp.single_eq_same,
    Algebra.algebraMap_self, map_id] at h
  rw [integral_eval_sq_eq_expect, ← h, map_sum]
  simp_rw [map_mul, Polynomial.aeval_C, algebraMap_eq, ← hermiteMv_single]

/-! ### The noise identity -/

/-- `E[h_j(ρx + s g)] = ρ^j h_j(x)` for `ρ² + s² = 1`. -/
private theorem expect_aeval_hermite (x : ℝ) {ρ s : ℝ} (hρs : ρ ^ 2 + s ^ 2 = 1) (j : ℕ) :
    expect (Polynomial.aeval (C (ρ * x) + C s * X 0 : MvPolynomial (Fin 1) ℝ) (hermite j)) =
      ρ ^ j * (hermite j).eval x := by
  set Y : MvPolynomial (Fin 1) ℝ := C (ρ * x) + C s * X 0 with hY
  have hdY : pderiv 0 Y = C s := by simp [hY]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  match j with
  | 0 => simp [hermite_zero, expect_one]
  | m + 1 =>
    have hrec := X_mul_sub_derivative_hermite m
    rw [derivative_hermite] at hrec
    have hXY : expect (Y * Polynomial.aeval Y (hermite m)) =
        ρ * x * expect (Polynomial.aeval Y (hermite m)) +
          s ^ 2 * √(m : ℝ) * expect (Polynomial.aeval Y (hermite (m - 1))) := by
      have hpd : pderiv 0 (Polynomial.aeval Y (hermite m)) =
          C (s * √(m : ℝ)) * Polynomial.aeval Y (hermite (m - 1)) := by
        rw [Derivation.map_aeval, hdY, derivative_hermite, map_mul, Polynomial.aeval_C,
          algebraMap_eq, smul_eq_mul, map_mul]
        ring
      rw [hY, add_mul, expect_add, mul_assoc, expect_C_mul, expect_C_mul, expect_X_mul, ← hY,
        hpd, expect_C_mul]
      ring
    have h1 := congrArg (fun p ↦ expect (Polynomial.aeval Y p)) hrec
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
      expect_sub, expect_C_mul] at h1
    rw [hXY, ih m (by omega), ih (m - 1) (by omega)] at h1
    have h2 := congrArg (Polynomial.eval x) hrec
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at h2
    have hm : √(m : ℝ) * ρ ^ (m + 1) = √(m : ℝ) * (ρ ^ 2 * ρ ^ (m - 1)) := by
      rcases m with _ | m
      · simp
      · rw [← pow_add]
        congr 2
        omega
    have hpos : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    refine mul_left_cancel₀ hpos.ne' ?_
    rw [← h1]
    linear_combination ρ ^ (m + 1) * h2 + (hermite (m - 1)).eval x * hm +
      √(m : ℝ) * ρ ^ (m - 1) * (hermite (m - 1)).eval x * hρs

/-! ### Change of measure -/

/-- The density `dN(μ, s²)/dN(0, 1)` at `g`. -/
private noncomputable def ratio (μ s g : ℝ) : ℝ :=
  s⁻¹ * Real.exp (-(g - μ) ^ 2 / (2 * s ^ 2) + g ^ 2 / 2)

private theorem continuous_ratio (μ s : ℝ) : Continuous (ratio μ s) := by
  unfold ratio
  fun_prop

private theorem gaussianPDFReal_eq_mul_ratio {s : ℝ} (hs : 0 < s) {v : NNReal}
    (hv : (v : ℝ) = s ^ 2) (μ g : ℝ) :
    gaussianPDFReal μ v g = gaussianPDFReal 0 1 g * ratio μ s g := by
  have he : Real.exp (-g ^ 2 / 2) * Real.exp (g ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  simp only [gaussianPDFReal, ratio, hv, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, Real.exp_add, mul_inv]
  linear_combination (-(√(2 * Real.pi))⁻¹ * s⁻¹ * Real.exp (-(g - μ) ^ 2 / (2 * s ^ 2))) * he

private theorem gaussianPDFReal_mul_ratio_sq {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 < 2) {v : NNReal}
    (hv : (v : ℝ) = s ^ 2 / (2 - s ^ 2)) (μ g : ℝ) :
    gaussianPDFReal 0 1 g * ratio μ s g ^ 2 =
      Real.exp (μ ^ 2 / (2 - s ^ 2)) / (s * √(2 - s ^ 2)) *
        gaussianPDFReal (2 * μ / (2 - s ^ 2)) v g := by
  have hw : 0 < 2 - s ^ 2 := by linarith
  have he : Real.exp (-g ^ 2 / 2) * Real.exp (-(g - μ) ^ 2 / (2 * s ^ 2) + g ^ 2 / 2) ^ 2 =
      Real.exp (μ ^ 2 / (2 - s ^ 2)) *
        Real.exp (-(g - 2 * μ / (2 - s ^ 2)) ^ 2 / (2 * (s ^ 2 / (2 - s ^ 2)))) := by
    rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hsq : √(2 * Real.pi * (s ^ 2 / (2 - s ^ 2))) = √(2 * Real.pi) * s / √(2 - s ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.le]
    ring
  have hw' : 0 < √(2 - s ^ 2) := Real.sqrt_pos.2 hw
  simp only [gaussianPDFReal, ratio, hv, NNReal.coe_one, mul_one, sub_zero]
  rw [hsq]
  generalize Real.exp (-g ^ 2 / 2) = a at he ⊢
  generalize Real.exp (-(g - μ) ^ 2 / (2 * s ^ 2) + g ^ 2 / 2) = b at he ⊢
  generalize Real.exp (μ ^ 2 / (2 - s ^ 2)) = c at he ⊢
  generalize Real.exp (-(g - 2 * μ / (2 - s ^ 2)) ^ 2 / (2 * (s ^ 2 / (2 - s ^ 2)))) = d at he ⊢
  field_simp
  linear_combination he

/-- **Cauchy–Schwarz under a change of measure**: for `0 < s` and `s² < 2`,
`E[p(μ + s g)]² ≤ E[p(g)²] e^{μ²/(2 - s²)} / (s √(2 - s²))`. -/
private theorem sq_integral_eval_add_mul_le (p : Polynomial ℝ) (μ : ℝ) {s : ℝ} (hs : 0 < s)
    (hs2 : s ^ 2 < 2) :
    (∫ z, p.eval (μ + s * z) ∂gaussianReal 0 1) ^ 2 ≤ (∫ z, p.eval z ^ 2 ∂gaussianReal 0 1) *
      (Real.exp (μ ^ 2 / (2 - s ^ 2)) / (s * √(2 - s ^ 2))) := by
  set B := Real.exp (μ ^ 2 / (2 - s ^ 2)) / (s * √(2 - s ^ 2))
  have hw : 0 < 2 - s ^ 2 := by linarith
  have hB0 : 0 < B := div_pos (Real.exp_pos _) (mul_pos hs (Real.sqrt_pos.2 hw))
  set v : NNReal := ⟨s ^ 2, sq_nonneg s⟩
  have hvs : (v : ℝ) = s ^ 2 := rfl
  set v' : NNReal := ⟨s ^ 2 / (2 - s ^ 2), div_nonneg (sq_nonneg s) hw.le⟩
  have hvs' : (v' : ℝ) = s ^ 2 / (2 - s ^ 2) := rfl
  have hv : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, hvs]
    positivity
  have hv' : v' ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, hvs']
    positivity
  have hmap : (gaussianReal 0 1).map (fun z ↦ μ + s * z) = gaussianReal μ v := by
    rw [show (fun z : ℝ ↦ μ + s * z) = (fun z ↦ μ + z) ∘ (fun z ↦ s * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_one, mul_zero, zero_add]
    rfl
  have hS : ∫ z, p.eval (μ + s * z) ∂gaussianReal 0 1 =
      ∫ z, ratio μ s z * p.eval z ∂gaussianReal 0 1 := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℝ ↦ μ + s * z) (gaussianReal 0 1))
      p.continuous.aestronglyMeasurable, hmap, integral_gaussianReal_eq_integral_smul hv,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    ext g
    rw [gaussianPDFReal_eq_mul_ratio hs hvs, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hB' : ∫ z, ratio μ s z ^ 2 ∂gaussianReal 0 1 = B := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, gaussianPDFReal_mul_ratio_sq hs hs2 hvs']
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv', mul_one]
  have hH2 : Integrable (fun z ↦ ratio μ s z ^ 2) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [hB']; exact hB0.ne')
  have hf2 : Integrable (fun z ↦ p.eval z ^ 2) (gaussianReal 0 1) :=
    (integrable_eval_gaussianReal (p ^ 2)).congr (ae_of_all _ fun z ↦ Polynomial.eval_pow 2)
  have hfH : Integrable (fun z ↦ ratio μ s z * p.eval z) (gaussianReal 0 1) := by
    refine (hf2.add hH2).mono' ((continuous_ratio μ s).mul p.continuous).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    change |ratio μ s z * p.eval z| ≤ p.eval z ^ 2 + ratio μ s z ^ 2
    rw [abs_mul]
    nlinarith [abs_nonneg (ratio μ s z), abs_nonneg (p.eval z), sq_abs (ratio μ s z),
      sq_abs (p.eval z)]
  set A := ∫ z, p.eval z ^ 2 ∂gaussianReal 0 1
  set S := ∫ z, ratio μ s z * p.eval z ∂gaussianReal 0 1
  have key : ∀ t : ℝ, 2 * t * S ≤ A + t ^ 2 * B := fun t ↦ by
    have h := integral_mono (f := fun z ↦ 2 * t * (ratio μ s z * p.eval z))
      (g := fun z ↦ p.eval z ^ 2 + t ^ 2 * ratio μ s z ^ 2) (hfH.const_mul (2 * t))
      (hf2.add (hH2.const_mul (t ^ 2))) fun z ↦ by
        nlinarith [sq_nonneg (p.eval z - t * ratio μ s z)]
    rwa [integral_const_mul, integral_add hf2 (hH2.const_mul _), integral_const_mul, hB'] at h
  rw [hS]
  have h := key (S / B)
  have e1 : 2 * (S / B) * S = 2 * (S ^ 2 / B) := by ring
  have e2 : (S / B) ^ 2 * B = S ^ 2 / B := by field_simp
  rw [e1, e2] at h
  have h' : S ^ 2 / B ≤ A := by linarith
  rwa [div_le_iff₀ hB0] at h'

/-! ### The finite Mehler bound -/

/-- **The finite Mehler bound**: `∑_{j ≤ N} r^j h_j(x)² ≤ e^{r x²/(1 + r)} / √(1 - r²)` for
`0 ≤ r < 1`. -/
theorem sum_pow_mul_eval_hermite_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) (x : ℝ) :
    ∑ j ∈ range (N + 1), r ^ j * (hermite j).eval x ^ 2 ≤
      Real.exp (r * x ^ 2 / (1 + r)) / √(1 - r ^ 2) := by
  set ρ := √r
  set s := √(1 - r)
  have hρ2 : ρ ^ 2 = r := Real.sq_sqrt hr0
  have hs2 : s ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hρs : ρ ^ 2 + s ^ 2 = 1 := by rw [hρ2, hs2]; ring
  set c : ℕ → ℝ := fun j ↦ ρ ^ j * (hermite j).eval x
  set p := ∑ j ∈ range (N + 1), Polynomial.C (c j) * hermite j
  set S := ∑ j ∈ range (N + 1), r ^ j * (hermite j).eval x ^ 2
  have hcS : ∑ j ∈ range (N + 1), c j ^ 2 = S := sum_congr rfl fun j _ ↦ by
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hρ2]
  have hA : ∫ z, p.eval z ^ 2 ∂gaussianReal 0 1 = S := by rw [integral_sum_hermite_sq, hcS]
  have hT : ∫ z, p.eval (ρ * x + s * z) ∂gaussianReal 0 1 = S := by
    rw [integral_eval_add_mul_gaussianReal, map_sum, expect_sum, ← hcS]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, algebraMap_eq, expect_C_mul, expect_aeval_hermite x hρs, sq]
  have h := sq_integral_eval_add_mul_le p (ρ * x) hs (by rw [hs2]; linarith)
  have hB : Real.exp ((ρ * x) ^ 2 / (2 - s ^ 2)) / (s * √(2 - s ^ 2)) =
      Real.exp (r * x ^ 2 / (1 + r)) / √(1 - r ^ 2) := by
    rw [mul_pow, hρ2, hs2, show 2 - (1 - r) = 1 + r by ring,
      show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.sqrt_mul (by linarith)]
  rw [hT, hA, hB] at h
  have hS0 : 0 ≤ S := sum_nonneg fun j _ ↦ by positivity
  have hB0 : 0 < Real.exp (r * x ^ 2 / (1 + r)) / √(1 - r ^ 2) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by nlinarith))
  nlinarith

/-- `e · (n/(n + 1))^n ≥ 1`. -/
private theorem one_le_exp_one_mul_pow {n : ℕ} (hn : 0 < n) :
    1 ≤ Real.exp 1 * ((n : ℝ) / (n + 1)) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / n) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul, mul_one_div_cancel hn'.ne']
  have h2 : ((n : ℝ) / (n + 1)) ^ n * (1 + 1 / (n : ℝ)) ^ n = 1 := by
    rw [← mul_pow]
    field_simp
    simp
  have h3 : 0 ≤ ((n : ℝ) / (n + 1)) ^ n := by positivity
  nlinarith

/-- **The Hermite kernel on the diagonal**: `∑_{j ≤ 2n} h_j(x)² ≤ 3 √(n + 1) e^{x²/2}`. -/
theorem sum_eval_hermite_sq_le (n : ℕ) (x : ℝ) :
    ∑ j ∈ range (2 * n + 1), (hermite j).eval x ^ 2 ≤
      3 * √((n : ℝ) + 1) * Real.exp (x ^ 2 / 2) := by
  have hE := Real.exp_one_lt_d9
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, zero_add, sum_range_one, hermite_zero, Polynomial.eval_one, one_pow,
      CharP.cast_eq_zero, Real.sqrt_one, mul_one]
    nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ x ^ 2 / 2)]
  set r := √((n : ℝ) / (n + 1))
  have hq0 : (0 : ℝ) ≤ n / (n + 1) := by positivity
  have hq1 : (n : ℝ) / (n + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hr2 : r ^ 2 = n / (n + 1) := Real.sq_sqrt hq0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hq1)
  have h := sum_pow_mul_eval_hermite_sq_le hr0 hr1 (2 * n) x
  have hsq : √(1 - r ^ 2) = 1 / √((n : ℝ) + 1) := by
    rw [hr2, show 1 - (n : ℝ) / (n + 1) = 1 / (n + 1) by field_simp; ring, Real.sqrt_div' _
      (by positivity : (0 : ℝ) ≤ n + 1), Real.sqrt_one]
  rw [hsq, div_div_eq_mul_div, div_one] at h
  have hexp : Real.exp (r * x ^ 2 / (1 + r)) ≤ Real.exp (x ^ 2 / 2) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg x]
  have hterm : ∀ j ∈ range (2 * n + 1),
      (hermite j).eval x ^ 2 ≤ Real.exp 1 * (r ^ j * (hermite j).eval x ^ 2) := fun j hj ↦ by
    have hj : r ^ (2 * n) ≤ r ^ j :=
      pow_le_pow_of_le_one hr0 hr1.le (by simpa [Nat.lt_succ_iff] using hj)
    rw [pow_mul, hr2] at hj
    have := one_le_exp_one_mul_pow hn
    have h0 := sq_nonneg ((hermite j).eval x)
    nlinarith [mul_le_mul_of_nonneg_left hj (Real.exp_pos 1).le]
  calc ∑ j ∈ range (2 * n + 1), (hermite j).eval x ^ 2
      ≤ ∑ j ∈ range (2 * n + 1), Real.exp 1 * (r ^ j * (hermite j).eval x ^ 2) :=
        sum_le_sum hterm
    _ = Real.exp 1 * ∑ j ∈ range (2 * n + 1), r ^ j * (hermite j).eval x ^ 2 := by
        rw [mul_sum]
    _ ≤ Real.exp 1 * (Real.exp (x ^ 2 / 2) * √((n : ℝ) + 1)) := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
    _ ≤ 3 * √((n : ℝ) + 1) * Real.exp (x ^ 2 / 2) := by
        have := Real.sqrt_nonneg ((n : ℝ) + 1)
        have := (Real.exp_pos (x ^ 2 / 2)).le
        nlinarith [mul_nonneg this ‹0 ≤ √((n : ℝ) + 1)›]

/-! ### The Hermite expansion, the Christoffel bound, and the Markov inequality -/

private theorem coeff_hermite_self (k : ℕ) : (hermite k).coeff k = (√(k ! : ℝ))⁻¹ := by
  rw [hermite, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_hermite_self,
    map_one, mul_one]

private theorem natDegree_hermite_le (k : ℕ) : (hermite k).natDegree ≤ k :=
  (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_map_le.trans Polynomial.natDegree_hermite.le)

/-- **The Hermite expansion**: a polynomial of degree at most `N` is `∑_{i ≤ N} a_i h_i`. -/
theorem exists_eq_sum_C_mul_hermite {p : Polynomial ℝ} {N : ℕ} (hp : p.natDegree ≤ N) :
    ∃ a : ℕ → ℝ, p = ∑ i ∈ range (N + 1), Polynomial.C (a i) * hermite i := by
  induction N generalizing p with
  | zero =>
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [sum_range_one, hermite_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hp
  | succ N ih =>
    set c := p.coeff (N + 1) * √((N + 1)! : ℝ)
    have hq : (p - Polynomial.C c * hermite (N + 1)).natDegree ≤ N := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
      · rw [← h, coeff_hermite_self, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one,
          sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),
          Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_hermite_le _).trans_lt h),
          mul_zero, sub_zero]
    obtain ⟨a, ha⟩ := ih hq
    refine ⟨fun i ↦ if i = N + 1 then c else a i, ?_⟩
    have hsum : ∑ i ∈ range (N + 1), Polynomial.C (if i = N + 1 then c else a i) * hermite i =
        ∑ i ∈ range (N + 1), Polynomial.C (a i) * hermite i :=
      sum_congr rfl fun i hi ↦ by rw [ite_eq_right (by simp only [mem_range] at hi; omega)]
    rw [sum_range_succ, hsum, ← ha]
    simp

/-- **The Christoffel bound**: `p(x)² ≤ E[p(g)²] ∑_{i ≤ N} h_i(x)²` for `deg p ≤ N`. -/
theorem sq_eval_le_integral_mul_sum_eval_hermite_sq {p : Polynomial ℝ} {N : ℕ}
    (hp : p.natDegree ≤ N) (x : ℝ) :
    p.eval x ^ 2 ≤
      (∫ z, p.eval z ^ 2 ∂gaussianReal 0 1) * ∑ i ∈ range (N + 1), (hermite i).eval x ^ 2 := by
  obtain ⟨a, rfl⟩ := exists_eq_sum_C_mul_hermite hp
  rw [integral_sum_hermite_sq, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

private theorem derivative_sum_C_mul_hermite (N : ℕ) (a : ℕ → ℝ) :
    Polynomial.derivative (∑ i ∈ range (N + 1), Polynomial.C (a i) * hermite i) =
      ∑ i ∈ range N, Polynomial.C (a (i + 1) * √((i : ℝ) + 1)) * hermite i := by
  rw [map_sum, sum_range_succ']
  simp only [Polynomial.derivative_C_mul, derivative_hermite, Nat.cast_zero, Real.sqrt_zero,
    map_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    Polynomial.C_mul, mul_assoc]

/-- **The Gaussian Markov inequality**: `E[p'(g)²] ≤ N E[p(g)²]` for `deg p ≤ N`. -/
theorem integral_eval_derivative_sq_le {p : Polynomial ℝ} {N : ℕ} (hp : p.natDegree ≤ N) :
    ∫ z, (Polynomial.derivative p).eval z ^ 2 ∂gaussianReal 0 1 ≤
      N * ∫ z, p.eval z ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨a, rfl⟩ := exists_eq_sum_C_mul_hermite hp
  rw [derivative_sum_C_mul_hermite, integral_sum_hermite_sq, integral_sum_hermite_sq,
    sum_range_succ', mul_add, mul_sum]
  have h : ∑ i ∈ range N, (a (i + 1) * √((i : ℝ) + 1)) ^ 2 ≤
      ∑ i ∈ range N, (N : ℝ) * a (i + 1) ^ 2 := sum_le_sum fun i hi ↦ by
    have hi' : (i : ℝ) + 1 ≤ N := by
      simp only [mem_range] at hi
      exact_mod_cast hi
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a (i + 1))]
  nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sq_nonneg (a 0))]

/-- **The Gaussian Markov inequality** for higher derivatives:
`E[p^{(r)}(g)²] ≤ N (N - 1) ⋯ (N - r + 1) E[p(g)²]` for `deg p ≤ N`. -/
theorem integral_eval_iterate_derivative_sq_le {p : Polynomial ℝ} {N : ℕ} (hp : p.natDegree ≤ N)
    (r : ℕ) :
    ∫ z, (Polynomial.derivative^[r] p).eval z ^ 2 ∂gaussianReal 0 1 ≤
      N.descFactorial r * ∫ z, p.eval z ^ 2 ∂gaussianReal 0 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdeg : (Polynomial.derivative^[r] p).natDegree ≤ N - r :=
      (Polynomial.natDegree_iterate_derivative p r).trans (by omega)
    rw [Function.iterate_succ_apply', Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]
    exact (integral_eval_derivative_sq_le hdeg).trans
      (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

end Gaussian

/-! ### Pointwise bounds on the box majorant -/

namespace AntiConcentration

open Gaussian

private theorem aeval_uniqueAlgEquiv (F : MvPolynomial (Fin 1) ℝ) :
    Polynomial.aeval (X 0) (uniqueAlgEquiv ℝ (Fin 1) F) = F := by
  conv_rhs => rw [← (uniqueAlgEquiv ℝ (Fin 1)).symm_apply_apply F]
  rfl

private theorem iterate_pderiv_aeval (p : Polynomial ℝ) (r : ℕ) :
    (pderiv 0)^[r] (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℝ) p) =
      Polynomial.aeval (X 0) (Polynomial.derivative^[r] p) := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.map_aeval,
      pderiv_X_self, smul_eq_mul, mul_one, ih]

private theorem eval_aeval (p : Polynomial ℝ) (x : ℝ) :
    eval (fun _ ↦ x) (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℝ) p) = p.eval x := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (fun _ : Fin 1 ↦ x)) (X 0) p
  rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  rfl

/-- `E[P_n^{(r)}(g)²] ≤ (2n)^r / K_n`. -/
theorem expect_iterate_pderiv_boxPoly_sq_le (n r : ℕ) :
    Gaussian.expect ((pderiv 0)^[r] (boxPoly n) ^ 2) ≤ (2 * n) ^ r / boxKernel n := by
  set p := uniqueAlgEquiv ℝ (Fin 1) (boxPoly n)
  have hp : p.natDegree ≤ 2 * n :=
    (natDegree_uniqueAlgEquiv_le _).trans (totalDegree_boxPoly_le n)
  have h := integral_eval_iterate_derivative_sq_le hp r
  rw [integral_eval_sq_eq_expect, integral_eval_sq_eq_expect, ← iterate_pderiv_aeval,
    aeval_uniqueAlgEquiv, expect_boxPoly_sq, mul_one_div] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (boxKernel_pos n).le)
  exact_mod_cast Nat.descFactorial_le_pow _ _

/-- `P_n^{(r)}(x)² ≤ 3 (2n)^r e^{x²/2}`. -/
theorem sq_eval_iterate_pderiv_boxPoly_le (n r : ℕ) (x : ℝ) :
    eval (fun _ ↦ x) ((pderiv 0)^[r] (boxPoly n)) ^ 2 ≤ 3 * (2 * n) ^ r * Real.exp (x ^ 2 / 2) := by
  set p := uniqueAlgEquiv ℝ (Fin 1) (boxPoly n)
  have hp : p.natDegree ≤ 2 * n :=
    (natDegree_uniqueAlgEquiv_le _).trans (totalDegree_boxPoly_le n)
  have hq : (Polynomial.derivative^[r] p).natDegree ≤ 2 * n :=
    (Polynomial.natDegree_iterate_derivative p r).trans (by omega)
  have h1 := sq_eval_le_integral_mul_sum_eval_hermite_sq hq x
  have h2 := sum_eval_hermite_sq_le n x
  have h3 := expect_iterate_pderiv_boxPoly_sq_le n r
  rw [← aeval_uniqueAlgEquiv (boxPoly n), iterate_pderiv_aeval,
    ← integral_eval_sq_eq_expect] at h3
  rw [← aeval_uniqueAlgEquiv (boxPoly n), iterate_pderiv_aeval, eval_aeval]
  have hK : √((n : ℝ) + 1) ≤ boxKernel n := by
    rw [← Real.sqrt_sq (boxKernel_pos n).le]
    exact Real.sqrt_le_sqrt (le_boxKernel_sq n)
  have hK0 := boxKernel_pos n
  have hE := Real.exp_pos (x ^ 2 / 2)
  refine h1.trans ((mul_le_mul h3 h2 (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
  have h0 : (0 : ℝ) ≤ (2 * n) ^ r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 3 * (2 * n) ^ r *
    Real.exp (x ^ 2 / 2))]

private theorem eval_pderiv_boxMajorant (δ : ℝ) (v : Fin 1 → ℝ) :
    eval v (pderiv 0 (boxMajorant δ)) =
      9 / 2 * (eval v (boxPoly (boxIndex δ)) * eval v (pderiv 0 (boxPoly (boxIndex δ)))) := by
  rw [boxMajorant, pderiv_C_mul, sq, Derivation.leibniz]
  simp only [smul_eq_mul, map_mul, map_add, eval_C]
  ring

private theorem eval_pderiv_pderiv_boxMajorant (δ : ℝ) (v : Fin 1 → ℝ) :
    eval v (pderiv 0 (pderiv 0 (boxMajorant δ))) =
      9 / 2 * (eval v (pderiv 0 (boxPoly (boxIndex δ))) ^ 2 +
        eval v (boxPoly (boxIndex δ)) * eval v (pderiv 0 (pderiv 0 (boxPoly (boxIndex δ))))) := by
  simp only [boxMajorant, sq, Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_C,
    pderiv_C, mul_zero, add_zero]
  ring

/-- **The envelope of the box majorant**: `|q_δ^{(r)}(x)| ≤ (27/4) δ^{-r} e^{x²/2}` for `r ≤ 2` and
`δ > 0`. -/
theorem abs_eval_iterate_pderiv_boxMajorant_le {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : r ≤ 2)
    (x : ℝ) :
    |eval (fun _ ↦ x) ((pderiv 0)^[r] (boxMajorant δ))| ≤
      27 / 4 / δ ^ r * Real.exp (x ^ 2 / 2) := by
  set n := boxIndex δ
  set P := boxPoly n
  set E := Real.exp (x ^ 2 / 2)
  have hE : 0 < E := Real.exp_pos _
  have hn : 2 * (n : ℝ) ≤ 1 / (4 * δ ^ 2) := by
    have h := four_mul_boxIndex_le hδ
    have : 1 / (2 * δ ^ 2) = 2 * (1 / (4 * δ ^ 2)) := by field_simp; norm_num
    linarith
  have hn0 : (0 : ℝ) ≤ 2 * n := by positivity
  have h0 := sq_eval_iterate_pderiv_boxPoly_le n 0 x
  have h1 := sq_eval_iterate_pderiv_boxPoly_le n 1 x
  have h2 := sq_eval_iterate_pderiv_boxPoly_le n 2 x
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply', pow_zero, pow_one,
    mul_one] at h0 h1 h2
  set a := eval (fun _ ↦ x) P
  set b := eval (fun _ ↦ x) (pderiv 0 P)
  set c := eval (fun _ ↦ x) (pderiv 0 (pderiv 0 P))
  have h2n : 2 * (n : ℝ) * E ≤ E / (4 * δ ^ 2) := by
    rw [div_eq_mul_one_div, mul_comm E]
    exact mul_le_mul_of_nonneg_right hn hE.le
  interval_cases r
  · rw [Function.iterate_zero_apply, boxMajorant, map_mul, eval_C, map_pow, pow_zero, div_one,
      abs_of_nonneg (by positivity)]
    nlinarith
  · rw [Function.iterate_one, eval_pderiv_boxMajorant, pow_one]
    have hab : |a * b| ≤ 3 * E / (2 * δ) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have e : (3 * E / (2 * δ)) ^ 2 = 9 * E * (E / (4 * δ ^ 2)) := by field_simp; ring
      rw [e, mul_pow]
      nlinarith [mul_le_mul h0 h1 (sq_nonneg _) (by positivity)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 2)]
    calc 9 / 2 * |a * b| ≤ 9 / 2 * (3 * E / (2 * δ)) := by gcongr
      _ = 27 / 4 / δ * E := by field_simp; ring
  · rw [Function.iterate_succ_apply', Function.iterate_one, eval_pderiv_pderiv_boxMajorant]
    have hac : |a * c| ≤ 3 * E / (4 * δ ^ 2) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have e : (3 * E / (4 * δ ^ 2)) ^ 2 = 9 * (E / (4 * δ ^ 2)) ^ 2 := by ring
      rw [e, mul_pow]
      have hm := mul_le_mul h0 h2 (sq_nonneg _) (by positivity)
      have hsq : (2 * (n : ℝ) * E) ^ 2 ≤ (E / (4 * δ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2n 2
      nlinarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 2)]
    calc 9 / 2 * |b ^ 2 + a * c| ≤ 9 / 2 * (3 * (E / (4 * δ ^ 2)) + 3 * E / (4 * δ ^ 2)) := by
          gcongr
          refine (abs_add_le _ _).trans (add_le_add ?_ hac)
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith
      _ = 27 / 4 / δ ^ 2 * E := by field_simp; ring

end AntiConcentration

end SoS

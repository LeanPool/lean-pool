/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinChaos
public import LeanPool.StochasticAnalysisToolkit.GaussianSteinLipschitz
public import LeanPool.StochasticAnalysisToolkit.IntegralProbabilityMetric

/-!
# Normal approximation by the discrete Malliavin–Stein method

Let `X = (X_a)_{a ∈ ι}` be independent random variables with finitely many values (the setting
of `LeanPool.StochasticAnalysisToolkit.DiscreteMalliavin`), `F` a centred functional of `X` and
`G = -L⁻¹ F`, so that `∑ a, D_a G = F`. Write `F⁽ᵃ⁾` for `F` with `X_a` replaced by an
independent copy and `E'_a` for the average over that copy, i.e.
`E'_a (F - F⁽ᵃ⁾)² (x) = ∑ y, p a y (F x - F (x with x_a := y))²`.

## Main results

* `ProbabilityTheory.DiscreteMalliavin.abs_expect_deriv_sub_mul_le`: the abstract
  Malliavin–Stein inequality. If `f` is differentiable, `|f'| ≤ A` and `f'` is `B`-Lipschitz,
  then
  `|E[f'(F) - F f(F)]| ≤ A E|1 - ∑ a, D_a F D_a G| + (B / 2) ∑ a, E[|D_a G| E'_a (F - F⁽ᵃ⁾)²]`.
* `ProbabilityTheory.DiscreteMalliavin.abs_expect_sub_integral_gaussianReal_le`: for every
  `1`-Lipschitz `h`,
  `|E[h(F)] - E[h(Z)]| ≤ (1 + √(2/π)) E|1 - ∑ a, D_a F D_a G| + ∑ a, E[|D_a G| E'_a (F - F⁽ᵃ⁾)²]`
  with `Z ∼ N(0, 1)`.
* `ProbabilityTheory.DiscreteMalliavin.wasserstein_gaussianReal_le`: the same bound for the
  `1`-Wasserstein distance `ipm {h | LipschitzWith 1 h} (law p F) (gaussianReal 0 1)`.
* `ProbabilityTheory.DiscreteMalliavin.abs_expect_sum_sub_integral_gaussianReal_le`: for a sum
  `F = ∑ a, X_a` of independent centred variables (where `G = F`),
  `|E[h(F)] - E[h(Z)]| ≤ (1 + √(2/π)) E|1 - ∑ a, X_a²| + ∑ a, E[|X_a| E'_a (X_a - X'_a)²]`.

The first two results hold more generally for any `G` with `∑ a, D_a G = F`
(`abs_expect_deriv_sub_mul_le_of_sum_grad_eq`,
`abs_expect_sub_integral_gaussianReal_le_of_sum_grad_eq`); `G = -L⁻¹ F` is the canonical choice
(`sum_grad_neg_pseudoInv`).

This finite-product version of Decreusefond and Halconruy's Theorem 5.9 uses all
`1`-Lipschitz test functions and the coefficient `1 + √(2/π)` on the gradient discrepancy.
The abstract inequality isolates the resampling and Taylor argument for arbitrary bounds
on the derivative and its Lipschitz constant.

The proof follows Stein's method. The identity `E[F f(F)] = ∑ a, E[D_a G · D_a f(F)]` uses that
`D_a` is a self-adjoint idempotent. A second order Taylor expansion of `f` around `F` gives
`D_a f(F) = f'(F) D_a F - E'_a R` with `|R| ≤ (B / 2) (F - F⁽ᵃ⁾)²`. The Wasserstein bound then
applies this to the solution `ProbabilityTheory.steinSolution` of the Gaussian Stein equation,
whose derivative is bounded by `1 + √(2/π)` and is `2`-Lipschitz
(`LeanPool.StochasticAnalysisToolkit.GaussianSteinLipschitz`).

No normalisation `E[F²] = 1` is assumed: since `E[∑ a, D_a F D_a G] = Var F`
(`ProbabilityTheory.DiscreteMalliavin.covariance_eq`), the first term of the bound is small only
when `Var F` is close to `1`.

## References

* L. Decreusefond and H. Halconruy, *Malliavin and Dirichlet structures for independent random
  variables*, Stochastic Process. Appl. 129 (2019) 2611–2653, doi:10.1016/j.spa.2018.07.019.
* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer (2011), doi:10.1007/978-3-642-15007-4.
* N. Ross, *Fundamentals of Stein's method*, Probab. Surv. 8 (2011) 210–293,
  doi:10.1214/11-PS182.
-/

@[expose] public section

open Finset MeasureTheory
open scoped NNReal

/-- **Second order Taylor bound**: if `f'` is the derivative of `f` and is `B`-Lipschitz, then
`|f y - f x - f' x (y - x)| ≤ (B / 2) (y - x)²`. -/
theorem abs_sub_sub_mul_le_of_lipschitzWith {f f' : ℝ → ℝ} {B : ℝ≥0}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hB : LipschitzWith B f') (x y : ℝ) :
    |f y - f x - f' x * (y - x)| ≤ B / 2 * (y - x) ^ 2 := by
  have key : ∀ {g g' : ℝ → ℝ}, (∀ x, HasDerivAt g (g' x) x) → LipschitzWith B g' →
      ∀ x y : ℝ, x ≤ y → |g y - g x - g' x * (y - x)| ≤ B / 2 * (y - x) ^ 2 := by
    intro g g' hg hgB x y hxy
    have hr : ∀ t, HasDerivAt (fun t => g t - g x - g' x * (t - x)) (g' t - g' x) t := by
      intro t
      convert ((hg t).sub_const (g x)).sub (((hasDerivAt_id' t).sub_const x).const_mul (g' x))
        using 1
      ring
    have hb : ∀ t, HasDerivAt (fun t => (B : ℝ) / 2 * (t - x) ^ 2) (B * (t - x)) t := by
      intro t
      convert (((hasDerivAt_id' t).sub_const x).pow 2).const_mul ((B : ℝ) / 2) using 1
      ring
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun t => g t - g x - g' x * (t - x)) (a := x) (b := y)
      (continuous_iff_continuousAt.2 fun t => (hr t).continuousAt).continuousOn
      (fun t _ => (hr t).hasDerivWithinAt) (by simp) hb
      (fun t ht => by
        have h1 := hgB.dist_le_mul t x
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)] at h1
        rwa [Real.norm_eq_abs])
      (Set.right_mem_Icc.2 hxy)
    simpa only [Real.norm_eq_abs] using this
  rcases le_total x y with hxy | hxy
  · exact key hf hB x y hxy
  · have hg : ∀ t, HasDerivAt (fun t => f (-t)) (-f' (-t)) t := fun t => by
      have := (hf (-t)).comp t (hasDerivAt_neg t)
      simp only [mul_neg, mul_one] at this
      exact this
    have hgB : LipschitzWith B fun t => -f' (-t) := LipschitzWith.of_dist_le_mul fun s t => by
      rw [dist_neg_neg, ← dist_neg_neg s t]
      exact hB.dist_le_mul _ _
    have := key hg hgB (-x) (-y) (neg_le_neg hxy)
    simp only [neg_neg] at this
    convert this using 2 <;> ring

namespace ProbabilityTheory.DiscreteMalliavin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
variable {p : ∀ i, Ω i → ℝ}

theorem abs_expect_le (hp : IsProbWeights p) (H : (∀ i, Ω i) → ℝ) :
    |expect p H| ≤ expect p fun x => |H x| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [abs_mul, abs_of_nonneg (weight_nonneg hp x)]

theorem expect_mono (hp : IsProbWeights p) {H H' : (∀ i, Ω i) → ℝ} (h : ∀ x, H x ≤ H' x) :
    expect p H ≤ expect p H' :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_nonneg hp x)

/-- For a centred `F`, the gradients of `G = -L⁻¹ F` sum to `F`. -/
theorem sum_grad_neg_pseudoInv (hp : IsProbWeights p) {F : (∀ i, Ω i) → ℝ}
    (hF : expect p F = 0) : ∑ a, grad p a (-pseudoInv p F) = F := by
  have h := numberOp_pseudoInv hp F
  rw [hF, numberOp_apply] at h
  simp only [map_neg, sum_neg_distrib, h]
  ext
  simp

/-- If `∑ a, D_a G = F`, then `E[F f(F)] = ∑ a, E[D_a G · D_a f(F)]`. -/
theorem expect_mul_comp_eq_sum_of_sum_grad_eq (hp : IsProbWeights p)
    {F G : (∀ i, Ω i) → ℝ} (hG : ∑ a, grad p a G = F) (f : ℝ → ℝ) :
    expect p (fun x => F x * f (F x)) =
      ∑ a, expect p (grad p a G * grad p a (fun x => f (F x))) := by
  have hstep (a : ι) : expect p (grad p a G * grad p a (fun x => f (F x))) =
      expect p (grad p a G * fun x => f (F x)) := by
    rw [expect_mul_grad, grad_idem hp]
  simp only [hstep, ← expect_sum, ← sum_mul, hG]
  rfl

theorem expect_const_mul (c : ℝ) (H : (∀ i, Ω i) → ℝ) :
    expect p (fun x => c * H x) = c * expect p H :=
  expect_smul c H

/-- The expected absolute difference between the gradient product sum and one. -/
noncomputable def gradientDiscrepancy (p : ∀ i, Ω i → ℝ) (F G : (∀ i, Ω i) → ℝ) : ℝ :=
  expect p (fun x => |1 - ∑ a, grad p a F x * grad p a G x|)

/-- The squared coordinate resampling differences weighted by the gradient of `G`. -/
noncomputable def resamplingError (p : ∀ i, Ω i → ℝ) (F G : (∀ i, Ω i) → ℝ) : ℝ :=
  ∑ a, expect p (fun x => |grad p a G x| *
    ∑ y, p a y * (F x - F (Function.update x a y)) ^ 2)

/-- **Abstract discrete Malliavin–Stein inequality**, for any `G` with `∑ a, D_a G = F`. If `f`
is differentiable with `|f'| ≤ A` and `f'` `B`-Lipschitz, then
`|E[f'(F) - F f(F)]| ≤ A E|1 - ∑ a, D_a F D_a G| + (B / 2) ∑ a, E[|D_a G| E'_a (F - F⁽ᵃ⁾)²]`,
where `E'_a (F - F⁽ᵃ⁾)² (x) = ∑ y, p a y (F x - F (x with x_a := y))²`. -/
theorem abs_expect_deriv_sub_mul_le_of_sum_grad_eq (hp : IsProbWeights p)
    {F G : (∀ i, Ω i) → ℝ} (hG : ∑ a, grad p a G = F) {f f' : ℝ → ℝ} {A : ℝ} {B : ℝ≥0}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hA : ∀ x, |f' x| ≤ A) (hB : LipschitzWith B f') :
    |expect p (fun x => f' (F x) - F x * f (F x))| ≤
      A * gradientDiscrepancy p F G + B / 2 * resamplingError p F G := by
  -- the Taylor remainder: `|f'(F) D_a F - D_a f(F)| ≤ (B / 2) E'_a (F - F⁽ᵃ⁾)²`
  have hrem (a : ι) (x : ∀ i, Ω i) :
      |f' (F x) * grad p a F x - grad p a (fun x => f (F x)) x| ≤
        B / 2 * ∑ y, p a y * (F x - F (Function.update x a y)) ^ 2 := by
    rw [grad_apply_eq_sum hp, grad_apply_eq_sum hp, mul_sum, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    have ht := abs_sub_sub_mul_le_of_lipschitzWith hf hB (F x) (F (Function.update x a y))
    rw [show f' (F x) * (p a y * (F x - F (Function.update x a y))) -
        p a y * (f (F x) - f (F (Function.update x a y))) =
        p a y * (f (F (Function.update x a y)) - f (F x) -
          f' (F x) * (F (Function.update x a y) - F x)) by ring,
      abs_mul, abs_of_nonneg (hp.nonneg a y)]
    calc p a y * |f (F (Function.update x a y)) - f (F x) -
          f' (F x) * (F (Function.update x a y) - F x)|
        ≤ p a y * (B / 2 * (F (Function.update x a y) - F x) ^ 2) :=
          mul_le_mul_of_nonneg_left ht (hp.nonneg a y)
      _ = B / 2 * (p a y * (F x - F (Function.update x a y)) ^ 2) := by ring
  -- the decomposition
  have hdecomp : expect p (fun x => f' (F x) - F x * f (F x)) =
      expect p (fun x => f' (F x) * (1 - ∑ a, grad p a F x * grad p a G x)) +
        ∑ a, expect p (fun x => grad p a G x *
          (f' (F x) * grad p a F x - grad p a (fun x => f (F x)) x)) := by
    have h1 := expect_mul_comp_eq_sum_of_sum_grad_eq hp hG f
    simp only [expect, Pi.mul_apply] at h1 ⊢
    simp only [mul_sub, mul_one, sum_sub_distrib, mul_sum]
    have hswap : ∑ x, ∑ a, weight p x * (f' (F x) * (grad p a F x * grad p a G x)) =
        ∑ a, ∑ x, weight p x * (grad p a G x * (f' (F x) * grad p a F x)) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    linarith
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
  · refine (abs_expect_le hp _).trans ?_
    rw [gradientDiscrepancy, ← expect_const_mul]
    refine expect_mono hp fun x => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)
  · rw [resamplingError, mul_sum]
    refine sum_le_sum fun a _ => (abs_expect_le hp _).trans ?_
    rw [← expect_const_mul]
    refine expect_mono hp fun x => ?_
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hrem a x) (abs_nonneg _)

/-- **Abstract discrete Malliavin–Stein inequality.** Let `F` be centred, `G = -L⁻¹ F`, and let
`f` be differentiable with `|f'| ≤ A` and `f'` `B`-Lipschitz. Then
`|E[f'(F) - F f(F)]| ≤ A E|1 - ∑ a, D_a F D_a G| + (B / 2) ∑ a, E[|D_a G| E'_a (F - F⁽ᵃ⁾)²]`,
where `E'_a (F - F⁽ᵃ⁾)² (x) = ∑ y, p a y (F x - F (x with x_a := y))²`. -/
theorem abs_expect_deriv_sub_mul_le (hp : IsProbWeights p) {F : (∀ i, Ω i) → ℝ}
    (hF : expect p F = 0) {f f' : ℝ → ℝ} {A : ℝ} {B : ℝ≥0} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hA : ∀ x, |f' x| ≤ A) (hB : LipschitzWith B f') :
    |expect p (fun x => f' (F x) - F x * f (F x))| ≤
      A * gradientDiscrepancy p F (-pseudoInv p F) + B / 2 * resamplingError p F (-pseudoInv p F) :=
  abs_expect_deriv_sub_mul_le_of_sum_grad_eq hp (sum_grad_neg_pseudoInv hp hF) hf hA hB

/-- **Discrete Malliavin–Stein bound for Lipschitz test functions**, for any `G` with
`∑ a, D_a G = F`: for every `1`-Lipschitz `h` and `Z ∼ N(0, 1)`,
`|E[h(F)] - E[h(Z)]| ≤ (1 + √(2/π)) E|1 - ∑ a, D_a F D_a G| + ∑ a, E[|D_a G| E'_a (F - F⁽ᵃ⁾)²]`.
-/
theorem abs_expect_sub_integral_gaussianReal_le_of_sum_grad_eq (hp : IsProbWeights p)
    {F G : (∀ i, Ω i) → ℝ} (hG : ∑ a, grad p a G = F) {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |expect p (fun x => h (F x)) - ∫ z, h z ∂gaussianReal 0 1| ≤
      (1 + √(2 / Real.pi)) * gradientDiscrepancy p F G + resamplingError p F G := by
  have key := abs_expect_deriv_sub_mul_le_of_sum_grad_eq hp hG (f := steinSolution h)
    (f' := deriv (steinSolution h)) (A := 1 + √(2 / Real.pi)) (B := 2 * 1)
    (fun x => (hasDerivAt_steinSolution hh x).differentiableAt.hasDerivAt)
    (fun x => ((by simpa using abs_deriv_steinSolution_le_sqrt_two_div_pi hh x :
      |deriv (steinSolution h) x| ≤ √(2 / Real.pi))).trans (le_add_of_nonneg_left zero_le_one))
    (lipschitzWith_deriv_steinSolution hh)
  have hE : expect p (fun x => deriv (steinSolution h) (F x) - F x * steinSolution h (F x)) =
      expect p (fun x => h (F x)) - ∫ z, h z ∂gaussianReal 0 1 := by
    simp only [deriv_steinSolution hh, add_sub_cancel_left]
    simp only [expect, mul_sub, sum_sub_distrib, ← sum_mul, sum_weight hp, one_mul]
  rw [hE] at key
  convert key using 2
  push_cast
  ring

/-- **Discrete Malliavin–Stein bound for Lipschitz test functions.** Let `F` be centred and
`G = -L⁻¹ F`. For every `1`-Lipschitz `h` and `Z ∼ N(0, 1)`,
`|E[h(F)] - E[h(Z)]| ≤ (1 + √(2/π)) E|1 - ∑ a, D_a F D_a G| + ∑ a, E[|D_a G| E'_a (F - F⁽ᵃ⁾)²]`.
-/
theorem abs_expect_sub_integral_gaussianReal_le (hp : IsProbWeights p) {F : (∀ i, Ω i) → ℝ}
    (hF : expect p F = 0) {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |expect p (fun x => h (F x)) - ∫ z, h z ∂gaussianReal 0 1| ≤
      (1 + √(2 / Real.pi)) * gradientDiscrepancy p F (-pseudoInv p F) +
        resamplingError p F (-pseudoInv p F) :=
  abs_expect_sub_integral_gaussianReal_le_of_sum_grad_eq hp (sum_grad_neg_pseudoInv hp hF) hh

variable (p) in
/-- The law of a functional `F` of the product law: `∑ x, weight p x • δ_{F x}`. -/
noncomputable def law (F : (∀ i, Ω i) → ℝ) : Measure ℝ :=
  ∑ x, ENNReal.ofReal (weight p x) • Measure.dirac (F x)

theorem integral_law (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) (h : ℝ → ℝ) :
    ∫ z, h z ∂law p F = expect p (fun x => h (F x)) := by
  rw [law, integral_finsetSum_measure fun x _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weight_nonneg hp x),
    smul_eq_mul]

theorem isProbabilityMeasure_law (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    IsProbabilityMeasure (law p F) := by
  constructor
  simp only [law, _root_.sum_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => weight_nonneg hp x, sum_weight hp,
    ENNReal.ofReal_one]

/-- **Discrete Malliavin–Stein bound in Wasserstein distance.** For a centred `F` with
`G = -L⁻¹ F`, the `1`-Wasserstein distance (as the integral probability metric of the
`1`-Lipschitz functions) between the law of `F` and `N(0, 1)` satisfies
`d_W(F, N(0, 1)) ≤ (1 + √(2/π)) E|1 - ∑ a, D_a F D_a G| + ∑ a, E[|D_a G| E'_a (F - F⁽ᵃ⁾)²]`.
-/
theorem wasserstein_gaussianReal_le (hp : IsProbWeights p) {F : (∀ i, Ω i) → ℝ}
    (hF : expect p F = 0) :
    ipm {h : ℝ → ℝ | LipschitzWith 1 h} (law p F) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((1 + √(2 / Real.pi)) * gradientDiscrepancy p F (-pseudoInv p F) +
        resamplingError p F (-pseudoInv p F)) :=
  iSup₂_le fun h hh => ENNReal.ofReal_le_ofReal <| by
    rw [integral_law hp]
    exact abs_expect_sub_integral_gaussianReal_le hp hF hh

/-! ### Sums of independent random variables -/

omit [∀ i, Fintype (Ω i)] in
theorem sum_sub_sum_update (X : ∀ a, Ω a → ℝ) (x : ∀ i, Ω i) (a : ι) (y : Ω a) :
    ∑ b, X b (x b) - ∑ b, X b (Function.update x a y b) = X a (x a) - X a y := by
  rw [← sum_sub_distrib, sum_eq_single a (fun b _ hb => by rw [Function.update_of_ne hb, sub_self])
    (fun h => absurd (mem_univ a) h), Function.update_self]

/-- The gradient of a sum `F x = ∑ a, X a (x a)` of centred coordinates is `D_a F = X_a`. -/
theorem grad_sum_apply (hp : IsProbWeights p) {X : ∀ a, Ω a → ℝ}
    (hX : ∀ a, ∑ y, p a y * X a y = 0) (a : ι) (x : ∀ i, Ω i) :
    grad p a (fun x => ∑ b, X b (x b)) x = X a (x a) := by
  rw [grad_apply_eq_sum hp]
  simp only [sum_sub_sum_update, mul_sub, sum_sub_distrib, ← sum_mul, hp.sum_eq_one a, one_mul,
    hX a, sub_zero]

/-- **Normal approximation of a sum of independent random variables.** Let `F = ∑ a, X_a`
with `X_a = X a (x a)` independent and centred. For every `1`-Lipschitz `h` and
`Z ∼ N(0, 1)`,
`|E[h(F)] - E[h(Z)]| ≤ (1 + √(2/π)) E|1 - ∑ a, X_a²| + ∑ a, E[|X_a| E'_a (X_a - X'_a)²]`,
where `X'_a` is an independent copy of `X_a`. With `X_a = Y_a / √n` for i.i.d. `Y_a` of
variance `1`, both terms are `O(1 / √n)`. -/
theorem abs_expect_sum_sub_integral_gaussianReal_le (hp : IsProbWeights p)
    {X : ∀ a, Ω a → ℝ} (hX : ∀ a, ∑ y, p a y * X a y = 0) {h : ℝ → ℝ}
    (hh : LipschitzWith 1 h) :
    |expect p (fun x => h (∑ a, X a (x a))) - ∫ z, h z ∂gaussianReal 0 1| ≤
      (1 + √(2 / Real.pi)) * expect p (fun x => |1 - ∑ a, X a (x a) ^ 2|) +
        ∑ a, expect p (fun x => |X a (x a)| * ∑ y, p a y * (X a (x a) - X a y) ^ 2) := by
  have hgrad := grad_sum_apply hp hX
  have hG : ∑ a, grad p a (fun x => ∑ b, X b (x b)) = fun x => ∑ b, X b (x b) := by
    ext x
    simp only [Finset.sum_apply, hgrad]
  have key := abs_expect_sub_integral_gaussianReal_le_of_sum_grad_eq hp hG hh
  simp only [gradientDiscrepancy, resamplingError, hgrad, ← sq] at key
  simpa only [sum_sub_sum_update] using key

end ProbabilityTheory.DiscreteMalliavin

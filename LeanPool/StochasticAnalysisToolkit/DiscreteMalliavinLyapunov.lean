/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinStein

/-!
# Lyapunov's Wasserstein bound for sums of independent variables

On a finite product of finite probability spaces, let `S = ∑ a, X_a(x_a)` be a sum of independent
centred variables with `∑ a, E[X_a²] = 1`. Then, for every `1`-Lipschitz test function `h`,
`|E[h(S)] - E[h(N)]| ≤ 3 ∑ a, E|X_a|³`, with `N` standard Gaussian.

## Main results

* `ProbabilityTheory.DiscreteMalliavin.abs_expect_deriv_sub_mul_sum_le`: the Stein-method step.
  If `f'` is `B`-Lipschitz, `|E[f'(S) - S f(S)]| ≤ (3B/2) ∑ a, E|X_a|³`, by the leave-one-out
  Taylor expansion of `f(S)` around `W_a = S - X_a`.
* `ProbabilityTheory.DiscreteMalliavin.abs_expect_sum_sub_integral_gaussianReal_le_three`: the
  bound in Wasserstein form, from the Stein solution of a `1`-Lipschitz test function, whose
  derivative is `2`-Lipschitz.
* `ProbabilityTheory.DiscreteMalliavin.sum_mul_sq_mul_sum_mul_abs_le`:
  `E[X²] E[|X|] ≤ E[|X|³]` for a finite probability vector (Chebyshev's sum inequality).

## References

* N. Ross, *Fundamentals of Stein's method*, Probab. Surveys 8 (2011) 210–293,
  doi:10.1214/11-PS182, §3.1: the third-moment variant of Theorem 3.2 that the remark after it
  mentions, by the leave-one-out argument of Lemmas 3.3–3.4.
-/

@[expose] public section

open Finset hiding expect
open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.DiscreteMalliavin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {p : ∀ i, Ω i → ℝ}

/-- Independence in the finite product: if `ψ` does not depend on the `a`-th coordinate, then
`E[φ(X_a) ψ] = E[φ(X_a)] E[ψ]`. -/
theorem expect_mul_of_update_eq (hp : IsProbWeights p) (a : ι) (φ : Ω a → ℝ)
    {ψ : (∀ i, Ω i) → ℝ} (hψ : ∀ x y, ψ (Function.update x a y) = ψ x) :
    expect p (fun x => φ (x a) * ψ x) = (∑ y, p a y * φ y) * expect p ψ := by
  rw [← expect_condOut hp {a}, ← expect_const_mul]
  congr 1
  funext x
  simp only [condOut_singleton hp, Function.update_self, hψ, ← mul_assoc, ← sum_mul]

/-- The expectation of a function of the `a`-th coordinate alone. -/
theorem expect_comp_apply (hp : IsProbWeights p) (a : ι) (φ : Ω a → ℝ) :
    expect p (fun x => φ (x a)) = ∑ y, p a y * φ y := by
  simpa [expect_const hp] using expect_mul_of_update_eq hp a φ (ψ := fun _ => 1) fun _ _ => rfl

/-- `E[X²] E[|X|] ≤ E[|X|³]` for a probability vector (Chebyshev's sum inequality). -/
theorem sum_mul_sq_mul_sum_mul_abs_le {κ : Type*} [Fintype κ] {q : κ → ℝ}
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (X : κ → ℝ) :
    (∑ y, q y * X y ^ 2) * ∑ y, q y * |X y| ≤ ∑ y, q y * |X y| ^ 3 := by
  have hpos : 0 ≤ ∑ y, ∑ y', q y * q y' * ((|X y| ^ 2 - |X y'| ^ 2) * (|X y| - |X y'|)) :=
    sum_nonneg fun y _ => sum_nonneg fun y' _ => mul_nonneg (mul_nonneg (hq0 y) (hq0 y')) <| by
      nlinarith [abs_nonneg (X y), abs_nonneg (X y'), sq_nonneg (|X y| - |X y'|)]
  have hexp : ∑ y, ∑ y', q y * q y' * ((|X y| ^ 2 - |X y'| ^ 2) * (|X y| - |X y'|)) =
      2 * (∑ y, q y * |X y| ^ 3) - 2 * ((∑ y, q y * X y ^ 2) * ∑ y, q y * |X y|) := by
    have h (y y' : κ) : q y * q y' * ((|X y| ^ 2 - |X y'| ^ 2) * (|X y| - |X y'|)) =
        q y' * (q y * |X y| ^ 3) + q y * (q y' * |X y'| ^ 3) -
          (q y * X y ^ 2) * (q y' * |X y'|) - (q y' * X y' ^ 2) * (q y * |X y|) := by
      rw [← sq_abs (X y), ← sq_abs (X y')]
      ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hq1]
    ring
  linarith

variable {f f' : ℝ → ℝ} {B : ℝ≥0}

/-- **Lyapunov's bound for sums of independent variables**, abstract form. Let
`S = ∑ a, X_a(x_a)` with `E[X_a] = 0` and `∑ a, E[X_a²] = 1`, and let `f'` be `B`-Lipschitz.
Then `|E[f'(S) - S f(S)]| ≤ (3B/2) ∑ a, E|X_a|³`. -/
theorem abs_expect_deriv_sub_mul_sum_le (hp : IsProbWeights p) {X : ∀ a, Ω a → ℝ}
    (hX : ∀ a, ∑ y, p a y * X a y = 0) (hσ : ∑ a, ∑ y, p a y * X a y ^ 2 = 1)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hB : LipschitzWith B f') :
    |expect p (fun x => f' (∑ a, X a (x a)) - (∑ a, X a (x a)) * f (∑ a, X a (x a)))| ≤
      3 * B / 2 * ∑ a, ∑ y, p a y * |X a y| ^ 3 := by
  set S : (∀ i, Ω i) → ℝ := fun x => ∑ a, X a (x a)
  set W : ι → (∀ i, Ω i) → ℝ := fun a x => S x - X a (x a)
  set σ2 : ι → ℝ := fun a => ∑ y, p a y * X a y ^ 2
  have hW (a : ι) (x : ∀ i, Ω i) (y : Ω a) : W a (Function.update x a y) = W a x := by
    have := sum_sub_sum_update X x a y
    simp only [W, S, Function.update_self]
    linarith
  -- the Taylor remainder `r_a = f(S) - f(W_a) - f'(W_a) X_a`
  set r : ι → (∀ i, Ω i) → ℝ := fun a x => f (S x) - f (W a x) - f' (W a x) * X a (x a)
  have hr (a : ι) (x : ∀ i, Ω i) : |r a x| ≤ B / 2 * X a (x a) ^ 2 := by
    have := abs_sub_sub_mul_le_of_lipschitzWith hf hB (W a x) (S x)
    simpa [r, W] using this
  -- `E[X_a f(S)] = σ_a² E[f'(W_a)] + E[X_a r_a]`
  have hterm (a : ι) : expect p (fun x => X a (x a) * f (S x)) =
      σ2 a * expect p (fun x => f' (W a x)) + expect p (fun x => X a (x a) * r a x) := by
    have h0 : expect p (fun x => X a (x a) * f (W a x)) = 0 := by
      rw [expect_mul_of_update_eq hp a (X a) fun x y => by rw [hW], hX, zero_mul]
    have h2 : expect p (fun x => X a (x a) ^ 2 * f' (W a x)) =
        σ2 a * expect p (fun x => f' (W a x)) :=
      expect_mul_of_update_eq hp a (fun t => X a t ^ 2) fun x y => by rw [hW]
    have hsplit : (fun x => X a (x a) * f (S x)) = (fun x => X a (x a) * f (W a x)) +
        (fun x => X a (x a) ^ 2 * f' (W a x)) + fun x => X a (x a) * r a x := by
      funext x
      simp only [Pi.add_apply, r]
      ring
    rw [hsplit, expect_add, expect_add, h0, h2, zero_add]
  have hSf : expect p (fun x => S x * f (S x)) =
      ∑ a, (σ2 a * expect p (fun x => f' (W a x)) + expect p (fun x => X a (x a) * r a x)) := by
    rw [← sum_congr rfl fun a _ => hterm a, ← expect_sum]
    congr 1
    funext x
    simp only [S, Finset.sum_apply, sum_mul]
  have hf'S : expect p (fun x => f' (S x)) = ∑ a, σ2 a * expect p (fun x => f' (S x)) := by
    rw [← sum_mul, hσ, one_mul]
  have hdiff : expect p (fun x => f' (S x) - S x * f (S x)) =
      ∑ a, σ2 a * expect p (fun x => f' (S x) - f' (W a x)) -
        ∑ a, expect p (fun x => X a (x a) * r a x) := by
    have h1 : expect p (fun x => f' (S x) - S x * f (S x)) =
        expect p (fun x => f' (S x)) - expect p (fun x => S x * f (S x)) :=
      expect_sub (fun x => f' (S x)) fun x => S x * f (S x)
    have h2 (a : ι) : expect p (fun x => f' (S x) - f' (W a x)) =
        expect p (fun x => f' (S x)) - expect p (fun x => f' (W a x)) :=
      expect_sub (fun x => f' (S x)) fun x => f' (W a x)
    rw [h1, hSf, sum_add_distrib]
    simp only [h2, mul_sub, sum_sub_distrib]
    rw [← hf'S]
    ring
  have hσ0 (a : ι) : 0 ≤ σ2 a := sum_nonneg fun y _ => mul_nonneg (hp.nonneg a y) (sq_nonneg _)
  -- the two error terms
  have hA (a : ι) : |σ2 a * expect p (fun x => f' (S x) - f' (W a x))| ≤
      B * ∑ y, p a y * |X a y| ^ 3 := by
    rw [abs_mul, abs_of_nonneg (hσ0 a)]
    have hle : |expect p (fun x => f' (S x) - f' (W a x))| ≤ B * ∑ y, p a y * |X a y| := by
      refine (abs_expect_le hp _).trans ?_
      have hm : expect p (fun x => (B : ℝ) * |X a (x a)|) = B * ∑ y, p a y * |X a y| := by
        rw [expect_const_mul, expect_comp_apply hp a fun t => |X a t|]
      rw [← hm]
      refine expect_mono hp fun x => ?_
      have := hB.dist_le_mul (S x) (W a x)
      simpa [Real.dist_eq, W] using this
    calc σ2 a * |expect p (fun x => f' (S x) - f' (W a x))|
        ≤ σ2 a * (B * ∑ y, p a y * |X a y|) := mul_le_mul_of_nonneg_left hle (hσ0 a)
      _ = B * (σ2 a * ∑ y, p a y * |X a y|) := by ring
      _ ≤ B * ∑ y, p a y * |X a y| ^ 3 := mul_le_mul_of_nonneg_left
          (sum_mul_sq_mul_sum_mul_abs_le (hp.nonneg a) (hp.sum_eq_one a) (X a)) B.2
  have hR (a : ι) : |expect p (fun x => X a (x a) * r a x)| ≤
      B / 2 * ∑ y, p a y * |X a y| ^ 3 := by
    refine (abs_expect_le hp _).trans ?_
    have hm : expect p (fun x => (B : ℝ) / 2 * |X a (x a)| ^ 3) =
        B / 2 * ∑ y, p a y * |X a y| ^ 3 := by
      rw [expect_const_mul, expect_comp_apply hp a fun t => |X a t| ^ 3]
    rw [← hm]
    refine expect_mono hp fun x => ?_
    rw [abs_mul]
    calc |X a (x a)| * |r a x| ≤ |X a (x a)| * (B / 2 * X a (x a) ^ 2) :=
          mul_le_mul_of_nonneg_left (hr a x) (abs_nonneg _)
      _ = B / 2 * |X a (x a)| ^ 3 := by rw [← sq_abs (X a (x a))]; ring
  rw [hdiff]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => hA a))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => hR a))).trans (le_of_eq ?_)
  rw [← mul_sum, ← mul_sum]
  ring

/-- **Lyapunov's bound for sums of independent variables**, against `1`-Lipschitz test
functions: if `E[X_a] = 0` and `∑ a, E[X_a²] = 1`, then
`|E[h(∑ a, X_a)] - E[h(Z)]| ≤ 3 ∑ a, E|X_a|³`. -/
theorem abs_expect_sum_sub_integral_gaussianReal_le_three (hp : IsProbWeights p)
    {X : ∀ a, Ω a → ℝ} (hX : ∀ a, ∑ y, p a y * X a y = 0)
    (hσ : ∑ a, ∑ y, p a y * X a y ^ 2 = 1) {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |expect p (fun x => h (∑ a, X a (x a))) - ∫ z, h z ∂gaussianReal 0 1| ≤
      3 * ∑ a, ∑ y, p a y * |X a y| ^ 3 := by
  have key := abs_expect_deriv_sub_mul_sum_le hp hX hσ (f := steinSolution h)
    (f' := deriv (steinSolution h)) (B := 2 * 1)
    (fun x => (hasDerivAt_steinSolution hh x).differentiableAt.hasDerivAt)
    (lipschitzWith_deriv_steinSolution hh)
  have hE : expect p (fun x => deriv (steinSolution h) (∑ a, X a (x a)) -
      (∑ a, X a (x a)) * steinSolution h (∑ a, X a (x a))) =
      expect p (fun x => h (∑ a, X a (x a))) - ∫ z, h z ∂gaussianReal 0 1 := by
    simp only [deriv_steinSolution hh, add_sub_cancel_left]
    simp only [expect, mul_sub, sum_sub_distrib, ← sum_mul, sum_weight hp, one_mul]
  rw [hE] at key
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end ProbabilityTheory.DiscreteMalliavin

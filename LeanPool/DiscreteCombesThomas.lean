/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A discrete Combes–Thomas estimate

Source: doi:10.1007/BF01646473
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.DiscreteCombesThomas.sum_sq_exp_mul_le`,
  `LeanPool.DiscreteCombesThomas.abs_le_of_combesThomas`,
  `LeanPool.DiscreteCombesThomas.combesThomasRate_admissible`
Tags: combes-thomas, exponential-decay, graph-laplacian, resolvent
MSC: 35J10, 05C50, 47B39
-/

@[expose] public section

/-!
## Mathematical overview

Let `V` be a finite set, `a : V → V → ℝ` symmetric nonnegative conductances with row sums at most
`Λ`, `k ≥ 0` a killing term (for instance the conductances to a Dirichlet boundary) and `m > 0` a
mass. If `u` solves

`m u(x) + k(x) u(x) + ∑_y a(x,y) (u(x) - u(y)) = f(x)`  for every `x`,

and `ψ` is `1`-Lipschitz along the conductances (`|ψ x - ψ y| ≤ 1` whenever `a x y ≠ 0`), then for
every `μ ≥ 0` with `Λ (cosh μ - 1) ≤ m / 2`,

`∑_x (e^{μ ψ x} u x)² ≤ (2/m)² ∑_x (e^{μ ψ x} f x)²`.

Taking `ψ` to vanish on the support of `f` gives decay in `ψ`. For `Λ > 0`, the largest
rate satisfying the sufficient condition `Λ (cosh μ - 1) ≤ m / 2` is
`μ = arcosh (1 + m / (2Λ))`, asymptotic to `√(m/Λ)` as `m/Λ` tends to zero from above.
For `Λ = 0` the sufficient condition holds for every `μ ≥ 0`.

The proof is the energy method behind the Combes–Thomas estimate: test the equation against
`e^{2μψ} u` and write `w = e^{μψ} u`. For each pair `x, y`, with `δ = μ (ψ x - ψ y)`,

`(u x - u y)(e^{2μψ x} u x - e^{2μψ y} u y) = cosh δ (w x - w y)² - (cosh δ - 1)(w x² + w y²)`,

and `cosh δ ≤ cosh μ` along the conductances.

* `sum_sq_exp_mul_le`: the weighted `ℓ²` estimate above.
* `abs_le_of_combesThomas`: the pointwise form, `|u x| ≤ (2/m) e^{-μ ψ x} ‖e^{μψ} f‖₂`.
* `combesThomasRate`, `combesThomasRate_admissible`: the rate `arcosh (1 + m/(2Λ))`.

## Relation to Mathlib, Tau Ceti and the pool

Mathlib and Tau Ceti have no Combes–Thomas or Agmon estimate. The pool's
`Superdiffusion` project proves an Agmon-type weighted estimate for divergence-form operators on
domains of `ℝ^d` (`DivergenceFormProcess.Decay.exponentialWeight_gradient_le`); the statements
here are for finite weighted graphs, with the explicit rate `arcosh (1 + m/(2Λ))`.

## References

* J.-M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle
  Schrödinger operators*, Comm. Math. Phys. 34 (1973) 251–270, doi:10.1007/BF01646473. The
  exponential-weight argument there is for Schrödinger operators on `ℝ^n`; the statements here
  are its discrete form on a finite weighted graph with a mass term.
-/

noncomputable section

open Finset Real

namespace LeanPool
namespace DiscreteCombesThomas

/-- `2 cosh (s - t) e^s e^t = e^{2s} + e^{2t}`. -/
theorem two_mul_cosh_sub_mul_exp_mul_exp (s t : ℝ) :
    2 * cosh (s - t) * exp s * exp t = exp s ^ 2 + exp t ^ 2 := by
  rw [cosh_eq, neg_sub, exp_sub, exp_sub]
  field_simp

/-- The pointwise identity behind the estimate: with `w = e^{μψ} u` and `δ = μ (ψ x - ψ y)`,
`(u x - u y)(e^{2μψ x} u x - e^{2μψ y} u y) = cosh δ (w x - w y)² - (cosh δ - 1)(w x² + w y²)`. -/
theorem sub_mul_sub_eq (p q u v : ℝ) :
    (u - v) * (exp p ^ 2 * u - exp q ^ 2 * v) =
      cosh (p - q) * (exp p * u - exp q * v) ^ 2 -
        (cosh (p - q) - 1) * ((exp p * u) ^ 2 + (exp q * v) ^ 2) := by
  have h := two_mul_cosh_sub_mul_exp_mul_exp p q
  linear_combination (u * v) * h

variable {V : Type*} [Fintype V]

/-- Swapping the two variables of a double sum, for symmetric `a`. -/
theorem sum_sum_symm {a : V → V → ℝ} (ha : ∀ x y, a x y = a y x) (F : V → V → ℝ) :
    ∑ x, ∑ y, a x y * F y x = ∑ x, ∑ y, a x y * F x y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [ha]

/-- **Weighted `ℓ²` (Combes–Thomas) estimate.** For a solution of
`m u + k u + ∑_y a(·,y)(u - u y) = f` with symmetric nonnegative conductances of row sums at most
`Λ`, `k ≥ 0`, `ψ` `1`-Lipschitz along the conductances and `Λ (cosh μ - 1) ≤ m/2`,
`∑ (e^{μψ} u)² ≤ (2/m)² ∑ (e^{μψ} f)²`. -/
theorem sum_sq_exp_mul_le {a : V → V → ℝ} (ha0 : ∀ x y, 0 ≤ a x y)
    (ha : ∀ x y, a x y = a y x) {Λ : ℝ} (hΛ : ∀ x, ∑ y, a x y ≤ Λ) {k : V → ℝ}
    (hk : ∀ x, 0 ≤ k x) {ψ : V → ℝ} (hψ : ∀ x y, a x y ≠ 0 → |ψ x - ψ y| ≤ 1)
    {m μ : ℝ} (hm : 0 < m) (hμ : 0 ≤ μ) (hμm : Λ * (cosh μ - 1) ≤ m / 2) {u f : V → ℝ}
    (hu : ∀ x, m * u x + k x * u x + ∑ y, a x y * (u x - u y) = f x) :
    ∑ x, (exp (μ * ψ x) * u x) ^ 2 ≤ (2 / m) ^ 2 * ∑ x, (exp (μ * ψ x) * f x) ^ 2 := by
  set s : V → ℝ := fun x => exp (μ * ψ x) with hs
  set w : V → ℝ := fun x => s x * u x with hw
  set W := ∑ x, w x ^ 2 with hW
  set F := ∑ x, (s x * f x) ^ 2 with hF
  have hc1 : 0 ≤ cosh μ - 1 := by linarith [one_le_cosh μ]
  -- The double sum `D = ∑_x ∑_y a x y s x² u x (u x - u y)`.
  set D := ∑ x, ∑ y, a x y * (s x ^ 2 * u x * (u x - u y)) with hD
  -- Testing the equation against `s² u`.
  have htest : ∑ x, w x * (s x * f x) = m * W + ∑ x, k x * w x ^ 2 + D := by
    have : ∀ x, w x * (s x * f x) =
        m * w x ^ 2 + k x * w x ^ 2 + ∑ y, a x y * (s x ^ 2 * u x * (u x - u y)) := by
      intro x
      rw [← hu x, hw]
      simp only
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun y _ => ?_
        ring
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Symmetrisation: `2 D = ∑_x ∑_y a x y (u x - u y)(s x² u x - s y² u y)`.
  have hsym : 2 * D = ∑ x, ∑ y, a x y * ((u x - u y) * (s x ^ 2 * u x - s y ^ 2 * u y)) := by
    have h2 : ∑ x, ∑ y, a x y * (s y ^ 2 * u y * (u y - u x)) = D :=
      sum_sum_symm ha (fun x y => s x ^ 2 * u x * (u x - u y))
    have : ∀ x y, a x y * ((u x - u y) * (s x ^ 2 * u x - s y ^ 2 * u y)) =
        a x y * (s x ^ 2 * u x * (u x - u y)) + a x y * (s y ^ 2 * u y * (u y - u x)) := by
      intro x y; ring
    simp_rw [this, Finset.sum_add_distrib]
    rw [h2]; ring
  -- Lower bound on each term.
  have hterm : ∀ x y, -(a x y * ((cosh μ - 1) * (w x ^ 2 + w y ^ 2))) ≤
      a x y * ((u x - u y) * (s x ^ 2 * u x - s y ^ 2 * u y)) := by
    intro x y
    by_cases hxy : a x y = 0
    · simp [hxy]
    have hδ : cosh (μ * ψ x - μ * ψ y) ≤ cosh μ := by
      rw [cosh_le_cosh, ← mul_sub, abs_mul, abs_of_nonneg hμ]
      simpa using mul_le_mul_of_nonneg_left (hψ x y hxy) hμ
    have hid := sub_mul_sub_eq (μ * ψ x) (μ * ψ y) (u x) (u y)
    have hpos : 0 ≤ cosh (μ * ψ x - μ * ψ y) * (w x - w y) ^ 2 :=
      mul_nonneg (cosh_pos _).le (sq_nonneg _)
    have hmono : (cosh (μ * ψ x - μ * ψ y) - 1) * (w x ^ 2 + w y ^ 2) ≤
        (cosh μ - 1) * (w x ^ 2 + w y ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : -((cosh μ - 1) * (w x ^ 2 + w y ^ 2)) ≤
        (u x - u y) * (s x ^ 2 * u x - s y ^ 2 * u y) := by
      simp only [hs, hw] at hid ⊢
      rw [hid]; linarith
    have := mul_le_mul_of_nonneg_left this (ha0 x y)
    linarith
  -- Summing: `2 D ≥ -2 (cosh μ - 1) Λ W`.
  have hlow : -(2 * ((cosh μ - 1) * Λ * W)) ≤ 2 * D := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm x y
    rw [← hsym] at hsum
    have hsplit : ∑ x, ∑ y, a x y * ((cosh μ - 1) * (w x ^ 2 + w y ^ 2)) =
        2 * ((cosh μ - 1) * ∑ x, w x ^ 2 * ∑ y, a x y) := by
      have h1 : ∑ x, ∑ y, a x y * ((cosh μ - 1) * w y ^ 2) =
          ∑ x, ∑ y, a x y * ((cosh μ - 1) * w x ^ 2) :=
        sum_sum_symm ha (fun x _ => (cosh μ - 1) * w x ^ 2)
      have h2 : ∀ x y, a x y * ((cosh μ - 1) * (w x ^ 2 + w y ^ 2)) =
          a x y * ((cosh μ - 1) * w x ^ 2) + a x y * ((cosh μ - 1) * w y ^ 2) := by
        intro x y; ring
      have h3 : ∀ x, ∑ y, a x y * ((cosh μ - 1) * w x ^ 2) =
          (cosh μ - 1) * (w x ^ 2 * ∑ y, a x y) := by
        intro x
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp_rw [h2, Finset.sum_add_distrib]
      rw [h1]
      simp_rw [h3]
      rw [← Finset.mul_sum]
      ring
    have hbound : ∑ x, w x ^ 2 * ∑ y, a x y ≤ Λ * W := by
      rw [hW, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_comm Λ]
      exact mul_le_mul_of_nonneg_left (hΛ x) (sq_nonneg _)
    have : ∑ x, ∑ y, -(a x y * ((cosh μ - 1) * (w x ^ 2 + w y ^ 2))) =
        -(∑ x, ∑ y, a x y * ((cosh μ - 1) * (w x ^ 2 + w y ^ 2))) := by
      simp [Finset.sum_neg_distrib]
    rw [this, hsplit] at hsum
    nlinarith [mul_le_mul_of_nonneg_left hbound hc1]
  -- Hence `(m/2) W ≤ ∑ w (s f)`.
  have hkW : 0 ≤ ∑ x, k x * w x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hk x) (sq_nonneg _)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hmain : m / 2 * W ≤ ∑ x, w x * (s x * f x) := by
    rw [htest]
    nlinarith [mul_le_mul_of_nonneg_right hμm hW0]
  -- Cauchy–Schwarz.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun x => s x * f x)
  have hsq : (m / 2 * W) ^ 2 ≤ W * F := by
    have h0 : 0 ≤ m / 2 * W := by positivity
    calc (m / 2 * W) ^ 2 ≤ (∑ x, w x * (s x * f x)) ^ 2 := pow_le_pow_left₀ h0 hmain 2
      _ ≤ W * F := hcs
  rcases hW0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have : (m / 2) ^ 2 * W ≤ F := by
      have := hsq
      rw [mul_pow, sq W, ← mul_assoc] at this
      nlinarith
    have hm2 : (2 / m) ^ 2 * (m / 2) ^ 2 = 1 := by field_simp
    calc W = (2 / m) ^ 2 * ((m / 2) ^ 2 * W) := by rw [← mul_assoc, hm2, one_mul]
      _ ≤ (2 / m) ^ 2 * F := mul_le_mul_of_nonneg_left this (by positivity)

/-- **Pointwise decay.** Under the hypotheses of `sum_sq_exp_mul_le`,
`|u x| ≤ (2/m) e^{-μ ψ x} √(∑ (e^{μψ} f)²)`. -/
theorem abs_le_of_combesThomas {a : V → V → ℝ} (ha0 : ∀ x y, 0 ≤ a x y)
    (ha : ∀ x y, a x y = a y x) {Λ : ℝ} (hΛ : ∀ x, ∑ y, a x y ≤ Λ) {k : V → ℝ}
    (hk : ∀ x, 0 ≤ k x) {ψ : V → ℝ} (hψ : ∀ x y, a x y ≠ 0 → |ψ x - ψ y| ≤ 1)
    {m μ : ℝ} (hm : 0 < m) (hμ : 0 ≤ μ) (hμm : Λ * (cosh μ - 1) ≤ m / 2) {u f : V → ℝ}
    (hu : ∀ x, m * u x + k x * u x + ∑ y, a x y * (u x - u y) = f x) (x : V) :
    |u x| ≤ 2 / m * exp (-(μ * ψ x)) * √(∑ y, (exp (μ * ψ y) * f y) ^ 2) := by
  have hsum := sum_sq_exp_mul_le ha0 ha hΛ hk hψ hm hμ hμm hu
  have hx : (exp (μ * ψ x) * u x) ^ 2 ≤ ∑ y, (exp (μ * ψ y) * u y) ^ 2 :=
    Finset.single_le_sum (f := fun y => (exp (μ * ψ y) * u y) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have h1 : |exp (μ * ψ x) * u x| ≤ 2 / m * √(∑ y, (exp (μ * ψ y) * f y) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    calc √((exp (μ * ψ x) * u x) ^ 2) ≤ √((2 / m) ^ 2 * ∑ y, (exp (μ * ψ y) * f y) ^ 2) :=
          Real.sqrt_le_sqrt (hx.trans hsum)
      _ = 2 / m * √(∑ y, (exp (μ * ψ y) * f y) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [abs_mul, abs_of_pos (exp_pos _)] at h1
  have he : exp (-(μ * ψ x)) * exp (μ * ψ x) = 1 := by rw [← exp_add]; simp
  calc |u x| = exp (-(μ * ψ x)) * (exp (μ * ψ x) * |u x|) := by rw [← mul_assoc, he, one_mul]
    _ ≤ exp (-(μ * ψ x)) * (2 / m * √(∑ y, (exp (μ * ψ y) * f y) ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = _ := by ring

/-- For `Λ > 0`, the rate `arcosh (1 + m/(2Λ))` saturates the sufficient rate condition. -/
def combesThomasRate (m Λ : ℝ) : ℝ := arcosh (1 + m / (2 * Λ))

theorem combesThomasRate_nonneg {m Λ : ℝ} (hm : 0 ≤ m) (hΛ : 0 < Λ) :
    0 ≤ combesThomasRate m Λ := by
  have : 0 ≤ m / (2 * Λ) := by positivity
  exact arcosh_nonneg (by linarith)

theorem combesThomasRate_admissible {m Λ : ℝ} (hm : 0 ≤ m) (hΛ : 0 < Λ) :
    Λ * (cosh (combesThomasRate m Λ) - 1) ≤ m / 2 := by
  have : 0 ≤ m / (2 * Λ) := by positivity
  rw [combesThomasRate, cosh_arcosh (by linarith)]
  field_simp
  ring_nf
  exact le_refl _

end DiscreteCombesThomas
end LeanPool

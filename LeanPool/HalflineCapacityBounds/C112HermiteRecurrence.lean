/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
The classical Hermite recurrence and integral lemmas from the C112 DRE10
oscillator proofs. This file uses the full-line and half-line classical
Gaussians without importing the Dirichlet graph realization.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped Topology

namespace C112.Hermite

/-- Lebesgue measure restricted to the open positive half-line. -/
abbrev halfline : Measure ℝ := volume.restrict (Ioi 0)

/-- P₀=1, Pₙ₊₁=2aXPₙ-Pₙ'. -/
def oscillatorPolynomial (a : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => C (2 * a) * X * oscillatorPolynomial a n - (oscillatorPolynomial a n).derivative

@[simp] theorem oscillatorPolynomial_zero (a : ℝ) : oscillatorPolynomial a 0 = 1 := rfl
@[simp] theorem oscillatorPolynomial_succ (a : ℝ) (n : ℕ) :
    oscillatorPolynomial a (n + 1) = C (2 * a) * X * oscillatorPolynomial a n -
      (oscillatorPolynomial a n).derivative := rfl

/-- Hermite lowering relation, proved from the literal recurrence. -/
theorem oscillatorPolynomial_derivative (a : ℝ) (n : ℕ) :
    (oscillatorPolynomial a (n + 1)).derivative = C (2 * a * (n + 1)) * oscillatorPolynomial a
      n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (C (2 * a) * X * oscillatorPolynomial a (n + 1) -
      (oscillatorPolynomial a (n + 1)).derivative).derivative = _
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one]
    rw [ih, derivative_mul, derivative_C, zero_mul, zero_add,
      oscillatorPolynomial_succ]
    simp only [Nat.cast_add, Nat.cast_one, C_mul, C_add, map_one, map_ofNat]
    ring

/-- The polynomial differential equation holds at every index. -/
theorem oscillatorPolynomial_ode (a : ℝ) (n : ℕ) :
    (oscillatorPolynomial a n).derivative.derivative -
      C (2 * a) * X * (oscillatorPolynomial a n).derivative +
      C (2 * a * n) * oscillatorPolynomial a n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [oscillatorPolynomial_derivative, derivative_mul, derivative_C]
    simp only [zero_mul, zero_add]
    rw [oscillatorPolynomial_succ]
    simp only [Nat.cast_add, Nat.cast_one, C_mul, C_add, map_one, map_ofNat]
    ring

/-- Literal polynomial times the a-scaled Gaussian. -/
def polynomialGaussian (a : ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  p.eval x * Real.exp (-a * x ^ 2 / 2)

/-- Polynomial factor of the first derivative. -/
def gaussianDerivativePolynomial (a : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  p.derivative - C a * X * p

lemma hasDerivAt_polynomialGaussian (a : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (polynomialGaussian a p)
      (polynomialGaussian a (gaussianDerivativePolynomial a p) x) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-a * y ^ 2 / 2))
      (Real.exp (-a * x ^ 2 / 2) * (-a * x)) x := by
    have hx : HasDerivAt (fun y : ℝ => -a * y ^ 2 / 2) (-a * x) x := by
      convert (((hasDerivAt_id x).pow 2).const_mul (-a)).div_const 2 using 1
      all_goals dsimp
      ring
    exact hx.exp
  convert (p.hasDerivAt x).mul he using 1
  · rfl
  · simp only [polynomialGaussian, gaussianDerivativePolynomial, eval_sub,
      eval_mul, eval_C, eval_X]
    ring

lemma deriv_polynomialGaussian (a : ℝ) (p : Polynomial ℝ) :
    deriv (polynomialGaussian a p) = polynomialGaussian a (gaussianDerivativePolynomial a p) :=
  funext (fun x => (hasDerivAt_polynomialGaussian a p x).deriv)

lemma gaussianDerivativePolynomial_twice (a : ℝ) (p : Polynomial ℝ) :
    gaussianDerivativePolynomial a (gaussianDerivativePolynomial a p) =
      p.derivative.derivative - C (2 * a) * X * p.derivative + (C (a ^ 2) * X ^ 2 - C a) * p := by
  simp only [gaussianDerivativePolynomial, derivative_sub, derivative_mul,
    derivative_C, derivative_X, zero_mul, zero_add, mul_one]
  simp only [C_mul, C_pow, map_ofNat]
  ring

/-- Full-line literal differential equation; odd indices also satisfy Dirichlet
boundary conditions, to be established separately. -/
theorem polynomialGaussian_oscillator_ode {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : ℝ) :
    -a⁻¹ * deriv (deriv (polynomialGaussian a (oscillatorPolynomial a n))) x +
      a * x ^ 2 * polynomialGaussian a (oscillatorPolynomial a n) x =
      (2 * n + 1) * polynomialGaussian a (oscillatorPolynomial a n) x := by
  rw [deriv_polynomialGaussian, deriv_polynomialGaussian, gaussianDerivativePolynomial_twice]
  have hp := congrArg (fun p : Polynomial ℝ => p.eval x) (oscillatorPolynomial_ode a n)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hp
  simp only [polynomialGaussian, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  field_simp
  nlinarith

/-- The unnormalized jth odd oscillator mode. -/
def oddMode (a : ℝ) (j : ℕ) : ℝ → ℝ :=
  polynomialGaussian a (oscillatorPolynomial a (2 * j + 1))

theorem oddMode_oscillator_ode {a : ℝ} (ha : 0 < a) (j : ℕ) (x : ℝ) :
    -a⁻¹ * deriv (deriv (oddMode a j)) x + a * x ^ 2 * oddMode a j x =
      (4 * j + 3) * oddMode a j x := by
  have h := polynomialGaussian_oscillator_ode ha.ne' (2 * j + 1) x
  have hc : (2 * ((2 * j + 1 : ℕ) : ℝ) + 1) = 4 * (j : ℝ) + 3 := by push_cast; ring
  rw [hc] at h
  exact h


lemma oscillatorPolynomial_coeff_succ_zero (a : ℝ) (n : ℕ) :
    (oscillatorPolynomial a (n + 1)).coeff 0 = -(oscillatorPolynomial a n).coeff 1 := by
  rw [oscillatorPolynomial_succ, mul_assoc, coeff_sub, coeff_C_mul, coeff_derivative]
  simp

lemma oscillatorPolynomial_coeff_succ_succ (a : ℝ) (n k : ℕ) :
    (oscillatorPolynomial a (n + 1)).coeff (k + 1) =
      2 * a * (oscillatorPolynomial a n).coeff k -
      (k + 2) * (oscillatorPolynomial a n).coeff (k + 2) := by
  rw [oscillatorPolynomial_succ, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_derivative]
  push_cast
  ring

/-- Literal odd parity of the Hermite recurrence. -/
theorem oscillatorPolynomial_coeff_of_odd_add (a : ℝ) {n k : ℕ}
    (hnk : Odd (n + k)) : (oscillatorPolynomial a n).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    rw [zero_add k] at hnk
    simp only [oscillatorPolynomial_zero, coeff_one, ite_eq_right (ne_of_gt hnk.pos)]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.succ_add_eq_add_succ] at hnk
      rw [oscillatorPolynomial_coeff_succ_zero, ih hnk, neg_zero]
    | succ k =>
      rw [oscillatorPolynomial_coeff_succ_succ, ih, ih, mul_zero, mul_zero, sub_zero]
      · rwa [Nat.succ_add_eq_add_succ] at hnk
      · rw [(by omega : n.succ + k.succ = n + k + 2)] at hnk
        exact (Nat.odd_add.mp hnk).mpr even_two

theorem oddMode_zero (a : ℝ) (j : ℕ) : oddMode a j 0 = 0 := by
  have hodd : Odd (2 * j + 1 + 0) := ⟨j, by omega⟩
  have h := oscillatorPolynomial_coeff_of_odd_add a hodd
  change (oscillatorPolynomial a (2 * j + 1)).eval 0 * Real.exp (-a * 0 ^ 2 / 2) = 0
  rw [← coeff_zero_eq_eval_zero, h, zero_mul]

lemma integrable_polynomial_mul_gaussian {a : ℝ} (ha : 0 < a) (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-a * x ^ 2)) volume := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x
    simp only [eval_add, add_mul, Pi.add_apply]
  | monomial n c =>
    have hn : (-1 : ℝ) < (n : ℝ) := by have hn := Nat.cast_nonneg (α := ℝ) n; linarith
    have h := (integrable_rpow_mul_exp_neg_mul_sq ha hn).const_mul c
    simpa [Real.rpow_natCast, eval_monomial, mul_assoc] using h

lemma polynomialGaussian_continuous (a : ℝ) (p : Polynomial ℝ) :
    Continuous (polynomialGaussian a p) := by
  unfold polynomialGaussian
  exact p.continuous.mul (by fun_prop)

/-- Every polynomial Gaussian has actual finite L² norm, with no spectral input. -/
theorem polynomialGaussian_memLp {a : ℝ} (ha : 0 < a) (p : Polynomial ℝ) :
    MemLp (polynomialGaussian a p) 2 volume := by
  apply (memLp_two_iff_integrable_sq (polynomialGaussian_continuous a p).aestronglyMeasurable).mpr
  change Integrable (fun x : ℝ => polynomialGaussian a p x ^ 2) volume
  have h := integrable_polynomial_mul_gaussian ha (p * p)
  convert h using 1
  funext x
  dsimp only [polynomialGaussian]
  rw [mul_pow, eval_mul]
  have he : Real.exp (-a * x ^ 2 / 2) ^ 2 = Real.exp (-a * x ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, pow_two]

/-- The derivative is another literal polynomial Gaussian, hence L². -/
theorem polynomialGaussian_deriv_memLp {a : ℝ} (ha : 0 < a) (p : Polynomial ℝ) :
    MemLp (deriv (polynomialGaussian a p)) 2 volume := by
  rw [deriv_polynomialGaussian]
  exact polynomialGaussian_memLp ha _

/-- All integer coordinate weights are L², not only the requested first weight. -/
theorem polynomialGaussian_weighted_memLp {a : ℝ} (ha : 0 < a) (p : Polynomial ℝ) (k : ℕ) :
    MemLp (fun x : ℝ => x ^ k * polynomialGaussian a p x) 2 volume := by
  have h := polynomialGaussian_memLp ha (X ^ k * p)
  convert h using 1
  funext x
  dsimp only [polynomialGaussian]
  simp only [eval_mul, eval_pow, eval_X]
  ring

lemma polynomialGaussian_tendsto_zero {a : ℝ} (ha : 0 < a) (p : Polynomial ℝ) :
    Tendsto (polynomialGaussian a p) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext x
      simp [polynomialGaussian, eval_add, add_mul]
    · simp
  | monomial n c =>
    have he : Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul, id_eq] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_id)
    have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
      (by linarith : 0 < a / 2) (n : ℝ)).tendsto_zero_of_tendsto he
    have h' := h.const_mul c
    simp only [mul_zero] at h'
    simp only [Real.rpow_natCast] at h'
    convert h' using 1
    funext x
    simp only [polynomialGaussian, eval_monomial]
    rw [show - a * x ^ 2 / 2 = -(a / 2) * x ^ 2 by ring]
    ring

lemma polynomialGaussian_first_order_ibp {a : ℝ} (ha : 0 < a)
    (p q : Polynomial ℝ) (hpq : p.eval 0 * q.eval 0 = 0) :
    (∫ x, polynomialGaussian a p x * deriv (polynomialGaussian a q) x ∂halfline) =
      -(∫ x, deriv (polynomialGaussian a p) x * polynomialGaussian a q x ∂halfline) := by
  let f := polynomialGaussian a p
  let g := polynomialGaussian a q
  have hF := (polynomialGaussian_memLp ha p).restrict (Ioi 0)
  have hG := (polynomialGaussian_memLp ha q).restrict (Ioi 0)
  have hDF := (polynomialGaussian_deriv_memLp ha p).restrict (Ioi 0)
  have hDG := (polynomialGaussian_deriv_memLp ha q).restrict (Ioi 0)
  have hz : f 0 * g 0 = 0 := by
    simpa only [f,g,polynomialGaussian,zero_pow (by norm_num : 2 ≠ 0),
      mul_zero,neg_zero,zero_div,Real.exp_zero,mul_one] using hpq
  have hzero : Tendsto (f * g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (polynomialGaussian_continuous a p).mul (polynomialGaussian_continuous a q)
    have h := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    change Tendsto (f * g) (𝓝[>] (0 : ℝ)) (𝓝 (f 0 * g 0)) at h
    simpa only [hz] using h
  have hinfty : Tendsto (f * g) atTop (𝓝 0) := by
    change Tendsto (fun x => polynomialGaussian a p x * polynomialGaussian a q x) atTop (𝓝 0)
    simpa only [mul_zero] using
      (polynomialGaussian_tendsto_zero ha p).mul (polynomialGaussian_tendsto_zero ha q)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := f) (v := g) (u' := deriv f) (v' := deriv g)
    (fun x _ => (hasDerivAt_polynomialGaussian a p x).differentiableAt.hasDerivAt)
    (fun x _ => (hasDerivAt_polynomialGaussian a q x).differentiableAt.hasDerivAt)
    (hF.integrable_mul hDG) (hDF.integrable_mul hG) hzero hinfty
  simp only [sub_zero,zero_sub] at h
  change (∫ x, f x * deriv g x ∂halfline) = -(∫ x, deriv f x * g x ∂halfline) at h
  exact h

lemma oscillatorGaussian_raising (a : ℝ) (n : ℕ) (x : ℝ) :
    polynomialGaussian a (oscillatorPolynomial a (n + 1)) x =
      a * x * polynomialGaussian a (oscillatorPolynomial a n) x -
        deriv (polynomialGaussian a (oscillatorPolynomial a n)) x := by
  rw [deriv_polynomialGaussian]
  simp only [polynomialGaussian,gaussianDerivativePolynomial,oscillatorPolynomial_succ,
    eval_sub,eval_mul,eval_C,eval_X]
  ring

lemma oscillatorGaussian_lowering (a : ℝ) (n : ℕ) (x : ℝ) :
    a * x * polynomialGaussian a (oscillatorPolynomial a (n + 1)) x +
      deriv (polynomialGaussian a (oscillatorPolynomial a (n + 1))) x =
        (2 * a * (n + 1)) * polynomialGaussian a (oscillatorPolynomial a n) x := by
  rw [deriv_polynomialGaussian]
  simp only [polynomialGaussian,gaussianDerivativePolynomial,oscillatorPolynomial_derivative,
    eval_sub,eval_mul,eval_C,eval_X]
  ring

lemma oscillatorPolynomial_adjacent_zero_product (a : ℝ) (n : ℕ) :
    (oscillatorPolynomial a n).eval 0 * (oscillatorPolynomial a (n + 1)).eval 0 = 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · have ho : Odd ((n + 1) + 0) := by simpa using hn.add_odd (by decide : Odd (1 : ℕ))
    simp only [← coeff_zero_eq_eval_zero]
    rw [oscillatorPolynomial_coeff_of_odd_add a ho,mul_zero]
  · have ho : Odd (n + 0) := by simpa using hn
    rw [← coeff_zero_eq_eval_zero,oscillatorPolynomial_coeff_of_odd_add a ho,zero_mul]

/-- A genuine integral recurrence for all Hermite Gaussian half-line norms. -/
theorem oscillatorGaussian_norm_recurrence {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ x, (polynomialGaussian a (oscillatorPolynomial a (n + 1)) x) ^ 2 ∂halfline) =
      (2 * a * (n + 1)) * (∫ x, (polynomialGaussian a (oscillatorPolynomial a n) x) ^ 2
        ∂halfline) := by
  let f := polynomialGaussian a (oscillatorPolynomial a n)
  let g := polynomialGaussian a (oscillatorPolynomial a (n + 1))
  have hF := (polynomialGaussian_memLp ha (oscillatorPolynomial a n)).restrict (Ioi 0)
  have hG := (polynomialGaussian_memLp ha (oscillatorPolynomial a (n + 1))).restrict (Ioi 0)
  have hDF := (polynomialGaussian_deriv_memLp ha (oscillatorPolynomial a n)).restrict (Ioi 0)
  have hDG := (polynomialGaussian_deriv_memLp ha (oscillatorPolynomial a (n + 1))).restrict (Ioi 0)
  have hXF : MemLp (fun x => x * f x) 2 halfline := by
    have hm := (polynomialGaussian_weighted_memLp ha (oscillatorPolynomial a n) 1).restrict (Ioi 0)
    convert hm using 1
    · funext x; simp only [pow_one,f]
  have hXFG : Integrable (fun x => a * x * f x * g x) halfline := by
    convert (hXF.integrable_mul hG).const_mul a using 1
    funext x; simp only [Pi.mul_apply]; ring
  have hFG' : Integrable (fun x => f x * deriv g x) halfline := hF.integrable_mul hDG
  have hF'G : Integrable (fun x => deriv f x * g x) halfline := hDF.integrable_mul hG
  have hibp := polynomialGaussian_first_order_ibp ha (oscillatorPolynomial a n)
    (oscillatorPolynomial a (n + 1)) (oscillatorPolynomial_adjacent_zero_product a n)
  change (∫ x, f x * deriv g x ∂halfline) = -(∫ x, deriv f x * g x ∂halfline) at hibp
  have hraise : (∫ x, (g x) ^ 2 ∂halfline) =
      (∫ x, a * x * f x * g x ∂halfline) - (∫ x, deriv f x * g x ∂halfline) := by
    rw [← integral_sub hXFG hF'G]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    have hr := oscillatorGaussian_raising a n x
    change g x = a * x * f x - deriv f x at hr
    change (g x) ^ 2 = a * x * f x * g x - deriv f x * g x
    rw [hr]; ring
  have hlower : (∫ x, a * x * f x * g x ∂halfline) + (∫ x, f x * deriv g x ∂halfline) =
      (2 * a * (n + 1)) * (∫ x, (f x) ^ 2 ∂halfline) := by
    rw [← integral_add hXFG hFG', ← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    have hl := congrArg (fun t : ℝ => f x * t) (oscillatorGaussian_lowering a n x)
    change f x * (a * x * g x + deriv g x) = f x * ((2 * a * (n + 1)) * f x) at hl
    nlinarith only [hl]
  change (∫ x, (g x) ^ 2 ∂halfline) = (2 * a * (n + 1)) * (∫ x, (f x) ^ 2 ∂halfline)
  linarith

/-- Explicit factorial norm of the literal recurrence-defined Gaussian. -/
theorem oscillatorGaussian_squared_norm {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ x, (polynomialGaussian a (oscillatorPolynomial a n) x) ^ 2 ∂halfline) =
      (2 * a) ^ n * (n.factorial : ℝ) * Real.sqrt (Real.pi / a) / 2 := by
  induction n with
  | zero =>
    simp only [oscillatorPolynomial_zero,polynomialGaussian,eval_one,one_mul,pow_zero,
      Nat.factorial_zero,Nat.cast_one,mul_one]
    have he : (fun x : ℝ => Real.exp (-a * x ^ 2 / 2) ^ 2) = fun x => Real.exp (-a * x ^ 2) := by
      funext x
      rw [pow_two,← Real.exp_add]
      congr 1; ring
    rw [he]
    exact integral_gaussian_Ioi a
  | succ n ih =>
    rw [oscillatorGaussian_norm_recurrence ha n,ih,Nat.factorial_succ,pow_succ]
    push_cast
    ring

end C112.Hermite

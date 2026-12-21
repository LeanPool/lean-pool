/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The heat kernel of NQR and Gaussian integration by parts against polynomials

`rbmHeat t x = (2πt)^{−1/2} e^{−x²/(2t)}` is the kernel of `e^{t∂²/2}` (NQR (2.5)). Its
derivatives are polynomials times the kernel, so it can be integrated by parts against
polynomials on the whole line.
-/

@[expose] public section

open MeasureTheory Polynomial Real

namespace KPZIdentification.RBM.Formula

/-- The heat kernel `(2πt)^{−1/2} e^{−x²/(2t)}`, the integral kernel of `e^{t∂²/2}`. -/
noncomputable def rbmHeat (t x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * t)) / Real.sqrt (2 * π * t)

theorem rbmHeat_sub_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (a x : ℝ) :
    rbmHeat t (x - a) = ProbabilityTheory.gaussianPDFReal a t.toNNReal x := by
  rw [ProbabilityTheory.gaussianPDFReal_def, rbmHeat, Real.coe_toNNReal _ ht.le, div_eq_inv_mul]

theorem integral_rbmHeat_sub {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ x, rbmHeat t (x - a) = 1 := by
  simp_rw [rbmHeat_sub_eq_gaussianPDFReal ht]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one a (Real.toNNReal_pos.mpr ht).ne'

theorem hasDerivAt_rbmHeat_sub {t : ℝ} (ht : 0 < t) (a x : ℝ) :
    HasDerivAt (fun y => rbmHeat t (y - a)) (-(x - a) / t * rbmHeat t (x - a)) x := by
  unfold rbmHeat
  have h1 : HasDerivAt (fun y : ℝ => -(y - a) ^ 2 / (2 * t)) (-(x - a) / t) x := by
    have := (((hasDerivAt_id x).sub_const a).pow 2).neg.div_const (2 * t)
    convert this using 1
    · ext y; simp
    · simp only [id_eq, Nat.cast_ofNat]
      norm_num
      field_simp
      ring
  convert (h1.exp).div_const (Real.sqrt (2 * π * t)) using 1
  ring

/-- Polynomials are integrable against a centred Gaussian weight. -/
theorem integrable_eval_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (p : ℝ[X]) :
    Integrable (fun y : ℝ => p.eval y * Real.exp (-b * y ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1; ext x; simp [add_mul]
  | monomial n c =>
    have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have h' : Integrable (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) := by
      convert h using 1; ext x; simp only [Real.rpow_natCast]
    simpa only [Polynomial.eval_monomial, mul_assoc] using h'.const_mul c

/-- Polynomials are integrable against the heat kernel. -/
theorem integrable_eval_mul_rbmHeat_sub {t : ℝ} (ht : 0 < t) (a : ℝ) (p : ℝ[X]) :
    Integrable (fun x => p.eval x * rbmHeat t (x - a)) := by
  have hb : 0 < 1 / (2 * t) := by positivity
  have h := ((integrable_eval_mul_exp_neg_mul_sq hb (p.comp (X + C a))).div_const
    (Real.sqrt (2 * π * t))).comp_sub_right a
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [rbmHeat, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  rw [mul_div_assoc, show -(1 / (2 * t)) * (x - a) ^ 2 = -(x - a) ^ 2 / (2 * t) by ring]

/-- The polynomial factors of the derivatives of the heat kernel. -/
noncomputable def rbmHeatDerivPoly (t a : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => derivative (rbmHeatDerivPoly t a k) - C (1 / t) * (X - C a) * rbmHeatDerivPoly t a k

theorem hasDerivAt_rbmHeatDerivPoly {t : ℝ} (ht : 0 < t) (a : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (rbmHeatDerivPoly t a k).eval y * rbmHeat t (y - a))
      ((rbmHeatDerivPoly t a (k + 1)).eval x * rbmHeat t (x - a)) x := by
  convert ((rbmHeatDerivPoly t a k).hasDerivAt x).mul (hasDerivAt_rbmHeat_sub ht a x) using 1
  simp only [rbmHeatDerivPoly, eval_sub, eval_mul, eval_C, eval_X]
  field_simp
  ring

theorem iteratedDeriv_rbmHeat_sub {t : ℝ} (ht : 0 < t) (a : ℝ) (k : ℕ) :
    iteratedDeriv k (fun y => rbmHeat t (y - a)) =
      fun x => (rbmHeatDerivPoly t a k).eval x * rbmHeat t (x - a) := by
  induction k with
  | zero => ext x; simp [rbmHeatDerivPoly]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    exact (hasDerivAt_rbmHeatDerivPoly ht a k x).deriv

/-- Gaussian integration by parts: `∫ ∂^k p_t(x − a) q(x) dx = (−1)^k ∫ p_t(x − a) ∂^k q(x) dx`. -/
theorem integral_iteratedDeriv_rbmHeat_mul {t : ℝ} (ht : 0 < t) (a : ℝ) (k : ℕ) :
    ∀ q : ℝ[X], ∫ x, iteratedDeriv k (fun y => rbmHeat t (y - a)) x * q.eval x =
      (-1) ^ k * ∫ x, rbmHeat t (x - a) * (derivative^[k] q).eval x := by
  induction k with
  | zero => intro q; simp [mul_comm]
  | succ k ih =>
    intro q
    rw [iteratedDeriv_rbmHeat_sub ht]
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x => q.eval x) (u' := fun x => (derivative q).eval x)
      (v := fun x => (rbmHeatDerivPoly t a k).eval x * rbmHeat t (x - a))
      (v' := fun x => (rbmHeatDerivPoly t a (k + 1)).eval x * rbmHeat t (x - a))
      (fun x _ => q.hasDerivAt x) (fun x _ => hasDerivAt_rbmHeatDerivPoly ht a k x)
      (by
        convert integrable_eval_mul_rbmHeat_sub ht a (q * rbmHeatDerivPoly t a (k + 1)) using 1
        ext x; simp only [Pi.mul_apply, eval_mul]; ring)
      (by
        convert integrable_eval_mul_rbmHeat_sub ht a (derivative q * rbmHeatDerivPoly t a k)
          using 1
        ext x; simp only [Pi.mul_apply, eval_mul]; ring)
      (by
        convert integrable_eval_mul_rbmHeat_sub ht a (q * rbmHeatDerivPoly t a k) using 1
        ext x; simp only [Pi.mul_apply, eval_mul]; ring)
    have e1 : (∫ x, (rbmHeatDerivPoly t a (k + 1)).eval x * rbmHeat t (x - a) * q.eval x) =
        ∫ x, q.eval x * ((rbmHeatDerivPoly t a (k + 1)).eval x * rbmHeat t (x - a)) := by
      congr 1; ext x; ring
    have e2 := ih (derivative q)
    rw [iteratedDeriv_rbmHeat_sub ht] at e2
    have e3 : (∫ x, (derivative q).eval x * ((rbmHeatDerivPoly t a k).eval x *
        rbmHeat t (x - a))) =
        ∫ x, (rbmHeatDerivPoly t a k).eval x * rbmHeat t (x - a) * (derivative q).eval x := by
      congr 1; ext x; ring
    rw [e1, hibp, e3, e2, ← Function.iterate_succ_apply, pow_succ]
    ring

/-- Gaussian (Stein) identity: `∫ p_t(x − a) (x − a) q(x) dx = t ∫ p_t(x − a) q'(x) dx`. -/
theorem integral_rbmHeat_mul_X_sub_C {t : ℝ} (ht : 0 < t) (a : ℝ) (q : ℝ[X]) :
    ∫ x, rbmHeat t (x - a) * ((X - C a) * q).eval x =
      t * ∫ x, rbmHeat t (x - a) * (derivative q).eval x := by
  have h := integral_iteratedDeriv_rbmHeat_mul ht a 1 q
  rw [iteratedDeriv_rbmHeat_sub ht] at h
  simp only [rbmHeatDerivPoly, derivative_one, zero_sub, mul_one, Function.iterate_one,
    pow_one, eval_neg, eval_mul, eval_C, eval_sub, eval_X] at h
  have e : (∫ x, rbmHeat t (x - a) * ((X - C a) * q).eval x) =
      -t * ∫ x, -(1 / t * (x - a)) * rbmHeat t (x - a) * q.eval x := by
    rw [← integral_const_mul]
    congr 1; ext x
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    field_simp
  rw [e, h]
  ring

end KPZIdentification.RBM.Formula

end

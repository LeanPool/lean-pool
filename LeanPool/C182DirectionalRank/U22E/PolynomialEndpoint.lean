/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-! Endpoint reproduction on the unit interval. The derivative of
`X^n (1-X)^(n+1)` gives an exact degree-`n` kernel for evaluation at zero. This route
avoids using any pointwise estimate on the individual Legendre polynomials. -/

@[expose] public section


noncomputable section
namespace U22E.ExteriorCollar

open Set MeasureTheory Polynomial
open scoped Polynomial

private def rod (n : ℕ) : ℝ[X] := X^n * (1-X)^(n+1)

private def endKernel (n : ℕ) : ℝ[X] :=
  C (-(n.factorial:ℝ)⁻¹) * (derivative^[n+1] (rod n))

private theorem rod_left_low {j n : ℕ} (hj : j < n) :
    (derivative^[j] (rod n)).eval 0 = 0 := by
  have hdiv : (X : ℝ[X])^n ∣ rod n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j hdiv
  rw [hq]
  simp [Nat.sub_ne_zero_of_lt hj]

private theorem rod_right {j n : ℕ} (hj : j ≤ n) :
    (derivative^[j] (rod n)).eval 1 = 0 := by
  have hdiv : (1-X : ℝ[X])^(n+1) ∣ rod n := ⟨X^n, by dsimp [rod]; ring⟩
  obtain ⟨q, hq⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j hdiv
  rw [hq]
  simp [Nat.sub_ne_zero_of_lt (Nat.lt_succ_of_le hj)]

private theorem jet_zero (p : ℝ[X]) (j : ℕ) :
    (derivative^[j] p).eval 0 = (j.factorial : ℝ) * p.coeff j := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

private theorem rod_left (n : ℕ) : (derivative^[n] (rod n)).eval 0 = (n.factorial:ℝ) := by
  rw [jet_zero]
  simp [rod, coeff_X_pow_mul', coeff_zero_eq_eval_zero]

private theorem kernel_at_zero (n : ℕ) : (endKernel n).eval 0 = ((n:ℝ)+1)^2 := by
  have c1 : ((1-X : ℝ[X])^(n+1)).coeff 1 = -((n:ℝ)+1) := by
    have h := congrArg (fun p : ℝ[X] => p.eval 0) (derivative_pow (1-X : ℝ[X]) (n+1))
    have hc : (((1-X : ℝ[X])^(n+1)).derivative).eval 0 = ((1-X : ℝ[X])^(n+1)).coeff 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
    rw [← hc]
    simpa using h
  rw [endKernel, eval_mul, eval_C, jet_zero]
  have hcoeff : (rod n).coeff (n+1) = -((n:ℝ)+1) := by
    simp [rod, coeff_X_pow_mul', c1]
  rw [hcoeff, Nat.factorial_succ]
  push_cast
  field_simp

private theorem kernel_degree (n : ℕ) : (endKernel n).natDegree ≤ n := by
  have hbase : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hrod : (rod n).natDegree ≤ n + (n+1) :=
    natDegree_mul_le_of_le (by simp) (by simpa using natDegree_pow_le_of_le (n+1) hbase)
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_iterate_derivative _ _).trans
  omega

private theorem parts (p : ℂ[X]) (q : ℝ[X]) :
    (∫ x in (0:ℝ)..1, p.eval (x:ℂ) * Complex.ofReal (q.derivative.eval x)) =
      p.eval 1 * Complex.ofReal (q.eval 1) - p.eval 0 * Complex.ofReal (q.eval 0) -
      ∫ x in (0:ℝ)..1, p.derivative.eval (x:ℂ) * Complex.ofReal (q.eval x) := by
  simpa only [Complex.ofReal_one, Complex.ofReal_zero] using
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := 1)
      (u := fun x : ℝ => p.eval (x:ℂ)) (u' := fun x : ℝ => p.derivative.eval (x:ℂ))
      (v := fun x : ℝ => Complex.ofReal (q.eval x)) (v' := fun x : ℝ => Complex.ofReal
          (q.derivative.eval x))
      (fun x _ => (p.hasDerivAt (x:ℂ)).comp_ofReal)
      (fun x _ => (q.hasDerivAt x).ofReal_comp)
      ((p.derivative.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _)
      ((Complex.continuous_ofReal.comp q.derivative.continuous).intervalIntegrable _ _)

private theorem vanish_parts (n : ℕ) (p : ℂ[X]) (q : ℝ[X])
    (hend : ∀ j < n, (derivative^[j] q).eval 0 = 0 ∧ (derivative^[j] q).eval 1 = 0) :
    (∫ x in (0:ℝ)..1, p.eval (x:ℂ) * Complex.ofReal ((derivative^[n] q).eval x)) =
      (-1:ℂ)^n * ∫ x in (0:ℝ)..1, (derivative^[n] p).eval (x:ℂ) * Complex.ofReal (q.eval x) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ n q, parts, (hend n n.lt_succ_self).1,
      (hend n n.lt_succ_self).2, ih p.derivative (fun j hj => hend j (by omega)),
      Function.iterate_succ_apply _ n p, pow_succ]
    simp

private theorem kernel_reproduces (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n) :
    (∫ x in (0:ℝ)..1, p.eval (x:ℂ) * Complex.ofReal ((endKernel n).eval x)) = p.eval 0 := by
  have hv := vanish_parts n p.derivative (rod n)
    (fun j hj => ⟨rod_left_low hj, rod_right (Nat.le_of_lt hj)⟩)
  have hd : derivative^[n] p.derivative = 0 := by
    rw [← Function.iterate_succ_apply]
    exact iterate_derivative_eq_zero (by omega)
  rw [hd] at hv
  simp only [eval_zero, zero_mul, intervalIntegral.integral_zero, mul_zero] at hv
  have hi : ∀ x : ℝ, p.eval (x:ℂ) * Complex.ofReal ((endKernel n).eval x) =
      (-(n.factorial:ℂ)⁻¹) * (p.eval (x:ℂ) * Complex.ofReal ((derivative^[n+1] (rod n)).eval
          x)) := by
    intro x
    simp [endKernel, mul_left_comm]
  rw [show (fun x : ℝ => p.eval (x:ℂ) * Complex.ofReal ((endKernel n).eval x)) = _ from funext hi]
  rw [intervalIntegral.integral_const_mul, Function.iterate_succ_apply' _ n (rod n),
    parts, rod_left, rod_right (le_refl n), hv]
  push_cast
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hfac]
  ring

private theorem kernel_norm_sq (n : ℕ) :
    (∫ x in (0:ℝ)..1, ((endKernel n).eval x)^2) = ((n:ℝ)+1)^2 := by
  have h := kernel_reproduces n ((endKernel n).map Complex.ofRealHom)
    (natDegree_map_le.trans (kernel_degree n))
  have hev (x : ℝ) : ((endKernel n).map Complex.ofRealHom).eval (x:ℂ) =
      Complex.ofReal ((endKernel n).eval x) := eval_map_apply Complex.ofRealHom x
  rw [← Complex.ofReal_zero, hev 0, kernel_at_zero] at h
  simp_rw [hev, ← Complex.ofReal_mul, ← sq, intervalIntegral.integral_ofReal] at h
  exact Complex.ofReal_inj.mp h

/-- The exact norm of endpoint evaluation on complex polynomials of degree at most `n`
in unweighted L² on [0,1] is at most `n+1`. -/
theorem polynomial_endpoint_l2 (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n) :
    ‖p.eval 0‖ ≤ ((n:ℝ)+1) * Real.sqrt (∫ x in (0:ℝ)..1, ‖p.eval (x:ℂ)‖^2) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let F (x : ℝ) : ℂ := p.eval (x:ℂ)
  let G (x : ℝ) : ℂ := Complex.ofReal ((endKernel n).eval x)
  have hf : Continuous F := p.continuous.comp Complex.continuous_ofReal
  have hg : Continuous G := Complex.continuous_ofReal.comp (endKernel n).continuous
  have hmem {f : ℝ → ℂ} (h : Continuous f) : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).2
      ((h.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := F) (g := G)
    Real.HolderConjugate.two_two (by simpa using hmem hf) (by simpa using hmem hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hk : (∫ x, ‖G x‖^2 ∂μ) = ((n:ℝ)+1)^2 := by
    simpa only [μ, G, intervalIntegral.integral_of_le zero_le_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] using kernel_norm_sq n
  rw [hk, Real.sqrt_sq (by positivity)] at hCS
  calc
    _ = ‖∫ x, F x * G x ∂μ‖ := by
      rw [← kernel_reproduces n p hp]
      simp [F, G, μ, intervalIntegral.integral_of_le zero_le_one]
    _ ≤ ∫ x, ‖F x * G x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      simpa only [norm_mul, F, μ, mul_comm ((n:ℝ)+1), intervalIntegral.integral_of_le zero_le_one]
        using hCS


end U22E.ExteriorCollar

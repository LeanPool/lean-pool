/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Lower bounds on reciprocal moments without orthogonal polynomials

Integrating the derivative of x^(k+1) exp(-x) / (u+x)^j gives the
three-term recurrence for the continued fraction. Every remainder
in the recurrence is nonnegative by its integral representation.
-/

public section

namespace Lieb.Scalar
open Filter Set MeasureTheory Topology Real
variable {u : ℝ}

/-- The exponential moment integrand with a shifted reciprocal power. -/
@[expose] noncomputable def kernel (k j : ℕ) (u x : ℝ) := x^k * exp (-x) / (u+x)^j

/-- The integral of the reciprocal moment kernel over the positive real axis. -/
@[expose] noncomputable def integral (k j : ℕ) (u : ℝ) :=
  ∫ x in Ioi (0:ℝ), kernel k j u x

theorem gamma_integrable (k : ℕ) :
    IntegrableOn (fun x : ℝ => x^k * exp (-x)) (Ioi 0) := by
  simpa [Real.rpow_natCast, mul_comm] using
    Real.GammaIntegral_convergent (s := (k:ℝ)+1) (by positivity)

theorem integral_zero (k : ℕ) (u : ℝ) : integral k 0 u = k.factorial := by
  have h := Real.Gamma_eq_integral (s := (k:ℝ)+1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa [integral, kernel, mul_comm] using h.symm

theorem kernel_nonneg (k j : ℕ) (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ kernel k j u x := by unfold kernel; positivity

theorem integral_nonneg (k j : ℕ) (hu : 0 < u) : 0 ≤ integral k j u :=
  setIntegral_nonneg measurableSet_Ioi fun _ hx => kernel_nonneg k j hu (le_of_lt hx)

theorem kernel_le (k j : ℕ) (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) :
    kernel k j u x ≤ x^k * exp (-x) / u^j :=
  div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hu.le (le_add_of_nonneg_right hx) _)

theorem kernel_integrable (k j : ℕ) (hu : 0 < u) :
    IntegrableOn (kernel k j u) (Ioi 0) := by
  refine ((gamma_integrable k).div_const (u^j)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold kernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (kernel_nonneg k j hu (le_of_lt hx))]
  exact kernel_le k j hu (le_of_lt hx)

theorem kernel_tendsto (k j : ℕ) (hu : 0 < u) :
    Tendsto (kernel k j u) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => x^k * exp (-x) / u^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (u^j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hx => kernel_nonneg k j hu hx)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hx => kernel_le k j hu hx)

theorem kernel_deriv (k j : ℕ) (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (kernel (k+1) j u)
      (((k:ℝ)+1) * kernel k j u x - kernel (k+1) j u x -
        j * kernel (k+1) (j+1) u x) x := by
  have ha := ((hasDerivAt_id' x).pow (k+1)).mul ((hasDerivAt_id' x).neg.exp)
  have hb := ((hasDerivAt_id' x).const_add u).pow j
  have hu' : u+x ≠ 0 := by positivity
  convert ha.div hb (pow_ne_zero j hu') using 1
  · rfl
  unfold kernel
  cases j <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, Nat.add_sub_cancel, pow_zero, pow_succ, one_mul, zero_mul, mul_one] <;>
    field_simp <;> ring


theorem kernel_ibp (k j : ℕ) (hu : 0 < u) :
    ((k:ℝ)+1) * integral k j u =
      integral (k+1) j u + j * integral (k+1) (j+1) u := by
  have h₁ := (kernel_integrable k j hu).const_mul ((k:ℝ)+1)
  have h₂ := kernel_integrable (k+1) j hu
  have h₃ := (kernel_integrable (k+1) (j+1) hu).const_mul (j:ℝ)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => kernel_deriv k j hu (show 0 ≤ x from hx)) ((h₁.sub h₂).sub h₃)
    (kernel_tendsto (k+1) j hu)
  have he : kernel (k+1) j u 0 = 0 := by simp [kernel]
  have h12 : IntegrableOn (fun x => ((k:ℝ)+1) * kernel k j u x - kernel (k+1) j u x)
      (Ioi 0) := h₁.sub h₂
  rw [he, sub_zero, integral_sub h12 h₃, integral_sub h₁ h₂,
    integral_const_mul, integral_const_mul] at h
  unfold integral
  linarith

theorem kernel_split (k j : ℕ) (hu : 0 < u) :
    integral k j u = u * integral k (j+1) u + integral (k+1) (j+1) u := by
  unfold integral
  rw [← integral_const_mul, ← integral_add ((kernel_integrable _ _ hu).const_mul _)
    (kernel_integrable _ _ hu)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  simp only [kernel, pow_succ]
  field_simp

/-- The indexed reciprocal moment in the backward recurrence. -/
@[expose] noncomputable def moment (k r : ℕ) (u : ℝ) := integral (k+r) (r+1) u

theorem moment_base (k : ℕ) (hu : 0 < u) :
    (u + k + 1) * moment k 0 u = k.factorial + moment k 1 u := by
  have h := kernel_split k 0 hu
  rw [integral_zero] at h
  unfold moment
  push_cast
  linear_combination -(h) + kernel_ibp k 1 hu

theorem moment_step (k r : ℕ) (hu : 0 < u) :
    (u + k + 2*((r:ℝ)+1) + 1) * moment k (r+1) u =
      ((k:ℝ)+r+1)*moment k r u + ((r:ℝ)+2)*moment k (r+2) u := by
  have h₀ := kernel_ibp (k+r) (r+1) hu
  have h₁ := kernel_ibp (k+r+1) (r+2) hu
  have h₂ := kernel_split (k+r+1) (r+1) hu
  unfold moment
  simp only [← Nat.add_assoc] at *
  push_cast at *
  linear_combination -h₀ + h₁ - h₂

end Lieb.Scalar

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Radial Fourier polynomial approximation for the thin exterior collar in DRE16.
The Fourier convention here uses angular frequency, so its phase is `exp (i x·ξ)`. -/

@[expose] public section


noncomputable section

namespace U22E.ExteriorCollar

open MeasureTheory Set Complex
open scoped RealInnerProductSpace

private theorem radialExp_iterated (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Complex.exp ((t : ℂ) * z)) =
      fun t : ℝ => z ^ n * Complex.exp ((t : ℂ) * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := (((hasDerivAt_id t).ofReal_comp).mul_const z).cexp.const_mul (z ^ n)
    convert h.deriv using 1 <;> simp [pow_succ, mul_left_comm, mul_comm, mul_assoc]

/-- The real-parameter complex exponential has the sharp factorial remainder even for
unbounded angular frequency. The unit phase removes any exponential growth factor. -/
theorem norm_real_phase_sub_taylor (v : ℝ) (n : ℕ) :
    ‖Complex.exp ((v : ℂ) * I) -
      ∑ k ∈ Finset.range (n + 1), ((v : ℂ) * I) ^ k / (k.factorial : ℂ)‖ ≤
      |v| ^ (n + 1) / ((n+1).factorial : ℝ) := by
  let z : ℂ := (v : ℂ) * I
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * z)
  have hcont (j : ℕ) : ContDiff ℝ j f := by
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hwithin (j : ℕ) (y : ℝ) (hy : y ∈ uIcc (0:ℝ) 1) :
      iteratedDerivWithin j f (uIcc (0:ℝ) 1) y = z ^ j * f y := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
      (hcont j).contDiffAt hy, radialExp_iterated]
  have hpoly : taylorWithinEval f n (uIcc (0:ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (n+1), z^k / (k.factorial:ℂ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hwithin k 0 left_mem_uIcc]
    simp [f, RCLike.real_smul_eq_coe_mul, div_eq_mul_inv, mul_comm]
  have ht := taylor_integral_remainder (x₀ := (0:ℝ)) (x := 1) (n := n)
    (hcont (n+1)).contDiffOn
  rw [hpoly] at ht
  have h1 : f 1 = Complex.exp z := by simp [f]
  rw [h1] at ht
  change ‖Complex.exp z - ∑ k ∈ Finset.range (n+1), z^k / (k.factorial:ℂ)‖ ≤ _
  rw [ht]
  have hfn (t : ℝ) : ‖f t‖ = 1 := by
    have heq : f t = Complex.exp (((t*v:ℝ):ℂ)*I) := by simp [f, z, mul_assoc]
    rw [heq, norm_exp_ofReal_mul_I]
  have hz : ‖z‖ = |v| := by simp [z, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ((1-t)^n / (n.factorial:ℝ)) * |v|^(n+1) := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      · filter_upwards with t
        intro ht
        rw [hwithin _ t (Icc_subset_uIcc ⟨ht.1.le, ht.2⟩), norm_smul,
          norm_mul, norm_pow, hfn, mul_one, hz, Real.norm_eq_abs, abs_of_nonneg]
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n) (by positivity)
      · apply Continuous.intervalIntegrable
        fun_prop
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1,
        integral_pow, Nat.factorial_succ]
      simp only [sub_self, sub_zero, one_pow, zero_pow (Nat.succ_ne_zero n), Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
      field_simp


end U22E.ExteriorCollar

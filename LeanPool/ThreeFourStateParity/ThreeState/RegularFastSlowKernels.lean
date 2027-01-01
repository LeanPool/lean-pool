/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public import Mathlib.Analysis.Calculus.Deriv.Mul

public import Mathlib.Analysis.Calculus.Deriv.Inv

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exact scalar fast kernel and quantitative variation bounds for C.5 -/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Interval

namespace C153.RegularFastSlow

/-- Exact scalar variation of constants, for a complex fast coefficient
and real time. No decay bound is assumed for the trajectory. -/
theorem fast_variation_of_constants (r f : ℝ → ℂ) (γ : ℂ) (t : ℝ)
    (hr : ∀ u : ℝ, HasDerivAt r (-γ * r u + f u) u) (hf : Continuous f) :
    r t = Complex.exp (-(t : ℂ) * γ) * r 0 +
      ∫ u in 0..t, Complex.exp (((u-t : ℝ) : ℂ) * γ) * f u := by
  have hd (u : ℝ) : HasDerivAt (fun a : ℝ => Complex.exp ((a : ℂ) * γ) * r a)
      (Complex.exp ((u : ℂ) * γ) * f u) u := by
    have he : HasDerivAt (fun a : ℝ => Complex.exp ((a : ℂ) * γ))
        (Complex.exp ((u : ℂ) * γ) * γ) u := by
      simpa only [Complex.exp_eq_exp_ℂ, Complex.real_smul] using
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) γ u)
    convert he.mul (hr u) using 1
    ring
  have hi : Continuous (fun a : ℝ => Complex.exp ((a : ℂ) * γ) * f a) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul hf
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hi.intervalIntegrable 0 t)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hFTC
  let a := Complex.exp (-(t : ℂ) * γ)
  have ha : a * Complex.exp ((t : ℂ) * γ) = 1 := by
    dsimp only [a]
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  have heq : (∫ u in 0..t, Complex.exp (((u-t : ℝ) : ℂ) * γ) * f u) =
      a * ∫ u in 0..t, Complex.exp ((u : ℂ) * γ) * f u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    change Complex.exp (((u-t : ℝ) : ℂ) * γ) * f u = a * (Complex.exp ((u : ℂ) * γ) * f u)
    rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [heq, hFTC, mul_sub, ← mul_assoc, ha, one_mul]
  dsimp only [a]
  ring

theorem fast_kernel_norm (γ : ℂ) (t u : ℝ) :
    ‖Complex.exp (((u-t : ℝ) : ℂ) * γ)‖ = Real.exp (γ.re * (u-t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, mul_comm]

theorem initial_fast_kernel_norm (γ : ℂ) (t : ℝ) :
    ‖Complex.exp (-(t : ℂ) * γ)‖ = Real.exp (-(γ.re) * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, mul_comm]

/-- The exact real mass of the fast kernel on [0,t]. -/
theorem fast_kernel_mass (d t : ℝ) (hd : 0 < d) :
    (∫ u in 0..t, Real.exp (d*(u-t))) = (1-Real.exp (-d*t))/d := by
  have h (u : ℝ) : HasDerivAt (fun a : ℝ => Real.exp (d*(a-t))/d)
      (Real.exp (d*(u-t))) u := by
    have ht : HasDerivAt (fun a : ℝ => d*(a-t)) d u := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id u).sub_const t).const_mul d
    convert ht.exp.div_const d using 1
    field_simp
  have hc : Continuous (fun a : ℝ => Real.exp (d*(a-t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable 0 t)]
  simp [zero_sub, mul_neg, neg_mul, sub_div]

theorem fast_kernel_mass_le (d t : ℝ) (hd : 0 < d) :
    (∫ u in 0..t, Real.exp (d*(u-t))) ≤ 1/d := by
  rw [fast_kernel_mass d t hd]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-d*t)]) hd.le

private theorem initial_kernel_mass_le (d t : ℝ) (hd : 0 < d) :
    (∫ u in 0..t, Real.exp (-d*u)) ≤ 1/d := by
  have h (u : ℝ) : HasDerivAt (fun a : ℝ => Real.exp (-d*a)/(-d))
      (Real.exp (-d*u)) u := by
    have ht : HasDerivAt (fun a : ℝ => -d*a) (-d) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (-d)
    convert ht.exp.div_const (-d) using 1
    field_simp
  have hc : Continuous (fun a : ℝ => Real.exp (-d*a)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable 0 t)]
  have he : Real.exp (-d*t)/(-d) - Real.exp (-d*0)/(-d) = (1-Real.exp (-d*t))/d := by
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-d*t)]) hd.le

/-- The fast state at time t. Its homogeneous part decays exponentially
and its bounded forcing contributes at most F/Re γ. -/
theorem fast_norm_bound (r f : ℝ → ℂ) (γ : ℂ) (t F : ℝ)
    (ht : 0 ≤ t) (hγ : 0 < γ.re) (hF : 0 ≤ F)
    (hr : ∀ u : ℝ, HasDerivAt r (-γ * r u + f u) u) (hf : Continuous f)
    (hforcing : ∀ u ∈ Icc (0 : ℝ) t, ‖f u‖ ≤ F) :
    ‖r t‖ ≤ Real.exp (-γ.re*t) * ‖r 0‖ + F / γ.re := by
  let g : ℝ → ℂ := fun u => Complex.exp (((u-t : ℝ) : ℂ) * γ) * f u
  have hg : Continuous g := by unfold g; fun_prop
  have hk : Continuous (fun u : ℝ => Real.exp (γ.re*(u-t))*F) := by fun_prop
  rw [fast_variation_of_constants r f γ t hr hf]
  calc
    _ ≤ ‖Complex.exp (-(t : ℂ) * γ) * r 0‖ + ‖∫ u in 0..t, g u‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, initial_fast_kernel_norm]
      refine add_le_add le_rfl ?_
      have hi : (∫ u in 0..t, ‖g u‖) ≤ ∫u in 0..t, Real.exp (γ.re*(u-t))*F := by
        apply intervalIntegral.integral_mono_on ht (hg.norm.intervalIntegrable _ _)
          (hk.intervalIntegrable _ _)
        intro u hu
        dsimp only [g]
        rw [norm_mul, fast_kernel_norm]
        exact mul_le_mul_of_nonneg_left (hforcing u hu) (Real.exp_pos _).le
      apply (intervalIntegral.norm_integral_le_integral_norm ht).trans (hi.trans ?_)
      rw [intervalIntegral.integral_mul_const]
      exact (mul_le_mul_of_nonneg_right (fast_kernel_mass_le γ.re t hγ) hF).trans_eq (by ring)

/-- The integrated fast state also costs one inverse damping rate.
This includes its initially nonzero boundary layer. -/
theorem fast_L1_bound (r f : ℝ → ℂ) (γ : ℂ) (T F : ℝ)
    (hT : 0 ≤ T) (hγ : 0 < γ.re) (hF : 0 ≤ F)
    (hr : ∀ u : ℝ, HasDerivAt r (-γ * r u + f u) u) (hf : Continuous f)
    (hforcing : ∀ u ∈ Icc (0 : ℝ) T, ‖f u‖ ≤ F) :
    (∫ t in 0..T, ‖r t‖) ≤ (‖r 0‖+T*F)/γ.re := by
  have hrc : Continuous r := continuous_iff_continuousAt.mpr fun u => (hr u).continuousAt
  have hkc : Continuous (fun t : ℝ => Real.exp (-γ.re*t)*‖r 0‖+F/γ.re) := by fun_prop
  calc
    _ ≤ ∫ t in 0..T, Real.exp (-γ.re*t)*‖r 0‖+F/γ.re := by
      apply intervalIntegral.integral_mono_on hT (hrc.norm.intervalIntegrable _ _)
        (hkc.intervalIntegrable _ _)
      intro t ht
      exact fast_norm_bound r f γ t F ht.1 hγ hF hr hf
        (fun u hu => hforcing u ⟨hu.1, hu.2.trans ht.2⟩)
    _ ≤ _ := by
      have h0 : Continuous (fun t : ℝ => Real.exp (-γ.re*t)*‖r 0‖) := by fun_prop
      rw [intervalIntegral.integral_add (h0.intervalIntegrable 0 T)
        (continuous_const.intervalIntegrable 0 T), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      have hb := mul_le_mul_of_nonneg_right (initial_kernel_mass_le γ.re T hγ) (norm_nonneg (r 0))
      calc
        _ ≤ (1/γ.re)*‖r 0‖ + T*(F/γ.re) := add_le_add hb le_rfl
        _ = _ := by ring

end C153.RegularFastSlow

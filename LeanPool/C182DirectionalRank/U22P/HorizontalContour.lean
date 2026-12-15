/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

/-! Infinite horizontal contour displacement for the raw e^{-ikx} Fourier
transform. A common real L1 envelope vanishing at both ends controls all
vertical sides; the factor exp(k h) is retained *with its sign*. -/

@[expose] public section
noncomputable section
namespace U22P
open Complex MeasureTheory Filter Set
open scoped Topology Interval

/-- Fourier integral on the real line with phase `exp (-i * k * x)`. -/
def rawFourier (g : ℂ → ℂ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-I*k*x)*g x

private theorem fourNorm (k x y : ℝ) :
    ‖Complex.exp (-I*k*((x:ℂ)+y*I))‖ = Real.exp (k*y) := by
  rw [Complex.norm_exp]; congr 1
  simp [mul_re,mul_im]

theorem rawFourier_shift (g : ℂ → ℂ) (hg : Differentiable ℂ g) (h k : ℝ)
    (D : ℝ → ℝ) (hD : Integrable D) (hDp : Tendsto D atTop (𝓝 0))
    (hDm : Tendsto D atBot (𝓝 0))
    (hp : ∀ x y : ℝ, |y|≤|h| → ‖g ((x:ℂ)+y*I)‖ ≤ D x) :
    rawFourier g k = ∫ x : ℝ, Complex.exp (-I*k*((x:ℂ)+h*I))*g ((x:ℂ)+h*I) := by
  let f (z : ℂ) := Complex.exp (-I*k*z)*g z
  have hf : Differentiable ℂ f := by dsimp [f]; fun_prop
  let M := Real.exp (|k| * |h|)
  have hd (x y : ℝ) (hy : |y|≤|h|) : ‖f ((x:ℂ)+y*I)‖ ≤ M*D x := by
    dsimp [f]; rw [norm_mul,fourNorm]
    have a : k*y ≤ |k| * |h| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    exact mul_le_mul (Real.exp_le_exp.mpr a) (hp x y hy) (norm_nonneg _) (Real.exp_pos _).le
  have hint (y : ℝ) (hy : |y|≤|h|) : Integrable fun x : ℝ => f ((x:ℂ)+y*I) := by
    apply (hD.const_mul M).mono' (hf.continuous.comp
        (by fun_prop : Continuous (fun x : ℝ => (x:ℂ)+y*I))).aestronglyMeasurable
    exact .of_forall (fun x => hd x y hy)
  let V (T : ℝ) := ∫ y : ℝ in (0:ℝ)..h, f ((T:ℂ)+y*I)
  have hv (T : ℝ) : ‖V T‖ ≤ M*D T*|h| := by
    simpa [V] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun y : ℝ => f ((T:ℂ)+y*I)) (a:=0) (b:=h) (C:=M*D T) (fun y hy =>
       hd T y (by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hy)))
  have vt {l : Filter ℝ} (hd0 : Tendsto D l (𝓝 0)) : Tendsto V l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hv
    simpa using ((hd0.const_mul M).mul_const |h|)
  let topI (T : ℝ) := ∫ x : ℝ in -T..T, f ((x:ℂ)+h*I)
  let botI (T : ℝ) := ∫ x : ℝ in -T..T, f x
  have rect (T : ℝ) : botI T - topI T + I*V T - I*V (-T) = 0 := by
    have := integral_boundary_rect_eq_zero_of_differentiableOn f (-(T:ℂ)) (T+h*I)
        hf.differentiableOn
    simpa [botI,topI,V,smul_eq_mul,Complex.add_re,Complex.add_im,mul_re,mul_im] using this
  have htop := intervalIntegral_tendsto_integral (hint h le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have ibot : Integrable (fun x : ℝ => f x) := by simpa using hint 0 (by simp)
  have hbot := intervalIntegral_tendsto_integral ibot tendsto_neg_atTop_atBot tendsto_id
  have ht : Tendsto botI atTop (𝓝 (∫ x : ℝ, f ((x:ℂ)+h*I))) := by
    have z := (htop.sub ((vt hDp).const_mul I)).add (((vt hDm).comp
        tendsto_neg_atTop_atBot).const_mul I)
    simp only [mul_zero,sub_zero,add_zero] at z
    apply z.congr'
    filter_upwards with T
    change topI T-I*V T+I*V (-T)=botI T
    linear_combination -(rect T)
  exact tendsto_nhds_unique hbot ht

theorem rawFourier_bound (g : ℂ → ℂ) (hg : Differentiable ℂ g) (h k : ℝ)
    (D : ℝ → ℝ) (hD : Integrable D) (hDp : Tendsto D atTop (𝓝 0))
    (hDm : Tendsto D atBot (𝓝 0)) (hp : ∀ x y : ℝ, |y|≤|h| → ‖g ((x:ℂ)+y*I)‖ ≤ D x) :
    ‖rawFourier g k‖ ≤ Real.exp (k*h) * ∫ x : ℝ, D x := by
  rw [rawFourier_shift g hg h k D hD hDp hDm hp,←integral_const_mul]
  apply norm_integral_le_of_norm_le (hD.const_mul _)
  filter_upwards with x
  rw [norm_mul,fourNorm]
  exact mul_le_mul_of_nonneg_left (hp x h le_rfl) (Real.exp_pos _).le

end U22P

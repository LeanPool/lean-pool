/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Convex.Integral
public import LeanPool.LiYau.OU.Derivative

/-! # Weak Bakry–Émery at all times for essentially bounded measurable data -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal
namespace LiYau.OU
noncomputable section

theorem deviation (m : ℝ) (s : NNReal) :
    (∫ y, |y-m| ∂gaussianReal m s) ≤ √(s : ℝ) := by
  have I : MemLp (fun y => y-m) 2 (gaussianReal m s) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)
  have J : Integrable (fun y => |y-m|^2) (gaussianReal m s) := by
    simp only [sq_abs]
    exact I.integrable_sq
  have H := (convexOn_pow (𝕜:=ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all (gaussianReal m s) fun y => abs_nonneg (y-m)) (I.integrable (by norm_num)).abs J
  have V := variance_id_gaussianReal (μ:=m) (v:=s)
  rw [variance_eq_integral measurable_id.aemeasurable] at V
  simp only [id_eq,integral_id_gaussianReal] at V
  apply le_trans (le_abs_self _)
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  simpa only [sq_abs,id_eq] using H.trans_eq (by simpa only [sq_abs,id_eq] using V)

theorem scale {t : ℝ} (h : 0 < t) : a t / √(v t) ≤ 1 / √(2*t) := by
  have j := v_pos h
  have E : exp (2*t) * a t ^ 2 = 1 := by
    rw [a, sq, ← exp_add, ← exp_add,show 2*t+(-t+-t) = 0 by ring,exp_zero]
  have B := mul_le_mul_of_nonneg_right (add_one_le_exp (2*t)) (sq_nonneg (a t))
  rw [E] at B
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have := a_pos t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt j.le]
  unfold v
  linarith

theorem weak_BE {t : ℝ} (h : 0 < t) {f : ℝ → ℝ} (m : AEStronglyMeasurable f γ)
    {B : ℝ} (b : 0 ≤ B) (F : ∀ᵐ y ∂γ, |f y| ≤ B) (x : ℝ) :
    |deriv (P t f) x| ≤ B / √(2*t) := by
  have i : Integrable f γ := (integrable_const B).mono' m F
  have H := (differentiate h x i).2.deriv
  let μ := gaussianReal (a t*x) (variance t)
  have ac : μ ≪ γ := (gaussianReal_absolutelyContinuous _ (var_ne h)).trans
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have j := v_pos h
  have c := a_pos t
  let G := fun y => (a t / v t * B) * |y-a t*x|
  have I : Integrable G μ :=
    (((memLp_id_gaussianReal' 2 (by norm_num) (μ:=a t*x) (v:=variance t)).integrable
      (by norm_num)).sub (integrable_const (a t*x))).abs.const_mul _
  have J : ∀ᵐ y ∂μ, |slope t x y * f y| ≤ G y := by
    filter_upwards [ac.ae_le F] with y hy
    unfold G slope
    rw [abs_mul,abs_div,abs_of_pos j,abs_mul,abs_of_pos c]
    apply (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ a t * |y-a t*x| / v t)).trans
    exact le_of_eq (by ring)
  have L : Integrable (fun y => |slope t x y * f y|) μ :=
    I.mono' (continuous_abs.comp_aestronglyMeasurable
      ((show Continuous (slope t x) by unfold slope; fun_prop).aestronglyMeasurable.mul
      (m.mono_ac ac))) (by simpa only [Real.norm_eq_abs,abs_abs] using J)
  have E : deriv (P t f) x = ∫ y, slope t x y * f y ∂μ := by
    rw [H,← transition h]
    simp only [P,gradK,mul_assoc]
  rw [E]
  apply abs_integral_le_integral_abs.trans ((integral_mono_ae L I J).trans _)
  unfold G μ
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (deviation _ _) (by positivity : 0 ≤ a t / v t * B)).trans
  rw [coe_var h]
  calc
    _ = a t / √(v t) * B := by
      have R := Real.sqrt_pos.mpr j
      field_simp
      simp [sq_sqrt j.le,mul_comm]
    _ ≤ _ := by simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right (scale h) b
end
end LiYau.OU

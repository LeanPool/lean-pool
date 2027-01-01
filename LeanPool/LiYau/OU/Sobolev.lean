/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Convex.Integral
public import LeanPool.LiYau.OU.Core

/-! # The Gaussian Sobolev graph and pointwise gradient estimates on its closure -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal
namespace LiYau.OU
noncomputable section

/-- Square-integrable approximants converging in the Gaussian L² norm. -/
def Approx (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 γ ∧ (∀ n, MemLp (u n) 2 γ) ∧
    Tendsto (fun n => ∫ y, (u n y - f y)^2 ∂γ) atTop (𝓝 0)

/-- Gaussian W¹,² as the L² × L² closure of the classical derivative graph. -/
def Sobolev (f g : ℝ → ℝ) : Prop :=
  ∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 1 (u n)) ∧ (∀ n, HasCompactSupport (u n)) ∧
    Approx u f ∧ Approx (fun n => deriv (u n)) g

theorem test_limit {u : ℕ → ℝ → ℝ} {f k : ℝ → ℝ} (a : Approx u f)
    (c : Continuous k) {C : ℝ} (b : ∀ y, |k y| ≤ C) :
    Tendsto (fun n => ∫ y, k y * u n y ∂γ) atTop (𝓝 (∫ y, k y * f y ∂γ)) := by
  have I (g : ℝ → ℝ) (m : MemLp g 2 γ) : Integrable (fun y => k y * g y) γ :=
    (m.integrable (by norm_num)).bdd_mul c.aestronglyMeasurable (ae_of_all _ b)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have H := a.2.2.sqrt.const_mul C
  rw [sqrt_zero,mul_zero] at H
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) H
  let d := fun y => u n y - f y
  have D : MemLp d 2 γ := (a.2.1 n).sub a.1
  have J : Integrable (fun y => |d y|^2) γ := by simp only [sq_abs];exact D.integrable_sq
  have R := (convexOn_pow (𝕜:=ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all γ fun y => abs_nonneg (d y)) (D.integrable (by norm_num)).abs J
  simp only [sq_abs] at R
  rw [← integral_sub (I _ (a.2.1 n)) (I _ a.1),Real.norm_eq_abs]
  apply abs_integral_le_integral_abs.trans
  have L := ((I _ (a.2.1 n)).sub' (I _ a.1)).abs
  apply (integral_mono L ((D.integrable (by norm_num)).abs.const_mul C) (fun y => by
    simp only [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (b y) (abs_nonneg _))).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
    rw [← sqrt_sq_eq_abs];exact sqrt_le_sqrt R)) ((abs_nonneg _).trans (b 0))

theorem commute {f g : ℝ → ℝ} (w : Sobolev f g) {t : ℝ} (h : 0 < t) (x : ℝ) :
    deriv (P t f) x = a t * P t g x := by
  obtain ⟨u,c,k,F,G⟩ := w
  obtain ⟨C,_,b⟩ := uniform h |x|
  have L := test_limit F (grad_cont t x) (fun y => (b x le_rfl y).2)
  have R := (test_limit G (kernel_cont t x) (fun y => by
    rw [abs_of_pos (show 0 < kernel t x y from exp_pos _)]
    exact (b x le_rfl y).1)).const_mul (a t)
  rw [(differentiate h x (F.1.integrable (by norm_num))).2.deriv]
  apply tendsto_nhds_unique L
  apply R.congr'
  filter_upwards with n
  exact (core h x (c n) (k n)).symm.trans
    (differentiate h x ((F.2.1 n).integrable (by norm_num))).2.deriv

theorem quasi_BE {f g : ℝ → ℝ} (w : Sobolev f g) {t : ℝ} (h : 0 < t) (x : ℝ) :
    |deriv (P t f) x| ≤ a t * P t (fun y => |g y|) x := by
  rw [commute w h,abs_mul,abs_of_pos (a_pos _)]
  apply mul_le_mul_of_nonneg_left _ (a_pos _).le
  apply abs_integral_le_integral_abs.trans
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [abs_mul,abs_of_pos (show 0 < kernel t x y from exp_pos _)]))

theorem quadratic_BE {f g : ℝ → ℝ} (w : Sobolev f g) {t : ℝ} (h : 0 < t) (x : ℝ) :
    (deriv (P t f) x)^2 ≤ (a t)^2 * P t (fun y => (g y)^2) x := by
  rw [commute w h,mul_pow]
  obtain ⟨_,_,_,_,G⟩ := w
  exact mul_le_mul_of_nonneg_left (jensen h x G.1) (sq_nonneg _)

end
end LiYau.OU

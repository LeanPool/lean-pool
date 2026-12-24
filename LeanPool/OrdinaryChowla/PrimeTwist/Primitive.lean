/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Kernel

/-!
# The main term from translating the simple pole

A unit difference of the integrated pole primitive is a kernel value minus
a constant. Its norm decays at least as fast as the inverse frequency.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open ErdosGRH

/-- The contribution of the pole at `z+1` to the integrated sum. -/
def polePrimitive (y : ℝ) (z : ℂ) : ℂ :=
  ((y : ℂ) ^ (z + 1 + 1) - 1) / ((z + 1) * (z + 1 + 1)) - ((y : ℂ) - 1) / (z + 1)

theorem polePrimitive_eq_integral {y : ℝ} (hy : 1 ≤ y) {z : ℂ} (hz : z.re = 0) :
    (∫ u : ℝ in Set.Ioi 1, ((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z) =
      polePrimitive y z := by
  have hcut : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 y,
      ((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z = 0 := by
    intro u hu
    have hyu : y < u := lt_of_not_ge (fun h => hu.2 ⟨hu.1, h⟩)
    rw [max_eq_right (sub_nonpos.mpr hyu.le), ofReal_zero, zero_mul]
  have heq : ∀ u ∈ Set.Ioc (1 : ℝ) y, ((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z =
      (y : ℂ) * (u : ℂ) ^ z - (u : ℂ) ^ (z + 1) := by
    intro u hu
    have hu0 : 0 < u := one_pos.trans hu.1
    rw [max_eq_left (sub_nonneg.mpr hu.2), ofReal_sub,
      cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne'), cpow_one]
    ring
  have hz₁ : -1 < z.re := by simp [hz]
  have hz₂ : -1 < (z + 1).re := by simp [hz]
  have h₁ : z + 1 ≠ 0 := ne_zero_of_re_pos (by simp [hz])
  have h₂ : z + 1 + 1 ≠ 0 := ne_zero_of_re_pos (by simp [hz])
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Set.Ioc_subset_Ioi_self hcut, setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le hy, intervalIntegral.integral_sub
        ((intervalIntegral.intervalIntegrable_cpow' hz₁).const_mul _)
        (intervalIntegral.intervalIntegrable_cpow' hz₂),
      intervalIntegral.integral_const_mul, integral_cpow (Or.inl hz₁),
      integral_cpow (Or.inl hz₂), ofReal_one, one_cpow, one_cpow, polePrimitive,
      cpow_add (z + 1) 1 (ofReal_ne_zero.mpr (by linarith : y ≠ 0)), cpow_one]
  field_simp
  ring

theorem polePrimitive_diff {z : ℂ} (hz : z.re = 0) (x h : ℝ) (hh : 0 < h) :
    (1 / (h : ℂ)) * (polePrimitive (x + h) z - polePrimitive x z) =
      kernel x h (z + 1) - 1 / (z + 1) := by
  have h₁ : z + 1 ≠ 0 := ne_zero_of_re_pos (by simp [hz])
  have h₂ : z + 1 + 1 ≠ 0 := ne_zero_of_re_pos (by simp [hz])
  have h₃ : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  unfold polePrimitive kernel
  push_cast
  field_simp
  ring

theorem norm_pole_term {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (u : ℝ) :
    ‖kernel x h ((u : ℂ) * I + 1) - 1 / ((u : ℂ) * I + 1)‖ ≤
      2 * (x + h + 1) / (1 + |u|) := by
  have hre : ((u : ℂ) * I + 1).re = 1 := by simp
  have him : ((u : ℂ) * I + 1).im = u := by simp
  have ha := Complex.abs_re_le_norm ((u : ℂ) * I + 1)
  have hb := Complex.abs_im_le_norm ((u : ℂ) * I + 1)
  rw [hre, abs_one] at ha
  rw [him] at hb
  have hK := norm_kernel_le hx hh (s := (u : ℂ) * I + 1) (by simp)
  rw [hre, Real.rpow_one] at hK
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_one]
  refine (add_le_add hK le_rfl).trans ?_
  rw [← add_div]
  have hp : 0 < ‖(u : ℂ) * I + 1‖ := zero_lt_one.trans_le ha
  rw [div_le_div_iff₀ hp (by positivity)]
  calc
    _ ≤ (x + h + 1) * (2 * ‖(u : ℂ) * I + 1‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end Chowla.PrimeTwist

/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import LeanPool.LiYau.Book.Image

/-! # Euclidean normalization and square integrability of the heat profile -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

theorem bell_pos (h : 0 < t) (u v : Flat d) : 0 < bell t u v := by
  unfold bell gaussian
  positivity

theorem bell_swap (t : ℝ) (u v : Flat d) : bell t u v = bell t v u := by
  rw [bell,bell,dist_comm]

theorem bell_flip (t : ℝ) (u v : Flat d) : bell t u (mirror v) = bell t (mirror u) v := by
  rw [bell,bell,mirror_swap]

theorem bell_mass (h : 0 < t) (u : Flat d) : (∫ v, bell t u v) = 1 := by
  let b := (4*t)⁻¹
  have p : 0 < b := by unfold b; positivity
  have q : π / b = 4*π*t := by unfold b; rw [div_inv_eq_mul];ring
  have e (v : Flat d) : bell t u v =
      (4*π*t)^(-(dim d)/2) * exp (-b * ‖v-u‖^2) := by
    rw [bell,gaussian,dist_eq_norm]
    unfold b
    congr 2
    ring
  simp_rw [e]
  rw [integral_const_mul,show (∫ v : Flat d, exp (-b * ‖v-u‖^2)) =
      ∫ v : Flat d, exp (-b * ‖v‖^2) from
        integral_sub_right_eq_self (fun v => exp (-b * ‖v‖^2)) u,
    GaussianFourier.integral_rexp_neg_mul_sq_norm p,q,rank,dim,Nat.cast_add,Nat.cast_one,
    ← Real.rpow_add (by positivity),show -((d:ℝ)+1)/2+((d:ℝ)+1)/2 = 0 by ring,Real.rpow_zero]

theorem bell_int (h : 0 < t) (u : Flat d) : Integrable (bell t u) :=
  by
    by_contra e
    have w := bell_mass h u
    rw [integral_undef e] at w
    exact zero_ne_one w

theorem bell_bound (h : 0 < t) (u v : Flat d) :
    bell t u v ≤ (4*π*t)^(-(dim d)/2) := by
  unfold bell gaussian
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

theorem bell_mem (h : 0 < t) (u : Flat d) : MemLp (bell t u) 2 := by
  apply (memLp_two_iff_integrable_sq (bell_int h u).aestronglyMeasurable).mpr
  exact (bell_int h u).mul_bdd (bell_int h u).aestronglyMeasurable
    (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_pos (bell_pos h u v)]
      exact bell_bound h u v)
    |>.congr (by filter_upwards with v; simp [pow_two])

end
end LiYau.Book

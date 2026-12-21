/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Mehler

/-! # Gaussian convolution gives the semigroup law and invariance -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal
namespace LiYau.OU
noncomputable section

theorem translate {t : ℝ} (h : 0 < t) (x : ℝ) {f : ℝ → ℝ} (m : Measurable f) :
    P t f x = ∫ y, f (a t*x+y) ∂gaussianReal 0 (variance t) := by
  rw [transition h,← integral_map (φ:=fun y => a t*x+y)
    (by fun_prop) m.aestronglyMeasurable,gaussianReal_map_const_add,zero_add]

theorem average {t : ℝ} (h : 0 < t) (b : ℝ) (s : ℝ≥0) {f : ℝ → ℝ} (m : Measurable f)
    (i : Integrable f
      (gaussianReal (a t * b) (NNReal.mk (a t ^ 2) (sq_nonneg _) * s + variance t))) :
    (∫ x, P t f x ∂gaussianReal b s) =
      ∫ y, f y ∂gaussianReal (a t*b) (NNReal.mk (a t^2) (sq_nonneg _) * s + variance t) := by
  let G := fun z => ∫ y, f (z+y) ∂gaussianReal 0 (variance t)
  have g : StronglyMeasurable G :=
    StronglyMeasurable.integral_prod_right (f:=fun z y => f (z+y))
      (m.comp (show Measurable (fun z : ℝ × ℝ => z.1+z.2) by fun_prop)).stronglyMeasurable
  simp_rw [translate h _ m]
  rw [← integral_map (φ:=fun x => a t*x) (f:=G) (by fun_prop) g.aestronglyMeasurable,
    gaussianReal_map_const_mul]
  have C : Integrable f (gaussianReal (a t*b) (NNReal.mk (a t^2) (sq_nonneg _) * s) ∗
      gaussianReal 0 (variance t)) := by rwa [gaussianReal_conv_gaussianReal,add_zero]
  rw [← integral_conv C,gaussianReal_conv_gaussianReal,add_zero]

theorem invariant {t : ℝ} (h : 0 < t) {f : ℝ → ℝ} (m : Measurable f) (i : Integrable f γ) :
    (∫ x, P t f x ∂γ) = ∫ y, f y ∂γ := by
  have E : NNReal.mk (a t^2) (sq_nonneg _) * 1 + variance t = 1 := by
    ext
    simp [coe_var h,v]
  unfold γ at *
  rw [average h _ _ m (by rwa [mul_zero,E]),mul_zero,E]

theorem semigroup {t s : ℝ} (h : 0 < t) (j : 0 < s) {f : ℝ → ℝ} (m : Measurable f)
    (x : ℝ) (i : Integrable f (gaussianReal (a (s + t) * x) (variance (s + t)))) :
    P s (P t f) x = P (s+t) f x := by
  have A : a (s+t) = a t*a s := by unfold a;rw [neg_add,exp_add,mul_comm]
  have E : NNReal.mk (a t^2) (sq_nonneg _) * variance s + variance t = variance (s+t) := by
    ext
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mk,coe_var h,coe_var j,coe_var (add_pos j
      h)]
    unfold v
    rw [A]
    ring
  rw [transition j,transition (add_pos j h),average h _ _ m (by rwa [← mul_assoc,← A,E]),
    ← mul_assoc,← A,E]
end
end LiYau.OU

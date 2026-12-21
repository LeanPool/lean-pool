/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.EntropyTests
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Calculus.MeanValue

/-! On the dominated cone every bounded measurable entropy test
is recovered from compact continuous tests by clamped L1 density.
The same domination controls the nonlinear reference error. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory
noncomputable section




open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem expShift_lipschitz {M a b : ℝ} (aM : a ≤ M) (bM : b ≤ M) :
    ‖Real.exp (a-1)-Real.exp (b-1)‖≤Real.exp (M-1)*‖a-b‖ := by
  have hd (t : ℝ) : HasDerivAt (fun z : ℝ=>Real.exp (z-1)) (Real.exp (t-1)) t := by
    simpa only [Function.comp_def,id_eq,one_mul,mul_one] using
      (Real.hasDerivAt_exp (t-1)).comp t ((hasDerivAt_id t).sub_const 1)
  apply (convex_Iic M).norm_image_sub_le_of_norm_deriv_le (fun t _=>(hd t).differentiableAt)
  · intro t ht
    rw [(hd t).deriv,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (sub_le_sub_right ht _)
  · exact bM
  · exact aM

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Clip a continuous test above at `M` and then below at one. -/
def clippedTest (M : ℝ) (g : ℝ≥0∞ →ᵇ ℝ) : ℝ≥0∞→ᵇℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x=>max 1 (min M (g x)),
    continuous_const.max (continuous_const.min g.continuous)⟩

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem clipped_distance {M f x : ℝ} (h : f ∈ Icc 1 M) :
    ‖f-max 1 (min M x)‖≤‖f-x‖ := by
  have ho : 1≤M := h.1.trans h.2
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  by_cases xlo : x<1
  · rw [min_eq_right (xlo.le.trans ho),max_eq_left xlo.le,
      abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (xlo.le.trans h.1))]
    linarith
  by_cases xhi : M<x
  · rw [min_eq_left xhi.le,max_eq_right ho,
      abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.2.trans xhi.le))]
    linarith
  · rw [min_eq_right (le_of_not_gt xhi),max_eq_right (le_of_not_gt xlo)]

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem d0Tests_give_bounded_measurable (A B : FiniteMeasure ℝ≥0∞)
    (dom : (B : Measure ℝ≥0∞) ≤ (A : Measure ℝ≥0∞)) {z M : ℝ} (M1 : 1 ≤ M)
    (bt : ∀ g : ℝ≥0∞→ᵇℝ,d0Test A B g≤z)
    (f : ℝ≥0∞→ℝ) (fm : Measurable f) (fr : ∀ x,f x∈Icc 1 M) :
    (∫ s,f s ∂(A:Measure ℝ≥0∞))-(∫ s,Real.exp (f s-1) ∂(B:Measure ℝ≥0∞))≤z := by
  let μ : Measure ℝ≥0∞ := A
  let ν : Measure ℝ≥0∞ := B
  let L := Real.exp (M-1)
  have L0 : 0≤L := (Real.exp_pos _).le
  have I : Integrable f μ := by
    refine (integrable_const M).mono' fm.aestronglyMeasurable (Eventually.of_forall (fun x=>?_))
    rw [Real.norm_of_nonneg ((zero_le_one : (0:ℝ)≤1).trans (fr x).1)]
    exact (fr x).2
  have E : Integrable (fun x=>Real.exp (f x-1)) ν := by
    apply (integrable_const L).mono' (Real.continuous_exp.measurable.comp
      (fm.sub measurable_const)).aestronglyMeasurable
    refine Eventually.of_forall (fun x=>?_ )
    change ‖Real.exp (f x-1)‖≤L
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (sub_le_sub_right (fr x).2 _)
  change (∫ x,f x ∂μ)-(∫ x,Real.exp (f x-1) ∂ν)≤z
  by_contra! no
  let δ := ((∫ x,f x ∂μ)-(∫ x,Real.exp (f x-1) ∂ν)-z)/(2*(1+L))
  have dp : 0<δ := div_pos (sub_pos.mpr no) (by positivity)
  obtain ⟨g,er,_⟩:=I.exists_boundedContinuous_integral_sub_le dp
  let h := clippedTest M g
  have hi (x : ℝ≥0∞) : h x∈Icc 1 M := by
    change 1≤max 1 (min M (g x)) ∧ max 1 (min M (g x))≤M
    exact ⟨le_max_left _ _,max_le M1 (min_le_left _ _)⟩
  have D := (I.sub (test_integrable A h)).norm
  have ne : (∫ x,‖f x-h x‖ ∂μ)≤δ := by
    apply le_trans (integral_mono D (I.sub (test_integrable A g)).norm ?_) er
    intro x
    exact clipped_distance (fr x)
  have nv : (∫ x,‖f x-h x‖ ∂ν)≤δ := by
    apply le_trans (integral_mono_measure dom ?_ D) ne
    exact Eventually.of_forall (fun _=>norm_nonneg _)
  have hn : Integrable (fun x=>Real.exp (h x-1)) ν := test_integrable B (expTestShift h)
  have C : (∫ x,f x ∂μ)-(∫ x,h x ∂μ)≤δ := by
    rw [←integral_sub I (test_integrable A h)]
    exact (le_trans (integral_mono (I.sub (test_integrable A h)) D
      (fun _=>le_abs_self _)) ne)
  have C' : (∫ x,Real.exp (h x-1) ∂ν)-(∫ x,Real.exp (f x-1) ∂ν)≤L*δ := by
    rw [←integral_sub hn E]
    have domin : ∀ x,Real.exp (h x-1)-Real.exp (f x-1)≤L*‖f x-h x‖ := by
      intro x
      rw [norm_sub_rev]
      exact (le_abs_self _).trans (expShift_lipschitz (hi x).2 (fr x).2)
    have le := integral_mono (hn.sub E) ((D.mono_measure dom).const_mul L) domin
    exact le.trans (by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left nv L0)
  have test := bt h
  change (∫ x,h x ∂μ)-(∫ x,Real.exp (h x-1) ∂ν)≤z at test
  have div : δ*(2*(1+L))=(∫ x,f x ∂μ)-(∫ x,Real.exp (f x-1) ∂ν)-z := by
    unfold δ
    apply div_mul_cancel₀
    positivity
  nlinarith only [C,C',test,div,dp,L0]

end
end U12B223

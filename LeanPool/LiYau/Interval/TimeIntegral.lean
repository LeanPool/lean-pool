/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import LeanPool.LiYau.Interval.Time
public import LeanPool.LiYau.Interval.Semigroup

/-! # Time differentiation against integrable data on the interval -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

lemma timeSeries_slice (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    Continuous (timeSeries k t x) :=
  (timeSeries_continuous k).comp_continuous (f := fun z : X => (t,x,z)) (by fun_prop)
    (fun z => ⟨ht,mem_univ _⟩)

lemma timeSeries_integrable (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) {f : X → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun y => timeSeries k t x y * f y) volume := by
  refine (hf.norm.const_mul (∑' n, timeBound k t n)).mono'
    ((timeSeries_slice k ht x).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine ae_of_all _ fun y => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (timeSeries_bound k ht le_rfl x y) (norm_nonneg _)

theorem timeSeries_integral_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X)
    {f : X → ℝ} (hf : Integrable f volume) :
    HasDerivAt (fun s => ∫ y, timeSeries k s x y * f y)
      (∫ y, timeSeries (k+1) t x y * f y) t := by
  have ha := half_pos ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => timeSeries k s x y * f y)
    (F' := fun s y => timeSeries (k+1) s x y * f y)
    (Ioi_mem_nhds (half_lt_self ht))
    (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (timeSeries_integrable k hs x hf).aestronglyMeasurable)
    (timeSeries_integrable k ht x hf)
    (timeSeries_integrable (k+1) ht x hf).aestronglyMeasurable
    (ae_of_all _ fun y s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (timeSeries_bound (k+1) ha (le_of_lt hs) x y)
        (norm_nonneg _))
    (hf.norm.const_mul (∑' n, timeBound (k+1) (t/2) n))
    (ae_of_all _ fun y s hs =>
      (timeSeries_deriv k (ha.trans hs) x y).mul_const (f y))).2

theorem kernel_integral_iteratedDeriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X)
    {f : X → ℝ} (hf : Integrable f volume) :
    iteratedDeriv k (fun s => ∫ y, kernel s x y * f y) t =
      ∫ y, timeSeries k t x y * f y := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (timeSeries_integral_deriv k ht x hf).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ih hs

theorem timeSeries_mass (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    (∫ y, timeSeries (k+1) t x y) = 0 := by
  induction k generalizing t with
  | zero =>
    have hd := timeSeries_integral_deriv 0 ht x (integrable_const (1:ℝ))
    simp only [timeSeries_zero,mul_one] at hd
    apply hd.unique
    apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact kernel_mass hs x
  | succ k ih =>
    have hd := timeSeries_integral_deriv (k+1) ht x (integrable_const (1:ℝ))
    simp only [mul_one] at hd
    apply hd.unique
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ih hs

theorem timeSeries_semigroup (k : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : X) :
    (∫ z, timeSeries k s x z * kernel t z y) = timeSeries k (s+t) x y := by
  induction k generalizing s with
  | zero => simpa only [timeSeries_zero] using kernel_semigroup hs ht x y
  | succ k ih =>
    have hc : Continuous (fun z => kernel t z y) :=
      (kernel_slice ht y).congr fun z => kernel_symm t y z
    have hd := timeSeries_integral_deriv k hs x
      (hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _))
    apply hd.unique
    have h := (timeSeries_deriv k (add_pos hs ht) x y).comp s ((hasDerivAt_id' s).add_const t)
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact ih hr

end LiYau.Interval

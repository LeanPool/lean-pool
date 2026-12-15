/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualNativeNegativePressureBound
import all LeanPool.FermiWindowDepletion.C181Broader.Eq15ActualOriginalSubtypicalLimits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! # Eq16 Actual Native Negative Pressure Limit -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Negative pressure expressed as the interval integral of the original
confinement profile, including the saturated region beyond its support. -/
@[expose] def eq16NativeNegativePressure (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) w, h t

private theorem eq16_interval_profile_error (g h : ℝ → ℝ) (hg : Antitone g) (hh : Antitone h)
    (C w : ℝ) (hgs : ∀ t, C ≤ t → g t = 0) (hhs : ∀ t, C ≤ t → h t = 0) :
    |eq16NativeNegativePressure g w-eq16NativeNegativePressure h w| ≤
      ∫ t in Ioi (0 : ℝ), |g t-h t| := by
  let W := max C w
  have hIg : IntegrableOn g (Ioc (0 : ℝ) w) volume := hg.intervalIntegrable.1
  have hIh : IntegrableOn h (Ioc (0 : ℝ) w) volume := hh.intervalIntegrable.1
  have hD : IntegrableOn (fun t => |g t-h t|) (Ioc (0 : ℝ) W) volume :=
    ((hg.intervalIntegrable (μ:=volume) (a:=0) (b:=W)).1.sub
      (hh.intervalIntegrable (μ:=volume) (a:=0) (b:=W)).1).abs
  have hEq : (∫ t in Ioi (0 : ℝ), |g t-h t|) = ∫ t in Ioc (0 : ℝ) W, |g t-h t| := by
    have hsub : Ioc (0 : ℝ) W ⊆ Ioi 0 := fun _ ht => ht.1
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
    intro t ht
    have hCt : C ≤ t := (le_max_left C w).trans
      (le_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩))
    rw [hgs t hCt, hhs t hCt, sub_self, abs_zero]
  unfold eq16NativeNegativePressure
  rw [← integral_sub hIg hIh]
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) w, |g t-h t| := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (norm_integral_le_integral_norm (μ:=volume.restrict (Ioc (0 : ℝ) w)) (g-h))
    _ ≤ ∫ t in Ioc (0 : ℝ) W, |g t-h t| := setIntegral_mono_set hD
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ ht =>
        ⟨ht.1, ht.2.trans (le_max_right C w)⟩)
    _ = _ := hEq.symm

/-- Original negative-field angular pressure for every fixed nonnegative
field, along all real radii. This is Eq. (16), not the opposite-sign
positive-field pressure, and no law-coupling is inserted. -/
theorem eq16_actual_native_negative_pressure_limit {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (ca : Convex ℝ A)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (hg : ∀ R, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R))
    (hh : Antitone h) (hs : ∀ t, eq10EscapeRate M L ≤ t → h t = 0)
    (hLp : Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |g R t-h t|) atTop (𝓝 0))
    (w : ℝ) (hw : 0 ≤ w) :
    Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries F (R • A)
      (Real.exp (-w * R))) / R^(d + 1)) atTop (𝓝 (eq16NativeNegativePressure h w)) := by
  let C := eq10EscapeRate M L
  let ν := volume.real A * volume.real F / (2 * Real.pi)^d
  obtain ⟨N, hN, hNL⟩ := eq14_actual_profile_half_counts_tendsto A F hA hF ca g hg
  have hT : Tendsto (fun R : ℝ => eq16NativeNegativePressure (g R) w) atTop
      (𝓝 (eq16NativeNegativePressure h w)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hLp
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    obtain ⟨hG, hGs⟩ := eq15_actual_native_finite_profile_shape hd A F hA hF hM hL hR hP hAb
      (g R) (N R) (hN R hR)
    rw [Real.dist_eq]
    exact eq16_interval_profile_error (g R) h hG hh C w hGs hs
  have hOverL : Tendsto (fun R : ℝ => (N R : ℝ) * Real.log 2 / R^(d + 1)) atTop (𝓝 0) := by
    have H := (eq15_succ_overhead_tendsto (fun R => (N R : ℝ)) hNL).mul_const (Real.log 2)
    rw [zero_mul] at H
    convert H using 1
    funext R
    ring
  have hOverR : Tendsto (fun R : ℝ => 2 * ν / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_mul (2 * ν)
  have hTlo := hT.sub hOverL
  have hThi := hT.add hOverR
  rw [sub_zero] at hTlo
  rw [add_zero] at hThi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hTlo hThi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (eq16_actual_native_negative_pressure_bound hd A F hA hF hM hL hR hw
      hP hAb (g R) (N R) (hN R hR)).2.1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (eq16_actual_native_negative_pressure_bound hd A F hA hF hM hL hR hw
      hP hAb (g R) (N R) (hN R hR)).2.2

/-- The original observed measure's negative Laplace moment has the
same limiting pressure. The field is exactly -w with w≥0. -/
theorem eq16_actual_observed_negative_pressure_limit {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (ca : Convex ℝ A)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (hg : ∀ R, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R))
    (hh : Antitone h) (hs : ∀ t, eq10EscapeRate M L ≤ t → h t = 0)
    (hLp : Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |g R t-h t|) atTop (𝓝 0))
    (Ω : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)]
    (P : ∀ R, Measure (Ω R)) (S : ∀ R, Ω R → Finset (PhysicalSpace d))
    (hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S R ω).card) (P R))
    (law : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F))
    (w : ℝ) (hw : 0 ≤ w) :
    let ρ (R : ℝ) := Measure.map (fun ω => (S R ω).card) (P R)
    Tendsto (fun R : ℝ => -Real.log (∫ n : ℕ, Real.exp (-w * R * (n : ℝ)) ∂ρ R) / R^(d + 1))
      atTop (𝓝 (eq16NativeNegativePressure h w)) := by
  intro ρ
  apply (eq16_actual_native_negative_pressure_limit hd A F hA hF ca hM hL hP hAb
    g h hg hh hs hLp w hw).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hM := eq50_native_original_moment_series_eq_count A F hA hF (-w) R
    (P R) (S R) (hS R hR) (law R hR)
  change eq10AngularSeries F (R • A) (Real.exp (-w * R)) =
    ∫ n : ℕ, Real.exp (-w * R * (n : ℝ)) ∂ρ R at hM
  rw [hM]

end C181Broader

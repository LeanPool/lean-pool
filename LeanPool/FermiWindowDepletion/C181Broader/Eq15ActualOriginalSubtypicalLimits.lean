/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15ActualOriginalQuotaSandwich
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15NativeProfileClipLimit
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeRealRadiusProfileMoments
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Eq15 Actual Original Subtypical Limits -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Shape of the same checked finite profile, including the original
escape ceiling, derived from native eigenvalues and the exact trace. -/
theorem eq15_actual_native_finite_profile_shape {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    (g : ℝ → ℝ) (m : ℕ) (hg : IsEq14NativeProfileAndHalfCountAt A F hA hF R g m) :
    Antitone g ∧ ∀ t, eq10EscapeRate M L ≤ t → g t = 0 := by
  classical
  let ν := volume.real A * volume.real F / (2 * Real.pi)^d
  have hRp := zero_lt_one.trans_le hR
  let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F
    hF
  let _ : IsFiniteMeasure (volume.restrict (R • A)) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  obtain ⟨I, u, ell, H, he, hCut, hgR, _⟩ := hg
  have h0 (i : I) := (eq14_actual_spatial_eigen_unit_interval F (R • A) hF.measurableSet
    (hA.smul R).measurableSet u ell he i).1
  have hGap := eq15_actual_native_left_gap hd A F hF.measurableSet (hA.smul R).measurableSet
    hM hL hR hP hAb u ell he
  obtain ⟨hSum, hTr⟩ := eq14_actual_real_radius_spatial_trace F A hRp.le u ell he
  have hCap : (H.card : ℝ) ≤ 2 * ν * R^d := by
    have hC : (∑ _i ∈ H, (1 : ℝ) / 2) ≤ ∑ i ∈ H, ell i :=
      Finset.sum_le_sum (fun i hi => (hCut i).1 hi)
    have hS := hC.trans (hSum.sum_le_tsum H (fun i _ => h0 i))
    rw [Finset.sum_const, nsmul_eq_mul, hTr] at hS
    change (H.card : ℝ) * (1 / 2) ≤ ν * R^d at hS
    linarith only [hS]
  have hShape := eq14_native_finite_profile_control ell H d R (eq10EscapeRate M L) ν hRp h0 hGap
    hCap
  rw [hgR]
  exact ⟨hShape.1, hShape.2.2⟩

private theorem eq15_succ_overhead_tendsto {d : ℕ} {a : ℝ} (f : ℝ → ℝ)
    (hf : Tendsto (fun R : ℝ => f R / R^d) atTop (𝓝 a)) :
    Tendsto (fun R : ℝ => f R / R^(d + 1)) atTop (𝓝 0) := by
  have hh := hf.mul (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
  simpa only [mul_zero, ← div_eq_mul_inv, div_div, ← pow_succ] using hh

/-- Exact original Theorem 2 Eq. (15), for every real-radius family of
the original ordered-determinantal count laws and every integer quota
sequence with limit density 0≤x<ν. Both the exact singleton and lower
tail converge at R^(d+1) to the same original clipped-profile rate. -/
theorem eq15_actual_original_subtypical_limits {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (ca : Convex ℝ A)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    (Ω : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)]
    (P : ∀ R, Measure (Ω R)) (S : ∀ R, Ω R → Finset (PhysicalSpace d))
    (hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S R ω).card) (P R))
    (law : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F))
    (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (hg : ∀ R, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R))
    (hh : Antitone h) (hs : ∀ t, eq10EscapeRate M L ≤ t → h t = 0)
    (hLp : Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |g R t-h t|) atTop (𝓝 0))
    (k : ℝ → ℕ) {x : ℝ} (hx : 0 ≤ x) (hxν : x < volume.real A * volume.real F / (2 * Real.pi)^d)
    (hk : Tendsto (fun R : ℝ => (k R : ℝ) / R^d) atTop (𝓝 x)) :
    let ρ (R : ℝ) := Measure.map (fun ω => (S R ω).card) (P R)
    Tendsto (fun R : ℝ => -Real.log ((ρ R).real {k R}) / R^(d + 1)) atTop
      (𝓝 (eq15NativeDepletionRate h x)) ∧
    Tendsto (fun R : ℝ => -Real.log ((ρ R).real (Iic (k R))) / R^(d + 1)) atTop
      (𝓝 (eq15NativeDepletionRate h x)) := by
  intro ρ
  let ν := volume.real A * volume.real F / (2 * Real.pi)^d
  let C := eq10EscapeRate M L
  have hC : 0 ≤ C := by
    unfold C eq10EscapeRate
    have hM' : 0 ≤ M := zero_le_one.trans hM
    have hℓ : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    positivity
  obtain ⟨N, hN, hNL⟩ := eq14_actual_profile_half_counts_tendsto A F hA hF ca g hg
  have hShape : ∀ᶠ R : ℝ in atTop, Antitone (g R) ∧ ∀ t, C ≤ t → g R t = 0 :=
    (eventually_ge_atTop (1 : ℝ)).mono fun R hR =>
      eq15_actual_native_finite_profile_shape hd A F hA hF hM hL hR hP hAb (g R) (N R) (hN R hR)
  let T (R : ℝ) := ∫ t in Ioc (0 : ℝ) C, max (g R t - (k R : ℝ) / R^d) 0
  have hT : Tendsto T atTop (𝓝 (eq15NativeDepletionRate h x)) :=
    eq15_native_profile_clip_limit g h (fun R => (k R : ℝ) / R^d) hC hx hh hs hShape hLp hk
  let l (R : ℝ) := (N R : ℝ) * Real.log 2 / R^(d + 1)
  let r (R : ℝ) := ((k R : ℝ) * Real.log 2 + 2 * (ν * R^d)) / R^(d + 1)
  have hL0 : Tendsto l atTop (𝓝 0) := by
    have H := (eq15_succ_overhead_tendsto (fun R => (N R : ℝ)) hNL).mul_const (Real.log 2)
    rw [zero_mul] at H
    convert H using 1
    funext R
    dsimp only [l]
    ring
  have hR0 : Tendsto r atTop (𝓝 0) := by
    have H := (eq15_succ_overhead_tendsto (fun R => (k R : ℝ)) hk).mul_const (Real.log 2)
    have H' := (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_mul (2 * ν)
    have H'' := H.add H'
    rw [zero_mul, mul_zero, zero_add] at H''
    apply H''.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    dsimp only [r, Pi.add_apply, Pi.mul_apply]
    have hRp := zero_lt_one.trans_le hR
    rw [pow_succ]
    field_simp [hRp.ne']
  have hLo : Tendsto (fun R => T R-l R) atTop (𝓝 (eq15NativeDepletionRate h x)) := by
    simpa only [sub_zero] using hT.sub hL0
  have hHi : Tendsto (fun R => T R + r R) atTop (𝓝 (eq15NativeDepletionRate h x)) := by
    simpa only [add_zero] using hT.add hR0
  have hQ : ∀ᶠ R : ℝ in atTop, (k R : ℝ) / R^d < (N R : ℝ) / R^d := hk.eventually_lt hNL hxν
  have hBoth : ∀ᶠ R : ℝ in atTop,
      T R-l R ≤ -Real.log ((ρ R).real (Iic (k R))) / R^(d + 1) ∧
      -Real.log ((ρ R).real (Iic (k R))) / R^(d + 1) ≤ -Real.log ((ρ R).real {k R}) / R^(d + 1) ∧
      -Real.log ((ρ R).real {k R}) / R^(d + 1) ≤ T R + r R := by
    filter_upwards [hQ, eventually_ge_atTop (1 : ℝ)] with R hq hR
    have hq' : k R ≤ N R := Nat.cast_le.mp ((div_lt_div_iff_of_pos_right
      (pow_pos (zero_lt_one.trans_le hR) _)).1 hq).le
    exact (eq15_actual_original_quota_sandwich hd A F hA hF hM hL hR hP hAb
      (P R) (S R) (hS R hR) (law R hR) (g R) (N R) (k R) (hN R hR) hq').2
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
      (hBoth.mono (fun _ hx => hx.1.trans hx.2.1)) (hBoth.mono (fun _ hx => hx.2.2)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
      (hBoth.mono (fun _ hx => hx.1)) (hBoth.mono (fun _ hx => hx.2.1.trans hx.2.2))⟩

end C181Broader

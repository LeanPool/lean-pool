/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14WidePhysicalTorusGram
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.ContinuousMap.Basic

/-! # Eq14 Actual Wide Window Exterior -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

private theorem eq14_positive_convolution_measurable {d : ℕ} (M : Set (PhysicalSpace d))
    (hM : MeasurableSet M) (η : PhysicalSpace d → ℝ≥0∞) (hη : Measurable η) :
    Measurable (eq14PositiveSpatialConvolution M η) := by
  let S : Set (PhysicalSpace d × PhysicalSpace d) := {p | p.1-p.2 ∈ M}
  have hS : MeasurableSet S := hM.preimage (measurable_fst.sub measurable_snd)
  have ht : Measurable (S.indicator (fun p : PhysicalSpace d × PhysicalSpace d => η p.2)) :=
    (hη.comp measurable_snd).indicator hS
  have hEq : (fun x : PhysicalSpace d =>
      ∫⁻ y, S.indicator (fun p : PhysicalSpace d × PhysicalSpace d => η p.2) (x, y)) =
        eq14PositiveSpatialConvolution M η := by
    funext x
    unfold eq14PositiveSpatialConvolution
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ (fun y => x-y) ⁻¹' M
    · have hS : (x, y) ∈ S := hy
      rw [indicator_of_mem hS, indicator_of_mem hy]
    · have hS : (x, y) ∉ S := hy
      rw [indicator_of_notMem hS, indicator_of_notMem hy]
  rw [← hEq]
  exact ht.lintegral_prod_right'

private theorem eq14_positive_convolution_le_mass {d : ℕ} (M : Set (PhysicalSpace d))
    (η : PhysicalSpace d → ℝ≥0∞) (x : PhysicalSpace d) :
    eq14PositiveSpatialConvolution M η x ≤ ∫⁻ y, η y := by
  unfold eq14PositiveSpatialConvolution
  apply lintegral_mono
  intro y
  by_cases h : x-y ∈ M
  · rw [indicator_of_mem (show y ∈ (fun y => x-y) ⁻¹' M from h)]
  · rw [indicator_of_notMem (show y ∉ (fun y => x-y) ⁻¹' M from h)]
    exact zero_le

private theorem eq14_wide_torus_polynomial_measurable {d : ℕ} (L : ℝ)
    (c : PhysicalSpace d) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    Measurable (eq14WidePhysicalTorusPolynomial L c K a) := by
  let Q (x : PhysicalSpace d) : UnitAddTorus (Fin d) :=
    fun i => ((L⁻¹ * (x-c).ofLp i : ℝ) : UnitAddCircle)
  have hQ : Continuous Q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_id.sub continuous_const)))
  apply Continuous.measurable
  change Continuous fun x => ∑ j ∈ K,
    physicalForwardCoefficients L⁻¹ a j * UnitAddTorus.mFourier j (Q x)
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul ((UnitAddTorus.mFourier
    j).continuous.comp hQ))

/-- The concentration window on the unchanged physical middle cube sees
all displacements in the true positive collar at every inner-cube point. -/
theorem eq14_positive_physical_convolution_plateau {d : ℕ} (h : ℝ) (k : Fin d → ℤ)
    {q q' : ℝ} (hh : 0 < h) (hq : q < q') (η : PhysicalSpace d → ℝ≥0∞)
    {x : PhysicalSpace d} (hx : x ∈ eq14ConcentricPhysicalSubcube h k q) :
    (∫⁻ y in Metric.closedBall (0 : PhysicalSpace d) ((q'-q) * h / 4), η y) ≤
      eq14PositiveSpatialConvolution (eq14ConcentricPhysicalSubcube h k q') η x := by
  let Ball := Metric.closedBall (0 : PhysicalSpace d) ((q'-q) * h / 4)
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  unfold eq14PositiveSpatialConvolution
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ Ball
  · have hy' : -y ∈ Ball := by
      change dist (-y) 0 ≤ _
      have hy₀ : dist y 0 ≤ _ := hy
      simpa only [dist_zero_right, norm_neg] using hy₀
    have hxy : x-y ∈ eq14ConcentricPhysicalSubcube h k q' :=
      eq14_concentric_subcube_padded hh hq k
        (show x-y ∈ eq14ConcentricPhysicalSubcube h k q + Ball from
          ⟨x, hx, -y, hy', rfl⟩)
    have hP : y ∈ (fun y => x-y) ⁻¹' eq14ConcentricPhysicalSubcube h k q' := hxy
    rw [indicator_of_mem hy, indicator_of_mem hP]
  · rw [indicator_of_notMem hy]
    exact zero_le

/-- Actual windowed periodic source on the plane. Both pointwise factors
use the original aperture placements and the same Haar measures. -/
@[expose] def eq14WideWindowPhysicalEnergy {d : ℕ} (L : ℝ) (c : PhysicalSpace d)
    (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (M : Set (PhysicalSpace d)) (η : PhysicalSpace d → ℝ≥0∞) (x : PhysicalSpace d) : ℝ≥0∞ :=
  (eq14PositiveSpatialConvolution M η x)^2 *
    ENNReal.ofReal (‖eq14WidePhysicalTorusPolynomial L c K a x‖^2)

/-- Exact finite-space wide exterior leakage: periodization, the full-copy
Tonelli tail, and the native Gram identity use the *same* polynomial.
The power of the window is squared before comparing with the mass bound. -/
theorem eq14_wide_window_physical_exterior {d : ℕ} (h : ℝ) (k : Fin d → ℤ)
    {q q' L : ℝ} (hh : 0 < h) (hq : q < q') (hL : 0 < L) (hW : q * h < 2 * L)
    (c : PhysicalSpace d) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (η : PhysicalSpace d → ℝ≥0∞) (hη : Measurable η) (hMass : (∫⁻ y, η y) = 1) :
    (∫⁻ x in (eq14ConcentricPhysicalSubcube h k q')ᶜ,
      eq14WideWindowPhysicalEnergy L c K a (eq14ConcentricPhysicalSubcube h k q) η x) ≤
      ((2 : ℝ≥0∞)^d * ∫⁻ y in (Metric.closedBall (0 : PhysicalSpace d) ((q'-q) * h / 4))ᶜ, η y) *
        ENNReal.ofReal (∑ j ∈ K, ‖a j‖^2) := by
  classical
  let M := eq14ConcentricPhysicalSubcube h k q
  let D := eq14ConcentricPhysicalSubcube h k q'
  let U := (Metric.closedBall (0 : PhysicalSpace d) ((q'-q) * h / 4))ᶜ
  let w := eq14PositiveSpatialConvolution M η
  let p := eq14WidePhysicalTorusPolynomial L c K a
  let v (x : PhysicalSpace d) := ENNReal.ofReal (‖p x‖ ^ 2)
  let f := Dᶜ.indicator (fun x => w x^2 * v x)
  let Q := eq14PhysicalPeriodFundamental L c
  let B := (2 : ℝ≥0∞)^d * ∫⁻ y in U, η y
  have hm (s : ℝ) : MeasurableSet (eq14ConcentricPhysicalSubcube h k s) :=
    (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).preimage
      (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hw := eq14_positive_convolution_measurable M (hm q) η hη
  have hv : Measurable v := ((eq14_wide_torus_polynomial_measurable L c K a).norm.pow_const
    (2 : ℕ)).ennreal_ofReal
  have hf : Measurable f := ((hw.pow_const (2 : ℕ)).mul hv).indicator (hm q').compl
  have hw₁ (x : PhysicalSpace d) : w x ≤ 1 :=
    (eq14_positive_convolution_le_mass M η x).trans_eq hMass
  have hPoint (x : PhysicalSpace d) :
      (∑' j : Fin d → ℤ, f (eq14PhysicalPeriodTranslate L j + x)) ≤ B * v x := by
    let J : Set (Fin d → ℤ) := {j | x + eq14PhysicalPeriodTranslate L j ∉ D}
    have hBound (j : Fin d → ℤ) :
        f (eq14PhysicalPeriodTranslate L j + x) ≤
          J.indicator (fun j => w (x + eq14PhysicalPeriodTranslate L j)) j * v x := by
      by_cases hj : j ∈ J
      · have hD : eq14PhysicalPeriodTranslate L j + x ∈ Dᶜ := by
          change _ ∉ D
          have hj' : x + eq14PhysicalPeriodTranslate L j ∉ D := hj
          simpa only [add_comm] using hj'
        change Dᶜ.indicator (fun x => w x^2 * v x) (eq14PhysicalPeriodTranslate L j + x) ≤ _
        rw [indicator_of_mem hD, indicator_of_mem hj]
        have hvEq : v (eq14PhysicalPeriodTranslate L j + x) = v x := by
          change ENNReal.ofReal (‖p (eq14PhysicalPeriodTranslate L j + x)‖^2) = _
          rw [show p (eq14PhysicalPeriodTranslate L j + x) = p x from
            eq14_wide_physical_polynomial_periodic hL c K a x j]
        rw [hvEq, add_comm (eq14PhysicalPeriodTranslate L j) x, pow_two]
        have hSq : w (x + eq14PhysicalPeriodTranslate L j) * w (x + eq14PhysicalPeriodTranslate L
          j) ≤
            w (x + eq14PhysicalPeriodTranslate L j) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw₁
            (x + eq14PhysicalPeriodTranslate L j))
            (zero_le : 0 ≤ w (x + eq14PhysicalPeriodTranslate L j))
        exact mul_le_mul_of_nonneg_right hSq zero_le
      · have hD : eq14PhysicalPeriodTranslate L j + x ∉ Dᶜ := by
          intro h
          apply hj
          change x + eq14PhysicalPeriodTranslate L j ∉ D
          have h' : eq14PhysicalPeriodTranslate L j + x ∉ D := h
          simpa only [add_comm] using h'
        change Dᶜ.indicator (fun x => w x^2 * v x) (eq14PhysicalPeriodTranslate L j + x) ≤ _
        rw [indicator_of_notMem hD]
        exact zero_le
    calc
      _ ≤ ∑' j, J.indicator (fun j => w (x + eq14PhysicalPeriodTranslate L j)) j * v x :=
        tsum_le_tsum hBound
      _ = (∑' j : J, w (x + eq14PhysicalPeriodTranslate L j.val)) * v x := by
        rw [ENNReal.tsum_mul_right, tsum_subtype J (fun j => w (x + eq14PhysicalPeriodTranslate L
          j))]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (eq14_positive_physical_convolution_period_tail h k hh hq hL hW η hη x) zero_le
  change (∫⁻ x in Dᶜ, w x^2 * v x) ≤ B * _
  rw [← lintegral_indicator (hm q').compl]
  change (∫⁻ x, f x) ≤ B * _
  rw [eq14_physical_lintegral_periodize hL c f]
  have hjF (j : Fin d → ℤ) :
      AEMeasurable (fun x => f (eq14PhysicalPeriodTranslate L j + x)) (volume.restrict Q) :=
    (hf.comp ((measurable_const (a := eq14PhysicalPeriodTranslate L j)).add
      measurable_id)).aemeasurable
  have hSwap : (∫⁻ x in Q, ∑' j : Fin d → ℤ, f (eq14PhysicalPeriodTranslate L j + x)) =
      ∑' j : Fin d → ℤ, ∫⁻ x in Q, f (eq14PhysicalPeriodTranslate L j + x) :=
    lintegral_tsum hjF
  rw [← hSwap]
  calc
    _ ≤ ∫⁻ x in Q, B * v x := lintegral_mono hPoint
    _ = _ := by
      rw [lintegral_const_mul _ hv]
      exact congrArg (B * ·) (eq14_wide_physical_polynomial_gram hL c K a)

end C181Broader

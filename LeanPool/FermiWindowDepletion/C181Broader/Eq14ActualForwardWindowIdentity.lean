/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualWideWindowInner
public import LeanPool.FermiWindowDepletion.C181Broader.ForwardSincSpectrum
import all LeanPool.FermiWindowDepletion.C181Broader.ForwardSincSpectrum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Eq14 Actual Forward Window Identity -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise FourierTransform

namespace C181Broader

/-- Original even-power index for the retained forward analytic owner. -/
@[expose] def eq14ForwardSincIndex (R : ℝ) : ℕ := 2*⌊R⌋₊+1

/-- Original forward box bandwidth, with the exact physical cycle padding. -/
@[expose] def eq14ForwardSincA (b R : ℝ) : ℝ := b / ((2*⌊R⌋₊+2 : ℕ) : ℝ)

/-- Same per-coordinate normalization as the positive actual real wave. -/
@[expose] def eq14ForwardSincNormalizer (b R : ℝ) : ℝ :=
  eq14SincPhysicalScale b R / ∫ y, eq14SincWindowPower ⌊R⌋₊ y

/-- The retained forward centered window box is of half-width L/4, so
placing the middle physical cube requires the exact input L=2qh. -/
theorem eq14_middle_cube_eq_translate_forward_box {d : ℕ} (h q : ℝ) (k : Fin d → ℤ) :
    eq14ConcentricPhysicalSubcube h k q =
      eq14PhysicalPeriodTranslate h k +ᵥ (forwardSpatialBox (d:=d) (2 * q * h)) := by
  ext x
  rw [eq14_mem_translated_aperture]
  constructor
  · intro hx i hi
    have h' := hx i hi
    change (k i : ℝ) * h-q * h / 2 ≤ x.ofLp i ∧ x.ofLp i ≤ (k i : ℝ) * h + q * h / 2 at h'
    change -(2 * q * h / 4) ≤ x.ofLp i-h * (k i : ℝ) ∧ x.ofLp i-h * (k i : ℝ) ≤ 2 * q * h / 4
    constructor <;> nlinarith only [h'.1, h'.2, mul_comm h (k i : ℝ)]
  · intro hx i hi
    have h' := hx i hi
    change -(2 * q * h / 4) ≤ x.ofLp i-h * (k i : ℝ) ∧ x.ofLp i-h * (k i : ℝ) ≤ 2 * q * h / 4 at h'
    change (k i : ℝ) * h-q * h / 2 ≤ x.ofLp i ∧ x.ofLp i ≤ (k i : ℝ) * h + q * h / 2
    constructor <;> nlinarith only [h'.1, h'.2, mul_comm h (k i : ℝ)]

/-- Identity of the exact scaled nonnegative tensor with the established
original forward synthesis kernel, on the same Euclidean Haar chart. -/
theorem eq14_real_radius_tensor_eq_forward_kernel {d : ℕ} (b R : ℝ) (x : PhysicalSpace d) :
    eq14RealRadiusSincTensor b R x =
      forwardKernelReal (eq14ForwardSincA b R) (eq14ForwardSincIndex R)
        (eq14ForwardSincNormalizer b R) x := by
  unfold eq14RealRadiusSincTensor eq14PhysicalPositiveTensor eq14ScaledSincWeight
    eq14SincWindowPower forwardKernelReal eq14ForwardSincNormalizer eq14ForwardSincIndex
    eq14SincPhysicalScale eq14ForwardSincA
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Pointwise native positive convolution is exactly the norm readback of
the retained translated forward window; its width, center, scale and
normalization are all the same as the checked Gram and leakage objects. -/
theorem eq14_native_positive_window_forward_readback {d : ℕ}
    {b R : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (h q : ℝ) (k : Fin d → ℤ)
    (x : PhysicalSpace d) :
    eq14PositiveSpatialConvolution (eq14ConcentricPhysicalSubcube h k q)
      (fun y => ENNReal.ofReal (eq14RealRadiusSincTensor b R y)) x =
      ENNReal.ofReal ‖forwardSincWindow (2 * q * h) (eq14ForwardSincA b R)
        (eq14ForwardSincIndex R) (eq14ForwardSincNormalizer b R)
        (x - eq14PhysicalPeriodTranslate h k)‖ := by
  let M := eq14ConcentricPhysicalSubcube h k q
  let c := eq14PhysicalPeriodTranslate h k
  let W := eq14RealRadiusSincTensor (d:=d) b R
  have hBox : (fun y : PhysicalSpace d => x-y) ⁻¹' M =
      (fun y : PhysicalSpace d => x-c-y) ⁻¹' forwardSpatialBox (2 * q * h) := by
    rw [show M = c +ᵥ forwardSpatialBox (2 * q * h) from
      eq14_middle_cube_eq_translate_forward_box h
      q k]
    ext y
    simp only [mem_preimage, eq14_mem_translated_aperture]
    have hE : x-y-c = x-c-y := by abel
    rw [hE]
  have hM : MeasurableSet M :=
    (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).preimage
      (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hPre : MeasurableSet ((fun y : PhysicalSpace d => x-y) ⁻¹' M) :=
    hM.preimage (measurable_const.sub measurable_id)
  obtain ⟨hI, _, h₀, _⟩ := eq14_real_radius_sinc_tensor_mass (d:=d) hb hR
  unfold eq14PositiveSpatialConvolution
  change (∫⁻ y, ((fun y => x-y) ⁻¹' M).indicator (fun y => ENNReal.ofReal (W y)) y) = _
  rw [lintegral_indicator hPre,
    ← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (Eventually.of_forall h₀),
    forwardWindow_setIntegral, Complex.norm_real]
  rw [hBox]
  have hK : forwardKernelReal (d:=d) (eq14ForwardSincA b R) (eq14ForwardSincIndex R)
      (eq14ForwardSincNormalizer b R) = W :=
    funext fun y => (eq14_real_radius_tensor_eq_forward_kernel b R y).symm
  rw [hK, Real.norm_of_nonneg (integral_nonneg h₀)]

end C181Broader

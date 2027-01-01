/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.WitnessSupport

/-! # The certified three-tick Airy observation -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest MeasureTheory Stage1Native.SharedAction UnitAddTorus Set Filter

private theorem model_integral (j : Fin 3) (i : CubicSite) :
    (∫ u in turnBox witnessInner, modelIntegrand j i u ∂chartMeasure) =
      rootCarrier j * ((witnessGain⁻¹ : ℝ) : ℂ) *
        freeTruncation 65536 (-(airyCadence * j.val)) (markerCoordinate 0 witnessScale i) := by
  unfold modelIntegrand
  rw [MeasureTheory.integral_const_mul]
  let σ : ℝ := 2 * Real.pi * (witnessScale : ℝ)
  have hm : (0 : ℝ) < witnessScale := by norm_num [witnessScale]
  have hσ : 0 < σ := mul_pos (by positivity) hm
  have hq (u : Fin 3 → ℝ) : (witnessScale : ℝ) * radians u 0 = σ * u 0 := by
    unfold radians σ
    ring
  simp_rw [hq, sub_eq_add_neg]
  have hbox := chart_airy_comparison inner_nonnegative
    (fun a => (box_inclusion_width a).trans (outer_below_half a)) σ hσ
    (-(airyCadence * j.val)) (markerCoordinate 0 witnessScale i)
  simp only [neg_mul] at hbox
  rw [hbox]
  have hR : σ * witnessInner 0 = 65536 := by
    unfold σ witnessInner witnessRadius witnessScale
    norm_num
    field_simp [Real.pi_pos.ne']
    ring
  have hg : (2 * witnessInner 1) * (2 * witnessInner 2) / σ = witnessGain⁻¹ := by
    unfold witnessGain σ
    rw [inv_div]
  rw [hR, hg, ← mul_assoc]

private theorem native_integrable (j : Fin 3) (i : CubicSite) :
    Integrable (nativeIntegrand j i) chartMeasure := by
  have : IsFiniteMeasure chartMeasure := by unfold chartMeasure; infer_instance
  have hcT : Continuous toTorus :=
    continuous_pi fun a => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply a)
  let g := fun u : Fin 3 → ℝ =>
    mFourier i (toTorus u) * spectrumAt witnessDt witnessPacket (tick j) (toTorus u)
  have hc : Continuous g :=
    ((mFourier i).continuous.comp hcT).mul
      ((spectrumAt witnessDt witnessPacket (tick j)).continuous.comp hcT)
  have he : g = nativeIntegrand j i := by
    funext u
    change mFourier i (toTorus u) * spectrumAt witnessDt witnessPacket (tick j) (toTorus u) =
      nativeIntegrand j i u
    rw [monomial_on_lift]
    rfl
  rw [← he]
  exact Integrable.of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun u => by rw [he]; exact nativeIntegrand_size j i u)

private theorem phase_polynomial_integrable (k : (Fin 3 → ℝ) → ℝ)
    (hk : Continuous k) (carrier : ℂ) (hn : ‖carrier‖ = 1) (t x : ℝ) :
    Integrable (fun u => carrier * phase (k u ^ 3 / 3 - t * k u ^ 2 + x * k u)) chartMeasure := by
  have : IsFiniteMeasure chartMeasure := by unfold chartMeasure; infer_instance
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hpoly : Continuous (fun u => k u ^ 3 / 3 - t * k u ^ 2 + x * k u) :=
    (((hk.pow 3).div_const 3).sub (continuous_const.mul (hk.pow 2))).add
      (continuous_const.mul hk)
  have hc : Continuous (fun u => carrier * phase (k u ^ 3 / 3 - t * k u ^ 2 + x * k u)) :=
    continuous_const.mul (hphase.comp hpoly)
  exact Integrable.of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun _ => by rw [norm_mul, hn, norm_phase, one_mul])

private theorem model_integrable (j : Fin 3) (i : CubicSite) :
    Integrable (modelIntegrand j i) chartMeasure := by
  let k := fun u : Fin 3 → ℝ => (witnessScale : ℝ) * radians u 0
  have hk : Continuous k := by
    unfold k radians
    exact continuous_const.mul (continuous_const.mul (continuous_apply (0 : Fin 3)))
  exact phase_polynomial_integrable k hk (rootCarrier j) (carrier_unit j)
    (airyCadence * j.val) (markerCoordinate 0 witnessScale i)

private theorem comparison_budget :
    witnessGain * ((1 / 2 ^ 28) * chartMeasure.real (turnBox witnessInner) +
      chartMeasure.real (turnBox witnessOuter \ turnBox witnessInner)) ≤ 1 / 32 := by
  rw [mul_add, ← mul_assoc, show witnessGain * (1 / 2 ^ 28) = (1 / 2 ^ 28) * witnessGain by ring,
    mul_assoc, gain_inner_size]
  linarith [gain_shell_size]

private theorem integrated_detector_error (j : Fin 3) (i : CubicSite) (hi : i ∈ witnessScan) :
    witnessGain * ‖(∫ u, nativeIntegrand j i u ∂chartMeasure) -
      ∫ u in turnBox witnessInner, modelIntegrand j i u ∂chartMeasure‖ ≤ 1 / 32 :=
  (mul_le_mul_of_nonneg_left
    (chart_box_error (native_integrable j i) (model_integrable j i)
      (fun _ hu => witness_inside hu j hi) (nativeIntegrand_size j i) (witness_outside j i))
    gain_positive.le).trans comparison_budget

private theorem normalized_detector_error (gain : ℝ) (hg : 0 < gain)
    (carrier a z : ℂ) (hc : ‖carrier‖ = 1) :
    |gain * ‖a‖ - ‖z‖| ≤ gain * ‖a - (carrier * ((gain⁻¹ : ℝ) : ℂ) * z)‖ := by
  -- Use the norm of the reference with its two scalar factors grouped.
  have hnorm : ‖carrier * ((gain⁻¹ : ℝ) : ℂ) * z‖ = gain⁻¹ * ‖z‖ := by
    rw [norm_mul, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hg)]
  have hh := abs_norm_sub_norm_le a (carrier * ((gain⁻¹ : ℝ) : ℂ) * z)
  rw [hnorm] at hh
  have hgain : |gain * ‖a‖ - ‖z‖| ≤ gain * ‖a - (carrier * ((gain⁻¹ : ℝ) : ℂ) * z)‖ := by
    calc
      _ = |gain * (‖a‖ - gain⁻¹ * ‖z‖)| := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul]
      _ = gain * |‖a‖ - gain⁻¹ * ‖z‖| := by rw [abs_mul, abs_of_pos hg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hg.le
  exact hgain

private theorem native_integral (j : Fin 3) (i : CubicSite) :
    (∫ u, nativeIntegrand j i u ∂chartMeasure) =
      packetAt witnessDt witnessPacket (tick j) i :=
  (chart_packet witnessDt witnessPacket (tick j) i).symm

theorem witness_cutoff_match (j : Fin 3) (i : CubicSite) (hi : i ∈ witnessScan) :
    |witnessGain * detector witnessDt witnessPacket (j.val * witnessStride) i -
      ‖freeTruncation 65536 (-(airyCadence * j.val)) (markerCoordinate 0 witnessScale i)‖|
          ≤ 1 / 32 := by
  let z := freeTruncation 65536 (-(airyCadence * j.val)) (markerCoordinate 0 witnessScale i)
  let a := packetAt witnessDt witnessPacket (tick j) i
  have hn := normalized_detector_error witnessGain gain_positive (rootCarrier j) a z
      (carrier_unit j)
  have h := integrated_detector_error j i hi
  rw [native_integral j i, model_integral j i] at h
  exact hn.trans h

/-- One explicit normalized detector gain, one smooth compact aperture, and
three native tick layers on the same freely evolved C19 packet. -/
theorem explicit_witness :
    (∀ direction n, center direction (packetAt witnessDt witnessPacket n) =
      center direction (packetAt witnessDt witnessPacket 0)) ∧
    0 < weight witnessPacket ∧
    ∃ peaks : Fin 3 → CubicSite,
      (∀ j, peaks j ∈ witnessScan) ∧
      (∀ (j : Fin 3) i, i ∈ witnessScan →
        detector witnessDt witnessPacket (j.val * witnessStride) i ≤
        detector witnessDt witnessPacket (j.val * witnessStride) (peaks j)) ∧
      0 < ((peaks 2 (0 : Fin 3) : ℝ) - 2 * (peaks 1 (0 : Fin 3) : ℝ) +
        (peaks 0 (0 : Fin 3) : ℝ)) / ((witnessStride : ℝ) * witnessDt) ^ 2 :=
  ⟨witness_center,
    aperture_packet_weight_pos _ _ _ _ witness_aperture_margin,
    witness_reduces_to_native_cutoff witnessGain gain_positive witness_cutoff_match⟩

end
end C19Airy

/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativePhysicalTrialCut
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualWideWindowInner
import all LeanPool.FermiWindowDepletion.C181Broader.Eq14PositivePhysicalPeriodLeakage

/-! # Eq14 Actual Native Window Mask Bounds -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace C181Broader

/-- The checked native concentric closed cube is measurable in the same
Euclidean measure used by the restricted original synthesis. -/
theorem eq14ConcentricPhysicalSubcube_measurable {d : ℕ} (h q : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (eq14ConcentricPhysicalSubcube h k q) :=
  eq14_concentric_subcube_measurable h q k

/-- Lower mass and upper omitted mass of the *actual* normalized sinc yield
the corresponding L² masks on the same original translated trial waveform.
For cross-cube assembly both masks are cut at the common outer cube. -/
theorem eq14_actual_native_window_mask_bounds {d : ℕ} {b R h qi qm qo : ℝ}
    (hb : 0 < b) (hR : 1 ≤ R) (hh : 0 < h) (hi : 0 < qi)
    (him : qi < qm) (hmo : qm < qo) (hw : qm * h < 2 * (qi * h))
    (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hIn : ENNReal.ofReal α ≤ ∫⁻ y in Metric.closedBall (0 : PhysicalSpace d) ((qm - qi) * h / 4),
      ENNReal.ofReal (eq14RealRadiusSincTensor b R y))
    (hOut : (2 : ℝ≥0∞) ^ d *
      (∫⁻ y in (Metric.closedBall (0 : PhysicalSpace d) ((qo - qm) * h / 4))ᶜ,
        ENNReal.ofReal (eq14RealRadiusSincTensor b R y)) ≤ ENNReal.ofReal ε) :
    let u := eq14ActualCenteredForwardWave b R h qm (qi * h) k K a
    let D := eq14ConcentricPhysicalSubcube h k qo
    let hD := eq14ConcentricPhysicalSubcube_measurable h qo k
    α^2 * (∑ j ∈ K, ‖a j‖^2) ≤ ‖eq14PhysicalCut D hD u‖^2 ∧
      ‖eq14PhysicalCut Dᶜ hD.compl u‖^2 ≤ ε * (∑ j ∈ K, ‖a j‖^2) := by
  intro u D hD
  let η (y : PhysicalSpace d) := ENNReal.ofReal (eq14RealRadiusSincTensor b R y)
  let s := ∑ j ∈ K, ‖a j‖^2
  let W := eq14WideWindowPhysicalEnergy (qi * h) (eq14PhysicalPeriodTranslate h k) K a
    (eq14ConcentricPhysicalSubcube h k qm) η
  have hEtat := eq14_actual_centered_forward_wave_energy (q:=qm) (L:=qi * h) (h:=h) hb hR k K a
  change (fun x => ENNReal.ofReal (‖u x‖^2)) =ᵐ[volume] W at hEtat
  obtain ⟨hU, hM, h₀, hOne⟩ := eq14_real_radius_sinc_tensor_mass (d:=d) hb hR
  have hη : Measurable η := hM.ennreal_ofReal
  have hMass : (∫⁻ y, η y) = 1 := by
    change (∫⁻ y, ENNReal.ofReal (eq14RealRadiusSincTensor b R y)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hU (Eventually.of_forall h₀), hOne,
      ENNReal.ofReal_one]
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hDsub : eq14ConcentricPhysicalSubcube h k qi ⊆ D := by
    intro x hx
    have h' : qi < qo := him.trans hmo
    have hm : qi * h / 2 ≤ qo * h / 2 := by gcongr
    intro j hj
    have hxj := hx j hj
    exact ⟨(sub_le_sub_left hm _).trans hxj.1, hxj.2.trans (add_le_add le_rfl hm)⟩
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖eq14PhysicalCut D hD u‖)).mp
    rw [eq14PhysicalCut_norm_sq_lintegral, lintegral_congr_ae (ae_restrict_of_ae hEtat)]
    change ENNReal.ofReal (α^2 * s) ≤ ∫⁻ x in D, W x
    rw [ENNReal.ofReal_mul (sq_nonneg α), ENNReal.ofReal_pow hα]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left' hIn 2) zero_le).trans
      ((eq14_wide_window_physical_inner h k hh hi him K a η hMass).trans
        (lintegral_mono' (Measure.restrict_mono_set _ hDsub) le_rfl))
  · apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε hs)).mp
    rw [eq14PhysicalCut_norm_sq_lintegral, lintegral_congr_ae (ae_restrict_of_ae hEtat)]
    change (∫⁻ x in Dᶜ, W x) ≤ ENNReal.ofReal (ε * s)
    rw [ENNReal.ofReal_mul hε]
    exact (eq14_wide_window_physical_exterior h k hh hmo (mul_pos hi hh) hw
      (eq14PhysicalPeriodTranslate h k) K a η hη hMass).trans
      (mul_le_mul_of_nonneg_right hOut zero_le)

end C181Broader

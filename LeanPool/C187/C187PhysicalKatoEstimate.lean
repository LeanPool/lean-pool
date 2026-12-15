/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ConfigKineticFactor
public import LeanPool.C187.C187WeightedResolventJoin

/-! # Physical Kato estimate -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace C187.PassB

/-- Transfer the physical heat-kernel row estimate to the absolute pair
potential on the shifted kinetic form domain. The rate and row constant are
fixed independently of the test function. -/
theorem physical_pair_bound_at_rate {L : ℕ} {w : KatoPlane → ℝ} (hw : Measurable w)
    {rate : ℝ} (hrate : 0 < rate) {c : ℝ≥0}
    (hrow : ∀ a : KatoConfiguration L,
      (∫⁻ y, ENNReal.ofReal |pairPotential w y| * configFreeResolventKernel rate (a, y))
        ≤ (c : ℝ≥0∞))
    (u : Lp (α := KatoConfiguration L) ℂ 2)
    (hu : MemLp (freeKineticSqrtFrequency rate (configEuclideanL2 L u)) 2
      (volume : Measure (KatoEuclideanConfiguration L))) :
    (∫⁻ y, ENNReal.ofReal |pairPotential w y| * ‖u y‖ₑ ^ 2) ≤
      (c : ℝ≥0∞) * freeKineticShiftedEnergy rate (configEuclideanL2 L u) := by
  let W : KatoConfiguration L → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |pairPotential w y|
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_pairPotential hw))
  have henu : Measurable (fun y ↦ ‖u y‖ₑ ^ 2) :=
    (continuous_eNorm.measurable.comp (Lp.stronglyMeasurable u).measurable).pow_const 2
  obtain ⟨v, hv, henergy⟩ := exists_configKineticInvSqrt_preimage hrate u hu
  rw [← henergy]
  change (∫⁻ y, W y * ‖u y‖ₑ ^ 2) ≤ _
  refine lintegral_mul_le_of_min_natCast hW henu fun n ↦ ?_
  let X := KatoConfiguration L
  let μ : Measure X := volume
  let Wn : X → ℝ≥0∞ := fun y ↦ min (W y) n
  let ν : Measure X := μ.withDensity Wn
  have hWn : Measurable Wn := hW.min measurable_const
  have hC (x : X) : Wn x ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_natCast]
    exact min_le_right _ _
  let S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := configKineticInvSqrt L hrate
  let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν := (boundedDensityInclusion hC) ∘L S
  have hrow_n (a : X) : (∫⁻ y, configFreeResolventKernel rate (a, y) ∂ν) ≤ (c : ℝ≥0∞) := by
    have hpair : Measurable (fun y : X ↦ (a, y)) := measurable_const.prodMk measurable_id
    have hm : Measurable (fun y : X ↦ configFreeResolventKernel rate (a, y)) :=
      (measurable_configFreeResolventKernel L rate).comp hpair
    calc
      (∫⁻ y, configFreeResolventKernel rate (a, y) ∂ν) =
          ∫⁻ y, Wn y * configFreeResolventKernel rate (a, y) ∂μ :=
        lintegral_withDensity_eq_lintegral_mul μ hWn hm
      _ ≤ ∫⁻ y, W y * configFreeResolventKernel rate (a, y) ∂μ :=
        lintegral_mono fun y ↦ mul_le_mul_left (min_le_left _ _) _
      _ ≤ _ := hrow a
  have hpair := norm_sq_adjoint_boundedDensity_factor (μ := μ) hWn hC
      (K := configFreeResolventKernel rate) S
    (configKineticInvSqrt_adjoint L hrate) (norm_sq_configKineticInvSqrt_eq_kernel hrate)
  have hb := norm_sq_le_of_resolvent_kernel_pairing
    (measurable_configFreeResolventKernel L rate) (configFreeResolventKernel_symmetric rate)
    hrow_n A hpair v
  have hev : (A v : X → ℂ) =ᵐ[ν] u := by
    change (boundedDensityInclusion hC (S v) : X → ℂ) =ᵐ[ν] u
    change S v = u at hv
    rw [hv]
    exact coeFn_boundedDensityInclusion hC u
  calc
    (∫⁻ y, Wn y * ‖u y‖ₑ ^ 2 ∂μ) = ∫⁻ y, ‖u y‖ₑ ^ 2 ∂ν :=
      (lintegral_withDensity_eq_lintegral_mul μ hWn henu).symm
    _ = ∫⁻ y, ‖(A v) y‖ₑ ^ 2 ∂ν :=
      lintegral_congr_ae (hev.mono fun y hy ↦ congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) hy.symm)
    _ = ENNReal.ofReal (‖A v‖ ^ 2) := lintegral_enorm_sq_eq_ofReal_norm_sq (A v)
    _ ≤ ENNReal.ofReal ((c : ℝ) * ‖v‖ ^ 2) := ENNReal.ofReal_le_ofReal hb
    _ = _ := by rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end C187.PassB
